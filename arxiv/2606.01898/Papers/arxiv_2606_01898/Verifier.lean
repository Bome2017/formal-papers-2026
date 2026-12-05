module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.Subst

/-!
# Guard's Internal Proof Verifier `thmT` and Completeness (Sections 5.5 & 8.5)

This module constructs Guard's proof-enumerating verifier `thmT : Fun₁` (Definition 16 of
Guard 1963; Sections 5.5 and 8.5 of Coquand, `arXiv:2606.01898`) by course-of-values recursion
over all 17 constructors of `Deriv` with the validating-decoder invariant (returning `code(O = O)`
on invalid inputs), and proves its internal per-rule closures and completeness. Standard-model
soundness (`thmT_sound`) is proved in `VerifierSoundness.lean`.

## Main definitions

- `encDeriv`: meta-level Gödel encoding of explicit Hilbert derivation trees `Deriv A`.
- `thmT`: internal proof verifier `Fun₁` in Church's combinator grammar.

## Main results

- Internal per-rule closure equations (`thmT_at_ax0`, `imp_thmT_at_ax1` .. `imp_thmT_at_ax13`,
  `imp_thmT_at_mp`, `imp_thmT_at_sb`, `imp_thmT_at_ind`).
- `thmT_complete`: for every derivation `d : Deriv A`,
  `⊢ thmT(k_{encDeriv d}) = code(A)`.
- `eval₁_thmT_encDeriv`: standard-model completeness `eval₁ thmT (encDeriv d) = encFormula A`.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Unary code-building combinators for `thmT` -/

/-- Unary pairing combinator `mkPair₁ a b (x) = pair(a(x), b(x))`. -/
@[expose] def mkPair₁ (a b : Fun₁) : Fun₁ := .C pair a b

/-- Unary variable-code constructor `mkVar₁ k (x) = ⟨tagVar, k(x)⟩`. -/
@[expose] def mkVar₁ (k : Fun₁) : Fun₁ := mkPair₁ (const₁ tagVar) k

/-- Unary `ap₁`-code constructor. -/
@[expose] def mkAp1₁ (f t : Fun₁) : Fun₁ := mkPair₁ (const₁ tagAp1) (mkPair₁ f t)

/-- Unary `ap₂`-code constructor. -/
@[expose] def mkAp2₁ (g t₁ t₂ : Fun₁) : Fun₁ :=
  mkPair₁ (const₁ tagAp2) (mkPair₁ g (mkPair₁ t₁ t₂))

/-- Unary equation-code constructor `mkEq₁ a b (x) = ⟨tagEq, ⟨a(x), b(x)⟩⟩`. -/
@[expose] def mkEq₁ (a b : Fun₁) : Fun₁ := mkPair₁ (const₁ tagEq) (mkPair₁ a b)

/-- Unary negation-code constructor `mkNeg₁ a (x) = ⟨tagNeg, a(x)⟩`. -/
@[expose] def mkNeg₁ (a : Fun₁) : Fun₁ := mkPair₁ (const₁ tagNeg) a

/-- Unary implication-code constructor `mkImp₁ a b (x) = ⟨tagImp, ⟨a(x), b(x)⟩⟩`. -/
@[expose] def mkImp₁ (a b : Fun₁) : Fun₁ := mkPair₁ (const₁ tagImp) (mkPair₁ a b)

/-- Constant unary functor returning `codeFun₁ .o`. -/
@[expose] def codeOFun : Fun₁ := mkPair₁ (const₁ tagO) .o

/-- Constant unary functor returning `codeFun₁ .u`. -/
@[expose] def codeUFun : Fun₁ := mkPair₁ (const₁ tagU) .o

/-- Constant unary functor returning `codeFun₂ .v`. -/
@[expose] def codeVFun : Fun₁ := mkPair₁ (const₁ tagV) .o

/-- Unary `C`-code constructor. -/
@[expose] def codeCFun (g f₁ f₂ : Fun₁) : Fun₁ :=
  mkPair₁ (const₁ tagC) (mkPair₁ g (mkPair₁ f₁ f₂))

/-- Unary `R`-code constructor. -/
@[expose] def codeRFun (f g₁ g₂ : Fun₁) : Fun₁ :=
  mkPair₁ (const₁ tagR) (mkPair₁ f (mkPair₁ g₁ g₂))

/-- Constant unary functor returning `codeTrue = code(O = O)`. -/
@[expose] def codeTrueFun : Fun₁ := mkEq₁ .o .o

/-- Validating-decoder guard: returns `code(O = O)` if `cond(st) = 0`, else `body(st)`. -/
@[expose] def guard₁ (cond body : Fun₁) : Fun₁ := ifZero₁ cond codeTrueFun body

/-- Standard-model evaluation of `mkPair₁`. -/
@[simp] theorem eval₁_mkPair₁ (a b : Fun₁) (x : ℕ) :
    eval₁ (mkPair₁ a b) x = eval₂ pair (eval₁ a x) (eval₁ b x) := by
  simp only [mkPair₁, eval₁]

/-- Standard-model evaluation of `mkVar₁`. -/
@[simp] theorem eval₁_mkVar₁ (k : Fun₁) (x : ℕ) :
    eval₁ (mkVar₁ k) x = eval₂ pair tagVar (eval₁ k x) := by
  simp only [mkVar₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `mkAp1₁`. -/
@[simp] theorem eval₁_mkAp1₁ (f t : Fun₁) (x : ℕ) :
    eval₁ (mkAp1₁ f t) x = eval₂ pair tagAp1 (eval₂ pair (eval₁ f x) (eval₁ t x)) := by
  simp only [mkAp1₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `mkAp2₁`. -/
@[simp] theorem eval₁_mkAp2₁ (g t₁ t₂ : Fun₁) (x : ℕ) :
    eval₁ (mkAp2₁ g t₁ t₂) x =
      eval₂ pair tagAp2 (eval₂ pair (eval₁ g x) (eval₂ pair (eval₁ t₁ x) (eval₁ t₂ x))) := by
  simp only [mkAp2₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `mkEq₁`. -/
@[simp] theorem eval₁_mkEq₁ (a b : Fun₁) (x : ℕ) :
    eval₁ (mkEq₁ a b) x = eval₂ pair tagEq (eval₂ pair (eval₁ a x) (eval₁ b x)) := by
  simp only [mkEq₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `mkNeg₁`. -/
@[simp] theorem eval₁_mkNeg₁ (a : Fun₁) (x : ℕ) :
    eval₁ (mkNeg₁ a) x = eval₂ pair tagNeg (eval₁ a x) := by
  simp only [mkNeg₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `mkImp₁`. -/
@[simp] theorem eval₁_mkImp₁ (a b : Fun₁) (x : ℕ) :
    eval₁ (mkImp₁ a b) x = eval₂ pair tagImp (eval₂ pair (eval₁ a x) (eval₁ b x)) := by
  simp only [mkImp₁, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `codeSFun`. -/
@[simp] theorem eval₁_codeSFun (x : ℕ) : eval₁ codeSFun x = encFun₁ .s :=
  eval₁_codeSFun_eq x

/-- Standard-model evaluation of `codeOFun`. -/
@[simp] theorem eval₁_codeOFun (x : ℕ) : eval₁ codeOFun x = encFun₁ .o := by
  simp only [codeOFun, encFun₁, eval₁_mkPair₁, eval₁_const₁, eval₁]

/-- Standard-model evaluation of `codeUFun`. -/
@[simp] theorem eval₁_codeUFun (x : ℕ) : eval₁ codeUFun x = encFun₁ .u := by
  simp only [codeUFun, encFun₁, eval₁_mkPair₁, eval₁_const₁, eval₁]

/-- Standard-model evaluation of `codeVFun`. -/
@[simp] theorem eval₁_codeVFun (x : ℕ) : eval₁ codeVFun x = encFun₂ .v := by
  simp only [codeVFun, encFun₂, eval₁_mkPair₁, eval₁_const₁, eval₁]

/-- Standard-model evaluation of `codeCFun`. -/
@[simp] theorem eval₁_codeCFun (g f₁ f₂ : Fun₁) (x : ℕ) :
    eval₁ (codeCFun g f₁ f₂) x =
      eval₂ pair tagC (eval₂ pair (eval₁ g x) (eval₂ pair (eval₁ f₁ x) (eval₁ f₂ x))) := by
  simp only [codeCFun, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `codeRFun`. -/
@[simp] theorem eval₁_codeRFun (f g₁ g₂ : Fun₁) (x : ℕ) :
    eval₁ (codeRFun f g₁ g₂) x =
      eval₂ pair tagR (eval₂ pair (eval₁ f x) (eval₂ pair (eval₁ g₁ x) (eval₁ g₂ x))) := by
  simp only [codeRFun, eval₁_mkPair₁, eval₁_const₁]

/-- Standard-model evaluation of `codeTrueFun`. -/
@[simp] theorem eval₁_codeTrueFun (x : ℕ) : eval₁ codeTrueFun x = encFormula pTrue := by
  simp only [codeTrueFun, encFormula_pTrue, eval₁_mkEq₁, eval₁]

/-- Standard-model evaluation of `guard₁`. -/
@[simp] theorem eval₁_guard₁ (cond body : Fun₁) (x : ℕ) :
    eval₁ (guard₁ cond body) x =
      if eval₁ cond x = 0 then encFormula pTrue else eval₁ body x := by
  simp only [guard₁, eval₁_ifZero₁, eval₁_codeTrueFun]

/-! ### Internal evaluation helpers for code constructors -/

/-- Carneiro-lifted internal evaluation of `mkPair₁`. -/
def imp_mkPair₁_eq (a b : Fun₁) {P : Formula} {st u v : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) u))) (hb : Deriv (.imp P (.eq (.ap₁ b st) v))) :
    Deriv (.imp P (.eq (.ap₁ (mkPair₁ a b) st) (.ap₂ pair u v))) :=
  impEqTrans (impLift P (.ax_C pair a b st)) (impCong₂ pair ha hb)

/-- Carneiro-lifted internal evaluation of `mkVar₁`. -/
def imp_mkVar₁_eq (k : Fun₁) {P : Formula} {st u : Term}
    (hk : Deriv (.imp P (.eq (.ap₁ k st) u))) :
    Deriv (.imp P (.eq (.ap₁ (mkVar₁ k) st) (.ap₂ pair (numeral tagVar) u))) :=
  imp_mkPair₁_eq (const₁ tagVar) k (impLift P (const₁_eq tagVar st)) hk

/-- Carneiro-lifted internal evaluation of `mkAp1₁`. -/
def imp_mkAp1₁_eq (f t : Fun₁) {P : Formula} {st uf ut : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ f st) uf))) (ht : Deriv (.imp P (.eq (.ap₁ t st) ut))) :
    Deriv (.imp P (.eq (.ap₁ (mkAp1₁ f t) st)
      (.ap₂ pair (numeral tagAp1) (.ap₂ pair uf ut)))) :=
  imp_mkPair₁_eq (const₁ tagAp1) (mkPair₁ f t) (impLift P (const₁_eq tagAp1 st))
    (imp_mkPair₁_eq f t hf ht)

/-- Carneiro-lifted internal evaluation of `mkAp2₁`. -/
def imp_mkAp2₁_eq (g t₁ t₂ : Fun₁) {P : Formula} {st ug u1 u2 : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) ug)))
    (h1 : Deriv (.imp P (.eq (.ap₁ t₁ st) u1)))
    (h2 : Deriv (.imp P (.eq (.ap₁ t₂ st) u2))) :
    Deriv (.imp P (.eq (.ap₁ (mkAp2₁ g t₁ t₂) st)
      (.ap₂ pair (numeral tagAp2) (.ap₂ pair ug (.ap₂ pair u1 u2))))) :=
  imp_mkPair₁_eq (const₁ tagAp2) (mkPair₁ g (mkPair₁ t₁ t₂)) (impLift P (const₁_eq tagAp2 st))
    (imp_mkPair₁_eq g (mkPair₁ t₁ t₂) hg (imp_mkPair₁_eq t₁ t₂ h1 h2))

/-- Carneiro-lifted internal evaluation of `mkEq₁`. -/
def imp_mkEq₁_eq (a b : Fun₁) {P : Formula} {st u v : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) u))) (hb : Deriv (.imp P (.eq (.ap₁ b st) v))) :
    Deriv (.imp P (.eq (.ap₁ (mkEq₁ a b) st) (.ap₂ pair (numeral tagEq) (.ap₂ pair u v)))) :=
  imp_mkPair₁_eq (const₁ tagEq) (mkPair₁ a b) (impLift P (const₁_eq tagEq st))
    (imp_mkPair₁_eq a b ha hb)

/-- Carneiro-lifted internal evaluation of `mkNeg₁`. -/
def imp_mkNeg₁_eq (a : Fun₁) {P : Formula} {st u : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) u))) :
    Deriv (.imp P (.eq (.ap₁ (mkNeg₁ a) st) (.ap₂ pair (numeral tagNeg) u))) :=
  imp_mkPair₁_eq (const₁ tagNeg) a (impLift P (const₁_eq tagNeg st)) ha

/-- Carneiro-lifted internal evaluation of `mkImp₁`. -/
def imp_mkImp₁_eq (a b : Fun₁) {P : Formula} {st u v : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) u))) (hb : Deriv (.imp P (.eq (.ap₁ b st) v))) :
    Deriv (.imp P (.eq (.ap₁ (mkImp₁ a b) st) (.ap₂ pair (numeral tagImp) (.ap₂ pair u v)))) :=
  imp_mkPair₁_eq (const₁ tagImp) (mkPair₁ a b) (impLift P (const₁_eq tagImp st))
    (imp_mkPair₁_eq a b ha hb)

private def imp_codeOFun_eq (P : Formula) (st : Term) :
    Deriv (.imp P (.eq (.ap₁ codeOFun st) (codeFun₁ .o))) :=
  imp_mkPair₁_eq (const₁ tagO) .o (impLift P (const₁_eq tagO st)) (impLift P (.ax_o st))

private def imp_codeUFun_eq (P : Formula) (st : Term) :
    Deriv (.imp P (.eq (.ap₁ codeUFun st) (codeFun₁ .u))) :=
  imp_mkPair₁_eq (const₁ tagU) .o (impLift P (const₁_eq tagU st)) (impLift P (.ax_o st))

private def imp_codeVFun_eq (P : Formula) (st : Term) :
    Deriv (.imp P (.eq (.ap₁ codeVFun st) (codeFun₂ .v))) :=
  imp_mkPair₁_eq (const₁ tagV) .o (impLift P (const₁_eq tagV st)) (impLift P (.ax_o st))

private def imp_codeCFun_eq (g f₁ f₂ : Fun₁) {P : Formula} {st ug u1 u2 : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) ug)))
    (h1 : Deriv (.imp P (.eq (.ap₁ f₁ st) u1)))
    (h2 : Deriv (.imp P (.eq (.ap₁ f₂ st) u2))) :
    Deriv (.imp P (.eq (.ap₁ (codeCFun g f₁ f₂) st)
      (.ap₂ pair (numeral tagC) (.ap₂ pair ug (.ap₂ pair u1 u2))))) :=
  imp_mkPair₁_eq (const₁ tagC) (mkPair₁ g (mkPair₁ f₁ f₂)) (impLift P (const₁_eq tagC st))
    (imp_mkPair₁_eq g (mkPair₁ f₁ f₂) hg (imp_mkPair₁_eq f₁ f₂ h1 h2))

private def imp_codeRFun_eq (f g₁ g₂ : Fun₁) {P : Formula} {st uf u1 u2 : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ f st) uf)))
    (h1 : Deriv (.imp P (.eq (.ap₁ g₁ st) u1)))
    (h2 : Deriv (.imp P (.eq (.ap₁ g₂ st) u2))) :
    Deriv (.imp P (.eq (.ap₁ (codeRFun f g₁ g₂) st)
      (.ap₂ pair (numeral tagR) (.ap₂ pair uf (.ap₂ pair u1 u2))))) :=
  imp_mkPair₁_eq (const₁ tagR) (mkPair₁ f (mkPair₁ g₁ g₂)) (impLift P (const₁_eq tagR st))
    (imp_mkPair₁_eq f (mkPair₁ g₁ g₂) hf (imp_mkPair₁_eq g₁ g₂ h1 h2))

private def imp_guard₁_one (cond body : Fun₁) {P : Formula} {st : Term}
    (h : Deriv (.imp P (.eq (.ap₁ cond st) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ (guard₁ cond body) st) (.ap₁ body st))) :=
  imp_ifZero₁_succ cond codeTrueFun body (w := .O) h

private def imp_eqb_one (a b : Fun₁) {P : Formula} {st u : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) u))) (hb : Deriv (.imp P (.eq (.ap₁ b st) u))) :
    Deriv (.imp P (.eq (.ap₁ (.C eqb a b) st) (numeral 1))) :=
  impEqTrans (impLift P (.ax_C eqb a b st))
    (impEqTrans (impCong₂ eqb ha hb) (impLift P (eqb_self u)))

/-! ### Definition of Guard's verifier `thmT` and `encDeriv` -/

/-- Step function of Guard's verifier `thmT` handling all 17 constructors of `Deriv` and returning
    `code(O = O)` on invalid inputs (validating-decoder invariant, Section 8.5). -/
@[expose] def thmTStep : Fun₁ :=
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let p21 := comp₁ fst p2
  let p22 := comp₁ snd p2
  let p221 := comp₁ fst p22
  let p222 := comp₁ snd p22
  let p2221 := comp₁ fst p222
  let p2222 := comp₁ snd p222
  let fp := covLookup p1
  let fq := covLookup p2
  let fb := covLookup p21
  let fs := covLookup p22
  let fsA := comp₁ fst (comp₁ snd fs)
  let fsB := comp₁ snd (comp₁ snd fs)
  switch₁ stTag codeTrueFun
    [ (tagAx0, mkNeg₁ (mkEq₁ (mkAp1₁ codeSFun .o) .o)),
      (tagAx1, guard₁ (comp₁ isTerm stPay) (mkEq₁ (mkAp1₁ codeOFun stPay) .o)),
      (tagAx2, guard₁ (comp₁ isTerm stPay) (mkEq₁ (mkAp1₁ codeUFun stPay) stPay)),
      (tagAx3, guard₁ (and₁ (comp₁ isTerm p1) (comp₁ isTerm p2))
        (mkEq₁ (mkAp2₁ codeVFun p1 p2) p2)),
      (tagAx4, guard₁ (and₁ (comp₁ isTerm p1) (and₁ (comp₁ isTerm p21) (comp₁ isTerm p22)))
        (mkImp₁ (mkEq₁ p1 p21) (mkImp₁ (mkEq₁ p1 p22) (mkEq₁ p21 p22)))),
      (tagAx5, guard₁ (and₁ (comp₁ isFun₁ p1) (and₁ (comp₁ isTerm p21) (comp₁ isTerm p22)))
        (mkImp₁ (mkEq₁ p21 p22) (mkEq₁ (mkAp1₁ p1 p21) (mkAp1₁ p1 p22)))),
      (tagAx6, guard₁ (and₁ (comp₁ isFun₂ p1)
          (and₁ (comp₁ isTerm p21) (and₁ (comp₁ isTerm p221) (comp₁ isTerm p222))))
        (mkImp₁ (mkEq₁ p21 p221) (mkEq₁ (mkAp2₁ p1 p21 p222) (mkAp2₁ p1 p221 p222)))),
      (tagAx7, guard₁ (and₁ (comp₁ isFun₂ p1)
          (and₁ (comp₁ isTerm p21) (and₁ (comp₁ isTerm p221) (comp₁ isTerm p222))))
        (mkImp₁ (mkEq₁ p21 p221) (mkEq₁ (mkAp2₁ p1 p222 p21) (mkAp2₁ p1 p222 p221)))),
      (tagAx8, guard₁ (and₁ (comp₁ isFun₂ p1)
          (and₁ (comp₁ isFun₁ p21) (and₁ (comp₁ isFun₁ p221) (comp₁ isTerm p222))))
        (mkEq₁ (mkAp1₁ (codeCFun p1 p21 p221) p222)
          (mkAp2₁ p1 (mkAp1₁ p21 p222) (mkAp1₁ p221 p222)))),
      (tagAx9, guard₁ (and₁ (comp₁ isFun₁ p1)
          (and₁ (comp₁ isFun₂ p21) (and₁ (comp₁ isFun₂ p221) (comp₁ isTerm p222))))
        (mkEq₁ (mkAp2₁ (codeRFun p1 p21 p221) p222 .o) (mkAp1₁ p1 p222))),
      (tagAx10, guard₁ (and₁ (comp₁ isFun₁ p1)
          (and₁ (comp₁ isFun₂ p21) (and₁ (comp₁ isFun₂ p221)
            (and₁ (comp₁ isTerm p2221) (comp₁ isTerm p2222)))))
        (mkEq₁ (mkAp2₁ (codeRFun p1 p21 p221) p2221 (mkAp1₁ codeSFun p2222))
          (mkAp2₁ p21 (mkAp2₁ p221 p2221 p2222) (mkAp2₁ (codeRFun p1 p21 p221) p2221 p2222)))),
      (tagAx11, guard₁ (and₁ (comp₁ isFormula p1) (comp₁ isFormula p2))
        (mkImp₁ p1 (mkImp₁ p2 p1))),
      (tagAx12, guard₁ (and₁ (comp₁ isFormula p1)
          (and₁ (comp₁ isFormula p21) (comp₁ isFormula p22)))
        (mkImp₁ (mkImp₁ p1 (mkImp₁ p21 p22)) (mkImp₁ (mkImp₁ p1 p21) (mkImp₁ p1 p22)))),
      (tagAx13, guard₁ (and₁ (comp₁ isFormula p1) (comp₁ isFormula p2))
        (mkImp₁ (mkImp₁ (mkNeg₁ p1) (mkNeg₁ p2)) (mkImp₁ p2 p1))),
      (tagMp, guard₁ (and₁ (.C eqb (comp₁ fst fp) (const₁ tagImp))
          (.C eqb (comp₁ fst (comp₁ snd fp)) fq))
        (comp₁ snd (comp₁ snd fp))),
      (tagSb, guard₁ (and₁ (comp₁ isPos p1) (comp₁ isTerm (comp₁ snd p1)))
        (.C sbf p1 fq)),
      (tagInd, guard₁ (and₁ (.C eqb (comp₁ fst fs) (const₁ tagImp))
          (and₁ (.C eqb (.C sbf (mkPair₁ p1 .o) fsA) fb)
            (.C eqb (.C sbf (mkPair₁ p1 (mkAp1₁ codeSFun (mkVar₁ p1))) fsA) fsB)))
        fsA) ]

/-- Guard's internal proof verifier `thmT : Fun₁` (Definition 16 of Guard 1963; Section 5.5). -/
@[expose] def thmT : Fun₁ := cov₁ codeTrueFun thmTStep

/-- Meta-level Gödel encoding of explicit Hilbert derivation trees `Deriv A`. -/
@[expose] def encDeriv : {A : Formula} → Deriv A → ℕ
  | _, .ax_succ_nonzero => eval₂ pair tagAx0 0
  | _, .ax_o t => eval₂ pair tagAx1 (encTerm t)
  | _, .ax_u t => eval₂ pair tagAx2 (encTerm t)
  | _, .ax_v a b => eval₂ pair tagAx3 (eval₂ pair (encTerm a) (encTerm b))
  | _, .ax_eqTrans x y z =>
    eval₂ pair tagAx4 (eval₂ pair (encTerm x) (eval₂ pair (encTerm y) (encTerm z)))
  | _, .ax_eqCong₁ f a b =>
    eval₂ pair tagAx5 (eval₂ pair (encFun₁ f) (eval₂ pair (encTerm a) (encTerm b)))
  | _, .ax_eqCongL g a b c =>
    eval₂ pair tagAx6
      (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c))))
  | _, .ax_eqCongR g a b c =>
    eval₂ pair tagAx7
      (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c))))
  | _, .ax_C g f₁ f₂ t =>
    eval₂ pair tagAx8
      (eval₂ pair (encFun₂ g) (eval₂ pair (encFun₁ f₁) (eval₂ pair (encFun₁ f₂) (encTerm t))))
  | _, .ax_R_base f g₁ g₂ x =>
    eval₂ pair tagAx9
      (eval₂ pair (encFun₁ f) (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (encTerm x))))
  | _, .ax_R_step f g₁ g₂ x n =>
    eval₂ pair tagAx10
      (eval₂ pair (encFun₁ f)
        (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (eval₂ pair (encTerm x) (encTerm n)))))
  | _, .axK A B => eval₂ pair tagAx11 (eval₂ pair (encFormula A) (encFormula B))
  | _, .axS A B C =>
    eval₂ pair tagAx12 (eval₂ pair (encFormula A) (eval₂ pair (encFormula B) (encFormula C)))
  | _, .axNeg A B => eval₂ pair tagAx13 (eval₂ pair (encFormula A) (encFormula B))
  | _, .mp d₁ d₂ => eval₂ pair tagMp (eval₂ pair (encDeriv d₁) (encDeriv d₂))
  | _, .ruleInst a t d =>
    eval₂ pair tagSb (eval₂ pair (eval₂ pair a (encTerm t)) (encDeriv d))
  | _, .ruleIndNat a dB dS =>
    eval₂ pair tagInd (eval₂ pair a (eval₂ pair (encDeriv dB) (encDeriv dS)))

/-! ### Internal per-rule closure theorems of `thmT` -/

private def imp_thmT_dispatch (tag : ℕ) {P : Formula} (pay : Term) {f : Fun₁}
    (hfind : [(tagAx0, mkNeg₁ (mkEq₁ (mkAp1₁ codeSFun .o) .o)),
      (tagAx1, guard₁ (comp₁ isTerm stPay) (mkEq₁ (mkAp1₁ codeOFun stPay) .o)),
      (tagAx2, guard₁ (comp₁ isTerm stPay) (mkEq₁ (mkAp1₁ codeUFun stPay) stPay)),
      (tagAx3, guard₁ (and₁ (comp₁ isTerm (comp₁ fst stPay)) (comp₁ isTerm (comp₁ snd stPay)))
        (mkEq₁ (mkAp2₁ codeVFun (comp₁ fst stPay) (comp₁ snd stPay)) (comp₁ snd stPay))),
      (tagAx4, guard₁ (and₁ (comp₁ isTerm (comp₁ fst stPay))
          (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd stPay)))
            (comp₁ isTerm (comp₁ snd (comp₁ snd stPay)))))
        (mkImp₁ (mkEq₁ (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay)))
          (mkImp₁ (mkEq₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd stPay)))
            (mkEq₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ snd (comp₁ snd stPay)))))),
      (tagAx5, guard₁ (and₁ (comp₁ isFun₁ (comp₁ fst stPay))
          (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd stPay)))
            (comp₁ isTerm (comp₁ snd (comp₁ snd stPay)))))
        (mkImp₁ (mkEq₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ snd (comp₁ snd stPay)))
          (mkEq₁ (mkAp1₁ (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay)))
            (mkAp1₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd stPay)))))),
      (tagAx6, guard₁ (and₁ (comp₁ isFun₂ (comp₁ fst stPay))
          (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd stPay)))
            (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (comp₁ isTerm (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))
        (mkImp₁ (mkEq₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
          (mkEq₁ (mkAp2₁ (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay))
              (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
            (mkAp2₁ (comp₁ fst stPay) (comp₁ fst (comp₁ snd (comp₁ snd stPay)))
              (comp₁ snd (comp₁ snd (comp₁ snd stPay))))))),
      (tagAx7, guard₁ (and₁ (comp₁ isFun₂ (comp₁ fst stPay))
          (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd stPay)))
            (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (comp₁ isTerm (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))
        (mkImp₁ (mkEq₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
          (mkEq₁ (mkAp2₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd (comp₁ snd stPay)))
              (comp₁ fst (comp₁ snd stPay)))
            (mkAp2₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd (comp₁ snd stPay)))
              (comp₁ fst (comp₁ snd (comp₁ snd stPay))))))),
      (tagAx8, guard₁ (and₁ (comp₁ isFun₂ (comp₁ fst stPay))
          (and₁ (comp₁ isFun₁ (comp₁ fst (comp₁ snd stPay)))
            (and₁ (comp₁ isFun₁ (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (comp₁ isTerm (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))
        (mkEq₁ (mkAp1₁ (codeCFun (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay))
              (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
            (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
          (mkAp2₁ (comp₁ fst stPay)
            (mkAp1₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
            (mkAp1₁ (comp₁ fst (comp₁ snd (comp₁ snd stPay)))
              (comp₁ snd (comp₁ snd (comp₁ snd stPay))))))),
      (tagAx9, guard₁ (and₁ (comp₁ isFun₁ (comp₁ fst stPay))
          (and₁ (comp₁ isFun₂ (comp₁ fst (comp₁ snd stPay)))
            (and₁ (comp₁ isFun₂ (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (comp₁ isTerm (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))
        (mkEq₁ (mkAp2₁ (codeRFun (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay))
              (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
            (comp₁ snd (comp₁ snd (comp₁ snd stPay))) .o)
          (mkAp1₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))),
      (tagAx10, guard₁ (and₁ (comp₁ isFun₁ (comp₁ fst stPay))
          (and₁ (comp₁ isFun₂ (comp₁ fst (comp₁ snd stPay)))
            (and₁ (comp₁ isFun₂ (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (and₁ (comp₁ isTerm (comp₁ fst (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))
                (comp₁ isTerm (comp₁ snd (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))))
        (mkEq₁ (mkAp2₁ (codeRFun (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay))
              (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
            (comp₁ fst (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
            (mkAp1₁ codeSFun (comp₁ snd (comp₁ snd (comp₁ snd (comp₁ snd stPay))))))
          (mkAp2₁ (comp₁ fst (comp₁ snd stPay))
            (mkAp2₁ (comp₁ fst (comp₁ snd (comp₁ snd stPay)))
              (comp₁ fst (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
              (comp₁ snd (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))
            (mkAp2₁ (codeRFun (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay))
                (comp₁ fst (comp₁ snd (comp₁ snd stPay))))
              (comp₁ fst (comp₁ snd (comp₁ snd (comp₁ snd stPay))))
              (comp₁ snd (comp₁ snd (comp₁ snd (comp₁ snd stPay)))))))),
      (tagAx11, guard₁ (and₁ (comp₁ isFormula (comp₁ fst stPay))
          (comp₁ isFormula (comp₁ snd stPay)))
        (mkImp₁ (comp₁ fst stPay) (mkImp₁ (comp₁ snd stPay) (comp₁ fst stPay)))),
      (tagAx12, guard₁ (and₁ (comp₁ isFormula (comp₁ fst stPay))
          (and₁ (comp₁ isFormula (comp₁ fst (comp₁ snd stPay)))
            (comp₁ isFormula (comp₁ snd (comp₁ snd stPay)))))
        (mkImp₁ (mkImp₁ (comp₁ fst stPay)
            (mkImp₁ (comp₁ fst (comp₁ snd stPay)) (comp₁ snd (comp₁ snd stPay))))
          (mkImp₁ (mkImp₁ (comp₁ fst stPay) (comp₁ fst (comp₁ snd stPay)))
            (mkImp₁ (comp₁ fst stPay) (comp₁ snd (comp₁ snd stPay)))))),
      (tagAx13, guard₁ (and₁ (comp₁ isFormula (comp₁ fst stPay))
          (comp₁ isFormula (comp₁ snd stPay)))
        (mkImp₁ (mkImp₁ (mkNeg₁ (comp₁ fst stPay)) (mkNeg₁ (comp₁ snd stPay)))
          (mkImp₁ (comp₁ snd stPay) (comp₁ fst stPay)))),
      (tagMp, guard₁ (and₁ (.C eqb (comp₁ fst (covLookup (comp₁ fst stPay))) (const₁ tagImp))
          (.C eqb (comp₁ fst (comp₁ snd (covLookup (comp₁ fst stPay))))
            (covLookup (comp₁ snd stPay))))
        (comp₁ snd (comp₁ snd (covLookup (comp₁ fst stPay))))),
      (tagSb, guard₁ (and₁ (comp₁ isPos (comp₁ fst stPay))
          (comp₁ isTerm (comp₁ snd (comp₁ fst stPay))))
        (.C sbf (comp₁ fst stPay) (covLookup (comp₁ snd stPay)))),
      (tagInd, guard₁ (and₁ (.C eqb (comp₁ fst (covLookup (comp₁ snd (comp₁ snd stPay))))
            (const₁ tagImp))
          (and₁ (.C eqb (.C sbf (mkPair₁ (comp₁ fst stPay) .o)
                (comp₁ fst (comp₁ snd (covLookup (comp₁ snd (comp₁ snd stPay))))))
              (covLookup (comp₁ fst (comp₁ snd stPay))))
            (.C eqb (.C sbf (mkPair₁ (comp₁ fst stPay)
                  (mkAp1₁ codeSFun (mkVar₁ (comp₁ fst stPay))))
                (comp₁ fst (comp₁ snd (covLookup (comp₁ snd (comp₁ snd stPay))))))
              (comp₁ snd (comp₁ snd (covLookup (comp₁ snd (comp₁ snd stPay))))))))
        (comp₁ fst (comp₁ snd (covLookup (comp₁ snd (comp₁ snd stPay))))))].find?
      (fun p ↦ decide (tag = p.1)) = some (tag, f)) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tag) pay))
      (.ap₁ f (.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tag) pay))))) :=
  let hUnf := eqTrans (cov₁_eq codeTrueFun thmTStep (.ap₂ pair (numeral tag) pay))
    (cov_pair codeTrueFun thmTStep .O (numeral tag) pay)
  let hTag := stTag_covState_cantorJ codeTrueFun thmTStep .O (numeral tag) pay
  let hSw := switch₁_eq stTag codeTrueFun _ hTag hfind
  impLift P (eqTrans hUnf hSw)

/-- Projection helper for payload tuples of `thmT`. -/
private def proj1_eq {P : Formula} {st a b : Term}
    (h : Deriv (.imp P (.eq (.ap₁ stPay st) (.ap₂ pair a b)))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ fst stPay) st) a)) :=
  impEqTrans (impLift P (comp₁_eq fst stPay st))
    (impEqTrans (impCong₁ fst h) (impLift P (fst_pair a b)))

private def proj2_eq {P : Formula} {st a b : Term}
    (h : Deriv (.imp P (.eq (.ap₁ stPay st) (.ap₂ pair a b)))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ snd stPay) st) b)) :=
  impEqTrans (impLift P (comp₁_eq snd stPay st))
    (impEqTrans (impCong₁ snd h) (impLift P (snd_pair a b)))

private def compFst_eq (g : Fun₁) {P : Formula} {st a b : Term}
    (h : Deriv (.imp P (.eq (.ap₁ g st) (.ap₂ pair a b)))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ fst g) st) a)) :=
  impEqTrans (impLift P (comp₁_eq fst g st))
    (impEqTrans (impCong₁ fst h) (impLift P (fst_pair a b)))

private def compSnd_eq (g : Fun₁) {P : Formula} {st a b : Term}
    (h : Deriv (.imp P (.eq (.ap₁ g st) (.ap₂ pair a b)))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ snd g) st) b)) :=
  impEqTrans (impLift P (comp₁_eq snd g st))
    (impEqTrans (impCong₁ snd h) (impLift P (snd_pair a b)))

private def compApply_eq (f g : Fun₁) {P : Formula} {st u v : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) u)))
    (hf : Deriv (.imp P (.eq (.ap₁ f u) v))) :
    Deriv (.imp P (.eq (.ap₁ (comp₁ f g) st) v)) :=
  impEqTrans (impEqTrans (impLift P (comp₁_eq f g st)) (impCong₁ f hg)) hf

/-- Internal closure of `thmT` on Axiom 0 (`ax_succ_nonzero`). -/
def thmT_at_ax0 (p : Term) :
    Deriv (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx0) p))
      (codeFormula (.neg (.eq (.ap₁ .s .O) .O)))) :=
  let P := Formula.eq .O .O
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx0) p)
  let hD := imp_thmT_dispatch tagAx0 (P := P) p rfl
  let hBody := imp_mkNeg₁_eq _ (imp_mkEq₁_eq _ _
    (imp_mkAp1₁_eq codeSFun .o (impLift P (codeSFun_eq st)) (impLift P (.ax_o st)))
    (impLift P (.ax_o st)))
  .mp (impEqTrans hD hBody) (eqRefl .O)

/-- Internal closure of `thmT` on Axiom 1 (`ax_o`) under `P ⊃ isTerm(t) = 1`. -/
def imp_thmT_at_ax1 {P : Formula} {t : Term}
    (ht : Deriv (.imp P (.eq (.ap₁ isTerm t) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx1) t))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .o) t)) .O)))) :=
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx1) t)
  let hD := imp_thmT_dispatch tagAx1 (P := P) t rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx1) t)
  let hG := imp_guard₁_one (comp₁ isTerm stPay) _ (compApply_eq isTerm stPay hPay ht)
  let hB := imp_mkEq₁_eq _ _ (imp_mkAp1₁_eq codeOFun stPay (imp_codeOFun_eq P st) hPay)
    (impLift P (.ax_o st))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 2 (`ax_u`) under `P ⊃ isTerm(t) = 1`. -/
def imp_thmT_at_ax2 {P : Formula} {t : Term}
    (ht : Deriv (.imp P (.eq (.ap₁ isTerm t) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx2) t))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .u) t)) t)))) :=
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx2) t)
  let hD := imp_thmT_dispatch tagAx2 (P := P) t rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx2) t)
  let hG := imp_guard₁_one (comp₁ isTerm stPay) _ (compApply_eq isTerm stPay hPay ht)
  let hB := imp_mkEq₁_eq _ _ (imp_mkAp1₁_eq codeUFun stPay (imp_codeUFun_eq P st) hPay) hPay
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 3 (`ax_v`). -/
def imp_thmT_at_ax3 {P : Formula} {a b : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx3) (.ap₂ pair a b)))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair (codeFun₂ .v) (.ap₂ pair a b))) b)))) :=
  let pay := Term.ap₂ pair a b
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx3) pay)
  let hD := imp_thmT_dispatch tagAx3 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx3) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isTerm _ hp1 ha) (compApply_eq isTerm _ hp2 hb))
  let hB := imp_mkEq₁_eq _ _ (imp_mkAp2₁_eq codeVFun _ _ (imp_codeVFun_eq P st) hp1 hp2) hp2
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 4 (`ax_eqTrans`). -/
def imp_thmT_at_ax4 {P : Formula} {x y z : Term}
    (hx : Deriv (.imp P (.eq (.ap₁ isTerm x) (numeral 1))))
    (hy : Deriv (.imp P (.eq (.ap₁ isTerm y) (numeral 1))))
    (hz : Deriv (.imp P (.eq (.ap₁ isTerm z) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx4) (.ap₂ pair x (.ap₂ pair y z))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair x y))
          (.ap₂ pair (numeral tagImp)
            (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair x z))
              (.ap₂ pair (numeral tagEq) (.ap₂ pair y z)))))))) :=
  let pay := Term.ap₂ pair x (.ap₂ pair y z)
  let hD := imp_thmT_dispatch tagAx4 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx4) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isTerm _ hp1 hx)
      (imp_and₁_one _ _ (compApply_eq isTerm _ hp21 hy) (compApply_eq isTerm _ hp22 hz)))
  let hB := imp_mkImp₁_eq _ _ (imp_mkEq₁_eq _ _ hp1 hp21)
    (imp_mkImp₁_eq _ _ (imp_mkEq₁_eq _ _ hp1 hp22) (imp_mkEq₁_eq _ _ hp21 hp22))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 5 (`ax_eqCong₁`). -/
def imp_thmT_at_ax5 {P : Formula} {f a b : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ isFun₁ f) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx5) (.ap₂ pair f (.ap₂ pair a b))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))
          (.ap₂ pair (numeral tagEq)
            (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair f a))
              (.ap₂ pair (numeral tagAp1) (.ap₂ pair f b)))))))) :=
  let pay := Term.ap₂ pair f (.ap₂ pair a b)
  let hD := imp_thmT_dispatch tagAx5 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx5) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₁ _ hp1 hf)
      (imp_and₁_one _ _ (compApply_eq isTerm _ hp21 ha) (compApply_eq isTerm _ hp22 hb)))
  let hB := imp_mkImp₁_eq _ _ (imp_mkEq₁_eq _ _ hp21 hp22)
    (imp_mkEq₁_eq _ _ (imp_mkAp1₁_eq _ _ hp1 hp21) (imp_mkAp1₁_eq _ _ hp1 hp22))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 6 (`ax_eqCongL`). -/
def imp_thmT_at_ax6 {P : Formula} {g a b c : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hc : Deriv (.imp P (.eq (.ap₁ isTerm c) (numeral 1)))) :
    Deriv (.imp P (.eq
      (.ap₁ thmT (.ap₂ pair (numeral tagAx6) (.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c)))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))
          (.ap₂ pair (numeral tagEq)
            (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair a c)))
              (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair b c))))))))) :=
  let pay := Term.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c))
  let hD := imp_thmT_dispatch tagAx6 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx6) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hp221 := compFst_eq _ hp22
  let hp222 := compSnd_eq _ hp22
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp1 hg)
      (imp_and₁_one _ _ (compApply_eq isTerm _ hp21 ha)
        (imp_and₁_one _ _ (compApply_eq isTerm _ hp221 hb) (compApply_eq isTerm _ hp222 hc))))
  let hB := imp_mkImp₁_eq _ _ (imp_mkEq₁_eq _ _ hp21 hp221)
    (imp_mkEq₁_eq _ _ (imp_mkAp2₁_eq _ _ _ hp1 hp21 hp222) (imp_mkAp2₁_eq _ _ _ hp1 hp221 hp222))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 7 (`ax_eqCongR`). -/
def imp_thmT_at_ax7 {P : Formula} {g a b c : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hc : Deriv (.imp P (.eq (.ap₁ isTerm c) (numeral 1)))) :
    Deriv (.imp P (.eq
      (.ap₁ thmT (.ap₂ pair (numeral tagAx7) (.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c)))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))
          (.ap₂ pair (numeral tagEq)
            (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair c a)))
              (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair c b))))))))) :=
  let pay := Term.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c))
  let hD := imp_thmT_dispatch tagAx7 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx7) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hp221 := compFst_eq _ hp22
  let hp222 := compSnd_eq _ hp22
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp1 hg)
      (imp_and₁_one _ _ (compApply_eq isTerm _ hp21 ha)
        (imp_and₁_one _ _ (compApply_eq isTerm _ hp221 hb) (compApply_eq isTerm _ hp222 hc))))
  let hB := imp_mkImp₁_eq _ _ (imp_mkEq₁_eq _ _ hp21 hp221)
    (imp_mkEq₁_eq _ _ (imp_mkAp2₁_eq _ _ _ hp1 hp222 hp21) (imp_mkAp2₁_eq _ _ _ hp1 hp222 hp221))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 8 (`ax_C`). -/
def imp_thmT_at_ax8 {P : Formula} {g f₁ f₂ t : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (h1 : Deriv (.imp P (.eq (.ap₁ isFun₁ f₁) (numeral 1))))
    (h2 : Deriv (.imp P (.eq (.ap₁ isFun₁ f₂) (numeral 1))))
    (ht : Deriv (.imp P (.eq (.ap₁ isTerm t) (numeral 1)))) :
    Deriv (.imp P (.eq
      (.ap₁ thmT (.ap₂ pair (numeral tagAx8) (.ap₂ pair g (.ap₂ pair f₁ (.ap₂ pair f₂ t)))))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair
          (.ap₂ pair (numeral tagAp1)
            (.ap₂ pair (.ap₂ pair (numeral tagC) (.ap₂ pair g (.ap₂ pair f₁ f₂))) t))
          (.ap₂ pair (numeral tagAp2)
            (.ap₂ pair g
              (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair f₁ t))
                (.ap₂ pair (numeral tagAp1) (.ap₂ pair f₂ t))))))))) :=
  let pay := Term.ap₂ pair g (.ap₂ pair f₁ (.ap₂ pair f₂ t))
  let hD := imp_thmT_dispatch tagAx8 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx8) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hp221 := compFst_eq _ hp22
  let hp222 := compSnd_eq _ hp22
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp1 hg)
      (imp_and₁_one _ _ (compApply_eq isFun₁ _ hp21 h1)
        (imp_and₁_one _ _ (compApply_eq isFun₁ _ hp221 h2) (compApply_eq isTerm _ hp222 ht))))
  let hB := imp_mkEq₁_eq _ _
    (imp_mkAp1₁_eq _ _ (imp_codeCFun_eq _ _ _ hp1 hp21 hp221) hp222)
    (imp_mkAp2₁_eq _ _ _ hp1 (imp_mkAp1₁_eq _ _ hp21 hp222) (imp_mkAp1₁_eq _ _ hp221 hp222))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 9 (`ax_R_base`). -/
def imp_thmT_at_ax9 {P : Formula} {f g₁ g₂ x : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ isFun₁ f) (numeral 1))))
    (h1 : Deriv (.imp P (.eq (.ap₁ isFun₂ g₁) (numeral 1))))
    (h2 : Deriv (.imp P (.eq (.ap₁ isFun₂ g₂) (numeral 1))))
    (hx : Deriv (.imp P (.eq (.ap₁ isTerm x) (numeral 1)))) :
    Deriv (.imp P (.eq
      (.ap₁ thmT (.ap₂ pair (numeral tagAx9) (.ap₂ pair f (.ap₂ pair g₁ (.ap₂ pair g₂ x)))))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair
          (.ap₂ pair (numeral tagAp2)
            (.ap₂ pair (.ap₂ pair (numeral tagR) (.ap₂ pair f (.ap₂ pair g₁ g₂)))
              (.ap₂ pair x .O)))
          (.ap₂ pair (numeral tagAp1) (.ap₂ pair f x)))))) :=
  let pay := Term.ap₂ pair f (.ap₂ pair g₁ (.ap₂ pair g₂ x))
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx9) pay)
  let hD := imp_thmT_dispatch tagAx9 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx9) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hp221 := compFst_eq _ hp22
  let hp222 := compSnd_eq _ hp22
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₁ _ hp1 hf)
      (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp21 h1)
        (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp221 h2) (compApply_eq isTerm _ hp222 hx))))
  let hB := imp_mkEq₁_eq _ _
    (imp_mkAp2₁_eq _ _ _ (imp_codeRFun_eq _ _ _ hp1 hp21 hp221) hp222 (impLift P (.ax_o st)))
    (imp_mkAp1₁_eq _ _ hp1 hp222)
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 10 (`ax_R_step`). -/
def imp_thmT_at_ax10 {P : Formula} {f g₁ g₂ x n : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ isFun₁ f) (numeral 1))))
    (h1 : Deriv (.imp P (.eq (.ap₁ isFun₂ g₁) (numeral 1))))
    (h2 : Deriv (.imp P (.eq (.ap₁ isFun₂ g₂) (numeral 1))))
    (hx : Deriv (.imp P (.eq (.ap₁ isTerm x) (numeral 1))))
    (hn : Deriv (.imp P (.eq (.ap₁ isTerm n) (numeral 1)))) :
    Deriv (.imp P (.eq
      (.ap₁ thmT (.ap₂ pair (numeral tagAx10)
        (.ap₂ pair f (.ap₂ pair g₁ (.ap₂ pair g₂ (.ap₂ pair x n))))))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair
          (.ap₂ pair (numeral tagAp2)
            (.ap₂ pair (.ap₂ pair (numeral tagR) (.ap₂ pair f (.ap₂ pair g₁ g₂)))
              (.ap₂ pair x (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .s) n)))))
          (.ap₂ pair (numeral tagAp2)
            (.ap₂ pair g₁
              (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair g₂ (.ap₂ pair x n)))
                (.ap₂ pair (numeral tagAp2)
                  (.ap₂ pair (.ap₂ pair (numeral tagR) (.ap₂ pair f (.ap₂ pair g₁ g₂)))
                    (.ap₂ pair x n)))))))))) :=
  let pay := Term.ap₂ pair f (.ap₂ pair g₁ (.ap₂ pair g₂ (.ap₂ pair x n)))
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagAx10) pay)
  let hD := imp_thmT_dispatch tagAx10 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx10) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hp221 := compFst_eq _ hp22
  let hp222 := compSnd_eq _ hp22
  let hp2221 := compFst_eq _ hp222
  let hp2222 := compSnd_eq _ hp222
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFun₁ _ hp1 hf)
      (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp21 h1)
        (imp_and₁_one _ _ (compApply_eq isFun₂ _ hp221 h2)
          (imp_and₁_one _ _ (compApply_eq isTerm _ hp2221 hx)
            (compApply_eq isTerm _ hp2222 hn)))))
  let hR := imp_codeRFun_eq _ _ _ hp1 hp21 hp221
  let hB := imp_mkEq₁_eq _ _
    (imp_mkAp2₁_eq _ _ _ hR hp2221 (imp_mkAp1₁_eq codeSFun _ (impLift P (codeSFun_eq st)) hp2222))
    (imp_mkAp2₁_eq _ _ _ hp21 (imp_mkAp2₁_eq _ _ _ hp221 hp2221 hp2222)
      (imp_mkAp2₁_eq _ _ _ hR hp2221 hp2222))
  impEqTrans (impEqTrans hD hG) hB

/-- Internal closure of `thmT` on Axiom 11 (`axK`). -/
def imp_thmT_at_ax11 {P : Formula} {A B : Term}
    (hA : Deriv (.imp P (.eq (.ap₁ isFormula A) (numeral 1))))
    (hB : Deriv (.imp P (.eq (.ap₁ isFormula B) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx11) (.ap₂ pair A B)))
      (.ap₂ pair (numeral tagImp) (.ap₂ pair A (.ap₂ pair (numeral tagImp) (.ap₂ pair B A)))))) :=
  let pay := Term.ap₂ pair A B
  let hD := imp_thmT_dispatch tagAx11 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx11) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFormula _ hp1 hA) (compApply_eq isFormula _ hp2 hB))
  let hBody := imp_mkImp₁_eq _ _ hp1 (imp_mkImp₁_eq _ _ hp2 hp1)
  impEqTrans (impEqTrans hD hG) hBody

/-- Internal closure of `thmT` on Axiom 12 (`axS`). -/
def imp_thmT_at_ax12 {P : Formula} {A B C : Term}
    (hA : Deriv (.imp P (.eq (.ap₁ isFormula A) (numeral 1))))
    (hB : Deriv (.imp P (.eq (.ap₁ isFormula B) (numeral 1))))
    (hC : Deriv (.imp P (.eq (.ap₁ isFormula C) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx12) (.ap₂ pair A (.ap₂ pair B C))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagImp)
            (.ap₂ pair A (.ap₂ pair (numeral tagImp) (.ap₂ pair B C))))
          (.ap₂ pair (numeral tagImp)
            (.ap₂ pair (.ap₂ pair (numeral tagImp) (.ap₂ pair A B))
              (.ap₂ pair (numeral tagImp) (.ap₂ pair A C)))))))) :=
  let pay := Term.ap₂ pair A (.ap₂ pair B C)
  let hD := imp_thmT_dispatch tagAx12 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx12) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFormula _ hp1 hA)
      (imp_and₁_one _ _ (compApply_eq isFormula _ hp21 hB) (compApply_eq isFormula _ hp22 hC)))
  let hBody := imp_mkImp₁_eq _ _ (imp_mkImp₁_eq _ _ hp1 (imp_mkImp₁_eq _ _ hp21 hp22))
    (imp_mkImp₁_eq _ _ (imp_mkImp₁_eq _ _ hp1 hp21) (imp_mkImp₁_eq _ _ hp1 hp22))
  impEqTrans (impEqTrans hD hG) hBody

/-- Internal closure of `thmT` on Axiom 13 (`axNeg`). -/
def imp_thmT_at_ax13 {P : Formula} {A B : Term}
    (hA : Deriv (.imp P (.eq (.ap₁ isFormula A) (numeral 1))))
    (hB : Deriv (.imp P (.eq (.ap₁ isFormula B) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagAx13) (.ap₂ pair A B)))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagImp)
            (.ap₂ pair (.ap₂ pair (numeral tagNeg) A) (.ap₂ pair (numeral tagNeg) B)))
          (.ap₂ pair (numeral tagImp) (.ap₂ pair B A)))))) :=
  let pay := Term.ap₂ pair A B
  let hD := imp_thmT_dispatch tagAx13 (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagAx13) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ (compApply_eq isFormula _ hp1 hA) (compApply_eq isFormula _ hp2 hB))
  let hBody := imp_mkImp₁_eq _ _ (imp_mkImp₁_eq _ _ (imp_mkNeg₁_eq _ hp1) (imp_mkNeg₁_eq _ hp2))
    (imp_mkImp₁_eq _ _ hp2 hp1)
  impEqTrans (impEqTrans hD hG) hBody

/-- Carneiro-lifted encoded modus ponens (`imp_thmT_at_mp`, Section 8.7): under `P`, if
    `thmT(p) = ⟨tagImp, ⟨A, B⟩⟩` and `thmT(q) = A`, then `thmT(⟨tagMp, ⟨p, q⟩⟩) = B`. -/
def imp_thmT_at_mp {P : Formula} {p q A B : Term}
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagImp) (.ap₂ pair A B)))))
    (hq : Deriv (.imp P (.eq (.ap₁ thmT q) A))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagMp) (.ap₂ pair p q))) B)) :=
  let pay := Term.ap₂ pair p q
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagMp) pay)
  let hD := imp_thmT_dispatch tagMp (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagMp) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hLePay := sub_right_cantorJ (numeral tagMp) pay
  let hFp : Deriv (.imp P (.eq (.ap₁ (covLookup (comp₁ fst stPay)) st)
      (.ap₂ pair (numeral tagImp) (.ap₂ pair A B)))) :=
    impEqTrans (imp_covLookup_eq codeTrueFun thmTStep (comp₁ fst stPay) hp1
      (impLift P (le_trans_deriv (le_pair_left p q) hLePay)))
      (impEqTrans (impLift P (eqSymm (cov₁_eq codeTrueFun thmTStep p))) hp)
  let hFq : Deriv (.imp P (.eq (.ap₁ (covLookup (comp₁ snd stPay)) st) A)) :=
    impEqTrans (imp_covLookup_eq codeTrueFun thmTStep (comp₁ snd stPay) hp2
      (impLift P (le_trans_deriv (le_pair_right p q) hLePay)))
      (impEqTrans (impLift P (eqSymm (cov₁_eq codeTrueFun thmTStep q))) hq)
  let hTagEq := imp_eqb_one _ _ (compFst_eq _ hFp) (impLift P (const₁_eq tagImp st))
  let hAntEq := imp_eqb_one _ _ (compFst_eq _ (compSnd_eq _ hFp)) hFq
  let hG := imp_guard₁_one _ _ (imp_and₁_one _ _ hTagEq hAntEq)
  let hOut := compSnd_eq _ (compSnd_eq _ hFp)
  impEqTrans (impEqTrans hD hG) hOut

/-- Carneiro-lifted encoded substitution (`imp_thmT_at_sb`, Section 8.5):
    under `P`, if `isTerm(t) = 1`, then `thmT(⟨tagSb, ⟨⟨k, t⟩, p⟩⟩) = sbf(⟨k, t⟩, thmT(p))`. -/
def imp_thmT_at_sb {P : Formula} {k t p : Term}
    (ht : Deriv (.imp P (.eq (.ap₁ isTerm t) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (.ap₂ pair (numeral tagSb) (.ap₂ pair (.ap₂ pair k t) p)))
      (.ap₂ sbf (.ap₂ pair k t) (.ap₁ thmT p)))) :=
  let spec := Term.ap₂ pair k t
  let pay := Term.ap₂ pair spec p
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagSb) pay)
  let hD := imp_thmT_dispatch tagSb (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagSb) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hLe2 := le_trans_deriv (le_pair_right spec p) (sub_right_cantorJ (numeral tagSb) pay)
  let hFq : Deriv (.imp P (.eq (.ap₁ (covLookup (comp₁ snd stPay)) st) (.ap₁ thmT p))) :=
    impEqTrans (imp_covLookup_eq codeTrueFun thmTStep (comp₁ snd stPay) hp2 (impLift P hLe2))
      (impLift P (eqSymm (cov₁_eq codeTrueFun thmTStep p)))
  let hPos1 := compApply_eq isPos _ hp1 (impLift P (isPos_pair k t))
  let hTermT := compApply_eq isTerm _ (compSnd_eq _ hp1) ht
  let hG := imp_guard₁_one _ _ (imp_and₁_one _ _ hPos1 hTermT)
  let hOut := impEqTrans (impLift P (.ax_C sbf (comp₁ fst stPay) (covLookup (comp₁ snd stPay)) st))
    (impCong₂ sbf hp1 hFq)
  impEqTrans (impEqTrans hD hG) hOut

/-- Internal closure of `thmT` on Rule VI (`ruleIndNat`). -/
def imp_thmT_at_ind {P : Formula} {k pb ps A B C : Term}
    (hpb : Deriv (.imp P (.eq (.ap₁ thmT pb) B)))
    (hps : Deriv (.imp P (.eq (.ap₁ thmT ps) (.ap₂ pair (numeral tagImp) (.ap₂ pair A C)))))
    (hB : Deriv (.imp P (.eq (.ap₂ sbf (.ap₂ pair k .O) A) B)))
    (hC : Deriv (.imp P (.eq (.ap₂ sbf (.ap₂ pair k
      (.ap₂ pair (numeral tagAp1)
        (.ap₂ pair (codeFun₁ .s) (.ap₂ pair (numeral tagVar) k)))) A) C))) :
    Deriv (.imp P (.eq (.ap₁ thmT
      (.ap₂ pair (numeral tagInd) (.ap₂ pair k (.ap₂ pair pb ps)))) A)) :=
  let pay := Term.ap₂ pair k (.ap₂ pair pb ps)
  let st := Term.ap₂ (covState codeTrueFun thmTStep) .O (.ap₂ cantorJ (numeral tagInd) pay)
  let hD := imp_thmT_dispatch tagInd (P := P) pay rfl
  let hPay := impLift P (stPay_covState_cantorJ codeTrueFun thmTStep .O (numeral tagInd) pay)
  let hp1 := proj1_eq hPay
  let hp2 := proj2_eq hPay
  let hp21 := compFst_eq _ hp2
  let hp22 := compSnd_eq _ hp2
  let hLePay := sub_right_cantorJ (numeral tagInd) pay
  let hLe2 := le_trans_deriv (le_pair_right k (.ap₂ pair pb ps)) hLePay
  let hFb : Deriv (.imp P (.eq (.ap₁ (covLookup (comp₁ fst (comp₁ snd stPay))) st) B)) :=
    impEqTrans (imp_covLookup_eq codeTrueFun thmTStep (comp₁ fst (comp₁ snd stPay)) hp21
      (impLift P (le_trans_deriv (le_pair_left pb ps) hLe2)))
      (impEqTrans (impLift P (eqSymm (cov₁_eq codeTrueFun thmTStep pb))) hpb)
  let hFs : Deriv (.imp P (.eq (.ap₁ (covLookup (comp₁ snd (comp₁ snd stPay))) st)
      (.ap₂ pair (numeral tagImp) (.ap₂ pair A C)))) :=
    impEqTrans (imp_covLookup_eq codeTrueFun thmTStep (comp₁ snd (comp₁ snd stPay)) hp22
      (impLift P (le_trans_deriv (le_pair_right pb ps) hLe2)))
      (impEqTrans (impLift P (eqSymm (cov₁_eq codeTrueFun thmTStep ps))) hps)
  let hFsA := compFst_eq _ (compSnd_eq _ hFs)
  let hFsB := compSnd_eq _ (compSnd_eq _ hFs)
  let hTagEq := imp_eqb_one _ _ (compFst_eq _ hFs) (impLift P (const₁_eq tagImp st))
  let hSbfB := impEqTrans (impLift P (.ax_C sbf _ _ st))
    (impEqTrans (impCong₂ sbf (imp_mkPair₁_eq _ _ hp1 (impLift P (.ax_o st))) hFsA) hB)
  let hSbfS := impEqTrans (impLift P (.ax_C sbf _ _ st))
    (impEqTrans (impCong₂ sbf
      (imp_mkPair₁_eq _ _ hp1 (imp_mkAp1₁_eq codeSFun _ (impLift P (codeSFun_eq st))
        (imp_mkVar₁_eq _ hp1))) hFsA) hC)
  let hG := imp_guard₁_one _ _
    (imp_and₁_one _ _ hTagEq (imp_and₁_one _ _ (imp_eqb_one _ _ hSbfB hFb)
      (imp_eqb_one _ _ hSbfS hFsB)))
  impEqTrans (impEqTrans hD hG) hFsA

/-! ### Completeness of `thmT` (`thmT_complete`, Sections 4 & 5.5) -/

/-- Internal completeness of `thmT`: for every Hilbert derivation `d : Deriv A`,
    `⊢ thmT(k_{encDeriv d}) = codeFormula A`. -/
def thmT_complete : {A : Formula} → (d : Deriv A) →
    Deriv (.eq (.ap₁ thmT (numeral (encDeriv d))) (codeFormula A))
  | _, .ax_succ_nonzero =>
    eqTrans (eqCong₁ thmT (eqSymm (ground_eval₂ pair tagAx0 0))) (thmT_at_ax0 .O)
  | _, .ax_o t =>
    let hEnc := eqTrans (eqCongR pair (numeral tagAx1) (codeTerm_eq_numeral t))
      (ground_eval₂ pair tagAx1 (encTerm t))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax1 (impLift (.eq .O .O) (isTerm_codeTerm t))) (eqRefl .O))
  | _, .ax_u t =>
    let hEnc := eqTrans (eqCongR pair (numeral tagAx2) (codeTerm_eq_numeral t))
      (ground_eval₂ pair tagAx2 (encTerm t))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax2 (impLift (.eq .O .O) (isTerm_codeTerm t))) (eqRefl .O))
  | _, .ax_v a b =>
    let hP := eqTrans (eqCong₂ pair (codeTerm_eq_numeral a) (codeTerm_eq_numeral b))
      (ground_eval₂ pair (encTerm a) (encTerm b))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx3) hP)
      (ground_eval₂ pair tagAx3 (eval₂ pair (encTerm a) (encTerm b)))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax3 (impLift (.eq .O .O) (isTerm_codeTerm a))
        (impLift (.eq .O .O) (isTerm_codeTerm b))) (eqRefl .O))
  | _, .ax_eqTrans x y z =>
    let hYZ := eqTrans (eqCong₂ pair (codeTerm_eq_numeral y) (codeTerm_eq_numeral z))
      (ground_eval₂ pair (encTerm y) (encTerm z))
    let hXYZ := eqTrans (eqCong₂ pair (codeTerm_eq_numeral x) hYZ)
      (ground_eval₂ pair (encTerm x) (eval₂ pair (encTerm y) (encTerm z)))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx4) hXYZ)
      (ground_eval₂ pair tagAx4 (eval₂ pair (encTerm x) (eval₂ pair (encTerm y) (encTerm z))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax4 (impLift (.eq .O .O) (isTerm_codeTerm x))
        (impLift (.eq .O .O) (isTerm_codeTerm y))
        (impLift (.eq .O .O) (isTerm_codeTerm z))) (eqRefl .O))
  | _, .ax_eqCong₁ f a b =>
    let hAB := eqTrans (eqCong₂ pair (codeTerm_eq_numeral a) (codeTerm_eq_numeral b))
      (ground_eval₂ pair (encTerm a) (encTerm b))
    let hFAB := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f) hAB)
      (ground_eval₂ pair (encFun₁ f) (eval₂ pair (encTerm a) (encTerm b)))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx5) hFAB)
      (ground_eval₂ pair tagAx5 (eval₂ pair (encFun₁ f) (eval₂ pair (encTerm a) (encTerm b))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax5 (impLift (.eq .O .O) (isFun₁_codeFun₁ f))
        (impLift (.eq .O .O) (isTerm_codeTerm a))
        (impLift (.eq .O .O) (isTerm_codeTerm b))) (eqRefl .O))
  | _, .ax_eqCongL g a b c =>
    let hBC := eqTrans (eqCong₂ pair (codeTerm_eq_numeral b) (codeTerm_eq_numeral c))
      (ground_eval₂ pair (encTerm b) (encTerm c))
    let hABC := eqTrans (eqCong₂ pair (codeTerm_eq_numeral a) hBC)
      (ground_eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c)))
    let hGABC := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g) hABC)
      (ground_eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c))))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx6) hGABC)
      (ground_eval₂ pair tagAx6
        (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c)))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax6 (impLift (.eq .O .O) (isFun₂_codeFun₂ g))
        (impLift (.eq .O .O) (isTerm_codeTerm a))
        (impLift (.eq .O .O) (isTerm_codeTerm b))
        (impLift (.eq .O .O) (isTerm_codeTerm c))) (eqRefl .O))
  | _, .ax_eqCongR g a b c =>
    let hBC := eqTrans (eqCong₂ pair (codeTerm_eq_numeral b) (codeTerm_eq_numeral c))
      (ground_eval₂ pair (encTerm b) (encTerm c))
    let hABC := eqTrans (eqCong₂ pair (codeTerm_eq_numeral a) hBC)
      (ground_eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c)))
    let hGABC := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g) hABC)
      (ground_eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c))))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx7) hGABC)
      (ground_eval₂ pair tagAx7
        (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm a) (eval₂ pair (encTerm b) (encTerm c)))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax7 (impLift (.eq .O .O) (isFun₂_codeFun₂ g))
        (impLift (.eq .O .O) (isTerm_codeTerm a))
        (impLift (.eq .O .O) (isTerm_codeTerm b))
        (impLift (.eq .O .O) (isTerm_codeTerm c))) (eqRefl .O))
  | _, .ax_C g f₁ f₂ t =>
    let h2t := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f₂) (codeTerm_eq_numeral t))
      (ground_eval₂ pair (encFun₁ f₂) (encTerm t))
    let h12t := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f₁) h2t)
      (ground_eval₂ pair (encFun₁ f₁) (eval₂ pair (encFun₁ f₂) (encTerm t)))
    let hg12t := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g) h12t)
      (ground_eval₂ pair (encFun₂ g)
        (eval₂ pair (encFun₁ f₁) (eval₂ pair (encFun₁ f₂) (encTerm t))))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx8) hg12t)
      (ground_eval₂ pair tagAx8 (eval₂ pair (encFun₂ g)
        (eval₂ pair (encFun₁ f₁) (eval₂ pair (encFun₁ f₂) (encTerm t)))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax8 (impLift (.eq .O .O) (isFun₂_codeFun₂ g))
        (impLift (.eq .O .O) (isFun₁_codeFun₁ f₁))
        (impLift (.eq .O .O) (isFun₁_codeFun₁ f₂))
        (impLift (.eq .O .O) (isTerm_codeTerm t))) (eqRefl .O))
  | _, .ax_R_base f g₁ g₂ x =>
    let h2x := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g₂) (codeTerm_eq_numeral x))
      (ground_eval₂ pair (encFun₂ g₂) (encTerm x))
    let h12x := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g₁) h2x)
      (ground_eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (encTerm x)))
    let hf12x := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f) h12x)
      (ground_eval₂ pair (encFun₁ f)
        (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (encTerm x))))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx9) hf12x)
      (ground_eval₂ pair tagAx9 (eval₂ pair (encFun₁ f)
        (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (encTerm x)))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax9 (impLift (.eq .O .O) (isFun₁_codeFun₁ f))
        (impLift (.eq .O .O) (isFun₂_codeFun₂ g₁))
        (impLift (.eq .O .O) (isFun₂_codeFun₂ g₂))
        (impLift (.eq .O .O) (isTerm_codeTerm x))) (eqRefl .O))
  | _, .ax_R_step f g₁ g₂ x n =>
    let hxn := eqTrans (eqCong₂ pair (codeTerm_eq_numeral x) (codeTerm_eq_numeral n))
      (ground_eval₂ pair (encTerm x) (encTerm n))
    let h2xn := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g₂) hxn)
      (ground_eval₂ pair (encFun₂ g₂) (eval₂ pair (encTerm x) (encTerm n)))
    let h12xn := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g₁) h2xn)
      (ground_eval₂ pair (encFun₂ g₁)
        (eval₂ pair (encFun₂ g₂) (eval₂ pair (encTerm x) (encTerm n))))
    let hf12xn := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f) h12xn)
      (ground_eval₂ pair (encFun₁ f)
        (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (eval₂ pair (encTerm x) (encTerm n)))))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx10) hf12xn)
      (ground_eval₂ pair tagAx10 (eval₂ pair (encFun₁ f)
        (eval₂ pair (encFun₂ g₁) (eval₂ pair (encFun₂ g₂) (eval₂ pair (encTerm x) (encTerm n))))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax10 (impLift (.eq .O .O) (isFun₁_codeFun₁ f))
        (impLift (.eq .O .O) (isFun₂_codeFun₂ g₁))
        (impLift (.eq .O .O) (isFun₂_codeFun₂ g₂))
        (impLift (.eq .O .O) (isTerm_codeTerm x))
        (impLift (.eq .O .O) (isTerm_codeTerm n))) (eqRefl .O))
  | _, .axK A B =>
    let hAB := eqTrans (eqCong₂ pair (codeFormula_eq_numeral A) (codeFormula_eq_numeral B))
      (ground_eval₂ pair (encFormula A) (encFormula B))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx11) hAB)
      (ground_eval₂ pair tagAx11 (eval₂ pair (encFormula A) (encFormula B)))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax11 (impLift (.eq .O .O) (isFormula_codeFormula A))
        (impLift (.eq .O .O) (isFormula_codeFormula B))) (eqRefl .O))
  | _, .axS A B C =>
    let hBC := eqTrans (eqCong₂ pair (codeFormula_eq_numeral B) (codeFormula_eq_numeral C))
      (ground_eval₂ pair (encFormula B) (encFormula C))
    let hABC := eqTrans (eqCong₂ pair (codeFormula_eq_numeral A) hBC)
      (ground_eval₂ pair (encFormula A) (eval₂ pair (encFormula B) (encFormula C)))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx12) hABC)
      (ground_eval₂ pair tagAx12
        (eval₂ pair (encFormula A) (eval₂ pair (encFormula B) (encFormula C))))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax12 (impLift (.eq .O .O) (isFormula_codeFormula A))
        (impLift (.eq .O .O) (isFormula_codeFormula B))
        (impLift (.eq .O .O) (isFormula_codeFormula C))) (eqRefl .O))
  | _, .axNeg A B =>
    let hAB := eqTrans (eqCong₂ pair (codeFormula_eq_numeral A) (codeFormula_eq_numeral B))
      (ground_eval₂ pair (encFormula A) (encFormula B))
    let hEnc := eqTrans (eqCongR pair (numeral tagAx13) hAB)
      (ground_eval₂ pair tagAx13 (eval₂ pair (encFormula A) (encFormula B)))
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_ax13 (impLift (.eq .O .O) (isFormula_codeFormula A))
        (impLift (.eq .O .O) (isFormula_codeFormula B))) (eqRefl .O))
  | _, .mp d₁ d₂ =>
    let hEnc := eqTrans (eqCongR pair (numeral tagMp)
        (ground_eval₂ pair (encDeriv d₁) (encDeriv d₂)))
      (ground_eval₂ pair tagMp (eval₂ pair (encDeriv d₁) (encDeriv d₂)))
    let ih1 := thmT_complete d₁
    let ih2 := thmT_complete d₂
    eqTrans (eqCong₁ thmT (eqSymm hEnc))
      (.mp (imp_thmT_at_mp (impLift (.eq .O .O) ih1) (impLift (.eq .O .O) ih2)) (eqRefl .O))
  | _, .ruleInst a t d =>
    let hSpec := eqTrans (eqCongR pair (numeral a) (codeTerm_eq_numeral t))
      (ground_eval₂ pair a (encTerm t))
    let hPay := eqTrans (eqCongL pair (numeral (encDeriv d)) hSpec)
      (ground_eval₂ pair (eval₂ pair a (encTerm t)) (encDeriv d))
    let hEnc := eqTrans (eqCongR pair (numeral tagSb) hPay)
      (ground_eval₂ pair tagSb (eval₂ pair (eval₂ pair a (encTerm t)) (encDeriv d)))
    let hSb := .mp (imp_thmT_at_sb (k := numeral a) (t := codeTerm t) (p := numeral (encDeriv d))
      (impLift (.eq .O .O) (isTerm_codeTerm t))) (eqRefl .O)
    let hSub := eqTrans (eqCongR sbf (.ap₂ pair (numeral a) (codeTerm t)) (thmT_complete d))
      (sbf_correct a t _)
    eqTrans (eqTrans (eqCong₁ thmT (eqSymm hEnc)) hSb) hSub
  | _, @Deriv.ruleIndNat a A dB dS =>
    let hBS := ground_eval₂ pair (encDeriv dB) (encDeriv dS)
    let hPay := eqTrans (eqCongR pair (numeral a) hBS)
      (ground_eval₂ pair a (eval₂ pair (encDeriv dB) (encDeriv dS)))
    let hEnc := eqTrans (eqCongR pair (numeral tagInd) hPay)
      (ground_eval₂ pair tagInd (eval₂ pair a (eval₂ pair (encDeriv dB) (encDeriv dS))))
    let hInd := .mp (imp_thmT_at_ind
      (impLift (.eq .O .O) (thmT_complete dB))
      (impLift (.eq .O .O) (thmT_complete dS))
      (impLift (.eq .O .O) (sbf_correct a .O A))
      (impLift (.eq .O .O) (sbf_correct a (.ap₁ .s (.var a)) A))) (eqRefl .O)
    eqTrans (eqCong₁ thmT (eqSymm hEnc)) hInd

/-- Standard-model completeness of `thmT`: `eval₁ thmT (encDeriv d) = encFormula A`. -/
theorem eval₁_thmT_encDeriv {A : Formula} (d : Deriv A) :
    eval₁ thmT (encDeriv d) = encFormula A := by
  have h := bra_sound (thmT_complete d) (fun _ ↦ 0)
  simpa only [evalFormula_eq, evalTerm_ap₁, evalTerm_numeral, evalTerm_codeFormula] using h

/-- Standard-model evaluation of `thmT` on `0`. -/
theorem eval₁_thmT_zero : eval₁ thmT 0 = encFormula pTrue := by
  simp only [thmT, eval₁_cov₁, eval₂_cov_zero, eval₁_codeTrueFun]

private theorem eval₁_fst_le_self (x : ℕ) : eval₁ fst x ≤ x := by
  cases x with
  | zero => simp only [eval₁_fst_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_fst_lt (Nat.succ_pos _))

private theorem eval₁_snd_le_self (x : ℕ) : eval₁ snd x ≤ x := by
  cases x with
  | zero => simp only [eval₁_snd_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_snd_lt (Nat.succ_pos _))

private theorem elim_switch₁_cons {P : ℕ → Prop} {k : ℕ} {body : Fun₁}
    {rest : List (ℕ × Fun₁)} {dflt : Fun₁} {st : ℕ}
    (hHit : P (eval₁ body st)) (hMiss : P (eval₁ (switch₁ stTag dflt rest) st)) :
    P (eval₁ (switch₁ stTag dflt ((k, body) :: rest)) st) := by
  rw [eval₁_switch₁_cons]
  split
  · exact hHit
  · exact hMiss

private theorem elim_guard₁ {P : ℕ → Prop} {cond body : Fun₁} {st : ℕ}
    (hDflt : P (encFormula pTrue)) (hPos : eval₁ cond st ≠ 0 → P (eval₁ body st)) :
    P (eval₁ (guard₁ cond body) st) := by
  rw [eval₁_guard₁]
  split
  · exact hDflt
  · exact hPos ‹_›

/-- Semantic case-analysis principle for `eval₁ thmT (m + 1)` over all 17 constructors of `Deriv`
    and the validating-decoder default branch, exposing only standard-model payload values. -/
theorem eval₁_thmT_succ_elim {P : ℕ → Prop} (m : ℕ) :
    let pay := eval₁ snd (m + 1)
    let p1 := eval₁ fst pay
    let p2 := eval₁ snd pay
    let p21 := eval₁ fst p2
    let p22 := eval₁ snd p2
    let p221 := eval₁ fst p22
    let p222 := eval₁ snd p22
    let p2221 := eval₁ fst p222
    let p2222 := eval₁ snd p222
    let fp := eval₁ thmT p1
    let fq := eval₁ thmT p2
    let fb := eval₁ thmT p21
    let fs := eval₁ thmT p22
    P (encFormula pTrue) →
    P (encFormula (.neg (.eq (.ap₁ .s .O) .O))) →
    (eval₁ isTerm pay ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp1 (eval₂ pair (encFun₁ .o) pay)) 0))) →
    (eval₁ isTerm pay ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp1 (eval₂ pair (encFun₁ .u) pay)) pay))) →
    (eval₁ isTerm p1 * eval₁ isTerm p2 ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp2 (eval₂ pair (encFun₂ .v)
        (eval₂ pair p1 p2))) p2))) →
    (eval₁ isTerm p1 * (eval₁ isTerm p21 * eval₁ isTerm p22) ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagEq (eval₂ pair p1 p21))
        (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagEq (eval₂ pair p1 p22))
          (eval₂ pair tagEq (eval₂ pair p21 p22))))))) →
    (eval₁ isFun₁ p1 * (eval₁ isTerm p21 * eval₁ isTerm p22) ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagEq (eval₂ pair p21 p22))
        (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp1 (eval₂ pair p1 p21))
          (eval₂ pair tagAp1 (eval₂ pair p1 p22))))))) →
    (eval₁ isFun₂ p1 *
        (eval₁ isTerm p21 * (eval₁ isTerm p221 * eval₁ isTerm p222)) ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagEq (eval₂ pair p21 p221))
        (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp2 (eval₂ pair p1 (eval₂ pair p21 p222)))
          (eval₂ pair tagAp2 (eval₂ pair p1 (eval₂ pair p221 p222)))))))) →
    (eval₁ isFun₂ p1 *
        (eval₁ isTerm p21 * (eval₁ isTerm p221 * eval₁ isTerm p222)) ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagEq (eval₂ pair p21 p221))
        (eval₂ pair tagEq (eval₂ pair (eval₂ pair tagAp2 (eval₂ pair p1 (eval₂ pair p222 p21)))
          (eval₂ pair tagAp2 (eval₂ pair p1 (eval₂ pair p222 p221)))))))) →
    (eval₁ isFun₂ p1 *
        (eval₁ isFun₁ p21 * (eval₁ isFun₁ p221 * eval₁ isTerm p222)) ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair
        (eval₂ pair tagAp1 (eval₂ pair
          (eval₂ pair tagC (eval₂ pair p1 (eval₂ pair p21 p221))) p222))
        (eval₂ pair tagAp2 (eval₂ pair p1
          (eval₂ pair (eval₂ pair tagAp1 (eval₂ pair p21 p222))
            (eval₂ pair tagAp1 (eval₂ pair p221 p222)))))))) →
    (eval₁ isFun₁ p1 *
        (eval₁ isFun₂ p21 * (eval₁ isFun₂ p221 * eval₁ isTerm p222)) ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair
        (eval₂ pair tagAp2 (eval₂ pair
          (eval₂ pair tagR (eval₂ pair p1 (eval₂ pair p21 p221))) (eval₂ pair p222 0)))
        (eval₂ pair tagAp1 (eval₂ pair p1 p222))))) →
    (eval₁ isFun₁ p1 * (eval₁ isFun₂ p21 *
        (eval₁ isFun₂ p221 * (eval₁ isTerm p2221 * eval₁ isTerm p2222))) ≠ 0 →
      P (eval₂ pair tagEq (eval₂ pair
        (eval₂ pair tagAp2 (eval₂ pair
          (eval₂ pair tagR (eval₂ pair p1 (eval₂ pair p21 p221)))
          (eval₂ pair p2221 (eval₂ pair tagAp1 (eval₂ pair (encFun₁ .s) p2222)))))
        (eval₂ pair tagAp2 (eval₂ pair p21 (eval₂ pair
          (eval₂ pair tagAp2 (eval₂ pair p221 (eval₂ pair p2221 p2222)))
          (eval₂ pair tagAp2 (eval₂ pair
            (eval₂ pair tagR (eval₂ pair p1 (eval₂ pair p21 p221)))
            (eval₂ pair p2221 p2222))))))))) →
    (eval₁ isFormula p1 * eval₁ isFormula p2 ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair p1 (eval₂ pair tagImp (eval₂ pair p2 p1))))) →
    (eval₁ isFormula p1 * (eval₁ isFormula p21 * eval₁ isFormula p22) ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair
        (eval₂ pair tagImp (eval₂ pair p1 (eval₂ pair tagImp (eval₂ pair p21 p22))))
        (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagImp (eval₂ pair p1 p21))
          (eval₂ pair tagImp (eval₂ pair p1 p22))))))) →
    (eval₁ isFormula p1 * eval₁ isFormula p2 ≠ 0 →
      P (eval₂ pair tagImp (eval₂ pair
        (eval₂ pair tagImp (eval₂ pair (eval₂ pair tagNeg p1) (eval₂ pair tagNeg p2)))
        (eval₂ pair tagImp (eval₂ pair p2 p1))))) →
    ((if eval₁ fst fp = tagImp then 1 else 0) *
        (if eval₁ fst (eval₁ snd fp) = fq then 1 else 0) ≠ 0 →
      P (eval₁ snd (eval₁ snd fp))) →
    (eval₁ isPos p1 * eval₁ isTerm (eval₁ snd p1) ≠ 0 →
      P (eval₂ sbf p1 fq)) →
    ((if eval₁ fst fs = tagImp then 1 else 0) *
        ((if eval₂ sbf (eval₂ pair p1 0) (eval₁ fst (eval₁ snd fs)) = fb then 1 else 0) *
         (if eval₂ sbf (eval₂ pair p1 (eval₂ pair tagAp1 (eval₂ pair (encFun₁ .s)
            (eval₂ pair tagVar p1)))) (eval₁ fst (eval₁ snd fs)) =
            eval₁ snd (eval₁ snd fs) then 1 else 0)) ≠ 0 →
      P (eval₁ fst (eval₁ snd fs))) →
    P (eval₁ thmT (m + 1)) := by
  intro pay p1 p2 p21 p22 p221 p222 p2221 p2222 fp fq fb fs
    hDflt hAx0 hAx1 hAx2 hAx3 hAx4 hAx5 hAx6 hAx7 hAx8 hAx9 hAx10
    hAx11 hAx12 hAx13 hMp hSb hInd
  have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
  have h1Lt : eval₁ fst (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_fst_le_self (eval₁ snd (m + 1)); omega
  have h2Lt : eval₁ snd (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_snd_le_self (eval₁ snd (m + 1)); omega
  have h21Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_fst_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
  have h22Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_snd_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
  have hFp : eval₁ (covLookup (comp₁ fst stPay)) (eval₂ (covState codeTrueFun thmTStep) 0 m) =
      fp := by
    rw [eval₁_covLookup_covState codeTrueFun thmTStep (comp₁ fst stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h1Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, fp, p1, pay, thmT, eval₁_cov₁]
  have hFq : eval₁ (covLookup (comp₁ snd stPay)) (eval₂ (covState codeTrueFun thmTStep) 0 m) =
      fq := by
    rw [eval₁_covLookup_covState codeTrueFun thmTStep (comp₁ snd stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h2Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, fq, p2, pay, thmT, eval₁_cov₁]
  have hFb : eval₁ (covLookup (comp₁ fst (comp₁ snd stPay)))
      (eval₂ (covState codeTrueFun thmTStep) 0 m) = fb := by
    rw [eval₁_covLookup_covState codeTrueFun thmTStep (comp₁ fst (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h21Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, fb, p21, p2, pay, thmT, eval₁_cov₁]
  have hFs : eval₁ (covLookup (comp₁ snd (comp₁ snd stPay)))
      (eval₂ (covState codeTrueFun thmTStep) 0 m) = fs := by
    rw [eval₁_covLookup_covState codeTrueFun thmTStep (comp₁ snd (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h22Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, fs, p22, p2, pay, thmT, eval₁_cov₁]
  have hMain : eval₁ thmT (m + 1) =
      eval₁ thmTStep (eval₂ (covState codeTrueFun thmTStep) 0 m) := by
    simp only [thmT, eval₁_cov₁, eval₂_cov_succ]
  rw [hMain]
  have hPay : eval₁ stPay (eval₂ (covState codeTrueFun thmTStep) 0 m) = pay :=
    eval₁_stPay_covState codeTrueFun thmTStep 0 m
  generalize eval₂ (covState codeTrueFun thmTStep) 0 m = st at hPay hFp hFq hFb hFs ⊢
  unfold thmTStep
  refine elim_switch₁_cons ?_ ?_
  · simp only [eval₁_mkNeg₁, eval₁_mkEq₁, eval₁_mkAp1₁, eval₁_codeSFun, eval₁]; exact hAx0
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp1₁, eval₁_codeOFun, eval₁, hPay] using
      hAx1 (by simpa only [eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp1₁, eval₁_codeUFun, hPay] using
      hAx2 (by simpa only [eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp2₁, eval₁_codeVFun, eval₁_comp₁, hPay] using
      hAx3 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_mkEq₁, eval₁_comp₁, hPay] using
      hAx4 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_mkEq₁, eval₁_mkAp1₁, eval₁_comp₁, hPay] using
      hAx5 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_mkEq₁, eval₁_mkAp2₁, eval₁_comp₁, hPay] using
      hAx6 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_mkEq₁, eval₁_mkAp2₁, eval₁_comp₁, hPay] using
      hAx7 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp1₁, eval₁_mkAp2₁, eval₁_codeCFun, eval₁_comp₁, hPay] using
      hAx8 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp2₁, eval₁_mkAp1₁, eval₁_codeRFun, eval₁_comp₁, hPay,
      eval₁] using hAx9 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkEq₁, eval₁_mkAp2₁, eval₁_mkAp1₁, eval₁_codeRFun, eval₁_codeSFun,
      eval₁_comp₁, hPay] using hAx10 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_comp₁, hPay] using
      hAx11 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_comp₁, hPay] using
      hAx12 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_mkImp₁, eval₁_mkNeg₁, eval₁_comp₁, hPay] using
      hAx13 (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_comp₁, hFp] using hMp
      (by simpa only [eval₁_and₁, eval₁, eval₂_eqb, eval₁_comp₁, eval₁_const₁, hFp, hFq] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁, eval₁_comp₁, hPay, hFq] using
      hSb (by simpa only [eval₁_and₁, eval₁_comp₁, hPay] using h)
  refine elim_switch₁_cons (elim_guard₁ hDflt fun h ↦ ?_) ?_
  · simpa only [eval₁_comp₁, hFs] using
      hInd (by simpa only [eval₁_and₁, eval₁, eval₂_eqb, eval₁_comp₁, eval₁_const₁,
        eval₁_mkPair₁, eval₁_mkAp1₁, eval₁_mkVar₁, eval₁_codeSFun, hPay, hFb, hFs] using h)
  · simpa only [eval₁_switch₁_nil, eval₁_codeTrueFun] using hDflt

end Papers.arxiv_2606_01898
