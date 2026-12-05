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

public import Papers.arxiv_2606_01898.Verifier

/-!
# Encoded Equality Combinators inside `thmT` (Sections 5.6, 7 & 8.7)

This module builds term-level and unary-combinator (`Fun₁`) proof-code constructors for reflexive,
symmetric, transitive, and congruent equalities inside Guard's verifier `thmT`, together with their
Carneiro-lifted internal verification theorems (`imp_thmT_encEq*`). It also provides compact
AST-sized constant functors `codeFun₁Fun` and `codeFun₂Fun` returning `codeFun₁ f` and `codeFun₂ g`
without constructing unary numerals of Gödel numbers.

## Main definitions

- `codeFun₁Fun`, `codeFun₂Fun`: compact `Fun₁` combinators for `codeFun₁ f` and `codeFun₂ g`.
- `encEqReflTerm`, `encEqSymmTerm`, `encEqTransTerm`, `encEqCong1Term`, `encEqCongLTerm`,
  `encEqCongRTerm`: term-level proof-code builders for encoded equality derivations.
- `encEqRefl₁`, `encEqSymm₁`, `encEqTrans₁`, `encEqCong1₁`, `encEqCongL₁`, `encEqCongR₁`:
  corresponding `Fun₁` combinator builders for internal primitive-recursive proof synthesis.

## Main results

- `imp_thmT_encEqRefl`, `imp_thmT_encEqSymm`, `imp_thmT_encEqTrans`, `imp_thmT_encEqCong1`,
  `imp_thmT_encEqCongL`, `imp_thmT_encEqCongR`: Carneiro-lifted internal correctness of the
  encoded equality combinators under `thmT`.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Compact `Fun₁` combinators returning `codeFun₁ f` and `codeFun₂ g` -/

mutual
  /-- Compact unary combinator returning `codeFun₁ f` on any input, avoiding large numerals. -/
  @[expose] def codeFun₁Fun : Fun₁ → Fun₁
    | .s => codeSFun
    | .o => codeOFun
    | .u => codeUFun
    | .C g f₁ f₂ => codeCFun (codeFun₂Fun g) (codeFun₁Fun f₁) (codeFun₁Fun f₂)

  /-- Compact unary combinator returning `codeFun₂ g` on any input, avoiding large numerals. -/
  @[expose] def codeFun₂Fun : Fun₂ → Fun₁
    | .v => codeVFun
    | .R f g₁ g₂ => codeRFun (codeFun₁Fun f) (codeFun₂Fun g₁) (codeFun₂Fun g₂)
end

mutual
  /-- Internal evaluation: `⊢ codeFun₁Fun(f)(x) = codeFun₁ f`. -/
  def codeFun₁Fun_eq : (f : Fun₁) → (x : Term) →
      Deriv (.eq (.ap₁ (codeFun₁Fun f) x) (codeFun₁ f))
    | .s, x => eqTrans (.ax_C pair (const₁ tagS) .o x)
        (eqCong₂ pair (const₁_eq tagS x) (.ax_o x))
    | .o, x => eqTrans (.ax_C pair (const₁ tagO) .o x)
        (eqCong₂ pair (const₁_eq tagO x) (.ax_o x))
    | .u, x => eqTrans (.ax_C pair (const₁ tagU) .o x)
        (eqCong₂ pair (const₁_eq tagU x) (.ax_o x))
    | .C g f₁ f₂, x =>
      let P := Formula.eq .O .O
      .mp (imp_mkPair₁_eq (const₁ tagC) (mkPair₁ (codeFun₂Fun g)
            (mkPair₁ (codeFun₁Fun f₁) (codeFun₁Fun f₂)))
          (impLift P (const₁_eq tagC x))
          (imp_mkPair₁_eq (codeFun₂Fun g) (mkPair₁ (codeFun₁Fun f₁) (codeFun₁Fun f₂))
            (impLift P (codeFun₂Fun_eq g x))
            (imp_mkPair₁_eq (codeFun₁Fun f₁) (codeFun₁Fun f₂)
              (impLift P (codeFun₁Fun_eq f₁ x)) (impLift P (codeFun₁Fun_eq f₂ x)))))
        (eqRefl .O)

  /-- Internal evaluation: `⊢ codeFun₂Fun(g)(x) = codeFun₂ g`. -/
  def codeFun₂Fun_eq : (g : Fun₂) → (x : Term) →
      Deriv (.eq (.ap₁ (codeFun₂Fun g) x) (codeFun₂ g))
    | .v, x => eqTrans (.ax_C pair (const₁ tagV) .o x)
        (eqCong₂ pair (const₁_eq tagV x) (.ax_o x))
    | .R f g₁ g₂, x =>
      let P := Formula.eq .O .O
      .mp (imp_mkPair₁_eq (const₁ tagR) (mkPair₁ (codeFun₁Fun f)
            (mkPair₁ (codeFun₂Fun g₁) (codeFun₂Fun g₂)))
          (impLift P (const₁_eq tagR x))
          (imp_mkPair₁_eq (codeFun₁Fun f) (mkPair₁ (codeFun₂Fun g₁) (codeFun₂Fun g₂))
            (impLift P (codeFun₁Fun_eq f x))
            (imp_mkPair₁_eq (codeFun₂Fun g₁) (codeFun₂Fun g₂)
              (impLift P (codeFun₂Fun_eq g₁ x)) (impLift P (codeFun₂Fun_eq g₂ x)))))
        (eqRefl .O)
end

/-! ### Term-level encoded equality derivation builders -/

/-- Encoded derivation term for reflexivity `a = a` from `ax4(u(a), a, a)` and `ax2(a)`. -/
@[expose] def encEqReflTerm (a : Term) : Term :=
  let ua := Term.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .u) a)
  let ax4 := Term.ap₂ pair (numeral tagAx4) (.ap₂ pair ua (.ap₂ pair a a))
  let ax2 := Term.ap₂ pair (numeral tagAx2) a
  .ap₂ pair (numeral tagMp) (.ap₂ pair (.ap₂ pair (numeral tagMp) (.ap₂ pair ax4 ax2)) ax2)

/-- Encoded derivation term for symmetry `b = a` from `p : a = b`. -/
@[expose] def encEqSymmTerm (a b p : Term) : Term :=
  let ax4 := Term.ap₂ pair (numeral tagAx4) (.ap₂ pair a (.ap₂ pair b a))
  .ap₂ pair (numeral tagMp)
    (.ap₂ pair (.ap₂ pair (numeral tagMp) (.ap₂ pair ax4 p)) (encEqReflTerm a))

/-- Encoded derivation term for transitivity `a = c` from `p : a = b` and `q : b = c`. -/
@[expose] def encEqTransTerm (a b c p q : Term) : Term :=
  let ax4 := Term.ap₂ pair (numeral tagAx4) (.ap₂ pair b (.ap₂ pair a c))
  .ap₂ pair (numeral tagMp)
    (.ap₂ pair (.ap₂ pair (numeral tagMp) (.ap₂ pair ax4 (encEqSymmTerm a b p))) q)

/-- Encoded derivation term for unary congruence `f(a) = f(b)` from `p : a = b`. -/
@[expose] def encEqCong1Term (f a b p : Term) : Term :=
  let ax5 := Term.ap₂ pair (numeral tagAx5) (.ap₂ pair f (.ap₂ pair a b))
  .ap₂ pair (numeral tagMp) (.ap₂ pair ax5 p)

/-- Encoded derivation term for left congruence `g(a, c) = g(b, c)` from `p : a = b`. -/
@[expose] def encEqCongLTerm (g a b c p : Term) : Term :=
  let ax6 := Term.ap₂ pair (numeral tagAx6) (.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c)))
  .ap₂ pair (numeral tagMp) (.ap₂ pair ax6 p)

/-- Encoded derivation term for right congruence `g(c, a) = g(c, b)` from `p : a = b`. -/
@[expose] def encEqCongRTerm (g a b c p : Term) : Term :=
  let ax7 := Term.ap₂ pair (numeral tagAx7) (.ap₂ pair g (.ap₂ pair a (.ap₂ pair b c)))
  .ap₂ pair (numeral tagMp) (.ap₂ pair ax7 p)

/-! ### Carneiro-lifted internal verification of encoded equality builders -/

/-- Carneiro-lifted encoded reflexivity: under `P`, `thmT(encEqReflTerm a) = code(a = a)`. -/
def imp_thmT_encEqRefl {P : Formula} {a : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqReflTerm a))
      (.ap₂ pair (numeral tagEq) (.ap₂ pair a a)))) :=
  let hua := imp_isTerm_ap₁ (impLift P (isFun₁_codeFun₁ .u)) ha
  let hAx4 := imp_thmT_at_ax4 hua ha ha
  let hAx2 := imp_thmT_at_ax2 ha
  imp_thmT_at_mp (imp_thmT_at_mp hAx4 hAx2) hAx2

/-- Carneiro-lifted encoded symmetry: under `P`, `thmT(encEqSymmTerm a b p) = code(b = a)`. -/
def imp_thmT_encEqSymm {P : Formula} {a b p : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqSymmTerm a b p))
      (.ap₂ pair (numeral tagEq) (.ap₂ pair b a)))) :=
  imp_thmT_at_mp (imp_thmT_at_mp (imp_thmT_at_ax4 ha hb ha) hp) (imp_thmT_encEqRefl ha)

/-- Carneiro-lifted encoded transitivity: under `P`, `thmT(encEqTransTerm a b c p q) = code(a = c)`.
-/
def imp_thmT_encEqTrans {P : Formula} {a b c p q : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hc : Deriv (.imp P (.eq (.ap₁ isTerm c) (numeral 1))))
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagEq) (.ap₂ pair a b)))))
    (hq : Deriv (.imp P (.eq (.ap₁ thmT q) (.ap₂ pair (numeral tagEq) (.ap₂ pair b c))))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqTransTerm a b c p q))
      (.ap₂ pair (numeral tagEq) (.ap₂ pair a c)))) :=
  imp_thmT_at_mp (imp_thmT_at_mp (imp_thmT_at_ax4 hb ha hc) (imp_thmT_encEqSymm ha hb hp)) hq

/-- Carneiro-lifted encoded unary congruence. -/
def imp_thmT_encEqCong1 {P : Formula} {f a b p : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ isFun₁ f) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqCong1Term f a b p))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp1) (.ap₂ pair f a))
                   (.ap₂ pair (numeral tagAp1) (.ap₂ pair f b)))))) :=
  imp_thmT_at_mp (imp_thmT_at_ax5 hf ha hb) hp

/-- Carneiro-lifted encoded left binary congruence. -/
def imp_thmT_encEqCongL {P : Formula} {g a b c p : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hc : Deriv (.imp P (.eq (.ap₁ isTerm c) (numeral 1))))
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqCongLTerm g a b c p))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair a c)))
                   (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair b c))))))) :=
  imp_thmT_at_mp (imp_thmT_at_ax6 hg ha hb hc) hp

/-- Carneiro-lifted encoded right binary congruence. -/
def imp_thmT_encEqCongR {P : Formula} {g a b c p : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (ha : Deriv (.imp P (.eq (.ap₁ isTerm a) (numeral 1))))
    (hb : Deriv (.imp P (.eq (.ap₁ isTerm b) (numeral 1))))
    (hc : Deriv (.imp P (.eq (.ap₁ isTerm c) (numeral 1))))
    (hp : Deriv (.imp P (.eq (.ap₁ thmT p) (.ap₂ pair (numeral tagEq) (.ap₂ pair a b))))) :
    Deriv (.imp P (.eq (.ap₁ thmT (encEqCongRTerm g a b c p))
      (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair c a)))
                   (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair c b))))))) :=
  imp_thmT_at_mp (imp_thmT_at_ax7 hg ha hb hc) hp

/-! ### Unary combinator (`Fun₁`) encoded equality builders -/

/-- Unary combinator building `encEqReflTerm (a(x))`. -/
@[expose] def encEqRefl₁ (a : Fun₁) : Fun₁ :=
  let ua := mkAp1₁ codeUFun a
  let ax4 := mkPair₁ (const₁ tagAx4) (mkPair₁ ua (mkPair₁ a a))
  let ax2 := mkPair₁ (const₁ tagAx2) a
  mkPair₁ (const₁ tagMp) (mkPair₁ (mkPair₁ (const₁ tagMp) (mkPair₁ ax4 ax2)) ax2)

/-- Unary combinator building `encEqSymmTerm (a(x)) (b(x)) (p(x))`. -/
@[expose] def encEqSymm₁ (a b p : Fun₁) : Fun₁ :=
  let ax4 := mkPair₁ (const₁ tagAx4) (mkPair₁ a (mkPair₁ b a))
  mkPair₁ (const₁ tagMp) (mkPair₁ (mkPair₁ (const₁ tagMp) (mkPair₁ ax4 p)) (encEqRefl₁ a))

/-- Unary combinator building `encEqTransTerm (a(x)) (b(x)) (c(x)) (p(x)) (q(x))`. -/
@[expose] def encEqTrans₁ (a b c p q : Fun₁) : Fun₁ :=
  let ax4 := mkPair₁ (const₁ tagAx4) (mkPair₁ b (mkPair₁ a c))
  mkPair₁ (const₁ tagMp)
    (mkPair₁ (mkPair₁ (const₁ tagMp) (mkPair₁ ax4 (encEqSymm₁ a b p))) q)

/-- Unary combinator building `encEqCong1Term (f(x)) (a(x)) (b(x)) (p(x))`. -/
@[expose] def encEqCong1₁ (f a b p : Fun₁) : Fun₁ :=
  let ax5 := mkPair₁ (const₁ tagAx5) (mkPair₁ f (mkPair₁ a b))
  mkPair₁ (const₁ tagMp) (mkPair₁ ax5 p)

/-- Unary combinator building `encEqCongLTerm (g(x)) (a(x)) (b(x)) (c(x)) (p(x))`. -/
@[expose] def encEqCongL₁ (g a b c p : Fun₁) : Fun₁ :=
  let ax6 := mkPair₁ (const₁ tagAx6) (mkPair₁ g (mkPair₁ a (mkPair₁ b c)))
  mkPair₁ (const₁ tagMp) (mkPair₁ ax6 p)

/-- Unary combinator building `encEqCongRTerm (g(x)) (a(x)) (b(x)) (c(x)) (p(x))`. -/
@[expose] def encEqCongR₁ (g a b c p : Fun₁) : Fun₁ :=
  let ax7 := mkPair₁ (const₁ tagAx7) (mkPair₁ g (mkPair₁ a (mkPair₁ b c)))
  mkPair₁ (const₁ tagMp) (mkPair₁ ax7 p)

/-- Carneiro-lifted evaluation of `encEqRefl₁`. -/
def imp_encEqRefl₁_eq (a : Fun₁) {P : Formula} {st ua : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua))) :
    Deriv (.imp P (.eq (.ap₁ (encEqRefl₁ a) st) (encEqReflTerm ua))) :=
  let hU : Deriv (.imp P (.eq (.ap₁ codeUFun st) (codeFun₁ .u))) :=
    impLift P (codeFun₁Fun_eq .u st)
  let hUA := imp_mkAp1₁_eq codeUFun a hU ha
  let hAx4 := imp_mkPair₁_eq (const₁ tagAx4) _ (impLift P (const₁_eq tagAx4 st))
    (imp_mkPair₁_eq _ _ hUA (imp_mkPair₁_eq a a ha ha))
  let hAx2 := imp_mkPair₁_eq (const₁ tagAx2) a (impLift P (const₁_eq tagAx2 st)) ha
  let hMp1 := imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st))
    (imp_mkPair₁_eq _ _ hAx4 hAx2)
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st)) (imp_mkPair₁_eq _ _ hMp1 hAx2)

/-- Carneiro-lifted evaluation of `encEqSymm₁`. -/
def imp_encEqSymm₁_eq (a b p : Fun₁) {P : Formula} {st ua ub up : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua)))
    (hb : Deriv (.imp P (.eq (.ap₁ b st) ub)))
    (hp : Deriv (.imp P (.eq (.ap₁ p st) up))) :
    Deriv (.imp P (.eq (.ap₁ (encEqSymm₁ a b p) st) (encEqSymmTerm ua ub up))) :=
  let hAx4 := imp_mkPair₁_eq (const₁ tagAx4) _ (impLift P (const₁_eq tagAx4 st))
    (imp_mkPair₁_eq a _ ha (imp_mkPair₁_eq b a hb ha))
  let hMp1 := imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st))
    (imp_mkPair₁_eq _ _ hAx4 hp)
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st))
    (imp_mkPair₁_eq _ _ hMp1 (imp_encEqRefl₁_eq a ha))

/-- Carneiro-lifted evaluation of `encEqTrans₁`. -/
def imp_encEqTrans₁_eq (a b c p q : Fun₁) {P : Formula} {st ua ub uc up uq : Term}
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua)))
    (hb : Deriv (.imp P (.eq (.ap₁ b st) ub)))
    (hc : Deriv (.imp P (.eq (.ap₁ c st) uc)))
    (hp : Deriv (.imp P (.eq (.ap₁ p st) up)))
    (hq : Deriv (.imp P (.eq (.ap₁ q st) uq))) :
    Deriv (.imp P (.eq (.ap₁ (encEqTrans₁ a b c p q) st) (encEqTransTerm ua ub uc up uq))) :=
  let hAx4 := imp_mkPair₁_eq (const₁ tagAx4) _ (impLift P (const₁_eq tagAx4 st))
    (imp_mkPair₁_eq b _ hb (imp_mkPair₁_eq a c ha hc))
  let hMp1 := imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st))
    (imp_mkPair₁_eq _ _ hAx4 (imp_encEqSymm₁_eq a b p ha hb hp))
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st))
    (imp_mkPair₁_eq _ _ hMp1 hq)

/-- Carneiro-lifted evaluation of `encEqCong1₁`. -/
def imp_encEqCong1₁_eq (f a b p : Fun₁) {P : Formula} {st uf ua ub up : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ f st) uf)))
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua)))
    (hb : Deriv (.imp P (.eq (.ap₁ b st) ub)))
    (hp : Deriv (.imp P (.eq (.ap₁ p st) up))) :
    Deriv (.imp P (.eq (.ap₁ (encEqCong1₁ f a b p) st) (encEqCong1Term uf ua ub up))) :=
  let hAx5 := imp_mkPair₁_eq (const₁ tagAx5) _ (impLift P (const₁_eq tagAx5 st))
    (imp_mkPair₁_eq f _ hf (imp_mkPair₁_eq a b ha hb))
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st)) (imp_mkPair₁_eq _ _ hAx5 hp)

/-- Carneiro-lifted evaluation of `encEqCongL₁`. -/
def imp_encEqCongL₁_eq (g a b c p : Fun₁) {P : Formula} {st ug ua ub uc up : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) ug)))
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua)))
    (hb : Deriv (.imp P (.eq (.ap₁ b st) ub)))
    (hc : Deriv (.imp P (.eq (.ap₁ c st) uc)))
    (hp : Deriv (.imp P (.eq (.ap₁ p st) up))) :
    Deriv (.imp P (.eq (.ap₁ (encEqCongL₁ g a b c p) st) (encEqCongLTerm ug ua ub uc up))) :=
  let hAx6 := imp_mkPair₁_eq (const₁ tagAx6) _ (impLift P (const₁_eq tagAx6 st))
    (imp_mkPair₁_eq g _ hg (imp_mkPair₁_eq a _ ha (imp_mkPair₁_eq b c hb hc)))
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st)) (imp_mkPair₁_eq _ _ hAx6 hp)

/-- Carneiro-lifted evaluation of `encEqCongR₁`. -/
def imp_encEqCongR₁_eq (g a b c p : Fun₁) {P : Formula} {st ug ua ub uc up : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ g st) ug)))
    (ha : Deriv (.imp P (.eq (.ap₁ a st) ua)))
    (hb : Deriv (.imp P (.eq (.ap₁ b st) ub)))
    (hc : Deriv (.imp P (.eq (.ap₁ c st) uc)))
    (hp : Deriv (.imp P (.eq (.ap₁ p st) up))) :
    Deriv (.imp P (.eq (.ap₁ (encEqCongR₁ g a b c p) st) (encEqCongRTerm ug ua ub uc up))) :=
  let hAx7 := imp_mkPair₁_eq (const₁ tagAx7) _ (impLift P (const₁_eq tagAx7 st))
    (imp_mkPair₁_eq g _ hg (imp_mkPair₁_eq a _ ha (imp_mkPair₁_eq b c hb hc)))
  imp_mkPair₁_eq (const₁ tagMp) _ (impLift P (const₁_eq tagMp st)) (imp_mkPair₁_eq _ _ hAx7 hp)

end Papers.arxiv_2606_01898
