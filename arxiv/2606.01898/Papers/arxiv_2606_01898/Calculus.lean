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

public import Papers.arxiv_2606_01898.Syntax

/-!
# Hilbert Propositional Calculus, Equality, Carneiro Lift, and Predicate-Leibniz

This module develops the derived inference combinators of BRA (Sections 8.7, 8.8, and 9 of
Coquand, `arXiv:2606.01898`):
- Propositional Hilbert tautologies (`impRefl`, `axExFalso`, `axDNE`, `axDNI`, `axContrapos`,
  `impCases`).
- Equality rules (`eqRefl`, `eqSymm`, `eqTrans`, `eqCong₁`, `eqCongL`, `eqCongR`).
- Carneiro's pointwise deduction-theorem lift (`impLift`, `impMp`, `impEqSymm`, `impEqTrans`,
  `impCong₁`, `impCongL`, `impCongR`).
- Predicate-Leibniz substitutivity (`substT_cong`, `substF_cong`).
- Church's Standard Metatheorem VII (`ruleInst2` for simultaneous two-variable instantiation).
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Propositional Hilbert combinators and Carneiro lift (Section 8.7) -/

/-- Carneiro lift: weaken any theorem `A` under an arbitrary hypothesis `P`. -/
def impLift (P : Formula) {A : Formula} (h : Deriv A) : Deriv (.imp P A) :=
  .mp (.axK A P) h

/-- Carneiro modus ponens under a shared hypothesis `P`. -/
def impMp {P A B : Formula} (h₁ : Deriv (.imp P (.imp A B))) (h₂ : Deriv (.imp P A)) :
    Deriv (.imp P B) :=
  .mp (.mp (.axS P A B) h₁) h₂

/-- Identity implication `A ⊃ A`. -/
def impRefl (A : Formula) : Deriv (.imp A A) :=
  impMp (.axK A (.imp A A)) (.axK A A)

/-- Composition of implications: from `B ⊃ C` and `A ⊃ B`, derive `A ⊃ C`. -/
def impComp {A B C : Formula} (hBC : Deriv (.imp B C)) (hAB : Deriv (.imp A B)) :
    Deriv (.imp A C) :=
  impMp (impLift A hBC) hAB

/-- Syllogism schema `(B ⊃ C) ⊃ ((A ⊃ B) ⊃ (A ⊃ C))`. -/
def axSyll (A B C : Formula) :
    Deriv (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  impComp (.axS A B C) (.axK (.imp B C) A)

/-- Argument-swapping rule: from `A ⊃ (B ⊃ C)`, derive `B ⊃ (A ⊃ C)`. -/
def impSwap {A B C : Formula} (h : Deriv (.imp A (.imp B C))) :
    Deriv (.imp B (.imp A C)) :=
  impMp (impComp (.axS A B C) (impLift B h)) (.axK B A)

/-- Contraction: from `A ⊃ (A ⊃ B)`, derive `A ⊃ B`. -/
def impDup {A B : Formula} (h : Deriv (.imp A (.imp A B))) : Deriv (.imp A B) :=
  impMp h (impRefl A)

/-- Carneiro-lifted implication composition under hypothesis `P`. -/
def impCompUnder {P A B C : Formula}
    (hBC : Deriv (.imp P (.imp B C))) (hAB : Deriv (.imp P (.imp A B))) :
    Deriv (.imp P (.imp A C)) :=
  impMp (impMp (impLift P (axSyll A B C)) hBC) hAB

/-- Internal swap combinator `(A ⊃ (B ⊃ C)) ⊃ (B ⊃ (A ⊃ C))`. -/
def axSwap (A B C : Formula) : Deriv (.imp (.imp A (.imp B C)) (.imp B (.imp A C))) :=
  let s₂ : Deriv (.imp (.imp (.imp A B) (.imp A C)) (.imp B (.imp A C))) :=
    .mp (impSwap (axSyll B (.imp A B) (.imp A C))) (.axK B A)
  impComp s₂ (.axS A B C)

/-- Carneiro-lifted argument swap under hypothesis `P`. -/
def impSwapUnder {P A B C : Formula} (h : Deriv (.imp P (.imp A (.imp B C)))) :
    Deriv (.imp P (.imp B (.imp A C))) :=
  impMp (impLift P (axSwap A B C)) h

/-- Ex falso quodlibet (negation-first): `¬A ⊃ (A ⊃ B)`. -/
def axExFalsoNeg (A B : Formula) : Deriv (.imp (.neg A) (.imp A B)) :=
  impComp (.axNeg B A) (.axK (.neg A) (.neg B))

/-- Ex falso quodlibet (Guard's schema for Step 5a): `A ⊃ (¬A ⊃ B)`. -/
def axExFalso (A B : Formula) : Deriv (.imp A (.imp (.neg A) B)) :=
  impSwap (axExFalsoNeg A B)

/-- Double negation elimination: `¬¬A ⊃ A`. -/
def axDNE (A : Formula) : Deriv (.imp (.neg (.neg A)) A) :=
  impDup (impComp (.axNeg A (.neg (.neg A)))
    (axExFalsoNeg (.neg A) (.neg (.neg (.neg A)))))

/-- Double negation introduction: `A ⊃ ¬¬A`. -/
def axDNI (A : Formula) : Deriv (.imp A (.neg (.neg A))) :=
  .mp (.axNeg (.neg (.neg A)) A) (axDNE (.neg A))

/-- Classical contrapositive: `(A ⊃ B) ⊃ (¬B ⊃ ¬A)`. -/
def axContrapos (A B : Formula) : Deriv (.imp (.imp A B) (.imp (.neg B) (.neg A))) :=
  let h₁ : Deriv (.imp (.imp A B) (.imp (.neg (.neg A)) B)) :=
    .mp (impSwap (axSyll (.neg (.neg A)) A B)) (axDNE A)
  let h₂ : Deriv (.imp (.imp (.neg (.neg A)) B) (.imp (.neg (.neg A)) (.neg (.neg B)))) :=
    .mp (axSyll (.neg (.neg A)) B (.neg (.neg B))) (axDNI B)
  impComp (.axNeg (.neg A) (.neg B)) (impComp h₂ h₁)

/-- Derived contrapositive rule: from `A ⊃ B`, derive `¬B ⊃ ¬A`. -/
def impContrapos {A B : Formula} (h : Deriv (.imp A B)) : Deriv (.imp (.neg B) (.neg A)) :=
  .mp (axContrapos A B) h

/-- Clavius's law: `(¬A ⊃ A) ⊃ A`. -/
def axClavius (A : Formula) : Deriv (.imp (.imp (.neg A) A) A) :=
  let X := Formula.imp (.neg A) A
  let e₁ : Deriv (.imp (.neg A) (.imp X A)) := impSwap (impRefl X)
  let e₂ : Deriv (.imp (.neg A) (.imp A (.neg X))) := axExFalsoNeg A (.neg X)
  let e₃ : Deriv (.imp (.neg A) (.imp X (.neg X))) := impCompUnder e₂ e₁
  let e₄ : Deriv (.imp X (.imp (.neg A) (.neg X))) := impSwap e₃
  impDup (impComp (.axNeg A X) e₄)

/-- Proof by cases: from `A ⊃ C` and `¬A ⊃ C`, derive `C`. -/
def impCases {A C : Formula} (hPos : Deriv (.imp A C)) (hNeg : Deriv (.imp (.neg A) C)) :
    Deriv C :=
  .mp (axClavius C) (impComp hNeg (impContrapos hPos))

/-- Carneiro-lifted proof by cases under hypothesis `P`. -/
def impCasesUnder {P A C : Formula}
    (hPos : Deriv (.imp P (.imp A C))) (hNeg : Deriv (.imp P (.imp (.neg A) C))) :
    Deriv (.imp P C) :=
  let h₁ : Deriv (.imp P (.imp (.neg C) (.neg A))) :=
    impMp (impLift P (axContrapos A C)) hPos
  impMp (impLift P (axClavius C)) (impCompUnder hNeg h₁)

/-- Congruence of implication in both antecedent and consequent under hypothesis `P`. -/
def impImpCong {P A₁ A₂ B₁ B₂ : Formula}
    (hA : Deriv (.imp P (.imp A₂ A₁))) (hB : Deriv (.imp P (.imp B₁ B₂))) :
    Deriv (.imp P (.imp (.imp A₁ B₁) (.imp A₂ B₂))) :=
  let step1 : Deriv (.imp P (.imp (.imp A₁ B₁) (.imp A₂ B₁))) :=
    impMp (impLift P (impSwap (axSyll A₂ A₁ B₁))) hA
  let step2 : Deriv (.imp P (.imp (.imp A₂ B₁) (.imp A₂ B₂))) :=
    impMp (impLift P (axSyll A₂ B₁ B₂)) hB
  impCompUnder step2 step1

/-! ### Equality calculus and Carneiro-lifted equality (Section 8.7) -/

/-- Reflexivity of equality `t = t`, derived from `ax_u` and `ax_eqTrans`. -/
def eqRefl (t : Term) : Deriv (.eq t t) :=
  .mp (.mp (.ax_eqTrans (.ap₁ .u t) t t) (.ax_u t)) (.ax_u t)

/-- Symmetry of equality: from `a = b`, derive `b = a`. -/
def eqSymm {a b : Term} (h : Deriv (.eq a b)) : Deriv (.eq b a) :=
  .mp (.mp (.ax_eqTrans a b a) h) (eqRefl a)

/-- Transitivity of equality: from `a = b` and `b = c`, derive `a = c`. -/
def eqTrans {a b c : Term} (h₁ : Deriv (.eq a b)) (h₂ : Deriv (.eq b c)) : Deriv (.eq a c) :=
  .mp (.mp (.ax_eqTrans b a c) (eqSymm h₁)) h₂

/-- Unary function congruence: from `a = b`, derive `f(a) = f(b)`. -/
def eqCong₁ (f : Fun₁) {a b : Term} (h : Deriv (.eq a b)) :
    Deriv (.eq (.ap₁ f a) (.ap₁ f b)) :=
  .mp (.ax_eqCong₁ f a b) h

/-- Left binary function congruence: from `a = b`, derive `g(a, c) = g(b, c)`. -/
def eqCongL (g : Fun₂) (c : Term) {a b : Term} (h : Deriv (.eq a b)) :
    Deriv (.eq (.ap₂ g a c) (.ap₂ g b c)) :=
  .mp (.ax_eqCongL g a b c) h

/-- Right binary function congruence: from `a = b`, derive `g(c, a) = g(c, b)`. -/
def eqCongR (g : Fun₂) (c : Term) {a b : Term} (h : Deriv (.eq a b)) :
    Deriv (.eq (.ap₂ g c a) (.ap₂ g c b)) :=
  .mp (.ax_eqCongR g a b c) h

/-- Binary congruence: `a₁ = b₁` and `a₂ = b₂` imply `g(a₁, a₂) = g(b₁, b₂)`. -/
def eqCong₂ (g : Fun₂) {a₁ b₁ a₂ b₂ : Term}
    (h₁ : Deriv (.eq a₁ b₁)) (h₂ : Deriv (.eq a₂ b₂)) :
    Deriv (.eq (.ap₂ g a₁ a₂) (.ap₂ g b₁ b₂)) :=
  eqTrans (eqCongL g a₂ h₁) (eqCongR g b₁ h₂)

/-- Carneiro-lifted reflexivity under hypothesis `P`. -/
def impEqRefl (P : Formula) (t : Term) : Deriv (.imp P (.eq t t)) :=
  impLift P (eqRefl t)

/-- Carneiro-lifted symmetry under hypothesis `P`. -/
def impEqSymm {P : Formula} {a b : Term} (h : Deriv (.imp P (.eq a b))) :
    Deriv (.imp P (.eq b a)) :=
  impMp (impMp (impLift P (.ax_eqTrans a b a)) h) (impEqRefl P a)

/-- Carneiro-lifted transitivity under hypothesis `P`. -/
def impEqTrans {P : Formula} {a b c : Term}
    (h₁ : Deriv (.imp P (.eq a b))) (h₂ : Deriv (.imp P (.eq b c))) :
    Deriv (.imp P (.eq a c)) :=
  impMp (impMp (impLift P (.ax_eqTrans b a c)) (impEqSymm h₁)) h₂

/-- Carneiro-lifted unary congruence under hypothesis `P`. -/
def impCong₁ (f : Fun₁) {P : Formula} {a b : Term} (h : Deriv (.imp P (.eq a b))) :
    Deriv (.imp P (.eq (.ap₁ f a) (.ap₁ f b))) :=
  impMp (impLift P (.ax_eqCong₁ f a b)) h

/-- Carneiro-lifted left binary congruence under hypothesis `P`. -/
def impCongL (g : Fun₂) (c : Term) {P : Formula} {a b : Term} (h : Deriv (.imp P (.eq a b))) :
    Deriv (.imp P (.eq (.ap₂ g a c) (.ap₂ g b c))) :=
  impMp (impLift P (.ax_eqCongL g a b c)) h

/-- Carneiro-lifted right binary congruence under hypothesis `P`. -/
def impCongR (g : Fun₂) (c : Term) {P : Formula} {a b : Term} (h : Deriv (.imp P (.eq a b))) :
    Deriv (.imp P (.eq (.ap₂ g c a) (.ap₂ g c b))) :=
  impMp (impLift P (.ax_eqCongR g a b c)) h

/-- Carneiro-lifted full binary congruence under hypothesis `P`. -/
def impCong₂ (g : Fun₂) {P : Formula} {a₁ b₁ a₂ b₂ : Term}
    (h₁ : Deriv (.imp P (.eq a₁ b₁))) (h₂ : Deriv (.imp P (.eq a₂ b₂))) :
    Deriv (.imp P (.eq (.ap₂ g a₁ a₂) (.ap₂ g b₁ b₂))) :=
  impEqTrans (impCongL g a₂ h₁) (impCongR g b₁ h₂)

/-- Double-hypothesis Carneiro modus ponens under hypotheses `P` and `Q`. -/
def imp2Mp {P Q A B : Formula}
    (h₁ : Deriv (.imp P (.imp Q (.imp A B)))) (h₂ : Deriv (.imp P (.imp Q A))) :
    Deriv (.imp P (.imp Q B)) :=
  impMp (impMp (impLift P (.axS Q A B)) h₁) h₂

/-- Double-hypothesis Carneiro lift of an unconditional theorem. -/
def imp2Lift (P Q : Formula) {A : Formula} (h : Deriv A) : Deriv (.imp P (.imp Q A)) :=
  impLift P (impLift Q h)

/-- Double-hypothesis Carneiro-lifted symmetry under `P` and `Q`. -/
def imp2EqSymm {P Q : Formula} {a b : Term} (h : Deriv (.imp P (.imp Q (.eq a b)))) :
    Deriv (.imp P (.imp Q (.eq b a))) :=
  imp2Mp (imp2Mp (imp2Lift P Q (.ax_eqTrans a b a)) h) (imp2Lift P Q (eqRefl a))

/-- Double-hypothesis Carneiro-lifted transitivity under `P` and `Q`. -/
def imp2EqTrans {P Q : Formula} {a b c : Term}
    (h₁ : Deriv (.imp P (.imp Q (.eq a b)))) (h₂ : Deriv (.imp P (.imp Q (.eq b c)))) :
    Deriv (.imp P (.imp Q (.eq a c))) :=
  imp2Mp (imp2Mp (imp2Lift P Q (.ax_eqTrans b a c)) (imp2EqSymm h₁)) h₂

/-- Double-hypothesis Carneiro-lifted unary congruence under `P` and `Q`. -/
def imp2Cong₁ (f : Fun₁) {P Q : Formula} {a b : Term} (h : Deriv (.imp P (.imp Q (.eq a b)))) :
    Deriv (.imp P (.imp Q (.eq (.ap₁ f a) (.ap₁ f b)))) :=
  imp2Mp (imp2Lift P Q (.ax_eqCong₁ f a b)) h

/-- Double-hypothesis Carneiro-lifted left binary congruence under `P` and `Q`. -/
def imp2CongL (g : Fun₂) (c : Term) {P Q : Formula} {a b : Term}
    (h : Deriv (.imp P (.imp Q (.eq a b)))) :
    Deriv (.imp P (.imp Q (.eq (.ap₂ g a c) (.ap₂ g b c)))) :=
  imp2Mp (imp2Lift P Q (.ax_eqCongL g a b c)) h

/-- Double-hypothesis Carneiro-lifted right binary congruence under `P` and `Q`. -/
def imp2CongR (g : Fun₂) (c : Term) {P Q : Formula} {a b : Term}
    (h : Deriv (.imp P (.imp Q (.eq a b)))) :
    Deriv (.imp P (.imp Q (.eq (.ap₂ g c a) (.ap₂ g c b)))) :=
  imp2Mp (imp2Lift P Q (.ax_eqCongR g a b c)) h

/-! ### Predicate-Leibniz substitutivity (Section 8.8) -/

/-- Carneiro-lifted term substitutivity: `P ⊃ (a = b)` implies `P ⊃ (t[a/x_k] = t[b/x_k])`. -/
def impSubstT_cong (k : ℕ) : (t : Term) → {P : Formula} → {a b : Term} →
    Deriv (.imp P (.eq a b)) → Deriv (.imp P (.eq (substT k a t) (substT k b t)))
  | .O, P, _, _, _ => impEqRefl P .O
  | .var m, P, a, b, h =>
    if hmk : m = k then by
      simpa only [substT, hmk, ↓reduceIte] using h
    else by
      simpa only [substT, hmk, ↓reduceIte] using impEqRefl P (.var m)
  | .ap₁ f t, _, _, _, h => impCong₁ f (impSubstT_cong k t h)
  | .ap₂ g t₁ t₂, _, _, _, h => impCong₂ g (impSubstT_cong k t₁ h) (impSubstT_cong k t₂ h)

/-- Unconditional term substitutivity: `a = b` implies `t[a/x_k] = t[b/x_k]`. -/
def substT_cong (k : ℕ) (t : Term) {a b : Term} (h : Deriv (.eq a b)) :
    Deriv (.eq (substT k a t) (substT k b t)) :=
  .mp (impSubstT_cong k t (impRefl (.eq a b))) h

private def impEqRightTrans {P : Formula} (u v w : Term) (h : Deriv (.imp P (.eq v w))) :
    Deriv (.imp P (.imp (.eq u v) (.eq u w))) :=
  let hsym : Deriv (.imp (.eq u v) (.eq v u)) :=
    .mp (impSwap (.ax_eqTrans u v u)) (eqRefl u)
  let htr : Deriv (.imp (.eq v w) (.imp (.eq u v) (.eq u w))) :=
    impSwap (impComp (.ax_eqTrans v u w) hsym)
  impMp (impLift P htr) h

/-- Bidirectional Carneiro-lifted predicate-Leibniz substitutivity (Section 8.8). -/
def impSubstF_cong_both (k : ℕ) : (Φ : Formula) → {P : Formula} → {a b : Term} →
    Deriv (.imp P (.eq a b)) →
    Deriv (.imp P (.imp (substF k a Φ) (substF k b Φ))) ×
    Deriv (.imp P (.imp (substF k b Φ) (substF k a Φ)))
  | .eq t₁ t₂, P, a, b, h =>
    let h₁ := impSubstT_cong k t₁ h
    let h₂ := impSubstT_cong k t₂ h
    let s₁ := impMp (impLift P (.ax_eqTrans (substT k a t₁) (substT k b t₁) (substT k a t₂))) h₁
    let s₂ := impEqRightTrans (substT k b t₁) (substT k a t₂) (substT k b t₂) h₂
    let h₁' := impEqSymm h₁
    let h₂' := impEqSymm h₂
    let r₁ := impMp (impLift P (.ax_eqTrans (substT k b t₁) (substT k a t₁) (substT k b t₂))) h₁'
    let r₂ := impEqRightTrans (substT k a t₁) (substT k b t₂) (substT k a t₂) h₂'
    ⟨impCompUnder s₂ s₁, impCompUnder r₂ r₁⟩
  | .neg A, P, a, b, h =>
    let ih := impSubstF_cong_both k A h
    ⟨impMp (impLift P (axContrapos (substF k b A) (substF k a A))) ih.2,
     impMp (impLift P (axContrapos (substF k a A) (substF k b A))) ih.1⟩
  | .imp A B, _, _, _, h =>
    let ihA := impSubstF_cong_both k A h
    let ihB := impSubstF_cong_both k B h
    ⟨impImpCong ihA.2 ihB.1, impImpCong ihA.1 ihB.2⟩

/-- Carneiro-lifted predicate-Leibniz substitutivity (Section 8.8). -/
def impSubstF_cong (k : ℕ) (Φ : Formula) {P : Formula} {a b : Term}
    (h : Deriv (.imp P (.eq a b))) :
    Deriv (.imp P (.imp (substF k a Φ) (substF k b Φ))) :=
  (impSubstF_cong_both k Φ h).1

/-- Predicate-Leibniz substitutivity: `⊢ a = b` implies `⊢ Φ[a/x_k] ⊃ Φ[b/x_k]` (Section 8.8). -/
def substF_cong (k : ℕ) (Φ : Formula) {a b : Term} (h : Deriv (.eq a b)) :
    Deriv (.imp (substF k a Φ) (substF k b Φ)) :=
  .mp (impSubstF_cong k Φ (impRefl (.eq a b))) h

/-! ### Induction helpers and Church's Standard Metatheorem VII (`ruleInst2`, Section 9) -/

/-- Case split on `x_a = O` vs `x_a = s(x_a)` via Rule VI without using the IH. -/
def ruleCasesNat (a : ℕ) {A : Formula}
    (h0 : Deriv (substF a .O A)) (hS : Deriv (substF a (.ap₁ .s (.var a)) A)) : Deriv A :=
  .ruleIndNat a h0 (impLift A hS)

/-- Simultaneous two-variable term substitution replacing `x_{k₁} ↦ t₁` and `x_{k₂} ↦ t₂`. -/
@[expose] def simSubstT (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) : Term → Term
  | .O => .O
  | .var m => if m = k₁ then t₁ else if m = k₂ then t₂ else .var m
  | .ap₁ f t => .ap₁ f (simSubstT k₁ t₁ k₂ t₂ t)
  | .ap₂ g a b => .ap₂ g (simSubstT k₁ t₁ k₂ t₂ a) (simSubstT k₁ t₁ k₂ t₂ b)

/-- Simultaneous two-variable formula substitution. -/
@[expose] def simSubstF (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) : Formula → Formula
  | .eq a b => .eq (simSubstT k₁ t₁ k₂ t₂ a) (simSubstT k₁ t₁ k₂ t₂ b)
  | .neg A => .neg (simSubstF k₁ t₁ k₂ t₂ A)
  | .imp A B => .imp (simSubstF k₁ t₁ k₂ t₂ A) (simSubstF k₁ t₁ k₂ t₂ B)

/-- Simultaneous term substitution on `O`. -/
@[simp] theorem simSubstT_O (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) :
    simSubstT k₁ t₁ k₂ t₂ .O = .O := rfl

/-- Simultaneous term substitution on a variable. -/
@[simp] theorem simSubstT_var (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) (m : ℕ) :
    simSubstT k₁ t₁ k₂ t₂ (.var m) = if m = k₁ then t₁ else if m = k₂ then t₂ else .var m := rfl

/-- Simultaneous term substitution on a unary application. -/
@[simp] theorem simSubstT_ap₁ (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) (f : Fun₁) (t : Term) :
    simSubstT k₁ t₁ k₂ t₂ (.ap₁ f t) = .ap₁ f (simSubstT k₁ t₁ k₂ t₂ t) := rfl

/-- Simultaneous term substitution on a binary application. -/
@[simp] theorem simSubstT_ap₂ (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term)
    (g : Fun₂) (a b : Term) :
    simSubstT k₁ t₁ k₂ t₂ (.ap₂ g a b) =
      .ap₂ g (simSubstT k₁ t₁ k₂ t₂ a) (simSubstT k₁ t₁ k₂ t₂ b) := rfl

/-- Simultaneous formula substitution on an equation. -/
@[simp] theorem simSubstF_eq (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) (a b : Term) :
    simSubstF k₁ t₁ k₂ t₂ (.eq a b) =
      .eq (simSubstT k₁ t₁ k₂ t₂ a) (simSubstT k₁ t₁ k₂ t₂ b) := rfl

/-- Simultaneous formula substitution on a negation. -/
@[simp] theorem simSubstF_neg (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) (A : Formula) :
    simSubstF k₁ t₁ k₂ t₂ (.neg A) = .neg (simSubstF k₁ t₁ k₂ t₂ A) := rfl

/-- Simultaneous formula substitution on an implication. -/
@[simp] theorem simSubstF_imp (k₁ : ℕ) (t₁ : Term) (k₂ : ℕ) (t₂ : Term) (A B : Formula) :
    simSubstF k₁ t₁ k₂ t₂ (.imp A B) =
      .imp (simSubstF k₁ t₁ k₂ t₂ A) (simSubstF k₁ t₁ k₂ t₂ B) := rfl

private theorem simSubstT_eq_three_single {k₁ k₂ fresh : ℕ} (hk : k₁ ≠ k₂)
    (hfk₁ : fresh ≠ k₁) (hfk₂ : fresh ≠ k₂)
    {t₁ t₂ t : Term} (hft₁ : occursT fresh t₁ = false) (hft : occursT fresh t = false) :
    simSubstT k₁ t₁ k₂ t₂ t =
      substT fresh t₂ (substT k₁ t₁ (substT k₂ (.var fresh) t)) := by
  induction t with
  | O => rfl
  | var m =>
    simp only [occursT_var, decide_eq_false_iff_not] at hft
    by_cases hm1 : m = k₁
    · subst hm1
      simp only [simSubstT, substT_var, hk, ↓reduceIte, substT_of_not_occursT hft₁]
    · by_cases hm2 : m = k₂
      · subst hm2
        simp only [simSubstT, substT_var, hm1, ↓reduceIte, hfk₁]
      · simp only [simSubstT, substT_var, hm1, hm2, hft, ↓reduceIte]
  | ap₁ f t ih => simp only [simSubstT, substT_ap₁, ih hft]
  | ap₂ g a b iha ihb =>
    simp only [occursT_ap₂, Bool.or_eq_false_iff] at hft
    simp only [simSubstT, substT_ap₂, iha hft.1, ihb hft.2]

private theorem simSubstF_eq_three_single {k₁ k₂ fresh : ℕ} (hk : k₁ ≠ k₂)
    (hfk₁ : fresh ≠ k₁) (hfk₂ : fresh ≠ k₂)
    {t₁ t₂ : Term} {A : Formula} (hft₁ : occursT fresh t₁ = false)
    (hfA : occursF fresh A = false) :
    simSubstF k₁ t₁ k₂ t₂ A =
      substF fresh t₂ (substF k₁ t₁ (substF k₂ (.var fresh) A)) := by
  induction A with
  | eq a b =>
    simp only [occursF_eq, Bool.or_eq_false_iff] at hfA
    simp only [simSubstF, substF_eq,
      simSubstT_eq_three_single hk hfk₁ hfk₂ hft₁ hfA.1,
      simSubstT_eq_three_single hk hfk₁ hfk₂ hft₁ hfA.2]
  | neg A ih => simp only [simSubstF, substF_neg, ih hfA]
  | imp A B ihA ihB =>
    simp only [occursF_imp, Bool.or_eq_false_iff] at hfA
    simp only [simSubstF, substF_imp, ihA hfA.1, ihB hfA.2]

/-- Church's Standard Metatheorem VII (`ruleInst2`, Section 9): simultaneous two-variable
    instantiation is admissible from single-variable Rule III via fresh-variable α-renaming. -/
def ruleInst2 {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) (t₁ t₂ : Term) {A : Formula} (d : Deriv A) :
    Deriv (simSubstF k₁ t₁ k₂ t₂ A) :=
  let fresh := max (max (k₁ + 1) (k₂ + 1)) (max (freshVarT t₁) (freshVarF A))
  have hfk₁ : fresh ≠ k₁ := by omega
  have hfk₂ : fresh ≠ k₂ := by omega
  have hft₁ : occursT fresh t₁ = false :=
    occursT_eq_false_of_freshVarT_le (by omega)
  have hfA : occursF fresh A = false :=
    occursF_eq_false_of_freshVarF_le (by omega)
  have hEq := simSubstF_eq_three_single (t₂ := t₂) hk hfk₁ hfk₂ hft₁ hfA
  hEq ▸ (.ruleInst fresh t₂ (.ruleInst k₁ t₁ (.ruleInst k₂ (.var fresh) d)))

end Papers.arxiv_2606_01898
