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

public import Papers.arxiv_2606_12462.Syntax

/-!
# Propositional Deduction Engine, Capture-Avoiding Substitution, and Bracket Abstraction

Builds the internal Hilbert deduction engine and bracket abstraction layer inside Guard's Basic
Recursive Arithmetic `T` (`arXiv:2606.12462`, Sections 6–7):

- Context-based deduction `DerivCtx` with the Hilbert deduction theorem `DerivCtx.deduct`,
  classical propositional reasoning, equality chains, capture-avoiding `Deriv.subst2`/`subst3`,
  and Leibniz congruence (`dCongTerm`, `dCongFormula`).
- Pairing round-trip `pair (left t) (right t) = t`, zero/successor case splitting, and
  object-level soundness of bracket abstraction (`dAbstract`, `dAbstract2`, `dAbstract3`).

## Main definitions

- `DerivCtx`, `DerivCtx.deduct`, `DerivCtx.toDeriv`, `pred2Comb`

## Main results

- `dCongTerm`, `dCongFormula`, `dPairLeftRight`, `dAbstract`, `dAbstract2`, `dAbstract3`
-/

public section

namespace Papers.arxiv_2606_12462

/-! ### Section 1: Context-Based Hilbert Deduction Engine -/

/-- Propositional derivation in a finite hypothesis context `Γ`, lifting arbitrary `T`-derivations
and closing under modus ponens so that the deduction theorem holds unconditionally. -/
public inductive DerivCtx : List Formula → Formula → Type
  | ofDeriv {Γ : List Formula} {A : Formula} : Deriv A → DerivCtx Γ A
  | hyp {Γ : List Formula} {A : Formula} : A ∈ Γ → DerivCtx Γ A
  | mp {Γ : List Formula} {A B : Formula} :
      DerivCtx Γ (.imp A B) → DerivCtx Γ A → DerivCtx Γ B

/-- Monotonicity (weakening) of `DerivCtx` under context inclusion. -/
public def DerivCtx.weaken {Γ Δ : List Formula} {A : Formula} (h : ∀ x, x ∈ Γ → x ∈ Δ) :
    DerivCtx Γ A → DerivCtx Δ A
  | .ofDeriv d => .ofDeriv d
  | .hyp hm => .hyp (h _ hm)
  | .mp d1 d2 => .mp (d1.weaken h) (d2.weaken h)

/-- Self-implication `A ⊃ A` in `T`. -/
public def dImpRefl (A : Formula) : Deriv (.imp A A) :=
  .mp (.mp (.axS A (.imp A A) A) (.axK A (.imp A A))) (.axK A A)

/-- Deduction theorem for `DerivCtx`: discharging the head hypothesis `H`. -/
public def DerivCtx.deduct {H A : Formula} {Γ : List Formula} :
    DerivCtx (H :: Γ) A → DerivCtx Γ (.imp H A)
  | .ofDeriv d => .mp (.ofDeriv (.axK A H)) (.ofDeriv d)
  | .hyp hm =>
    if hEq : H = A then
      hEq ▸ .ofDeriv (dImpRefl H)
    else
      have hMem : A ∈ Γ := by
        cases hm with
        | head => exact absurd rfl hEq
        | tail _ h => exact h
      .mp (.ofDeriv (.axK A H)) (.hyp hMem)
  | .mp d1 d2 => .mp (.mp (.ofDeriv (.axS H _ A)) (d1.deduct)) (d2.deduct)

/-- Convert an empty-context derivation back to a `T`-derivation. -/
public def DerivCtx.toDeriv {A : Formula} : DerivCtx [] A → Deriv A
  | .ofDeriv d => d
  | .hyp hm => nomatch hm
  | .mp d1 d2 => .mp d1.toDeriv d2.toDeriv

/-- Head hypothesis extraction in `DerivCtx`. -/
public def DerivCtx.hyp0 {A : Formula} {Γ : List Formula} : DerivCtx (A :: Γ) A :=
  .hyp (List.mem_cons_self ..)

/-- Second hypothesis extraction in `DerivCtx`. -/
public def DerivCtx.hyp1 {A B : Formula} {Γ : List Formula} : DerivCtx (A :: B :: Γ) B :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- Third hypothesis extraction in `DerivCtx`. -/
public def DerivCtx.hyp2 {A B C : Formula} {Γ : List Formula} :
    DerivCtx (A :: B :: C :: Γ) C :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- Fourth hypothesis extraction in `DerivCtx`. -/
public def DerivCtx.hyp3 {A B C D : Formula} {Γ : List Formula} :
    DerivCtx (A :: B :: C :: D :: Γ) D :=
  .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))

/-- Weakening by prepending one hypothesis to the context. -/
public def DerivCtx.shift {H A : Formula} {Γ : List Formula} (d : DerivCtx Γ A) :
    DerivCtx (H :: Γ) A :=
  d.weaken (fun _ hm ↦ List.mem_cons_of_mem H hm)

/-- Ex falso quodlibet in context: from `¬A` and `A`, derive any `B`. -/
public def DerivCtx.exFalso {Γ : List Formula} {A : Formula} (B : Formula)
    (hNA : DerivCtx Γ (.neg A)) (hA : DerivCtx Γ A) : DerivCtx Γ B :=
  let h1 : DerivCtx Γ (.imp (.neg B) (.neg A)) := .mp (.ofDeriv (.axK (.neg A) (.neg B))) hNA
  .mp (.mp (.ofDeriv (.axContra A B)) h1) hA

/-- Double negation elimination `¬¬A ⊢ A`. -/
public def DerivCtx.notNotElim {Γ : List Formula} {A : Formula}
    (h : DerivCtx Γ (.neg (.neg A))) : DerivCtx Γ A :=
  let h1 : DerivCtx (.neg A :: Γ) (.neg (.neg (.neg A))) :=
    DerivCtx.exFalso (.neg (.neg (.neg A))) h.shift .hyp0
  .mp (.mp (.ofDeriv (.axContra (.neg (.neg A)) A)) h1.deduct) h

/-- Proof by contradiction: if `¬A` entails `B` and `¬B`, then `A`. -/
public def DerivCtx.byContra {Γ : List Formula} {A B : Formula}
    (hB : DerivCtx (.neg A :: Γ) B) (hNB : DerivCtx (.neg A :: Γ) (.neg B)) : DerivCtx Γ A :=
  let h1 : DerivCtx (.neg A :: Γ) (.neg (.imp A A)) := DerivCtx.exFalso _ hNB hB
  .mp (.mp (.ofDeriv (.axContra (.imp A A) A)) h1.deduct) (.ofDeriv (dImpRefl A))

/-- Negation introduction: if `A` entails `B` and `¬B`, then `¬A`. -/
public def DerivCtx.negIntro {Γ : List Formula} {A B : Formula}
    (hB : DerivCtx (A :: Γ) B) (hNB : DerivCtx (A :: Γ) (.neg B)) : DerivCtx Γ (.neg A) :=
  DerivCtx.byContra
    (DerivCtx.mp hB.deduct.shift (DerivCtx.notNotElim .hyp0))
    (DerivCtx.mp hNB.deduct.shift (DerivCtx.notNotElim .hyp0))

/-- Double negation introduction `A ⊢ ¬¬A`. -/
public def DerivCtx.notNotIntro {Γ : List Formula} {A : Formula} (h : DerivCtx Γ A) :
    DerivCtx Γ (.neg (.neg A)) :=
  DerivCtx.negIntro h.shift .hyp0

/-- Classical case split on `P`: if `P ⊢ Q` and `¬P ⊢ Q`, then `⊢ Q`. -/
public def DerivCtx.byCases {Γ : List Formula} {P Q : Formula}
    (hPos : DerivCtx (P :: Γ) Q) (hNeg : DerivCtx (.neg P :: Γ) Q) : DerivCtx Γ Q :=
  DerivCtx.byContra
    (B := P)
    (DerivCtx.byContra
      (B := Q)
      (hNeg.weaken (fun _ hm ↦ by
        cases hm with
        | head => exact List.mem_cons_self ..
        | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      .hyp1)
    (DerivCtx.negIntro
      (B := Q)
      (hPos.weaken (fun _ hm ↦ by
        cases hm with
        | head => exact List.mem_cons_self ..
        | tail _ h => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      .hyp1)

/-- Contraposition: from `A ⊃ B`, derive `¬B ⊃ ¬A`. -/
public def DerivCtx.contrapose {Γ : List Formula} {A B : Formula}
    (h : DerivCtx Γ (.imp A B)) : DerivCtx Γ (.imp (.neg B) (.neg A)) :=
  (DerivCtx.negIntro (.mp h.shift.shift .hyp0) .hyp1).deduct

/-- Conjunction introduction in context. -/
public def DerivCtx.conjIntro {Γ : List Formula} {A B : Formula}
    (hA : DerivCtx Γ A) (hB : DerivCtx Γ B) : DerivCtx Γ (A.conj B) :=
  DerivCtx.negIntro hB.shift (.mp .hyp0 hA.shift)

/-- Left conjunction elimination in context. -/
public def DerivCtx.conjLeft {Γ : List Formula} {A B : Formula}
    (h : DerivCtx Γ (A.conj B)) : DerivCtx Γ A :=
  DerivCtx.byContra
    ((DerivCtx.exFalso (.neg B) .hyp1 .hyp0).deduct)
    h.shift

/-- Right conjunction elimination in context. -/
public def DerivCtx.conjRight {Γ : List Formula} {A B : Formula}
    (h : DerivCtx Γ (A.conj B)) : DerivCtx Γ B :=
  DerivCtx.byContra
    (.mp (.ofDeriv (.axK (.neg B) A)) .hyp0)
    h.shift

/-- Implication transitivity in context. -/
public def DerivCtx.impTrans {Γ : List Formula} {A B C : Formula}
    (h1 : DerivCtx Γ (.imp A B)) (h2 : DerivCtx Γ (.imp B C)) : DerivCtx Γ (.imp A C) :=
  (DerivCtx.mp h2.shift (DerivCtx.mp h1.shift .hyp0)).deduct

/-- Equality reflexivity in context. -/
public def DerivCtx.eqRefl {Γ : List Formula} (t : Term) : DerivCtx Γ (.eq t t) :=
  .ofDeriv (.axRefl t)

/-- Equality symmetry in context. -/
public def DerivCtx.eqSymm {Γ : List Formula} {t u : Term} (h : DerivCtx Γ (.eq t u)) :
    DerivCtx Γ (.eq u t) :=
  .mp (.ofDeriv (.axSymm t u)) h

/-- Equality transitivity in context. -/
public def DerivCtx.eqTrans {Γ : List Formula} {t u w : Term}
    (h1 : DerivCtx Γ (.eq t u)) (h2 : DerivCtx Γ (.eq u w)) : DerivCtx Γ (.eq t w) :=
  .mp (.mp (.ofDeriv (.axTrans t u w)) h1) h2

/-- Three-step equality chain in context. -/
public def DerivCtx.eqTrans3 {Γ : List Formula} {t₁ t₂ t₃ t₄ : Term}
    (h1 : DerivCtx Γ (.eq t₁ t₂)) (h2 : DerivCtx Γ (.eq t₂ t₃))
    (h3 : DerivCtx Γ (.eq t₃ t₄)) : DerivCtx Γ (.eq t₁ t₄) :=
  (h1.eqTrans h2).eqTrans h3

/-- Four-step equality chain in context. -/
public def DerivCtx.eqTrans4 {Γ : List Formula} {t₁ t₂ t₃ t₄ t₅ : Term}
    (h1 : DerivCtx Γ (.eq t₁ t₂)) (h2 : DerivCtx Γ (.eq t₂ t₃))
    (h3 : DerivCtx Γ (.eq t₃ t₄)) (h4 : DerivCtx Γ (.eq t₄ t₅)) : DerivCtx Γ (.eq t₁ t₅) :=
  (h1.eqTrans3 h2 h3).eqTrans h4

/-- Congruence for `Term.succ` in context. -/
public def DerivCtx.congSucc {Γ : List Formula} {t u : Term} (h : DerivCtx Γ (.eq t u)) :
    DerivCtx Γ (.eq (.succ t) (.succ u)) :=
  .mp (.ofDeriv (.axCongSucc t u)) h

/-- Congruence for `Term.pair` in context. -/
public def DerivCtx.congPair {Γ : List Formula} {t₁ u₁ t₂ u₂ : Term}
    (h1 : DerivCtx Γ (.eq t₁ u₁)) (h2 : DerivCtx Γ (.eq t₂ u₂)) :
    DerivCtx Γ (.eq (.pair t₁ t₂) (.pair u₁ u₂)) :=
  .mp (.mp (.ofDeriv (.axCongPair t₁ u₁ t₂ u₂)) h1) h2

/-- Congruence for `Term.app` in context. -/
public def DerivCtx.congApp {Γ : List Formula} (f : Fun) {t u : Term}
    (h : DerivCtx Γ (.eq t u)) : DerivCtx Γ (.eq (.app f t) (.app f u)) :=
  .mp (.ofDeriv (.axCongApp f t u)) h

/-- Successor injectivity in context. -/
public def DerivCtx.succInj {Γ : List Formula} {t u : Term}
    (h : DerivCtx Γ (.eq (.succ t) (.succ u))) : DerivCtx Γ (.eq t u) :=
  .mp (.ofDeriv (.axSuccInj t u)) h

/-- `s(t) ≠ O` in context. -/
public def DerivCtx.succNeZero {Γ : List Formula} (t : Term) :
    DerivCtx Γ (.neg (.eq (.succ t) .zero)) :=
  .ofDeriv (.axSuccNeZero t)

/-- `O ≠ s(t)` in context. -/
public def DerivCtx.zeroNeSucc {Γ : List Formula} (t : Term) :
    DerivCtx Γ (.neg (.eq .zero (.succ t))) :=
  DerivCtx.negIntro (.eqSymm .hyp0) (DerivCtx.succNeZero t)

/-- Closed `T`-derivation equality symmetry. -/
public def dEqSymm {t u : Term} (h : Deriv (.eq t u)) : Deriv (.eq u t) :=
  .mp (.axSymm t u) h

/-- Closed `T`-derivation equality transitivity. -/
public def dEqTrans {t u w : Term} (h1 : Deriv (.eq t u)) (h2 : Deriv (.eq u w)) :
    Deriv (.eq t w) :=
  .mp (.mp (.axTrans t u w) h1) h2

/-- Closed `T`-derivation three-step equality transitivity. -/
public def dEqTrans3 {t₁ t₂ t₃ t₄ : Term} (h1 : Deriv (.eq t₁ t₂))
    (h2 : Deriv (.eq t₂ t₃)) (h3 : Deriv (.eq t₃ t₄)) : Deriv (.eq t₁ t₄) :=
  dEqTrans (dEqTrans h1 h2) h3

/-- Closed `T`-derivation four-step equality transitivity. -/
public def dEqTrans4 {t₁ t₂ t₃ t₄ t₅ : Term} (h1 : Deriv (.eq t₁ t₂))
    (h2 : Deriv (.eq t₂ t₃)) (h3 : Deriv (.eq t₃ t₄)) (h4 : Deriv (.eq t₄ t₅)) :
    Deriv (.eq t₁ t₅) :=
  dEqTrans (dEqTrans3 h1 h2 h3) h4

/-- Closed `T`-derivation congruence for `Term.succ`. -/
public def dCongSucc {t u : Term} (h : Deriv (.eq t u)) : Deriv (.eq (.succ t) (.succ u)) :=
  .mp (.axCongSucc t u) h

/-- Closed `T`-derivation congruence for `Term.pair`. -/
public def dCongPair {t₁ u₁ t₂ u₂ : Term} (h1 : Deriv (.eq t₁ u₁)) (h2 : Deriv (.eq t₂ u₂)) :
    Deriv (.eq (.pair t₁ t₂) (.pair u₁ u₂)) :=
  .mp (.mp (.axCongPair t₁ u₁ t₂ u₂) h1) h2

/-- Closed `T`-derivation congruence for `Term.app`. -/
public def dCongApp (f : Fun) {t u : Term} (h : Deriv (.eq t u)) :
    Deriv (.eq (.app f t) (.app f u)) :=
  .mp (.axCongApp f t u) h

/-- Substitution with an explicit target-formula equality witness. -/
public def Deriv.substEq {A B : Formula} (v : Nat) (t : Term) (d : Deriv A)
    (h : A.subst v t = B) : Deriv B :=
  h ▸ .subst v t d

/-- Simultaneous substitution of two variables in a closed `Deriv`, using a fresh scratch variable
`999` to avoid variable capture between `u₀` and `u₁`. -/
private theorem term_subst_fresh_aux (t : Term) :
    ∀ k : Nat, (∀ i, i ≠ k → t.subst k (.var i) = t) → True := fun _ _ ↦ trivial

/-- Maximum variable index occurring in a term (plus one). -/
public def Term.maxVar : Term → Nat
  | .var i => i + 1
  | .zero => 0
  | .succ t => t.maxVar
  | .pair t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .app _ t => t.maxVar

/-- Maximum variable index occurring in a formula (plus one). -/
public def Formula.maxVar : Formula → Nat
  | .eq t₁ t₂ => max t₁.maxVar t₂.maxVar
  | .neg A => A.maxVar
  | .imp A B => max A.maxVar B.maxVar

/-- Substituting for a variable at or above `t.maxVar` leaves `t` unchanged. -/
public theorem Term.subst_of_maxVar_le {t s : Term} {v : Nat} (h : t.maxVar ≤ v) :
    t.subst v s = t := by
  induction t with
  | var i =>
    simp only [Term.maxVar] at h
    have hne : i ≠ v := by omega
    simp only [Term.subst_var, hne, ↓reduceIte]
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, ih h]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.maxVar] at h
    simp only [Term.subst_pair, ih₁ (Nat.le_trans (Nat.le_max_left ..) h),
      ih₂ (Nat.le_trans (Nat.le_max_right ..) h)]
  | app f t ih => simp only [Term.subst_app, ih h]

/-- Substituting for a variable at or above `A.maxVar` leaves `A` unchanged. -/
public theorem Formula.subst_of_maxVar_le {A : Formula} {s : Term} {v : Nat} (h : A.maxVar ≤ v) :
    A.subst v s = A := by
  induction A with
  | eq t₁ t₂ =>
    simp only [Formula.maxVar] at h
    simp only [Formula.subst_eq, Term.subst_of_maxVar_le (Nat.le_trans (Nat.le_max_left ..) h),
      Term.subst_of_maxVar_le (Nat.le_trans (Nat.le_max_right ..) h)]
  | neg A ih => simp only [Formula.subst_neg, ih h]
  | imp A B ihA ihB =>
    simp only [Formula.maxVar] at h
    simp only [Formula.subst_imp, ihA (Nat.le_trans (Nat.le_max_left ..) h),
      ihB (Nat.le_trans (Nat.le_max_right ..) h)]

private theorem term_subst_comm_fresh (t u₀ u₁ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hwt : t.maxVar ≤ w) (hw : 2 ≤ w) :
    (((t.subst 0 (.var w)).subst 1 u₁).subst w u₀) = t.subst2 u₀ u₁ := by
  induction t with
  | var i =>
    simp only [Term.maxVar] at hwt
    match i with
    | 0 =>
      have hw1' : w ≠ 1 := by omega
      simp only [Term.subst_var, ↓reduceIte, hw1', Term.subst2_var0]
    | 1 =>
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [Term.subst_var, h10, ↓reduceIte, Term.subst_of_maxVar_le hw1, Term.subst2_var1]
    | i + 2 =>
      have hne0 : i + 2 ≠ 0 := by omega
      have hne1 : i + 2 ≠ 1 := by omega
      have hnew : i + 2 ≠ w := by omega
      simp only [Term.subst_var, hne0, hne1, hnew, ↓reduceIte, Term.subst2_var_ge2]
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, Term.subst2_succ, ih hwt]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.maxVar] at hwt
    simp only [Term.subst_pair, Term.subst2_pair,
      ih₁ (Nat.le_trans (Nat.le_max_left ..) hwt),
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hwt)]
  | app f t ih => simp only [Term.subst_app, Term.subst2_app, ih hwt]

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁` in a formula. -/
@[expose]
public def Formula.subst2 : Formula → Term → Term → Formula
  | .eq t₁ t₂, u₀, u₁ => .eq (t₁.subst2 u₀ u₁) (t₂.subst2 u₀ u₁)
  | .neg A, u₀, u₁ => .neg (A.subst2 u₀ u₁)
  | .imp A B, u₀, u₁ => .imp (A.subst2 u₀ u₁) (B.subst2 u₀ u₁)

@[simp] public theorem Formula.subst2_eq (t₁ t₂ u₀ u₁ : Term) :
    (Formula.eq t₁ t₂).subst2 u₀ u₁ = .eq (t₁.subst2 u₀ u₁) (t₂.subst2 u₀ u₁) := rfl
@[simp] public theorem Formula.subst2_neg (A : Formula) (u₀ u₁ : Term) :
    (Formula.neg A).subst2 u₀ u₁ = .neg (A.subst2 u₀ u₁) := rfl
@[simp] public theorem Formula.subst2_imp (A B : Formula) (u₀ u₁ : Term) :
    (Formula.imp A B).subst2 u₀ u₁ = .imp (A.subst2 u₀ u₁) (B.subst2 u₀ u₁) := rfl

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁, x₂ ↦ u₂` in a formula. -/
@[expose]
public def Formula.subst3 : Formula → Term → Term → Term → Formula
  | .eq t₁ t₂, u₀, u₁, u₂ => .eq (t₁.subst3 u₀ u₁ u₂) (t₂.subst3 u₀ u₁ u₂)
  | .neg A, u₀, u₁, u₂ => .neg (A.subst3 u₀ u₁ u₂)
  | .imp A B, u₀, u₁, u₂ => .imp (A.subst3 u₀ u₁ u₂) (B.subst3 u₀ u₁ u₂)

private theorem form_subst_comm_fresh (A : Formula) (u₀ u₁ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hwA : A.maxVar ≤ w) (hw : 2 ≤ w) :
    (((A.subst 0 (.var w)).subst 1 u₁).subst w u₀) = A.subst2 u₀ u₁ := by
  induction A with
  | eq t₁ t₂ =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_eq, Formula.subst2,
      term_subst_comm_fresh t₁ u₀ u₁ w hw1 (Nat.le_trans (Nat.le_max_left ..) hwA) hw,
      term_subst_comm_fresh t₂ u₀ u₁ w hw1 (Nat.le_trans (Nat.le_max_right ..) hwA) hw]
  | neg A ih => simp only [Formula.subst_neg, Formula.subst2, ih hwA]
  | imp A B ihA ihB =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_imp, Formula.subst2,
      ihA (Nat.le_trans (Nat.le_max_left ..) hwA),
      ihB (Nat.le_trans (Nat.le_max_right ..) hwA)]

/-- Capture-avoiding simultaneous 2-variable substitution rule for `Deriv`. -/
public def Deriv.subst2 {A : Formula} (u₀ u₁ : Term) (d : Deriv A) :
    Deriv (A.subst2 u₀ u₁) := by
  let w := max 2 (max A.maxVar u₁.maxVar)
  have hw : 2 ≤ w := Nat.le_max_left ..
  have hwA : A.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have hw1 : u₁.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  exact ((d.subst 0 (.var w)).subst 1 u₁).substEq w u₀
    (form_subst_comm_fresh A u₀ u₁ w hw1 hwA hw)

private theorem term_subst3_comm_fresh (t u₀ u₁ u₂ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hw2 : u₂.maxVar ≤ w)
    (hwt : t.maxVar ≤ w) (hw : 3 ≤ w) :
    ((((((t.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 u₂).subst (w + 1) u₁).subst w u₀)) =
      t.subst3 u₀ u₁ u₂ := by
  induction t with
  | var i =>
    simp only [Term.maxVar] at hwt
    match i with
    | 0 =>
      have h1 : w ≠ 1 := by omega
      have h2 : w ≠ 2 := by omega
      have h3 : w ≠ w + 1 := by omega
      simp only [Term.subst_var, ↓reduceIte, h1, h2, h3, Term.subst3_var0]
    | 1 =>
      have h0 : (1 : Nat) ≠ 0 := by omega
      have h2 : w + 1 ≠ 2 := by omega
      simp only [Term.subst_var, h0, ↓reduceIte, h2, Term.subst_of_maxVar_le hw1, Term.subst3_var1]
    | 2 =>
      have h0 : (2 : Nat) ≠ 0 := by omega
      have h1 : (2 : Nat) ≠ 1 := by omega
      have hw2' : u₂.maxVar ≤ w + 1 := Nat.le_succ_of_le hw2
      simp only [Term.subst_var, h0, h1, ↓reduceIte, Term.subst_of_maxVar_le hw2',
        Term.subst_of_maxVar_le hw2, Term.subst3_var2]
    | i + 3 =>
      have h0 : i + 3 ≠ 0 := by omega
      have h1 : i + 3 ≠ 1 := by omega
      have h2 : i + 3 ≠ 2 := by omega
      have h3 : i + 3 ≠ w + 1 := by omega
      have h4 : i + 3 ≠ w := by omega
      simp only [Term.subst_var, h0, h1, h2, h3, h4, ↓reduceIte, Term.subst3_var_ge3]
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, Term.subst3_succ, ih hwt]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.maxVar] at hwt
    simp only [Term.subst_pair, Term.subst3_pair,
      ih₁ (Nat.le_trans (Nat.le_max_left ..) hwt),
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hwt)]
  | app f t ih => simp only [Term.subst_app, Term.subst3_app, ih hwt]

private theorem form_subst3_comm_fresh (A : Formula) (u₀ u₁ u₂ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hw2 : u₂.maxVar ≤ w)
    (hwA : A.maxVar ≤ w) (hw : 3 ≤ w) :
    ((((((A.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 u₂).subst (w + 1) u₁).subst w u₀)) =
      A.subst3 u₀ u₁ u₂ := by
  induction A with
  | eq t₁ t₂ =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_eq, Formula.subst3,
      term_subst3_comm_fresh t₁ u₀ u₁ u₂ w hw1 hw2 (Nat.le_trans (Nat.le_max_left ..) hwA) hw,
      term_subst3_comm_fresh t₂ u₀ u₁ u₂ w hw1 hw2 (Nat.le_trans (Nat.le_max_right ..) hwA) hw]
  | neg A ih => simp only [Formula.subst_neg, Formula.subst3, ih hwA]
  | imp A B ihA ihB =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_imp, Formula.subst3,
      ihA (Nat.le_trans (Nat.le_max_left ..) hwA),
      ihB (Nat.le_trans (Nat.le_max_right ..) hwA)]

/-- Capture-avoiding simultaneous 3-variable substitution rule for `Deriv`. -/
public def Deriv.subst3 {A : Formula} (u₀ u₁ u₂ : Term) (d : Deriv A) :
    Deriv (A.subst3 u₀ u₁ u₂) := by
  let w := max 3 (max A.maxVar (max u₁.maxVar u₂.maxVar))
  have hw : 3 ≤ w := Nat.le_max_left ..
  have hR1 : max A.maxVar (max u₁.maxVar u₂.maxVar) ≤ w := Nat.le_max_right ..
  have hwA : A.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR1
  have hR2 : max u₁.maxVar u₂.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR1
  have hw1 : u₁.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR2
  have hw2 : u₂.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR2
  exact ((((d.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 u₂).subst (w + 1) u₁).substEq w u₀
    (form_subst3_comm_fresh A u₀ u₁ u₂ w hw1 hw2 hwA hw)

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁, x₂ ↦ u₂, x₃ ↦ u₃` in a term. -/
@[expose]
public def Term.subst4 : Term → Term → Term → Term → Term → Term
  | .var 0, u₀, _, _, _ => u₀
  | .var 1, _, u₁, _, _ => u₁
  | .var 2, _, _, u₂, _ => u₂
  | .var 3, _, _, _, u₃ => u₃
  | .var i, _, _, _, _ => .var i
  | .zero, _, _, _, _ => .zero
  | .succ t, u₀, u₁, u₂, u₃ => .succ (t.subst4 u₀ u₁ u₂ u₃)
  | .pair t₁ t₂, u₀, u₁, u₂, u₃ => .pair (t₁.subst4 u₀ u₁ u₂ u₃) (t₂.subst4 u₀ u₁ u₂ u₃)
  | .app f t, u₀, u₁, u₂, u₃ => .app f (t.subst4 u₀ u₁ u₂ u₃)

/-- Simultaneous substitution of `x₀ ↦ u₀, x₁ ↦ u₁, x₂ ↦ u₂, x₃ ↦ u₃` in a formula. -/
@[expose]
public def Formula.subst4 : Formula → Term → Term → Term → Term → Formula
  | .eq t₁ t₂, u₀, u₁, u₂, u₃ => .eq (t₁.subst4 u₀ u₁ u₂ u₃) (t₂.subst4 u₀ u₁ u₂ u₃)
  | .neg A, u₀, u₁, u₂, u₃ => .neg (A.subst4 u₀ u₁ u₂ u₃)
  | .imp A B, u₀, u₁, u₂, u₃ => .imp (A.subst4 u₀ u₁ u₂ u₃) (B.subst4 u₀ u₁ u₂ u₃)

private theorem term_subst4_comm_fresh (t u₀ u₁ u₂ u₃ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hw2 : u₂.maxVar ≤ w) (hw3 : u₃.maxVar ≤ w)
    (hwt : t.maxVar ≤ w) (hw : 4 ≤ w) :
    (((((((t.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 (.var (w + 2))).subst 3 u₃).subst
      (w + 2) u₂).subst (w + 1) u₁).subst w u₀) = t.subst4 u₀ u₁ u₂ u₃ := by
  induction t with
  | var i =>
    simp only [Term.maxVar] at hwt
    match i with
    | 0 =>
      have h1 : w ≠ 1 := by omega
      have h2 : w ≠ 2 := by omega
      have h3 : w ≠ 3 := by omega
      have h4 : w ≠ w + 2 := by omega
      have h5 : w ≠ w + 1 := by omega
      simp only [Term.subst_var, ↓reduceIte, h1, h2, h3, h4, h5, Term.subst4]
    | 1 =>
      have h0 : (1 : Nat) ≠ 0 := by omega
      have h2 : w + 1 ≠ 2 := by omega
      have h3 : w + 1 ≠ 3 := by omega
      have h4 : w + 1 ≠ w + 2 := by omega
      simp only [Term.subst_var, h0, ↓reduceIte, h2, h3, h4, Term.subst_of_maxVar_le hw1,
        Term.subst4]
    | 2 =>
      have h0 : (2 : Nat) ≠ 0 := by omega
      have h1 : (2 : Nat) ≠ 1 := by omega
      have h3 : w + 2 ≠ 3 := by omega
      have hw2' : u₂.maxVar ≤ w + 1 := Nat.le_succ_of_le hw2
      simp only [Term.subst_var, h0, h1, ↓reduceIte, h3, Term.subst_of_maxVar_le hw2',
        Term.subst_of_maxVar_le hw2, Term.subst4]
    | 3 =>
      have h0 : (3 : Nat) ≠ 0 := by omega
      have h1 : (3 : Nat) ≠ 1 := by omega
      have h2 : (3 : Nat) ≠ 2 := by omega
      have hw3' : u₃.maxVar ≤ w + 1 := Nat.le_succ_of_le hw3
      have hw3'' : u₃.maxVar ≤ w + 2 := Nat.le_succ_of_le hw3'
      simp only [Term.subst_var, h0, h1, h2, ↓reduceIte, Term.subst_of_maxVar_le hw3'',
        Term.subst_of_maxVar_le hw3', Term.subst_of_maxVar_le hw3, Term.subst4]
    | i + 4 =>
      have h0 : i + 4 ≠ 0 := by omega
      have h1 : i + 4 ≠ 1 := by omega
      have h2 : i + 4 ≠ 2 := by omega
      have h3 : i + 4 ≠ 3 := by omega
      have h4 : i + 4 ≠ w + 2 := by omega
      have h5 : i + 4 ≠ w + 1 := by omega
      have h6 : i + 4 ≠ w := by omega
      simp only [Term.subst_var, h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, Term.subst4]
  | zero => rfl
  | succ t ih => simp only [Term.subst_succ, Term.subst4, ih hwt]
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.maxVar] at hwt
    simp only [Term.subst_pair, Term.subst4,
      ih₁ (Nat.le_trans (Nat.le_max_left ..) hwt),
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hwt)]
  | app f t ih => simp only [Term.subst_app, Term.subst4, ih hwt]

private theorem form_subst4_comm_fresh (A : Formula) (u₀ u₁ u₂ u₃ : Term) (w : Nat)
    (hw1 : u₁.maxVar ≤ w) (hw2 : u₂.maxVar ≤ w) (hw3 : u₃.maxVar ≤ w)
    (hwA : A.maxVar ≤ w) (hw : 4 ≤ w) :
    (((((((A.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 (.var (w + 2))).subst 3 u₃).subst
      (w + 2) u₂).subst (w + 1) u₁).subst w u₀) = A.subst4 u₀ u₁ u₂ u₃ := by
  induction A with
  | eq t₁ t₂ =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_eq, Formula.subst4,
      term_subst4_comm_fresh t₁ u₀ u₁ u₂ u₃ w hw1 hw2 hw3
        (Nat.le_trans (Nat.le_max_left ..) hwA) hw,
      term_subst4_comm_fresh t₂ u₀ u₁ u₂ u₃ w hw1 hw2 hw3
        (Nat.le_trans (Nat.le_max_right ..) hwA) hw]
  | neg A ih => simp only [Formula.subst_neg, Formula.subst4, ih hwA]
  | imp A B ihA ihB =>
    simp only [Formula.maxVar] at hwA
    simp only [Formula.subst_imp, Formula.subst4,
      ihA (Nat.le_trans (Nat.le_max_left ..) hwA),
      ihB (Nat.le_trans (Nat.le_max_right ..) hwA)]

/-- Capture-avoiding simultaneous 4-variable substitution rule for `Deriv`. -/
public def Deriv.subst4 {A : Formula} (u₀ u₁ u₂ u₃ : Term) (d : Deriv A) :
    Deriv (A.subst4 u₀ u₁ u₂ u₃) := by
  let w := max 4 (max A.maxVar (max u₁.maxVar (max u₂.maxVar u₃.maxVar)))
  have hw : 4 ≤ w := Nat.le_max_left ..
  have hR1 : max A.maxVar (max u₁.maxVar (max u₂.maxVar u₃.maxVar)) ≤ w := Nat.le_max_right ..
  have hwA : A.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR1
  have hR2 : max u₁.maxVar (max u₂.maxVar u₃.maxVar) ≤ w :=
    Nat.le_trans (Nat.le_max_right ..) hR1
  have hw1 : u₁.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR2
  have hR3 : max u₂.maxVar u₃.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR2
  have hw2 : u₂.maxVar ≤ w := Nat.le_trans (Nat.le_max_left ..) hR3
  have hw3 : u₃.maxVar ≤ w := Nat.le_trans (Nat.le_max_right ..) hR3
  exact ((((((d.subst 0 (.var w)).subst 1 (.var (w + 1))).subst 2 (.var (w + 2))).subst 3 u₃).subst
    (w + 2) u₂).subst (w + 1) u₁).substEq w u₀
      (form_subst4_comm_fresh A u₀ u₁ u₂ u₃ w hw1 hw2 hw3 hwA hw)

/-- Leibniz congruence for arbitrary terms: `a = b ⊃ t[v := a] = t[v := b]`. -/
public def dCongTerm : (t : Term) → (v : Nat) → (a b : Term) →
    Deriv (.imp (.eq a b) (.eq (t.subst v a) (t.subst v b)))
  | .var i, v, a, b =>
    if h : i = v then by
      simp only [Term.subst_var, h, ↓reduceIte]
      exact dImpRefl (.eq a b)
    else by
      simp only [Term.subst_var, h, ↓reduceIte]
      exact .mp (.axK (.eq (.var i) (.var i)) (.eq a b)) (.axRefl (.var i))
  | .zero, _, a, b =>
    .mp (.axK (.eq .zero .zero) (.eq a b)) (.axRefl .zero)
  | .succ t, v, a, b =>
    (DerivCtx.congSucc (.mp (.ofDeriv (dCongTerm t v a b)) .hyp0)).deduct.toDeriv
  | .pair t₁ t₂, v, a, b =>
    (DerivCtx.congPair (.mp (.ofDeriv (dCongTerm t₁ v a b)) .hyp0)
      (.mp (.ofDeriv (dCongTerm t₂ v a b)) .hyp0)).deduct.toDeriv
  | .app f t, v, a, b =>
    (DerivCtx.congApp f (.mp (.ofDeriv (dCongTerm t v a b)) .hyp0)).deduct.toDeriv

/-- Leibniz congruence for arbitrary formulas: `a = b ⊃ (F[v := a] ⊃ F[v := b])`. -/
public def dCongFormula : (F : Formula) → (v : Nat) → (a b : Term) →
    Deriv (.imp (.eq a b) (.imp (F.subst v a) (F.subst v b)))
  | .eq t₁ t₂, v, a, b =>
    ((DerivCtx.eqTrans3
      (DerivCtx.eqSymm (.mp (.ofDeriv (dCongTerm t₁ v a b)) .hyp1))
      .hyp0
      (.mp (.ofDeriv (dCongTerm t₂ v a b)) .hyp1)).deduct).deduct.toDeriv
  | .neg A, v, a, b =>
    let hBA := dCongFormula A v b a
    (DerivCtx.negIntro (B := A.subst v a)
      (.mp (.mp (.ofDeriv hBA) (DerivCtx.eqSymm .hyp2)) .hyp0)
      .hyp1).deduct.deduct.toDeriv
  | .imp A B, v, a, b =>
    let hBA := dCongFormula A v b a
    let ihB := dCongFormula B v a b
    (((DerivCtx.mp (DerivCtx.mp (.ofDeriv ihB) .hyp2)
      (DerivCtx.mp .hyp1 (DerivCtx.mp (DerivCtx.mp (.ofDeriv hBA) (DerivCtx.eqSymm .hyp2))
        .hyp0))).deduct).deduct).deduct.toDeriv

/-- Rewrite `a` to `b` at variable `v` inside a context formula `F`. -/
public def DerivCtx.rwForm {Γ : List Formula} (F : Formula) (v : Nat) {a b : Term}
    (heq : DerivCtx Γ (.eq a b)) (hF : DerivCtx Γ (F.subst v a)) :
    DerivCtx Γ (F.subst v b) :=
  .mp (.mp (.ofDeriv (dCongFormula F v a b)) heq) hF

/-- Induction in `T` using a context-style step proof `A ⊢ A[v := s v]`. -/
public def dInd {A : Formula} (v : Nat)
    (h0 : Deriv (A.subst v .zero))
    (hs : DerivCtx [A] (A.subst v (.succ (.var v)))) : Deriv A :=
  .ind v h0 hs.deduct.toDeriv

/-! ### Section 2: Predecessor, Pairing Round-Trip, and Bracket Abstraction -/

/-- Auxiliary binary predecessor combinator `⟨_, 0⟩ ↦ 0`, `⟨_, n + 1⟩ ↦ n`. -/
@[expose]
public def pred2Comb : Fun := .prec .zero (.comp .left .right)

/-- `pred2Comb ⟨a, O⟩ = O` in `T`. -/
public def dPred2Zero (a : Term) : Deriv (.eq (.app pred2Comb (.pair a .zero)) .zero) :=
  dEqTrans (.axPrecZero .zero (.comp .left .right) a) (.axZero a)

/-- `pred2Comb ⟨a, s(n)⟩ = n` in `T`. -/
public def dPred2Succ (a n : Term) : Deriv (.eq (.app pred2Comb (.pair a (.succ n))) n) :=
  dEqTrans3 (.axPrecSucc .zero (.comp .left .right) a n)
    (.axComp .left .right _)
    (dEqTrans (dCongApp .left (.axRightPair a _)) (.axLeftPair n _))

/-- Zero-or-successor lemma inside `T`: `t ≠ O ⊃ t = s(pred2 ⟨O, t⟩)`. -/
public def dZeroOrSucc (t : Term) :
    Deriv (.imp (.neg (.eq t .zero)) (.eq t (.succ (.app pred2Comb (.pair .zero t))))) := by
  let A : Formula :=
    .imp (.neg (.eq (.var 0) .zero)) (.eq (.var 0) (.succ (.app pred2Comb (.pair .zero (.var 0)))))
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact (DerivCtx.exFalso _ .hyp0 (.eqRefl .zero)).deduct.toDeriv
    · refine (DerivCtx.congSucc (DerivCtx.eqSymm (.ofDeriv (dPred2Succ .zero (.var 0))))).deduct
        |>.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  exact hInd.substEq 0 t (by rfl)

/-- Case split in context on `t = O` vs `t = s(pred2 ⟨O, t⟩)`. -/
public def DerivCtx.casesZeroSucc {Γ : List Formula} (t : Term) {Q : Formula}
    (hZero : DerivCtx (.eq t .zero :: Γ) Q)
    (hSucc : DerivCtx (.eq t (.succ (.app pred2Comb (.pair .zero t))) :: Γ) Q) :
    DerivCtx Γ Q :=
  DerivCtx.byCases hZero (.mp hSucc.deduct.shift (.mp (.ofDeriv (dZeroOrSucc t)) .hyp0))

/-- Cantor pairing round-trip `⟨left t, right t⟩ = t` proved inside `T` by induction. -/
public def dPairLeftRight (t : Term) :
    Deriv (.eq (.pair (.app .left t) (.app .right t)) t) := by
  let A : Formula := .eq (.pair (.app .left (.var 0)) (.app .right (.var 0))) (.var 0)
  have hInd : Deriv A := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongPair .axLeftZero .axRightZero) .axPairZeroZero
    · refine DerivCtx.casesZeroSucc (.app .left (.var 0)) ?_ ?_
      · exact DerivCtx.eqTrans3
          (DerivCtx.congPair (.mp (.ofDeriv (.axLeftSuccZero (.var 0))) .hyp0)
            (.mp (.ofDeriv (.axRightSuccZero (.var 0))) .hyp0))
          (.ofDeriv (.axPairSuccZero (.app .right (.var 0))))
          (DerivCtx.congSucc
            (DerivCtx.eqTrans (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _)) .hyp1))
      · let a : Term := .app pred2Comb (.pair .zero (.app .left (.var 0)))
        exact DerivCtx.eqTrans3
          (DerivCtx.congPair (.mp (.ofDeriv (.axLeftSuccSucc (.var 0) a)) .hyp0)
            (.mp (.ofDeriv (.axRightSuccSucc (.var 0) a)) .hyp0))
          (.ofDeriv (.axPairSucc a (.app .right (.var 0))))
          (DerivCtx.congSucc
            (DerivCtx.eqTrans (DerivCtx.congPair (DerivCtx.eqSymm .hyp0) (.eqRefl _)) .hyp1))
  exact hInd.substEq 0 t (by rfl)

/-- Identity combinator law `idComb · t = t` inside `T`. -/
public def dIdComb (t : Term) : Deriv (.eq (.app idComb t) t) :=
  dEqTrans (.axPair .left .right t) (dPairLeftRight t)

/-- Soundness of one-variable bracket abstraction inside `T`: `abstract t · u = t[x₀ := u]`. -/
public def dAbstract : (t : Term) → (ht : t.onlyVar0 = true) → (u : Term) →
    Deriv (.eq (.app (abstract t) u) (t.subst 0 u))
  | .var i, ht, u => by
    have hi : i = 0 := by
      simp only [Term.onlyVar0_var, beq_iff_eq] at ht
      exact ht
    subst hi
    simpa only [abstract_var, Term.subst_var, ↓reduceIte] using dIdComb u
  | .zero, _, u => Deriv.axZero u
  | .succ t, ht, u =>
    dEqTrans3 (.axComp .succ (abstract t) u) (.axSucc _) (dCongSucc (dAbstract t ht u))
  | .pair t₁ t₂, ht, u =>
    have h : t₁.onlyVar0 = true ∧ t₂.onlyVar0 = true := by
      simp only [Term.onlyVar0_pair, Bool.and_eq_true] at ht
      exact ht
    dEqTrans (.axPair (abstract t₁) (abstract t₂) u)
      (dCongPair (dAbstract t₁ h.1 u) (dAbstract t₂ h.2 u))
  | .app f t, ht, u =>
    dEqTrans (.axComp f (abstract t) u) (dCongApp f (dAbstract t ht u))

/-- Predicate checking that all variables occurring in a term are `< k`. -/
@[expose]
public def Term.varsLt (k : Nat) : Term → Bool
  | .var i => decide (i < k)
  | .zero => true
  | .succ t => t.varsLt k
  | .pair t₁ t₂ => t₁.varsLt k && t₂.varsLt k
  | .app _ t => t.varsLt k

@[simp] public theorem Term.varsLt_var (k i : Nat) : (Term.var i).varsLt k = decide (i < k) := rfl
@[simp] public theorem Term.varsLt_zero (k : Nat) : Term.zero.varsLt k = true := rfl
@[simp] public theorem Term.varsLt_succ (k : Nat) (t : Term) :
    (Term.succ t).varsLt k = t.varsLt k := rfl
@[simp] public theorem Term.varsLt_pair (k : Nat) (t₁ t₂ : Term) :
    (Term.pair t₁ t₂).varsLt k = (t₁.varsLt k && t₂.varsLt k) := rfl
@[simp] public theorem Term.varsLt_app (k : Nat) (f : Fun) (t : Term) :
    (Term.app f t).varsLt k = t.varsLt k := rfl
@[simp] public theorem numeral_varsLt_eq (k n : Nat) : (numeral n).varsLt k = true := by
  induction n with | zero => rfl | succ n ih => exact ih

/-- Substituting `onlyVar0` terms into a 2-variable term yields an `onlyVar0` term. -/
public theorem onlyVar0_of_varsLt2 {t u₀ u₁ : Term} (ht : t.varsLt 2 = true)
    (hu₀ : u₀.onlyVar0 = true) (hu₁ : u₁.onlyVar0 = true) :
    (t.subst2 u₀ u₁).onlyVar0 = true := by
  induction t with
  | var i =>
    simp only [Term.varsLt, decide_eq_true_eq] at ht
    match i with
    | 0 => exact hu₀
    | 1 => exact hu₁
    | i + 2 => omega
  | zero => rfl
  | succ t ih => exact ih ht
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.varsLt, Bool.and_eq_true] at ht
    simp only [Term.subst2_pair, Term.onlyVar0_pair, ih₁ ht.1, ih₂ ht.2, Bool.and_self]
  | app f t ih => exact ih ht

/-- Substituting `onlyVar0` terms into a 3-variable term yields an `onlyVar0` term. -/
public theorem onlyVar0_of_varsLt3 {t u₀ u₁ u₂ : Term} (ht : t.varsLt 3 = true)
    (hu₀ : u₀.onlyVar0 = true) (hu₁ : u₁.onlyVar0 = true) (hu₂ : u₂.onlyVar0 = true) :
    (t.subst3 u₀ u₁ u₂).onlyVar0 = true := by
  induction t with
  | var i =>
    simp only [Term.varsLt, decide_eq_true_eq] at ht
    match i with
    | 0 => exact hu₀
    | 1 => exact hu₁
    | 2 => exact hu₂
    | i + 3 => omega
  | zero => rfl
  | succ t ih => exact ih ht
  | pair t₁ t₂ ih₁ ih₂ =>
    simp only [Term.varsLt, Bool.and_eq_true] at ht
    simp only [Term.subst3_pair, Term.onlyVar0_pair, ih₁ ht.1, ih₂ ht.2, Bool.and_self]
  | app f t ih => exact ih ht

private def dSubst2Eq : (t : Term) → (ht : t.varsLt 2 = true) → (u₀ u₁ : Term) →
    Deriv (.eq ((t.subst2 (.app .left (.var 0)) (.app .right (.var 0))).subst 0 (.pair u₀ u₁))
      (t.subst2 u₀ u₁))
  | .var 0, _, u₀, u₁ => .axLeftPair u₀ u₁
  | .var 1, _, u₀, u₁ => .axRightPair u₀ u₁
  | .var (i + 2), ht, _, _ => by simp only [Term.varsLt, decide_eq_true_eq] at ht; omega
  | .zero, _, _, _ => .axRefl .zero
  | .succ t, ht, u₀, u₁ => dCongSucc (dSubst2Eq t ht u₀ u₁)
  | .pair t₁ t₂, ht, u₀, u₁ =>
    have h : t₁.varsLt 2 = true ∧ t₂.varsLt 2 = true := by
      simp only [Term.varsLt, Bool.and_eq_true] at ht; exact ht
    dCongPair (dSubst2Eq t₁ h.1 u₀ u₁) (dSubst2Eq t₂ h.2 u₀ u₁)
  | .app f t, ht, u₀, u₁ => dCongApp f (dSubst2Eq t ht u₀ u₁)

private def dSubst3Eq : (t : Term) → (ht : t.varsLt 3 = true) → (u₀ u₁ u₂ : Term) →
    Deriv (.eq ((t.subst3 (.app .left (.var 0)) (.app .left (.app .right (.var 0)))
      (.app .right (.app .right (.var 0)))).subst 0 (.pair u₀ (.pair u₁ u₂)))
      (t.subst3 u₀ u₁ u₂))
  | .var 0, _, u₀, u₁, u₂ => .axLeftPair u₀ (.pair u₁ u₂)
  | .var 1, _, u₀, u₁, u₂ =>
    dEqTrans (dCongApp .left (.axRightPair u₀ (.pair u₁ u₂))) (.axLeftPair u₁ u₂)
  | .var 2, _, u₀, u₁, u₂ =>
    dEqTrans (dCongApp .right (.axRightPair u₀ (.pair u₁ u₂))) (.axRightPair u₁ u₂)
  | .var (i + 3), ht, _, _, _ => by simp only [Term.varsLt, decide_eq_true_eq] at ht; omega
  | .zero, _, _, _, _ => .axRefl .zero
  | .succ t, ht, u₀, u₁, u₂ => dCongSucc (dSubst3Eq t ht u₀ u₁ u₂)
  | .pair t₁ t₂, ht, u₀, u₁, u₂ =>
    have h : t₁.varsLt 3 = true ∧ t₂.varsLt 3 = true := by
      simp only [Term.varsLt, Bool.and_eq_true] at ht; exact ht
    dCongPair (dSubst3Eq t₁ h.1 u₀ u₁ u₂) (dSubst3Eq t₂ h.2 u₀ u₁ u₂)
  | .app f t, ht, u₀, u₁, u₂ => dCongApp f (dSubst3Eq t ht u₀ u₁ u₂)

/-- Soundness of binary bracket abstraction inside `T`: `abstract2 t · ⟨u₀, u₁⟩ = t[u₀, u₁]`. -/
public def dAbstract2 (t : Term) (ht : t.varsLt 2 = true) (u₀ u₁ : Term) :
    Deriv (.eq (.app (abstract2 t) (.pair u₀ u₁)) (t.subst2 u₀ u₁)) :=
  dEqTrans (dAbstract _ (onlyVar0_of_varsLt2 ht rfl rfl) (.pair u₀ u₁)) (dSubst2Eq t ht u₀ u₁)

/-- Soundness of ternary bracket abstraction inside `T`. -/
public def dAbstract3 (t : Term) (ht : t.varsLt 3 = true) (u₀ u₁ u₂ : Term) :
    Deriv (.eq (.app (abstract3 t) (.pair u₀ (.pair u₁ u₂))) (t.subst3 u₀ u₁ u₂)) :=
  dEqTrans (dAbstract _ (onlyVar0_of_varsLt3 ht rfl rfl rfl) (.pair u₀ (.pair u₁ u₂)))
    (dSubst3Eq t ht u₀ u₁ u₂)


end Papers.arxiv_2606_12462
