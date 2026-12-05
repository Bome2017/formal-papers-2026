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

public import Papers.arxiv_2606_01898.CourseOfValues

/-!
# Gödel Numbering, Internal `num`, Ground Evaluation, and Syntax Checkers

This module defines the Gödel coding of BRA syntax (`Fun₁`, `Fun₂`, `Term`, `Formula`), proves
ground evaluation (`ground_eval₁`, `ground_eval₂`), constructs the internal numeral-to-code
functor `num` (Section 5.4 & 8.1 of `arXiv:2606.01898`), and constructs the internal syntax
recognizers `isFun`, `isFun₁`, `isFun₂`, `isTerm`, `isFormula` via course-of-values recursion,
proving both their internal (`Deriv`) closure theorems and exact standard-model specifications.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Concrete syntactic tag constants -/

/-- Tag for variables `x_k`. -/
@[expose] def tagVar : ℕ := 1
/-- Tag for unary applications `f(t)`. -/
@[expose] def tagAp1 : ℕ := 2
/-- Tag for binary applications `g(t₁, t₂)`. -/
@[expose] def tagAp2 : ℕ := 3
/-- Tag for successor symbol `s`. -/
@[expose] def tagS : ℕ := 4
/-- Tag for constant-zero symbol `o`. -/
@[expose] def tagO : ℕ := 5
/-- Tag for identity symbol `u`. -/
@[expose] def tagU : ℕ := 6
/-- Tag for composition symbol `C`. -/
@[expose] def tagC : ℕ := 7
/-- Tag for right-projection symbol `v`. -/
@[expose] def tagV : ℕ := 8
/-- Tag for primitive-recursor symbol `R`. -/
@[expose] def tagR : ℕ := 9
/-- Tag for equation formula `t₁ = t₂`. -/
@[expose] def tagEq : ℕ := 10
/-- Tag for negation formula `¬A`. -/
@[expose] def tagNeg : ℕ := 11
/-- Tag for implication formula `A ⊃ B`. -/
@[expose] def tagImp : ℕ := 12

/-- Tags for Guard's 17 Hilbert derivation constructors. -/
@[expose] def tagAx0 : ℕ := 20
/-- Tag for Axiom 1 (`ax_o`). -/
@[expose] def tagAx1 : ℕ := 21
/-- Tag for Axiom 2 (`ax_u`). -/
@[expose] def tagAx2 : ℕ := 22
/-- Tag for Axiom 3 (`ax_v`). -/
@[expose] def tagAx3 : ℕ := 23
/-- Tag for Axiom 4 (`ax_eqTrans`). -/
@[expose] def tagAx4 : ℕ := 24
/-- Tag for Axiom 5 (`ax_eqCong₁`). -/
@[expose] def tagAx5 : ℕ := 25
/-- Tag for Axiom 6 (`ax_eqCongL`). -/
@[expose] def tagAx6 : ℕ := 26
/-- Tag for Axiom 7 (`ax_eqCongR`). -/
@[expose] def tagAx7 : ℕ := 27
/-- Tag for Axiom 8 (`ax_C`). -/
@[expose] def tagAx8 : ℕ := 28
/-- Tag for Axiom 9 (`ax_R_base`). -/
@[expose] def tagAx9 : ℕ := 29
/-- Tag for Axiom 10 (`ax_R_step`). -/
@[expose] def tagAx10 : ℕ := 30
/-- Tag for Axiom 11 (`axK`). -/
@[expose] def tagAx11 : ℕ := 31
/-- Tag for Axiom 12 (`axS`). -/
@[expose] def tagAx12 : ℕ := 32
/-- Tag for Axiom 13 (`axNeg`). -/
@[expose] def tagAx13 : ℕ := 33
/-- Tag for Rule I (`mp`). -/
@[expose] def tagMp : ℕ := 34
/-- Tag for Rule III (`ruleInst`). -/
@[expose] def tagSb : ℕ := 35
/-- Tag for Rule VI (`ruleIndNat`). -/
@[expose] def tagInd : ℕ := 36

/-! ### Meta-level Gödel encoding (`enc*` to `ℕ`, `code*` to closed `Term`) -/

mutual
  /-- Natural-number Gödel code of a unary BRA function symbol. -/
  @[expose] def encFun₁ : Fun₁ → ℕ
    | .s => eval₂ pair tagS 0
    | .o => eval₂ pair tagO 0
    | .u => eval₂ pair tagU 0
    | .C g f₁ f₂ => eval₂ pair tagC (eval₂ pair (encFun₂ g) (eval₂ pair (encFun₁ f₁) (encFun₁ f₂)))

  /-- Natural-number Gödel code of a binary BRA function symbol. -/
  @[expose] def encFun₂ : Fun₂ → ℕ
    | .v => eval₂ pair tagV 0
    | .R f g₁ g₂ => eval₂ pair tagR (eval₂ pair (encFun₁ f) (eval₂ pair (encFun₂ g₁) (encFun₂ g₂)))
end

/-- Natural-number Gödel code of a BRA term. -/
@[expose] def encTerm : Term → ℕ
  | .O => 0
  | .var k => eval₂ pair tagVar k
  | .ap₁ f t => eval₂ pair tagAp1 (eval₂ pair (encFun₁ f) (encTerm t))
  | .ap₂ g t₁ t₂ =>
    eval₂ pair tagAp2 (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm t₁) (encTerm t₂)))

/-- Natural-number Gödel code of a BRA formula. -/
@[expose] def encFormula : Formula → ℕ
  | .eq t₁ t₂ => eval₂ pair tagEq (eval₂ pair (encTerm t₁) (encTerm t₂))
  | .neg A => eval₂ pair tagNeg (encFormula A)
  | .imp A B => eval₂ pair tagImp (eval₂ pair (encFormula A) (encFormula B))

mutual
  /-- Closed BRA term encoding a unary function symbol (Section 5.4). -/
  @[expose] def codeFun₁ : Fun₁ → Term
    | .s => .ap₂ pair (numeral tagS) .O
    | .o => .ap₂ pair (numeral tagO) .O
    | .u => .ap₂ pair (numeral tagU) .O
    | .C g f₁ f₂ =>
      .ap₂ pair (numeral tagC) (.ap₂ pair (codeFun₂ g) (.ap₂ pair (codeFun₁ f₁) (codeFun₁ f₂)))

  /-- Closed BRA term encoding a binary function symbol (Section 5.4). -/
  @[expose] def codeFun₂ : Fun₂ → Term
    | .v => .ap₂ pair (numeral tagV) .O
    | .R f g₁ g₂ =>
      .ap₂ pair (numeral tagR) (.ap₂ pair (codeFun₁ f) (.ap₂ pair (codeFun₂ g₁) (codeFun₂ g₂)))
end

/-- Closed BRA term encoding a BRA term (Section 5.4). -/
@[expose] def codeTerm : Term → Term
  | .O => .O
  | .var k => .ap₂ pair (numeral tagVar) (numeral k)
  | .ap₁ f t => .ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ f) (codeTerm t))
  | .ap₂ g t₁ t₂ =>
    .ap₂ pair (numeral tagAp2) (.ap₂ pair (codeFun₂ g) (.ap₂ pair (codeTerm t₁) (codeTerm t₂)))

/-- Closed BRA term encoding a BRA formula (Section 5.4). -/
@[expose] def codeFormula : Formula → Term
  | .eq t₁ t₂ => .ap₂ pair (numeral tagEq) (.ap₂ pair (codeTerm t₁) (codeTerm t₂))
  | .neg A => .ap₂ pair (numeral tagNeg) (codeFormula A)
  | .imp A B => .ap₂ pair (numeral tagImp) (.ap₂ pair (codeFormula A) (codeFormula B))

/-- Closed term encoding the falsum formula `O = s(O)`. -/
@[expose] def codeFalse : Term := codeFormula pFalse

/-- Closed term encoding the canonical truth formula `O = O`. -/
@[expose] def codeTrue : Term := codeFormula pTrue

/-- Closedness of `codeFun₁` and `codeFun₂`. -/
theorem closedT_codeFun_both :
    (∀ f : Fun₁, ClosedT (codeFun₁ f)) ∧ (∀ g : Fun₂, ClosedT (codeFun₂ g)) := by
  refine ⟨fun f ↦ Fun₁.rec (motive_1 := fun f ↦ ClosedT (codeFun₁ f))
      (motive_2 := fun g ↦ ClosedT (codeFun₂ g))
      ⟨closedT_numeral _, trivial⟩ ⟨closedT_numeral _, trivial⟩ ⟨closedT_numeral _, trivial⟩
      (fun _ _ _ hg h1 h2 ↦ ⟨closedT_numeral _, hg, h1, h2⟩)
      ⟨closedT_numeral _, trivial⟩ (fun _ _ _ hf h1 h2 ↦ ⟨closedT_numeral _, hf, h1, h2⟩) f,
    fun g ↦ Fun₂.rec (motive_1 := fun f ↦ ClosedT (codeFun₁ f))
      (motive_2 := fun g ↦ ClosedT (codeFun₂ g))
      ⟨closedT_numeral _, trivial⟩ ⟨closedT_numeral _, trivial⟩ ⟨closedT_numeral _, trivial⟩
      (fun _ _ _ hg h1 h2 ↦ ⟨closedT_numeral _, hg, h1, h2⟩)
      ⟨closedT_numeral _, trivial⟩ (fun _ _ _ hf h1 h2 ↦ ⟨closedT_numeral _, hf, h1, h2⟩) g⟩

/-- Every `codeTerm t` is a closed term. -/
theorem closedT_codeTerm (t : Term) : ClosedT (codeTerm t) := by
  induction t with
  | O => trivial
  | var k => exact ⟨closedT_numeral _, closedT_numeral k⟩
  | ap₁ f t ih => exact ⟨closedT_numeral _, closedT_codeFun_both.1 f, ih⟩
  | ap₂ g t₁ t₂ ih₁ ih₂ => exact ⟨closedT_numeral _, closedT_codeFun_both.2 g, ih₁, ih₂⟩

/-- Every `codeFormula A` is a closed term. -/
theorem closedT_codeFormula (A : Formula) : ClosedT (codeFormula A) := by
  induction A with
  | eq t₁ t₂ => exact ⟨closedT_numeral _, closedT_codeTerm t₁, closedT_codeTerm t₂⟩
  | neg A ih => exact ⟨closedT_numeral _, ih⟩
  | imp A B ihA ihB => exact ⟨closedT_numeral _, ihA, ihB⟩

/-- Injectivity of `encFun₁` and `encFun₂`. -/
theorem encFun_injective :
    (∀ f₁ f₂ : Fun₁, encFun₁ f₁ = encFun₁ f₂ → f₁ = f₂) ∧
    (∀ g₁ g₂ : Fun₂, encFun₂ g₁ = encFun₂ g₂ → g₁ = g₂) := by
  have h1 : ∀ f₁ : Fun₁, ∀ f₂ : Fun₁, encFun₁ f₁ = encFun₁ f₂ → f₁ = f₂ := by
    intro f₁
    refine Fun₁.rec
      (motive_1 := fun a ↦ ∀ b, encFun₁ a = encFun₁ b → a = b)
      (motive_2 := fun a ↦ ∀ b, encFun₂ a = encFun₂ b → a = b) ?_ ?_ ?_ ?_ ?_ ?_ f₁
    · intro b h; cases b with
      | s => rfl
      | _ => simp only [encFun₁] at h; have hp := (eval₂_pair_inj h).1
             simp only [tagS, tagO, tagU, tagC] at hp; omega
    · intro b h; cases b with
      | o => rfl
      | _ => simp only [encFun₁] at h; have hp := (eval₂_pair_inj h).1
             simp only [tagS, tagO, tagU, tagC] at hp; omega
    · intro b h; cases b with
      | u => rfl
      | _ => simp only [encFun₁] at h; have hp := (eval₂_pair_inj h).1
             simp only [tagS, tagO, tagU, tagC] at hp; omega
    · intro g f₁ f₂ ihg ih1 ih2 b h
      cases b with
      | C g' f₁' f₂' =>
        simp only [encFun₁] at h
        have h1 := (eval₂_pair_inj h).2
        have h2 := eval₂_pair_inj h1
        have h3 := eval₂_pair_inj h2.2
        rw [ihg g' h2.1, ih1 f₁' h3.1, ih2 f₂' h3.2]
      | _ =>
        simp only [encFun₁] at h
        have hp := (eval₂_pair_inj h).1
        simp only [tagS, tagO, tagU, tagC] at hp; omega
    · intro b h; cases b with
      | v => rfl
      | _ => simp only [encFun₂] at h; have hp := (eval₂_pair_inj h).1
             simp only [tagV, tagR] at hp; omega
    · intro f g₁ g₂ ihf ih1 ih2 b h
      cases b with
      | R f' g₁' g₂' =>
        simp only [encFun₂] at h
        have h1 := (eval₂_pair_inj h).2
        have h2 := eval₂_pair_inj h1
        have h3 := eval₂_pair_inj h2.2
        rw [ihf f' h2.1, ih1 g₁' h3.1, ih2 g₂' h3.2]
      | _ =>
        simp only [encFun₂] at h
        have hp := (eval₂_pair_inj h).1
        simp only [tagV, tagR] at hp; omega
  have h2 : ∀ g₁ : Fun₂, ∀ g₂ : Fun₂, encFun₂ g₁ = encFun₂ g₂ → g₁ = g₂ := by
    intro g₁
    refine Fun₂.rec
      (motive_1 := fun a ↦ ∀ b, encFun₁ a = encFun₁ b → a = b)
      (motive_2 := fun a ↦ ∀ b, encFun₂ a = encFun₂ b → a = b) ?_ ?_ ?_ ?_ ?_ ?_ g₁
    · intro b h; exact h1 .s b h
    · intro b h; exact h1 .o b h
    · intro b h; exact h1 .u b h
    · intro g f₁ f₂ _ _ _ b h; exact h1 (.C g f₁ f₂) b h
    · intro b h; cases b with
      | v => rfl
      | _ => simp only [encFun₂] at h; have hp := (eval₂_pair_inj h).1
             simp only [tagV, tagR] at hp; omega
    · intro f g₁ g₂ ihf ih1 ih2 b h
      cases b with
      | R f' g₁' g₂' =>
        simp only [encFun₂] at h
        have h1 := (eval₂_pair_inj h).2
        have h2 := eval₂_pair_inj h1
        have h3 := eval₂_pair_inj h2.2
        rw [ihf f' h2.1, ih1 g₁' h3.1, ih2 g₂' h3.2]
      | _ =>
        simp only [encFun₂] at h
        have hp := (eval₂_pair_inj h).1
        simp only [tagV, tagR] at hp; omega
  exact ⟨h1, h2⟩

/-- Injectivity of `encTerm`. -/
theorem encTerm_injective {t₁ t₂ : Term} (h : encTerm t₁ = encTerm t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | O =>
    cases t₂ with
    | O => rfl
    | _ => simp only [encTerm, eval₂_pair] at h; omega
  | var k =>
    cases t₂ with
    | O => simp only [encTerm, eval₂_pair] at h; omega
    | var k' =>
      simp only [encTerm] at h
      exact congrArg Term.var (eval₂_pair_inj h).2
    | _ =>
      simp only [encTerm] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagVar, tagAp1, tagAp2] at hp; omega
  | ap₁ f t ih =>
    cases t₂ with
    | O => simp only [encTerm, eval₂_pair] at h; omega
    | ap₁ f' t' =>
      simp only [encTerm] at h
      have h2 := eval₂_pair_inj (eval₂_pair_inj h).2
      rw [encFun_injective.1 f f' h2.1, ih h2.2]
    | _ =>
      simp only [encTerm] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagVar, tagAp1, tagAp2] at hp; omega
  | ap₂ g a b iha ihb =>
    cases t₂ with
    | O => simp only [encTerm, eval₂_pair] at h; omega
    | ap₂ g' a' b' =>
      simp only [encTerm] at h
      have h2 := eval₂_pair_inj (eval₂_pair_inj h).2
      have h3 := eval₂_pair_inj h2.2
      rw [encFun_injective.2 g g' h2.1, iha h3.1, ihb h3.2]
    | _ =>
      simp only [encTerm] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagVar, tagAp1, tagAp2] at hp; omega

/-- Injectivity of `encFormula`. -/
theorem encFormula_injective {A B : Formula} (h : encFormula A = encFormula B) : A = B := by
  induction A generalizing B with
  | eq t₁ t₂ =>
    cases B with
    | eq t₁' t₂' =>
      simp only [encFormula] at h
      have h2 := eval₂_pair_inj (eval₂_pair_inj h).2
      rw [encTerm_injective h2.1, encTerm_injective h2.2]
    | _ =>
      simp only [encFormula] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagEq, tagNeg, tagImp] at hp; omega
  | neg A ih =>
    cases B with
    | neg A' =>
      simp only [encFormula] at h
      exact congrArg Formula.neg (ih (eval₂_pair_inj h).2)
    | _ =>
      simp only [encFormula] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagEq, tagNeg, tagImp] at hp; omega
  | imp A B ihA ihB =>
    cases B with
    | imp A' B' =>
      simp only [encFormula] at h
      have h2 := eval₂_pair_inj (eval₂_pair_inj h).2
      rw [ihA h2.1, ihB h2.2]
    | _ =>
      simp only [encFormula] at h
      have hp := (eval₂_pair_inj h).1; simp only [tagEq, tagNeg, tagImp] at hp; omega

/-! ### Ground evaluation and numeral-code bridges -/

mutual
  /-- Ground evaluation for unary BRA function symbols: `⊢ f(k_n) = k_{eval₁ f n}`. -/
  def ground_eval₁ : (f : Fun₁) → (n : ℕ) →
      Deriv (.eq (.ap₁ f (numeral n)) (numeral (eval₁ f n)))
    | .s, n => by simpa only [eval₁, numeral] using eqRefl (numeral (n + 1))
    | .o, n => by simpa only [eval₁, numeral] using Deriv.ax_o (numeral n)
    | .u, n => by simpa only [eval₁] using Deriv.ax_u (numeral n)
    | .C g f₁ f₂, n =>
      let h1 := Deriv.ax_C g f₁ f₂ (numeral n)
      let h2 := eqCong₂ g (ground_eval₁ f₁ n) (ground_eval₁ f₂ n)
      let h3 := ground_eval₂ g (eval₁ f₁ n) (eval₁ f₂ n)
      by simpa only [eval₁] using eqTrans (eqTrans h1 h2) h3

  /-- Ground evaluation for binary BRA function symbols: `⊢ g(k_m, k_n) = k_{eval₂ g m n}`. -/
  def ground_eval₂ : (g : Fun₂) → (m n : ℕ) →
      Deriv (.eq (.ap₂ g (numeral m) (numeral n)) (numeral (eval₂ g m n)))
    | .v, m, n => by simpa only [eval₂] using Deriv.ax_v (numeral m) (numeral n)
    | .R f g₁ g₂, m, 0 => by
      simpa only [eval₂, numeral] using eqTrans (.ax_R_base f g₁ g₂ (numeral m)) (ground_eval₁ f m)
    | .R f g₁ g₂, m, n + 1 =>
      let h1 := Deriv.ax_R_step f g₁ g₂ (numeral m) (numeral n)
      let h2 := eqCong₂ g₁ (ground_eval₂ g₂ m n) (ground_eval₂ (.R f g₁ g₂) m n)
      let h3 := ground_eval₂ g₁ (eval₂ g₂ m n) (eval₂ (.R f g₁ g₂) m n)
      by simpa only [eval₂, numeral] using eqTrans (eqTrans h1 h2) h3
end

mutual
  /-- Every `codeFun₁ f` is provably equal to `numeral (encFun₁ f)`. -/
  def codeFun₁_eq_numeral : (f : Fun₁) → Deriv (.eq (codeFun₁ f) (numeral (encFun₁ f)))
    | .s => ground_eval₂ pair tagS 0
    | .o => ground_eval₂ pair tagO 0
    | .u => ground_eval₂ pair tagU 0
    | .C g f₁ f₂ =>
      let hPair := eqCong₂ pair (codeFun₁_eq_numeral f₁) (codeFun₁_eq_numeral f₂)
      let hPair2 := eqTrans hPair (ground_eval₂ pair (encFun₁ f₁) (encFun₁ f₂))
      let hInner := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g) hPair2)
        (ground_eval₂ pair (encFun₂ g) (eval₂ pair (encFun₁ f₁) (encFun₁ f₂)))
      eqTrans (eqCongR pair (numeral tagC) hInner)
        (ground_eval₂ pair tagC (eval₂ pair (encFun₂ g) (eval₂ pair (encFun₁ f₁) (encFun₁ f₂))))

  /-- Every `codeFun₂ g` is provably equal to `numeral (encFun₂ g)`. -/
  def codeFun₂_eq_numeral : (g : Fun₂) → Deriv (.eq (codeFun₂ g) (numeral (encFun₂ g)))
    | .v => ground_eval₂ pair tagV 0
    | .R f g₁ g₂ =>
      let hPair := eqCong₂ pair (codeFun₂_eq_numeral g₁) (codeFun₂_eq_numeral g₂)
      let hPair2 := eqTrans hPair (ground_eval₂ pair (encFun₂ g₁) (encFun₂ g₂))
      let hInner := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f) hPair2)
        (ground_eval₂ pair (encFun₁ f) (eval₂ pair (encFun₂ g₁) (encFun₂ g₂)))
      eqTrans (eqCongR pair (numeral tagR) hInner)
        (ground_eval₂ pair tagR (eval₂ pair (encFun₁ f) (eval₂ pair (encFun₂ g₁) (encFun₂ g₂))))
end

/-- Every `codeTerm t` is provably equal to `numeral (encTerm t)`. -/
def codeTerm_eq_numeral : (t : Term) → Deriv (.eq (codeTerm t) (numeral (encTerm t)))
  | .O => eqRefl .O
  | .var k => ground_eval₂ pair tagVar k
  | .ap₁ f t =>
    let hInner := eqTrans (eqCong₂ pair (codeFun₁_eq_numeral f) (codeTerm_eq_numeral t))
      (ground_eval₂ pair (encFun₁ f) (encTerm t))
    eqTrans (eqCongR pair (numeral tagAp1) hInner)
      (ground_eval₂ pair tagAp1 (eval₂ pair (encFun₁ f) (encTerm t)))
  | .ap₂ g t₁ t₂ =>
    let hPair := eqTrans (eqCong₂ pair (codeTerm_eq_numeral t₁) (codeTerm_eq_numeral t₂))
      (ground_eval₂ pair (encTerm t₁) (encTerm t₂))
    let hInner := eqTrans (eqCong₂ pair (codeFun₂_eq_numeral g) hPair)
      (ground_eval₂ pair (encFun₂ g) (eval₂ pair (encTerm t₁) (encTerm t₂)))
    eqTrans (eqCongR pair (numeral tagAp2) hInner)
      (ground_eval₂ pair tagAp2 (eval₂ pair (encFun₂ g) (eval₂ pair (encTerm t₁) (encTerm t₂))))

/-- Every `codeFormula A` is provably equal to `numeral (encFormula A)`. -/
def codeFormula_eq_numeral : (A : Formula) → Deriv (.eq (codeFormula A) (numeral (encFormula A)))
  | .eq t₁ t₂ =>
    let hPair := eqTrans (eqCong₂ pair (codeTerm_eq_numeral t₁) (codeTerm_eq_numeral t₂))
      (ground_eval₂ pair (encTerm t₁) (encTerm t₂))
    eqTrans (eqCongR pair (numeral tagEq) hPair)
      (ground_eval₂ pair tagEq (eval₂ pair (encTerm t₁) (encTerm t₂)))
  | .neg A =>
    eqTrans (eqCongR pair (numeral tagNeg) (codeFormula_eq_numeral A))
      (ground_eval₂ pair tagNeg (encFormula A))
  | .imp A B =>
    let hPair := eqTrans (eqCong₂ pair (codeFormula_eq_numeral A) (codeFormula_eq_numeral B))
      (ground_eval₂ pair (encFormula A) (encFormula B))
    eqTrans (eqCongR pair (numeral tagImp) hPair)
      (ground_eval₂ pair tagImp (eval₂ pair (encFormula A) (encFormula B)))

/-- Standard-model evaluation of `codeTerm`. -/
@[simp] theorem evalTerm_codeTerm (ρ : ℕ → ℕ) (t : Term) : evalTerm ρ (codeTerm t) = encTerm t := by
  have h := bra_sound (codeTerm_eq_numeral t) ρ
  simpa using h

/-- Standard-model evaluation of `codeFormula`. -/
@[simp] theorem evalTerm_codeFormula (ρ : ℕ → ℕ) (A : Formula) :
    evalTerm ρ (codeFormula A) = encFormula A := by
  have h := bra_sound (codeFormula_eq_numeral A) ρ
  simpa using h

/-! ### Internal numeral-to-code functor `num` (Section 5.4 & 8.1) -/

/-- Constant unary functor returning `codeFun₁ .s = ⟨tagS, O⟩`. -/
@[expose] def codeSFun : Fun₁ := .C pair (const₁ tagS) .o

/-- One successor-wrapping step `numStep(y) = ⟨tagAp1, ⟨codeFun₁ .s, y⟩⟩`. -/
@[expose] def numStep : Fun₁ := .C pair (const₁ tagAp1) (.C pair codeSFun .u)

/-- Guard's underline / internal numeral-to-code functor `num` (Section 5.4 & 8.1). -/
@[expose] def num : Fun₁ := .C (iter numStep) .o .u

/-- Internal evaluation of `codeSFun`. -/
def codeSFun_eq (t : Term) : Deriv (.eq (.ap₁ codeSFun t) (codeFun₁ .s)) :=
  eqTrans (.ax_C pair (const₁ tagS) .o t) (eqCong₂ pair (const₁_eq tagS t) (.ax_o t))

/-- Internal evaluation of `numStep`. -/
def numStep_eq (t : Term) :
    Deriv (.eq (.ap₁ numStep t) (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .s) t))) :=
  let h1 := Deriv.ax_C pair (const₁ tagAp1) (.C pair codeSFun .u) t
  let h2 := eqCong₂ pair (const₁_eq tagAp1 t)
    (eqTrans (.ax_C pair codeSFun .u t) (eqCong₂ pair (codeSFun_eq t) (.ax_u t)))
  eqTrans h1 h2

/-- Structural base closure `⊢ num(O) = O` (`num_at_O`, Section 5.4). -/
def num_at_O : Deriv (.eq (.ap₁ num .O) .O) :=
  eqTrans (.ax_C (iter numStep) .o .u .O)
    (eqTrans (eqCong₂ (iter numStep) (.ax_o .O) (.ax_u .O)) (iter_zero numStep .O))

/-- Structural step `⊢ num(s(t)) = ⟨tagAp1, ⟨code(s), num(t)⟩⟩` (`num_at_S`, Section 5.4). -/
def num_at_S (t : Term) :
    Deriv (.eq (.ap₁ num (.ap₁ .s t))
      (.ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ .s) (.ap₁ num t)))) :=
  let h1 := eqTrans (.ax_C (iter numStep) .o .u (.ap₁ .s t))
    (eqCong₂ (iter numStep) (.ax_o (.ap₁ .s t)) (.ax_u (.ap₁ .s t)))
  let h2 := eqTrans (iter_succ numStep .O t) (numStep_eq (.ap₂ (iter numStep) .O t))
  let hNum : Deriv (.eq (.ap₂ (iter numStep) .O t) (.ap₁ num t)) :=
    eqSymm (eqTrans (.ax_C (iter numStep) .o .u t)
      (eqCong₂ (iter numStep) (.ax_o t) (.ax_u t)))
  eqTrans (eqTrans h1 h2) (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ .s) hNum))

/-- Numeral-to-code bridge `⊢ num(k_n) = code(k_n)` (`numEq`, Section 5.4 & 8.1). -/
def numEq : (n : ℕ) → Deriv (.eq (.ap₁ num (numeral n)) (codeTerm (numeral n)))
  | 0 => num_at_O
  | n + 1 =>
    eqTrans (num_at_S (numeral n))
      (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ .s) (numEq n)))

/-- Standard-model evaluation of `num`. -/
@[simp] theorem eval₁_num (n : ℕ) : eval₁ num n = encTerm (numeral n) := by
  have h := bra_sound (numEq n) (fun _ ↦ 0)
  simpa using h

/-! ### Parameterless `cov₁` and internal syntax checkers (`isFun`, `isTerm`, `isFormula`) -/

/-- Parameterless course-of-values recursion `cov₁ base step (x) = cov base step (O, x)`. -/
@[expose] def cov₁ (base step : Fun₁) : Fun₁ := .C (cov base step) .o .u

/-- Internal equation `cov₁ base step (x) = cov base step (O, x)`. -/
def cov₁_eq (base step : Fun₁) (x : Term) :
    Deriv (.eq (.ap₁ (cov₁ base step) x) (.ap₂ (cov base step) .O x)) :=
  eqTrans (.ax_C (cov base step) .o .u x) (eqCong₂ (cov base step) (.ax_o x) (.ax_u x))

/-- Standard-model evaluation of `cov₁`. -/
@[simp] theorem eval₁_cov₁ (base step : Fun₁) (x : ℕ) :
    eval₁ (cov₁ base step) x = eval₂ (cov base step) 0 x := by
  simp only [cov₁, eval₁]

/-- Step function for `isFun`: returns `1` on valid `Fun₁`, `2` on valid `Fun₂`, `0` otherwise. -/
@[expose] def isFunStep : Fun₁ :=
  let p1 := comp₁ fst stPay
  let p2 := comp₁ fst (comp₁ snd stPay)
  let p3 := comp₁ snd (comp₁ snd stPay)
  let checkC := and₁ (.C eqb (covLookup p1) (const₁ 2))
    (and₁ (.C eqb (covLookup p2) (const₁ 1)) (.C eqb (covLookup p3) (const₁ 1)))
  let checkR := and₁ (.C eqb (covLookup p1) (const₁ 1))
    (and₁ (.C eqb (covLookup p2) (const₁ 2)) (.C eqb (covLookup p3) (const₁ 2)))
  switch₁ stTag .o
    [ (tagS, ifZero₁ stPay (const₁ 1) .o),
      (tagO, ifZero₁ stPay (const₁ 1) .o),
      (tagU, ifZero₁ stPay (const₁ 1) .o),
      (tagC, ifZero₁ checkC .o (const₁ 1)),
      (tagV, ifZero₁ stPay (const₁ 2) .o),
      (tagR, ifZero₁ checkR .o (const₁ 2)) ]

/-- Internal recognizer for function codes (`1` for `Fun₁`, `2` for `Fun₂`, `0` otherwise). -/
@[expose] def isFun : Fun₁ := cov₁ .o isFunStep

/-- Internal recognizer for valid `Fun₁` codes (`1` if valid, `0` otherwise). -/
@[expose] def isFun₁ : Fun₁ := .C eqb isFun (const₁ 1)

/-- Internal recognizer for valid `Fun₂` codes (`1` if valid, `0` otherwise). -/
@[expose] def isFun₂ : Fun₁ := .C eqb isFun (const₁ 2)

/-- Helper: `and₁ p q (x) = numeral 1` when `p(x) = numeral 1` and `q(x) = numeral 1`. -/
def imp_and₁_one (p q : Fun₁) {P : Formula} {x : Term}
    (hp : Deriv (.imp P (.eq (.ap₁ p x) (numeral 1))))
    (hq : Deriv (.imp P (.eq (.ap₁ q x) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ (and₁ p q) x) (numeral 1))) :=
  impEqTrans (impLift P (.ax_C mul p q x))
    (impEqTrans (impCong₂ mul hp hq) (impLift P (one_mul (numeral 1))))

/-- Internal closure of `isFun` on `C(g, f₁, f₂)` under arbitrary valid sub-codes. -/
def isFun_C {g f₁ f₂ : Term}
    (hg : Deriv (.eq (.ap₁ isFun g) (numeral 2)))
    (hf₁ : Deriv (.eq (.ap₁ isFun f₁) (numeral 1)))
    (hf₂ : Deriv (.eq (.ap₁ isFun f₂) (numeral 1))) :
    Deriv (.eq (.ap₁ isFun (.ap₂ pair (numeral tagC) (.ap₂ pair g (.ap₂ pair f₁ f₂))))
      (numeral 1)) :=
  let pay := Term.ap₂ pair g (.ap₂ pair f₁ f₂)
  let j := Term.ap₂ cantorJ (numeral tagC) pay
  let st := Term.ap₂ (covState .o isFunStep) .O j
  let hUnf := eqTrans (cov₁_eq .o isFunStep (.ap₂ pair (numeral tagC) pay))
    (cov_pair .o isFunStep .O (numeral tagC) pay)
  let hTag : Deriv (.eq (.ap₁ stTag st) (numeral tagC)) :=
    stTag_covState_cantorJ .o isFunStep .O (numeral tagC) pay
  let hPay : Deriv (.eq (.ap₁ stPay st) pay) :=
    stPay_covState_cantorJ .o isFunStep .O (numeral tagC) pay
  let hSw := switch₁_eq stTag .o _ hTag rfl
  -- Compute lookups on `g`, `f₁`, `f₂`.
  let p1 := comp₁ fst stPay
  let p2 := comp₁ fst (comp₁ snd stPay)
  let p3 := comp₁ snd (comp₁ snd stPay)
  let hp1 : Deriv (.eq (.ap₁ p1 st) g) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair g _))
  let hSndPay : Deriv (.eq (.ap₁ (comp₁ snd stPay) st) (.ap₂ pair f₁ f₂)) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair g _))
  let hp2 : Deriv (.eq (.ap₁ p2 st) f₁) :=
    eqTrans (comp₁_eq fst (comp₁ snd stPay) st)
      (eqTrans (eqCong₁ fst hSndPay) (fst_pair f₁ f₂))
  let hp3 : Deriv (.eq (.ap₁ p3 st) f₂) :=
    eqTrans (comp₁_eq snd (comp₁ snd stPay) st)
      (eqTrans (eqCong₁ snd hSndPay) (snd_pair f₁ f₂))
  let hLePay := sub_right_cantorJ (numeral tagC) pay
  let hLe1 := le_trans_deriv (le_pair_left g (.ap₂ pair f₁ f₂)) hLePay
  let hLe23 := le_trans_deriv (le_pair_right g (.ap₂ pair f₁ f₂)) hLePay
  let hLe2 := le_trans_deriv (le_pair_left f₁ f₂) hLe23
  let hLe3 := le_trans_deriv (le_pair_right f₁ f₂) hLe23
  let hL1 := eqTrans (covLookup_eq .o isFunStep p1 hp1 hLe1)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep g)) hg)
  let hL2 := eqTrans (covLookup_eq .o isFunStep p2 hp2 hLe2)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep f₁)) hf₁)
  let hL3 := eqTrans (covLookup_eq .o isFunStep p3 hp3 hLe3)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep f₂)) hf₂)
  let P := Formula.eq .O .O
  let hEq1 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p1) (const₁ 2)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p1) (const₁ 2) st)
      (eqTrans (eqCong₂ eqb hL1 (const₁_eq 2 st)) (eqb_self (numeral 2))))
  let hEq2 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p2) (const₁ 1)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p2) (const₁ 1) st)
      (eqTrans (eqCong₂ eqb hL2 (const₁_eq 1 st)) (eqb_self (numeral 1))))
  let hEq3 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p3) (const₁ 1)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p3) (const₁ 1) st)
      (eqTrans (eqCong₂ eqb hL3 (const₁_eq 1 st)) (eqb_self (numeral 1))))
  let hChk := imp_and₁_one _ _ hEq1 (imp_and₁_one _ _ hEq2 hEq3)
  let hBr := .mp (imp_ifZero₁_succ _ .o (const₁ 1) (w := .O) hChk) (eqRefl .O)
  eqTrans (eqTrans (eqTrans hUnf hSw) hBr) (const₁_eq 1 st)

/-- Internal closure of `isFun` on `R(f, g₁, g₂)` under arbitrary valid sub-codes. -/
def isFun_R {f g₁ g₂ : Term}
    (hf : Deriv (.eq (.ap₁ isFun f) (numeral 1)))
    (hg₁ : Deriv (.eq (.ap₁ isFun g₁) (numeral 2)))
    (hg₂ : Deriv (.eq (.ap₁ isFun g₂) (numeral 2))) :
    Deriv (.eq (.ap₁ isFun (.ap₂ pair (numeral tagR) (.ap₂ pair f (.ap₂ pair g₁ g₂))))
      (numeral 2)) :=
  let pay := Term.ap₂ pair f (.ap₂ pair g₁ g₂)
  let j := Term.ap₂ cantorJ (numeral tagR) pay
  let st := Term.ap₂ (covState .o isFunStep) .O j
  let hUnf := eqTrans (cov₁_eq .o isFunStep (.ap₂ pair (numeral tagR) pay))
    (cov_pair .o isFunStep .O (numeral tagR) pay)
  let hTag : Deriv (.eq (.ap₁ stTag st) (numeral tagR)) :=
    stTag_covState_cantorJ .o isFunStep .O (numeral tagR) pay
  let hPay : Deriv (.eq (.ap₁ stPay st) pay) :=
    stPay_covState_cantorJ .o isFunStep .O (numeral tagR) pay
  let hSw := switch₁_eq stTag .o _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ fst (comp₁ snd stPay)
  let p3 := comp₁ snd (comp₁ snd stPay)
  let hp1 : Deriv (.eq (.ap₁ p1 st) f) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair f _))
  let hSndPay : Deriv (.eq (.ap₁ (comp₁ snd stPay) st) (.ap₂ pair g₁ g₂)) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair f _))
  let hp2 : Deriv (.eq (.ap₁ p2 st) g₁) :=
    eqTrans (comp₁_eq fst (comp₁ snd stPay) st)
      (eqTrans (eqCong₁ fst hSndPay) (fst_pair g₁ g₂))
  let hp3 : Deriv (.eq (.ap₁ p3 st) g₂) :=
    eqTrans (comp₁_eq snd (comp₁ snd stPay) st)
      (eqTrans (eqCong₁ snd hSndPay) (snd_pair g₁ g₂))
  let hLePay := sub_right_cantorJ (numeral tagR) pay
  let hLe1 := le_trans_deriv (le_pair_left f (.ap₂ pair g₁ g₂)) hLePay
  let hLe23 := le_trans_deriv (le_pair_right f (.ap₂ pair g₁ g₂)) hLePay
  let hLe2 := le_trans_deriv (le_pair_left g₁ g₂) hLe23
  let hLe3 := le_trans_deriv (le_pair_right g₁ g₂) hLe23
  let hL1 := eqTrans (covLookup_eq .o isFunStep p1 hp1 hLe1)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep f)) hf)
  let hL2 := eqTrans (covLookup_eq .o isFunStep p2 hp2 hLe2)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep g₁)) hg₁)
  let hL3 := eqTrans (covLookup_eq .o isFunStep p3 hp3 hLe3)
    (eqTrans (eqSymm (cov₁_eq .o isFunStep g₂)) hg₂)
  let P := Formula.eq .O .O
  let hEq1 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p1) (const₁ 1)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p1) (const₁ 1) st)
      (eqTrans (eqCong₂ eqb hL1 (const₁_eq 1 st)) (eqb_self (numeral 1))))
  let hEq2 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p2) (const₁ 2)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p2) (const₁ 2) st)
      (eqTrans (eqCong₂ eqb hL2 (const₁_eq 2 st)) (eqb_self (numeral 2))))
  let hEq3 : Deriv (.imp P (.eq (.ap₁ (.C eqb (covLookup p3) (const₁ 2)) st) (numeral 1))) :=
    impLift P (eqTrans (.ax_C eqb (covLookup p3) (const₁ 2) st)
      (eqTrans (eqCong₂ eqb hL3 (const₁_eq 2 st)) (eqb_self (numeral 2))))
  let hChk := imp_and₁_one _ _ hEq1 (imp_and₁_one _ _ hEq2 hEq3)
  let hBr := .mp (imp_ifZero₁_succ _ .o (const₁ 2) (w := .O) hChk) (eqRefl .O)
  eqTrans (eqTrans (eqTrans hUnf hSw) hBr) (const₁_eq 2 st)

private def isFun_atom (tag val : ℕ)
    (hfind : [(tagS, ifZero₁ stPay (const₁ 1) .o), (tagO, ifZero₁ stPay (const₁ 1) .o),
              (tagU, ifZero₁ stPay (const₁ 1) .o),
              (tagC, ifZero₁ (and₁ (.C eqb (covLookup (comp₁ fst stPay)) (const₁ 2))
                (and₁ (.C eqb (covLookup (comp₁ fst (comp₁ snd stPay))) (const₁ 1))
                      (.C eqb (covLookup (comp₁ snd (comp₁ snd stPay))) (const₁ 1))))
                .o (const₁ 1)),
              (tagV, ifZero₁ stPay (const₁ 2) .o),
              (tagR, ifZero₁ (and₁ (.C eqb (covLookup (comp₁ fst stPay)) (const₁ 1))
                (and₁ (.C eqb (covLookup (comp₁ fst (comp₁ snd stPay))) (const₁ 2))
                      (.C eqb (covLookup (comp₁ snd (comp₁ snd stPay))) (const₁ 2))))
                .o (const₁ 2))].find? (fun p ↦ decide (tag = p.1)) =
      some (tag, ifZero₁ stPay (const₁ val) .o)) :
    Deriv (.eq (.ap₁ isFun (.ap₂ pair (numeral tag) .O)) (numeral val)) :=
  let j := Term.ap₂ cantorJ (numeral tag) .O
  let st := Term.ap₂ (covState .o isFunStep) .O j
  let hUnf := eqTrans (cov₁_eq .o isFunStep (.ap₂ pair (numeral tag) .O))
    (cov_pair .o isFunStep .O (numeral tag) .O)
  let hTag := stTag_covState_cantorJ .o isFunStep .O (numeral tag) .O
  let hPay := stPay_covState_cantorJ .o isFunStep .O (numeral tag) .O
  let hSw := switch₁_eq stTag .o _ hTag hfind
  let hBr := .mp (imp_ifZero₁_zero stPay (const₁ val) .o (impLift (.eq .O .O) hPay)) (eqRefl .O)
  eqTrans (eqTrans (eqTrans hUnf hSw) hBr) (const₁_eq val st)

mutual
  /-- Internal completeness of `isFun` on `Fun₁`: `⊢ isFun(codeFun₁ f) = 1`. -/
  def isFun_codeFun₁ : (f : Fun₁) → Deriv (.eq (.ap₁ isFun (codeFun₁ f)) (numeral 1))
    | .s => isFun_atom tagS 1 rfl
    | .o => isFun_atom tagO 1 rfl
    | .u => isFun_atom tagU 1 rfl
    | .C g f₁ f₂ => isFun_C (isFun_codeFun₂ g) (isFun_codeFun₁ f₁) (isFun_codeFun₁ f₂)

  /-- Internal completeness of `isFun` on `Fun₂`: `⊢ isFun(codeFun₂ g) = 2`. -/
  def isFun_codeFun₂ : (g : Fun₂) → Deriv (.eq (.ap₁ isFun (codeFun₂ g)) (numeral 2))
    | .v => isFun_atom tagV 2 rfl
    | .R f g₁ g₂ => isFun_R (isFun_codeFun₁ f) (isFun_codeFun₂ g₁) (isFun_codeFun₂ g₂)
end

/-- Internal completeness of `isFun₁`: `⊢ isFun₁(codeFun₁ f) = 1`. -/
def isFun₁_codeFun₁ (f : Fun₁) : Deriv (.eq (.ap₁ isFun₁ (codeFun₁ f)) (numeral 1)) :=
  eqTrans (.ax_C eqb isFun (const₁ 1) (codeFun₁ f))
    (eqTrans (eqCong₂ eqb (isFun_codeFun₁ f) (const₁_eq 1 (codeFun₁ f))) (eqb_self (numeral 1)))

/-- Internal completeness of `isFun₂`: `⊢ isFun₂(codeFun₂ g) = 1`. -/
def isFun₂_codeFun₂ (g : Fun₂) : Deriv (.eq (.ap₁ isFun₂ (codeFun₂ g)) (numeral 1)) :=
  eqTrans (.ax_C eqb isFun (const₁ 2) (codeFun₂ g))
    (eqTrans (eqCong₂ eqb (isFun_codeFun₂ g) (const₁_eq 2 (codeFun₂ g))) (eqb_self (numeral 2)))

private theorem eval₁_fst_le (x : ℕ) : eval₁ fst x ≤ x := by
  cases x with
  | zero => simp only [eval₁_fst_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_fst_lt (Nat.succ_pos _))

private theorem eval₁_snd_le (x : ℕ) : eval₁ snd x ≤ x := by
  cases x with
  | zero => simp only [eval₁_snd_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_snd_lt (Nat.succ_pos _))

private theorem eval₁_isFun_succ_unfold (m : ℕ) :
    eval₁ isFun (m + 1) =
      if eval₁ fst (m + 1) = tagS then (if eval₁ snd (m + 1) = 0 then 1 else 0)
      else if eval₁ fst (m + 1) = tagO then (if eval₁ snd (m + 1) = 0 then 1 else 0)
      else if eval₁ fst (m + 1) = tagU then (if eval₁ snd (m + 1) = 0 then 1 else 0)
      else if eval₁ fst (m + 1) = tagC then
        (if (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 2 then 1 else 0) *
            ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1 then 1 else 0) *
             (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1 then 1 else 0)) = 0
          then 0 else 1)
      else if eval₁ fst (m + 1) = tagV then (if eval₁ snd (m + 1) = 0 then 2 else 0)
      else if eval₁ fst (m + 1) = tagR then
        (if (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 1 then 1 else 0) *
            ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 2 then 1 else 0) *
             (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 2 then 1 else 0)) = 0
          then 0 else 2)
      else 0 := by
  have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
  have h1Lt : eval₁ fst (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_fst_le (eval₁ snd (m + 1)); omega
  have h2Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_fst_le (eval₁ snd (eval₁ snd (m + 1)))
    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
  have h3Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_snd_le (eval₁ snd (eval₁ snd (m + 1)))
    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
  have hL1 : eval₁ (covLookup (comp₁ fst stPay)) (eval₂ (covState .o isFunStep) 0 m) =
      eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) := by
    rw [eval₁_covLookup_covState .o isFunStep (comp₁ fst stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h1Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isFun, eval₁_cov₁]
  have hL2 : eval₁ (covLookup (comp₁ fst (comp₁ snd stPay))) (eval₂ (covState .o isFunStep) 0 m) =
      eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) := by
    rw [eval₁_covLookup_covState .o isFunStep (comp₁ fst (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h2Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isFun, eval₁_cov₁]
  have hL3 : eval₁ (covLookup (comp₁ snd (comp₁ snd stPay))) (eval₂ (covState .o isFunStep) 0 m) =
      eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) := by
    rw [eval₁_covLookup_covState .o isFunStep (comp₁ snd (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h3Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isFun, eval₁_cov₁]
  have hMain : eval₁ isFun (m + 1) = eval₁ isFunStep (eval₂ (covState .o isFunStep) 0 m) := by
    simp only [isFun, eval₁_cov₁, eval₂_cov_succ]
  rw [hMain]
  have hTag : eval₁ stTag (eval₂ (covState .o isFunStep) 0 m) = eval₁ fst (m + 1) :=
    eval₁_stTag_covState .o isFunStep 0 m
  have hPay : eval₁ stPay (eval₂ (covState .o isFunStep) 0 m) = eval₁ snd (m + 1) :=
    eval₁_stPay_covState .o isFunStep 0 m
  generalize eval₂ (covState .o isFunStep) 0 m = st at hTag hPay hL1 hL2 hL3 ⊢
  simp only [isFunStep, eval₁_switch₁_cons, eval₁_switch₁_nil, hTag, eval₁_ifZero₁,
    hPay, eval₁_const₁, eval₁_and₁, eval₁, eval₂_eqb, hL1, hL2, hL3]

private theorem strongRec_zero_succ {P : ℕ → Prop} (n : ℕ) (h0 : P 0)
    (hS : ∀ m, (∀ k < m + 1, P k) →
      eval₂ pair (eval₁ fst (m + 1)) (eval₁ snd (m + 1)) = m + 1 →
      eval₁ snd (m + 1) < m + 1 → P (m + 1)) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      exact hS m ih (eval₂_pair_fst_snd (Nat.succ_pos m)) (eval₁_snd_lt (Nat.succ_pos m))

/-- Exact standard-model characterization of `isFun` (`1` iff `encFun₁`, `2` iff `encFun₂`). -/
theorem eval₁_isFun_spec (n : ℕ) :
    (eval₁ isFun n = 1 ↔ ∃ f : Fun₁, n = encFun₁ f) ∧
    (eval₁ isFun n = 2 ↔ ∃ g : Fun₂, n = encFun₂ g) := by
  refine strongRec_zero_succ (P := fun n ↦
    (eval₁ isFun n = 1 ↔ ∃ f : Fun₁, n = encFun₁ f) ∧
    (eval₁ isFun n = 2 ↔ ∃ g : Fun₂, n = encFun₂ g)) n ?_ (fun m ih hPairEq hPayLt ↦ ?_)
  · constructor
    · constructor
      · intro h; simp only [isFun, eval₁_cov₁, eval₂_cov_zero, eval₁] at h; omega
      · rintro ⟨f, hf⟩; cases f <;> simp only [encFun₁, eval₂_pair] at hf <;> omega
    · constructor
      · intro h; simp only [isFun, eval₁_cov₁, eval₂_cov_zero, eval₁] at h; omega
      · rintro ⟨g, hg⟩; cases g <;> simp only [encFun₂, eval₂_pair] at hg <;> omega
  ·   have hU := eval₁_isFun_succ_unfold m
      constructor
      · constructor
        · intro h1
          rw [hU] at h1
          by_cases hS : eval₁ fst (m + 1) = tagS
          · simp only [hS, ↓reduceIte] at h1
            split at h1
            · next hp => exact ⟨.s, by simpa only [encFun₁, ← hS, ← hp] using hPairEq.symm⟩
            · omega
          · simp only [hS, ↓reduceIte] at h1
            by_cases hO : eval₁ fst (m + 1) = tagO
            · simp only [hO, ↓reduceIte] at h1
              split at h1
              · next hp => exact ⟨.o, by simpa only [encFun₁, ← hO, ← hp] using hPairEq.symm⟩
              · omega
            · simp only [hO, ↓reduceIte] at h1
              by_cases hU' : eval₁ fst (m + 1) = tagU
              · simp only [hU', ↓reduceIte] at h1
                split at h1
                · next hp => exact ⟨.u, by simpa only [encFun₁, ← hU', ← hp] using hPairEq.symm⟩
                · omega
              · simp only [hU', ↓reduceIte] at h1
                by_cases hC : eval₁ fst (m + 1) = tagC
                · simp only [hC, ↓reduceIte] at h1
                  have hne :
                      (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 2 then 1 else 0) *
                      ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1
                          then 1 else 0) *
                       (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1
                          then 1 else 0)) ≠ 0 := by
                    intro hz; simp only [hz, ↓reduceIte] at h1; omega
                  have hg1 : eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 2 := by
                    by_cases hc : eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 2
                    · exact hc
                    · simp only [hc, ↓reduceIte, Nat.zero_mul] at hne; exact absurd rfl hne
                  have hf1 : eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1 := by
                    by_cases hc : eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1
                    · exact hc
                    · simp only [hc, ↓reduceIte, Nat.zero_mul, Nat.mul_zero] at hne
                      exact absurd rfl hne
                  have hf2 : eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1 := by
                    by_cases hc : eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1
                    · exact hc
                    · simp only [hc, ↓reduceIte, Nat.mul_zero] at hne; exact absurd rfl hne
                  have h1Lt : eval₁ fst (eval₁ snd (m + 1)) < m + 1 := by
                    have := eval₁_fst_le (eval₁ snd (m + 1)); omega
                  have h2Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                    have := eval₁_fst_le (eval₁ snd (eval₁ snd (m + 1)))
                    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
                  have h3Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                    have := eval₁_snd_le (eval₁ snd (eval₁ snd (m + 1)))
                    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
                  rcases (ih _ h1Lt).2.1 hg1 with ⟨g, hg⟩
                  rcases (ih _ h2Lt).1.1 hf1 with ⟨f₁, hf₁⟩
                  rcases (ih _ h3Lt).1.1 hf2 with ⟨f₂, hf₂⟩
                  have hPayPos : 0 < eval₁ snd (m + 1) := by
                    by_cases hp0 : eval₁ snd (m + 1) = 0
                    · rw [hp0, eval₁_fst_zero] at hg
                      cases g <;> simp only [encFun₂, eval₂_pair] at hg <;> omega
                    · omega
                  have hSndPos : 0 < eval₁ snd (eval₁ snd (m + 1)) := by
                    by_cases hs0 : eval₁ snd (eval₁ snd (m + 1)) = 0
                    · rw [hs0, eval₁_fst_zero] at hf₁
                      cases f₁ <;> simp only [encFun₁, eval₂_pair] at hf₁ <;> omega
                    · omega
                  refine ⟨.C g f₁ f₂, ?_⟩
                  have hEq := hPairEq.symm
                  rw [hC, ← eval₂_pair_fst_snd hPayPos, ← eval₂_pair_fst_snd hSndPos,
                    hg, hf₁, hf₂] at hEq
                  exact hEq
                · simp only [hC, ↓reduceIte] at h1
                  by_cases hV : eval₁ fst (m + 1) = tagV
                  · simp only [hV, ↓reduceIte] at h1
                    split at h1 <;> omega
                  · simp only [hV, ↓reduceIte] at h1
                    by_cases hR : eval₁ fst (m + 1) = tagR
                    · simp only [hR, ↓reduceIte] at h1
                      by_cases hz :
                          (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 1 then 1 else 0) *
                          ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 2
                              then 1 else 0) *
                           (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 2
                              then 1 else 0)) = 0
                      · simp only [hz, ↓reduceIte] at h1; omega
                      · simp only [hz, ↓reduceIte] at h1; omega
                    · simp only [hR, ↓reduceIte] at h1; omega
        · rintro ⟨f, hf⟩
          rw [hf]
          have h := bra_sound (isFun_codeFun₁ f) (fun _ ↦ 0)
          have hEq := bra_sound (codeFun₁_eq_numeral f) (fun _ ↦ 0)
          simp only [evalFormula_eq, evalTerm_ap₁, evalTerm_numeral] at h hEq
          rwa [hEq] at h
      · constructor
        · intro h2
          rw [hU] at h2
          by_cases hS : eval₁ fst (m + 1) = tagS
          · simp only [hS, ↓reduceIte] at h2; split at h2 <;> omega
          · simp only [hS, ↓reduceIte] at h2
            by_cases hO : eval₁ fst (m + 1) = tagO
            · simp only [hO, ↓reduceIte] at h2; split at h2 <;> omega
            · simp only [hO, ↓reduceIte] at h2
              by_cases hU' : eval₁ fst (m + 1) = tagU
              · simp only [hU', ↓reduceIte] at h2; split at h2 <;> omega
              · simp only [hU', ↓reduceIte] at h2
                by_cases hC : eval₁ fst (m + 1) = tagC
                · simp only [hC, ↓reduceIte] at h2
                  by_cases hz :
                      (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 2 then 1 else 0) *
                      ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1
                          then 1 else 0) *
                       (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1
                          then 1 else 0)) = 0
                  · simp only [hz, ↓reduceIte] at h2; omega
                  · simp only [hz, ↓reduceIte] at h2; omega
                · simp only [hC, ↓reduceIte] at h2
                  by_cases hV : eval₁ fst (m + 1) = tagV
                  · simp only [hV, ↓reduceIte] at h2
                    split at h2
                    · next hp => exact ⟨.v, by simpa only [encFun₂, ← hV, ← hp] using hPairEq.symm⟩
                    · omega
                  · simp only [hV, ↓reduceIte] at h2
                    by_cases hR : eval₁ fst (m + 1) = tagR
                    · simp only [hR, ↓reduceIte] at h2
                      have hne :
                          (if eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 1 then 1 else 0) *
                          ((if eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 2
                              then 1 else 0) *
                           (if eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 2
                              then 1 else 0)) ≠ 0 := by
                        intro hz; simp only [hz, ↓reduceIte] at h2; omega
                      have hf : eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 1 := by
                        by_cases hc : eval₁ isFun (eval₁ fst (eval₁ snd (m + 1))) = 1
                        · exact hc
                        · simp only [hc, ↓reduceIte, Nat.zero_mul] at hne; exact absurd rfl hne
                      have hg1 : eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 2 := by
                        by_cases hc : eval₁ isFun (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 2
                        · exact hc
                        · simp only [hc, ↓reduceIte, Nat.zero_mul, Nat.mul_zero] at hne
                          exact absurd rfl hne
                      have hg2 : eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 2 := by
                        by_cases hc : eval₁ isFun (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 2
                        · exact hc
                        · simp only [hc, ↓reduceIte, Nat.mul_zero] at hne; exact absurd rfl hne
                      have h1Lt : eval₁ fst (eval₁ snd (m + 1)) < m + 1 := by
                        have := eval₁_fst_le (eval₁ snd (m + 1)); omega
                      have h2Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                        have := eval₁_fst_le (eval₁ snd (eval₁ snd (m + 1)))
                        have := eval₁_snd_le (eval₁ snd (m + 1)); omega
                      have h3Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                        have := eval₁_snd_le (eval₁ snd (eval₁ snd (m + 1)))
                        have := eval₁_snd_le (eval₁ snd (m + 1)); omega
                      rcases (ih _ h1Lt).1.1 hf with ⟨f, hf'⟩
                      rcases (ih _ h2Lt).2.1 hg1 with ⟨g₁, hg₁'⟩
                      rcases (ih _ h3Lt).2.1 hg2 with ⟨g₂, hg₂'⟩
                      have hPayPos : 0 < eval₁ snd (m + 1) := by
                        by_cases hp0 : eval₁ snd (m + 1) = 0
                        · rw [hp0, eval₁_fst_zero] at hf'
                          cases f <;> simp only [encFun₁, eval₂_pair] at hf' <;> omega
                        · omega
                      have hSndPos : 0 < eval₁ snd (eval₁ snd (m + 1)) := by
                        by_cases hs0 : eval₁ snd (eval₁ snd (m + 1)) = 0
                        · rw [hs0, eval₁_fst_zero] at hg₁'
                          cases g₁ <;> simp only [encFun₂, eval₂_pair] at hg₁' <;> omega
                        · omega
                      refine ⟨.R f g₁ g₂, ?_⟩
                      have hEq := hPairEq.symm
                      rw [hR, ← eval₂_pair_fst_snd hPayPos, ← eval₂_pair_fst_snd hSndPos,
                        hf', hg₁', hg₂'] at hEq
                      exact hEq
                    · simp only [hR, ↓reduceIte] at h2; omega
        · rintro ⟨g, hg⟩
          rw [hg]
          have h := bra_sound (isFun_codeFun₂ g) (fun _ ↦ 0)
          have hEq := bra_sound (codeFun₂_eq_numeral g) (fun _ ↦ 0)
          simp only [evalFormula_eq, evalTerm_ap₁, evalTerm_numeral] at h hEq
          rwa [hEq] at h

/-- Exact standard-model characterization of `isFun₁`. -/
theorem eval₁_isFun₁_eq_one_iff (n : ℕ) : eval₁ isFun₁ n = 1 ↔ ∃ f : Fun₁, n = encFun₁ f := by
  simp only [isFun₁, eval₁, eval₂_eqb, eval₁_const₁]
  constructor
  · intro h
    by_cases h1 : eval₁ isFun n = 1
    · exact (eval₁_isFun_spec n).1.1 h1
    · simp only [h1, ↓reduceIte] at h; omega
  · intro h
    rw [(eval₁_isFun_spec n).1.2 h]
    simp only [↓reduceIte]

/-- Exact standard-model characterization of `isFun₂`. -/
theorem eval₁_isFun₂_eq_one_iff (n : ℕ) : eval₁ isFun₂ n = 1 ↔ ∃ g : Fun₂, n = encFun₂ g := by
  simp only [isFun₂, eval₁, eval₂_eqb, eval₁_const₁]
  constructor
  · intro h
    by_cases h2 : eval₁ isFun n = 2
    · exact (eval₁_isFun_spec n).2.1 h2
    · simp only [h2, ↓reduceIte] at h; omega
  · intro h
    rw [(eval₁_isFun_spec n).2.2 h]
    simp only [↓reduceIte]

/-! ### Internal term recognizer `isTerm` -/

/-- Internal positivity of `pair`: `⊢ isPos(pair(x, y)) = numeral 1`. -/
def isPos_pair (x y : Term) : Deriv (.eq (.ap₁ isPos (.ap₂ pair x y)) (numeral 1)) :=
  eqTrans (eqCong₁ isPos (pair_eq_succ x y)) (isPos_succ (.ap₂ cantorJ x y))

/-- Step function for `isTerm`: returns `1` on valid `Term` codes, `0` otherwise. -/
@[expose] def isTermStep : Fun₁ :=
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let p21 := comp₁ fst p2
  let p22 := comp₁ snd p2
  switch₁ stTag .o
    [ (tagVar, const₁ 1),
      (tagAp1, and₁ (comp₁ isFun₁ p1) (covLookup p2)),
      (tagAp2, and₁ (comp₁ isFun₂ p1)
        (and₁ (comp₁ isPos p2) (and₁ (covLookup p21) (covLookup p22)))) ]

/-- Internal recognizer for valid `Term` codes (`1` if valid, `0` otherwise). -/
@[expose] def isTerm : Fun₁ := cov₁ (const₁ 1) isTermStep

/-- Internal closure `⊢ isTerm(O) = 1`. -/
def isTerm_O : Deriv (.eq (.ap₁ isTerm .O) (numeral 1)) :=
  eqTrans (cov₁_eq (const₁ 1) isTermStep .O)
    (eqTrans (cov_zero (const₁ 1) isTermStep .O) (const₁_eq 1 .O))

/-- Internal closure `⊢ isTerm(⟨tagVar, k⟩) = 1`. -/
def isTerm_var (k : Term) : Deriv (.eq (.ap₁ isTerm (.ap₂ pair (numeral tagVar) k)) (numeral 1)) :=
  let j := Term.ap₂ cantorJ (numeral tagVar) k
  let st := Term.ap₂ (covState (const₁ 1) isTermStep) .O j
  let hUnf := eqTrans (cov₁_eq (const₁ 1) isTermStep (.ap₂ pair (numeral tagVar) k))
    (cov_pair (const₁ 1) isTermStep .O (numeral tagVar) k)
  let hTag := stTag_covState_cantorJ (const₁ 1) isTermStep .O (numeral tagVar) k
  let hSw := switch₁_eq stTag .o _ hTag rfl
  eqTrans (eqTrans hUnf hSw) (const₁_eq 1 st)

/-- Internal closure `isTerm(⟨tagAp1, ⟨f, t⟩⟩) = 1` under `isFun₁(f) = 1` and `isTerm(t) = 1`. -/
def imp_isTerm_ap₁ {P : Formula} {f t : Term}
    (hf : Deriv (.imp P (.eq (.ap₁ isFun₁ f) (numeral 1))))
    (ht : Deriv (.imp P (.eq (.ap₁ isTerm t) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ isTerm (.ap₂ pair (numeral tagAp1) (.ap₂ pair f t))) (numeral 1))) :=
  let pay := Term.ap₂ pair f t
  let j := Term.ap₂ cantorJ (numeral tagAp1) pay
  let st := Term.ap₂ (covState (const₁ 1) isTermStep) .O j
  let hUnf := impLift P (eqTrans (cov₁_eq (const₁ 1) isTermStep (.ap₂ pair (numeral tagAp1) pay))
    (cov_pair (const₁ 1) isTermStep .O (numeral tagAp1) pay))
  let hTag := stTag_covState_cantorJ (const₁ 1) isTermStep .O (numeral tagAp1) pay
  let hPay := stPay_covState_cantorJ (const₁ 1) isTermStep .O (numeral tagAp1) pay
  let hSw := impLift P (switch₁_eq stTag .o _ hTag rfl)
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let hp1 : Deriv (.eq (.ap₁ p1 st) f) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair f t))
  let hp2 : Deriv (.eq (.ap₁ p2 st) t) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair f t))
  let hLe2 := le_trans_deriv (le_pair_right f t) (sub_right_cantorJ (numeral tagAp1) pay)
  let hF1 : Deriv (.imp P (.eq (.ap₁ (comp₁ isFun₁ p1) st) (numeral 1))) :=
    impEqTrans (impLift P (eqTrans (comp₁_eq isFun₁ p1 st) (eqCong₁ isFun₁ hp1))) hf
  let hT1 : Deriv (.imp P (.eq (.ap₁ (covLookup p2) st) (numeral 1))) :=
    impEqTrans (impLift P (eqTrans (covLookup_eq (const₁ 1) isTermStep p2 hp2 hLe2)
      (eqSymm (cov₁_eq (const₁ 1) isTermStep t)))) ht
  impEqTrans (impEqTrans hUnf hSw) (imp_and₁_one (comp₁ isFun₁ p1) (covLookup p2) hF1 hT1)

/-- Unconditional `isTerm` closure on `ap₁`. -/
def isTerm_ap₁ {f t : Term}
    (hf : Deriv (.eq (.ap₁ isFun₁ f) (numeral 1)))
    (ht : Deriv (.eq (.ap₁ isTerm t) (numeral 1))) :
    Deriv (.eq (.ap₁ isTerm (.ap₂ pair (numeral tagAp1) (.ap₂ pair f t))) (numeral 1)) :=
  .mp (imp_isTerm_ap₁ (impLift (.eq .O .O) hf) (impLift (.eq .O .O) ht)) (eqRefl .O)

/-- Internal closure `isTerm(⟨tagAp2, ⟨g, ⟨t₁, t₂⟩⟩⟩) = 1`. -/
def imp_isTerm_ap₂ {P : Formula} {g t₁ t₂ : Term}
    (hg : Deriv (.imp P (.eq (.ap₁ isFun₂ g) (numeral 1))))
    (h₁ : Deriv (.imp P (.eq (.ap₁ isTerm t₁) (numeral 1))))
    (h₂ : Deriv (.imp P (.eq (.ap₁ isTerm t₂) (numeral 1)))) :
    Deriv (.imp P (.eq (.ap₁ isTerm (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair t₁ t₂))))
      (numeral 1))) :=
  let pay := Term.ap₂ pair g (.ap₂ pair t₁ t₂)
  let j := Term.ap₂ cantorJ (numeral tagAp2) pay
  let st := Term.ap₂ (covState (const₁ 1) isTermStep) .O j
  let hUnf := impLift P (eqTrans (cov₁_eq (const₁ 1) isTermStep (.ap₂ pair (numeral tagAp2) pay))
    (cov_pair (const₁ 1) isTermStep .O (numeral tagAp2) pay))
  let hTag := stTag_covState_cantorJ (const₁ 1) isTermStep .O (numeral tagAp2) pay
  let hPay := stPay_covState_cantorJ (const₁ 1) isTermStep .O (numeral tagAp2) pay
  let hSw := impLift P (switch₁_eq stTag .o _ hTag rfl)
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let p21 := comp₁ fst p2
  let p22 := comp₁ snd p2
  let hp1 : Deriv (.eq (.ap₁ p1 st) g) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair g _))
  let hp2 : Deriv (.eq (.ap₁ p2 st) (.ap₂ pair t₁ t₂)) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair g _))
  let hp21 : Deriv (.eq (.ap₁ p21 st) t₁) :=
    eqTrans (comp₁_eq fst p2 st) (eqTrans (eqCong₁ fst hp2) (fst_pair t₁ t₂))
  let hp22 : Deriv (.eq (.ap₁ p22 st) t₂) :=
    eqTrans (comp₁_eq snd p2 st) (eqTrans (eqCong₁ snd hp2) (snd_pair t₁ t₂))
  let hLePay := sub_right_cantorJ (numeral tagAp2) pay
  let hLe2 := le_trans_deriv (le_pair_right g (.ap₂ pair t₁ t₂)) hLePay
  let hLe21 := le_trans_deriv (le_pair_left t₁ t₂) hLe2
  let hLe22 := le_trans_deriv (le_pair_right t₁ t₂) hLe2
  let hG : Deriv (.imp P (.eq (.ap₁ (comp₁ isFun₂ p1) st) (numeral 1))) :=
    impEqTrans (impLift P (eqTrans (comp₁_eq isFun₂ p1 st) (eqCong₁ isFun₂ hp1))) hg
  let hPos2 : Deriv (.imp P (.eq (.ap₁ (comp₁ isPos p2) st) (numeral 1))) :=
    impLift P (eqTrans (comp₁_eq isPos p2 st) (eqTrans (eqCong₁ isPos hp2) (isPos_pair t₁ t₂)))
  let hT1 : Deriv (.imp P (.eq (.ap₁ (covLookup p21) st) (numeral 1))) :=
    impEqTrans (impLift P (eqTrans (covLookup_eq (const₁ 1) isTermStep p21 hp21 hLe21)
      (eqSymm (cov₁_eq (const₁ 1) isTermStep t₁)))) h₁
  let hT2 : Deriv (.imp P (.eq (.ap₁ (covLookup p22) st) (numeral 1))) :=
    impEqTrans (impLift P (eqTrans (covLookup_eq (const₁ 1) isTermStep p22 hp22 hLe22)
      (eqSymm (cov₁_eq (const₁ 1) isTermStep t₂)))) h₂
  impEqTrans (impEqTrans hUnf hSw)
    (imp_and₁_one _ _ hG (imp_and₁_one _ _ hPos2 (imp_and₁_one _ _ hT1 hT2)))

/-- Unconditional `isTerm` closure on `ap₂`. -/
def isTerm_ap₂ {g t₁ t₂ : Term}
    (hg : Deriv (.eq (.ap₁ isFun₂ g) (numeral 1)))
    (h₁ : Deriv (.eq (.ap₁ isTerm t₁) (numeral 1)))
    (h₂ : Deriv (.eq (.ap₁ isTerm t₂) (numeral 1))) :
    Deriv (.eq (.ap₁ isTerm (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair t₁ t₂))))
      (numeral 1)) :=
  .mp (imp_isTerm_ap₂ (impLift (.eq .O .O) hg) (impLift (.eq .O .O) h₁) (impLift (.eq .O .O) h₂))
    (eqRefl .O)

/-- Internal theorem: `⊢ isTerm(num(x)) = 1` for every term `x` (proved by internal induction). -/
def isTerm_num (x : Term) : Deriv (.eq (.ap₁ isTerm (.ap₁ num x)) (numeral 1)) :=
  let A : Formula := .eq (.ap₁ isTerm (.ap₁ num (.var 0))) (numeral 1)
  let hBase : Deriv (substF 0 .O A) := by
    simpa [A] using
      eqTrans (eqCong₁ isTerm num_at_O) isTerm_O
  let hStep : Deriv (.imp A (substF 0 (.ap₁ .s (.var 0)) A)) := by
    have h1 := impCong₁ isTerm (impLift A (num_at_S (.var 0)))
    have h2 := imp_isTerm_ap₁ (impLift A (isFun₁_codeFun₁ .s)) (impRefl A)
    simpa [A] using impEqTrans h1 h2
  by simpa [A] using
    Deriv.ruleInst 0 x (.ruleIndNat 0 hBase hStep)

/-- Internal completeness of `isTerm`: `⊢ isTerm(codeTerm t) = 1` for every `t : Term`. -/
def isTerm_codeTerm : (t : Term) → Deriv (.eq (.ap₁ isTerm (codeTerm t)) (numeral 1))
  | .O => isTerm_O
  | .var k => isTerm_var (numeral k)
  | .ap₁ f t => isTerm_ap₁ (isFun₁_codeFun₁ f) (isTerm_codeTerm t)
  | .ap₂ g t₁ t₂ => isTerm_ap₂ (isFun₂_codeFun₂ g) (isTerm_codeTerm t₁) (isTerm_codeTerm t₂)

/-- Standard-model unfolding of `isTerm` on positive codes `m + 1`. -/
theorem eval₁_isTerm_succ_unfold (m : ℕ) :
    eval₁ isTerm (m + 1) =
      if eval₁ fst (m + 1) = tagVar then 1
      else if eval₁ fst (m + 1) = tagAp1 then
        eval₁ isFun₁ (eval₁ fst (eval₁ snd (m + 1))) * eval₁ isTerm (eval₁ snd (eval₁ snd (m + 1)))
      else if eval₁ fst (m + 1) = tagAp2 then
        eval₁ isFun₂ (eval₁ fst (eval₁ snd (m + 1))) *
          (eval₁ isPos (eval₁ snd (eval₁ snd (m + 1))) *
            (eval₁ isTerm (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) *
             eval₁ isTerm (eval₁ snd (eval₁ snd (eval₁ snd (m + 1))))))
      else 0 := by
  have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
  have hSndLt : eval₁ snd (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
  have h21Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_fst_le (eval₁ snd (eval₁ snd (m + 1))); omega
  have h22Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) ≤ m := by
    have := eval₁_snd_le (eval₁ snd (eval₁ snd (m + 1))); omega
  have hL2 : eval₁ (covLookup (comp₁ snd stPay)) (eval₂ (covState (const₁ 1) isTermStep) 0 m) =
      eval₁ isTerm (eval₁ snd (eval₁ snd (m + 1))) := by
    rw [eval₁_covLookup_covState (const₁ 1) isTermStep (comp₁ snd stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using hSndLt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isTerm, eval₁_cov₁]
  have hL21 : eval₁ (covLookup (comp₁ fst (comp₁ snd stPay)))
      (eval₂ (covState (const₁ 1) isTermStep) 0 m) =
      eval₁ isTerm (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) := by
    rw [eval₁_covLookup_covState (const₁ 1) isTermStep (comp₁ fst (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h21Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isTerm, eval₁_cov₁]
  have hL22 : eval₁ (covLookup (comp₁ snd (comp₁ snd stPay)))
      (eval₂ (covState (const₁ 1) isTermStep) 0 m) =
      eval₁ isTerm (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) := by
    rw [eval₁_covLookup_covState (const₁ 1) isTermStep (comp₁ snd (comp₁ snd stPay)) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h22Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isTerm, eval₁_cov₁]
  have hMain : eval₁ isTerm (m + 1) =
      eval₁ isTermStep (eval₂ (covState (const₁ 1) isTermStep) 0 m) := by
    simp only [isTerm, eval₁_cov₁, eval₂_cov_succ]
  rw [hMain]
  have hTag : eval₁ stTag (eval₂ (covState (const₁ 1) isTermStep) 0 m) = eval₁ fst (m + 1) :=
    eval₁_stTag_covState (const₁ 1) isTermStep 0 m
  have hPay : eval₁ stPay (eval₂ (covState (const₁ 1) isTermStep) 0 m) = eval₁ snd (m + 1) :=
    eval₁_stPay_covState (const₁ 1) isTermStep 0 m
  generalize eval₂ (covState (const₁ 1) isTermStep) 0 m = st at hTag hPay hL2 hL21 hL22 ⊢
  simp only [isTermStep, eval₁_switch₁_cons, eval₁_switch₁_nil, hTag, eval₁_const₁,
    eval₁_and₁, eval₁_comp₁, hPay, eval₁, hL2, hL21, hL22]

/-- Exact standard-model characterization of `isTerm`. -/
theorem eval₁_isTerm_eq_one_iff (n : ℕ) : eval₁ isTerm n = 1 ↔ ∃ t : Term, n = encTerm t := by
  refine strongRec_zero_succ (P := fun n ↦ eval₁ isTerm n = 1 ↔ ∃ t : Term, n = encTerm t)
    n ?_ (fun m ih hPairEq hPayLt ↦ ?_)
  · constructor
    · intro _; exact ⟨.O, rfl⟩
    · intro _; simp only [isTerm, eval₁_cov₁, eval₂_cov_zero, eval₁_const₁]
  ·   constructor
      · intro h1
        rw [eval₁_isTerm_succ_unfold m] at h1
        split at h1
        · next hV =>
          exact ⟨.var (eval₁ snd (m + 1)), by simpa only [encTerm, ← hV] using hPairEq.symm⟩
        · split at h1
          · next hA1 =>
            have hf1 : eval₁ isFun₁ (eval₁ fst (eval₁ snd (m + 1))) = 1 :=
              Nat.eq_one_of_mul_eq_one_right h1
            have ht1 : eval₁ isTerm (eval₁ snd (eval₁ snd (m + 1))) = 1 :=
              Nat.eq_one_of_mul_eq_one_left h1
            have hSndLt : eval₁ snd (eval₁ snd (m + 1)) < m + 1 := by
              have := eval₁_snd_le (eval₁ snd (m + 1)); omega
            rcases (eval₁_isFun₁_eq_one_iff _).1 hf1 with ⟨f, hf⟩
            rcases (ih _ hSndLt).1 ht1 with ⟨t, ht⟩
            have hPayPos : 0 < eval₁ snd (m + 1) := by
              by_cases hp0 : eval₁ snd (m + 1) = 0
              · rw [hp0, eval₁_fst_zero] at hf
                cases f <;> simp only [encFun₁, eval₂_pair] at hf <;> omega
              · omega
            refine ⟨.ap₁ f t, ?_⟩
            have hEq := hPairEq.symm
            rw [hA1, ← eval₂_pair_fst_snd hPayPos, hf, ht] at hEq
            exact hEq
          · split at h1
            · next hA2 =>
              have hg2 : eval₁ isFun₂ (eval₁ fst (eval₁ snd (m + 1))) = 1 :=
                Nat.eq_one_of_mul_eq_one_right h1
              have hR0 := Nat.eq_one_of_mul_eq_one_left h1
              have hPos2 : eval₁ isPos (eval₁ snd (eval₁ snd (m + 1))) = 1 :=
                Nat.eq_one_of_mul_eq_one_right hR0
              have hR := Nat.eq_one_of_mul_eq_one_left hR0
              have ht1 : eval₁ isTerm (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) = 1 :=
                Nat.eq_one_of_mul_eq_one_right hR
              have ht2 : eval₁ isTerm (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) = 1 :=
                Nat.eq_one_of_mul_eq_one_left hR
              have h21Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                have := eval₁_fst_le (eval₁ snd (eval₁ snd (m + 1)))
                have := eval₁_snd_le (eval₁ snd (m + 1)); omega
              have h22Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
                have := eval₁_snd_le (eval₁ snd (eval₁ snd (m + 1)))
                have := eval₁_snd_le (eval₁ snd (m + 1)); omega
              rcases (eval₁_isFun₂_eq_one_iff _).1 hg2 with ⟨g, hg⟩
              rcases (ih _ h21Lt).1 ht1 with ⟨t₁, ht₁⟩
              rcases (ih _ h22Lt).1 ht2 with ⟨t₂, ht₂⟩
              have hPayPos : 0 < eval₁ snd (m + 1) := by
                by_cases hp0 : eval₁ snd (m + 1) = 0
                · rw [hp0, eval₁_fst_zero] at hg
                  cases g <;> simp only [encFun₂, eval₂_pair] at hg <;> omega
                · omega
              have hSndPos : 0 < eval₁ snd (eval₁ snd (m + 1)) := by
                simp only [eval₁_isPos] at hPos2; split at hPos2 <;> omega
              refine ⟨.ap₂ g t₁ t₂, ?_⟩
              have hEq := hPairEq.symm
              rw [hA2, ← eval₂_pair_fst_snd hPayPos, ← eval₂_pair_fst_snd hSndPos,
                hg, ht₁, ht₂] at hEq
              exact hEq
            · omega
      · rintro ⟨t, ht⟩
        rw [ht]
        have h := bra_sound (isTerm_codeTerm t) (fun _ ↦ 0)
        have hEq := bra_sound (codeTerm_eq_numeral t) (fun _ ↦ 0)
        simp only [evalFormula_eq, evalTerm_ap₁, evalTerm_numeral] at h hEq
        rwa [hEq] at h

/-! ### Internal formula recognizer `isFormula` -/

/-- Step function for `isFormula`: returns `1` on valid `Formula` codes, `0` otherwise. -/
@[expose] def isFormulaStep : Fun₁ :=
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  switch₁ stTag .o
    [ (tagEq, and₁ (comp₁ isPos stPay) (and₁ (comp₁ isTerm p1) (comp₁ isTerm p2))),
      (tagNeg, covLookup stPay),
      (tagImp, and₁ (covLookup p1) (covLookup p2)) ]

/-- Internal recognizer for valid `Formula` codes (`1` if valid, `0` otherwise). -/
@[expose] def isFormula : Fun₁ := cov₁ .o isFormulaStep

/-- Internal closure of `isFormula` on `eq`. -/
def isFormula_eq {t₁ t₂ : Term}
    (h₁ : Deriv (.eq (.ap₁ isTerm t₁) (numeral 1)))
    (h₂ : Deriv (.eq (.ap₁ isTerm t₂) (numeral 1))) :
    Deriv (.eq (.ap₁ isFormula (.ap₂ pair (numeral tagEq) (.ap₂ pair t₁ t₂))) (numeral 1)) :=
  let pay := Term.ap₂ pair t₁ t₂
  let j := Term.ap₂ cantorJ (numeral tagEq) pay
  let st := Term.ap₂ (covState .o isFormulaStep) .O j
  let hUnf := eqTrans (cov₁_eq .o isFormulaStep (.ap₂ pair (numeral tagEq) pay))
    (cov_pair .o isFormulaStep .O (numeral tagEq) pay)
  let hTag := stTag_covState_cantorJ .o isFormulaStep .O (numeral tagEq) pay
  let hPay := stPay_covState_cantorJ .o isFormulaStep .O (numeral tagEq) pay
  let hSw := switch₁_eq stTag .o _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let P := Formula.eq .O .O
  let hPos : Deriv (.imp P (.eq (.ap₁ (comp₁ isPos stPay) st) (numeral 1))) :=
    impLift P (eqTrans (comp₁_eq isPos stPay st) (eqTrans (eqCong₁ isPos hPay) (isPos_pair t₁ t₂)))
  let hp1 : Deriv (.imp P (.eq (.ap₁ (comp₁ isTerm p1) st) (numeral 1))) :=
    impLift P (eqTrans (comp₁_eq isTerm p1 st)
      (eqTrans (eqCong₁ isTerm (eqTrans (comp₁_eq fst stPay st)
        (eqTrans (eqCong₁ fst hPay) (fst_pair t₁ t₂)))) h₁))
  let hp2 : Deriv (.imp P (.eq (.ap₁ (comp₁ isTerm p2) st) (numeral 1))) :=
    impLift P (eqTrans (comp₁_eq isTerm p2 st)
      (eqTrans (eqCong₁ isTerm (eqTrans (comp₁_eq snd stPay st)
        (eqTrans (eqCong₁ snd hPay) (snd_pair t₁ t₂)))) h₂))
  let hBody := .mp (imp_and₁_one _ _ hPos (imp_and₁_one _ _ hp1 hp2)) (eqRefl .O)
  eqTrans (eqTrans hUnf hSw) hBody

/-- Internal closure of `isFormula` on `neg`. -/
def isFormula_neg {A : Term} (hA : Deriv (.eq (.ap₁ isFormula A) (numeral 1))) :
    Deriv (.eq (.ap₁ isFormula (.ap₂ pair (numeral tagNeg) A)) (numeral 1)) :=
  let hUnf := eqTrans (cov₁_eq .o isFormulaStep (.ap₂ pair (numeral tagNeg) A))
    (cov_pair .o isFormulaStep .O (numeral tagNeg) A)
  let hTag := stTag_covState_cantorJ .o isFormulaStep .O (numeral tagNeg) A
  let hPay := stPay_covState_cantorJ .o isFormulaStep .O (numeral tagNeg) A
  let hSw := switch₁_eq stTag .o _ hTag rfl
  let hL := eqTrans (covLookup_eq .o isFormulaStep stPay hPay
    (sub_right_cantorJ (numeral tagNeg) A))
    (eqTrans (eqSymm (cov₁_eq .o isFormulaStep A)) hA)
  eqTrans (eqTrans hUnf hSw) hL

/-- Internal closure of `isFormula` on `imp`. -/
def isFormula_imp {A B : Term}
    (hA : Deriv (.eq (.ap₁ isFormula A) (numeral 1)))
    (hB : Deriv (.eq (.ap₁ isFormula B) (numeral 1))) :
    Deriv (.eq (.ap₁ isFormula (.ap₂ pair (numeral tagImp) (.ap₂ pair A B))) (numeral 1)) :=
  let pay := Term.ap₂ pair A B
  let j := Term.ap₂ cantorJ (numeral tagImp) pay
  let st := Term.ap₂ (covState .o isFormulaStep) .O j
  let hUnf := eqTrans (cov₁_eq .o isFormulaStep (.ap₂ pair (numeral tagImp) pay))
    (cov_pair .o isFormulaStep .O (numeral tagImp) pay)
  let hTag := stTag_covState_cantorJ .o isFormulaStep .O (numeral tagImp) pay
  let hPay := stPay_covState_cantorJ .o isFormulaStep .O (numeral tagImp) pay
  let hSw := switch₁_eq stTag .o _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let hp1 : Deriv (.eq (.ap₁ p1 st) A) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair A B))
  let hp2 : Deriv (.eq (.ap₁ p2 st) B) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair A B))
  let hLePay := sub_right_cantorJ (numeral tagImp) pay
  let hL1 := eqTrans (covLookup_eq .o isFormulaStep p1 hp1
    (le_trans_deriv (le_pair_left A B) hLePay))
    (eqTrans (eqSymm (cov₁_eq .o isFormulaStep A)) hA)
  let hL2 := eqTrans (covLookup_eq .o isFormulaStep p2 hp2
    (le_trans_deriv (le_pair_right A B) hLePay))
    (eqTrans (eqSymm (cov₁_eq .o isFormulaStep B)) hB)
  let P := Formula.eq .O .O
  let hBody := .mp (imp_and₁_one _ _ (impLift P hL1) (impLift P hL2)) (eqRefl .O)
  eqTrans (eqTrans hUnf hSw) hBody

/-- Internal completeness of `isFormula`: `⊢ isFormula(codeFormula A) = 1`. -/
def isFormula_codeFormula : (A : Formula) → Deriv (.eq (.ap₁ isFormula (codeFormula A)) (numeral 1))
  | .eq t₁ t₂ => isFormula_eq (isTerm_codeTerm t₁) (isTerm_codeTerm t₂)
  | .neg A => isFormula_neg (isFormula_codeFormula A)
  | .imp A B => isFormula_imp (isFormula_codeFormula A) (isFormula_codeFormula B)

/-- Standard-model unfolding of `isFormula` on positive codes `m + 1`. -/
theorem eval₁_isFormula_succ_unfold (m : ℕ) :
    eval₁ isFormula (m + 1) =
      if eval₁ fst (m + 1) = tagEq then
        eval₁ isPos (eval₁ snd (m + 1)) *
          (eval₁ isTerm (eval₁ fst (eval₁ snd (m + 1))) *
           eval₁ isTerm (eval₁ snd (eval₁ snd (m + 1))))
      else if eval₁ fst (m + 1) = tagNeg then
        eval₁ isFormula (eval₁ snd (m + 1))
      else if eval₁ fst (m + 1) = tagImp then
        eval₁ isFormula (eval₁ fst (eval₁ snd (m + 1))) *
          eval₁ isFormula (eval₁ snd (eval₁ snd (m + 1)))
      else 0 := by
  have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
  have h1Lt : eval₁ fst (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_fst_le (eval₁ snd (m + 1)); omega
  have h2Lt : eval₁ snd (eval₁ snd (m + 1)) ≤ m := by
    have := eval₁_snd_le (eval₁ snd (m + 1)); omega
  have hLP : eval₁ (covLookup stPay) (eval₂ (covState .o isFormulaStep) 0 m) =
      eval₁ isFormula (eval₁ snd (m + 1)) := by
    rw [eval₁_covLookup_covState .o isFormulaStep stPay 0 m
      (by simpa only [eval₁_stPay_covState] using Nat.le_of_lt_succ hPayLt)]
    simp only [eval₁_stPay_covState, isFormula, eval₁_cov₁]
  have hL1 : eval₁ (covLookup (comp₁ fst stPay)) (eval₂ (covState .o isFormulaStep) 0 m) =
      eval₁ isFormula (eval₁ fst (eval₁ snd (m + 1))) := by
    rw [eval₁_covLookup_covState .o isFormulaStep (comp₁ fst stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h1Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isFormula, eval₁_cov₁]
  have hL2 : eval₁ (covLookup (comp₁ snd stPay)) (eval₂ (covState .o isFormulaStep) 0 m) =
      eval₁ isFormula (eval₁ snd (eval₁ snd (m + 1))) := by
    rw [eval₁_covLookup_covState .o isFormulaStep (comp₁ snd stPay) 0 m
      (by simpa only [eval₁_comp₁, eval₁_stPay_covState] using h2Lt)]
    simp only [eval₁_comp₁, eval₁_stPay_covState, isFormula, eval₁_cov₁]
  have hMain : eval₁ isFormula (m + 1) =
      eval₁ isFormulaStep (eval₂ (covState .o isFormulaStep) 0 m) := by
    simp only [isFormula, eval₁_cov₁, eval₂_cov_succ]
  rw [hMain]
  have hTag : eval₁ stTag (eval₂ (covState .o isFormulaStep) 0 m) = eval₁ fst (m + 1) :=
    eval₁_stTag_covState .o isFormulaStep 0 m
  have hPay : eval₁ stPay (eval₂ (covState .o isFormulaStep) 0 m) = eval₁ snd (m + 1) :=
    eval₁_stPay_covState .o isFormulaStep 0 m
  generalize eval₂ (covState .o isFormulaStep) 0 m = st at hTag hPay hLP hL1 hL2 ⊢
  simp only [isFormulaStep, eval₁_switch₁_cons, eval₁_switch₁_nil, hTag, eval₁_and₁,
    eval₁_comp₁, hPay, eval₁, hLP, hL1, hL2]

/-- Exact standard-model characterization of `isFormula`. -/
theorem eval₁_isFormula_eq_one_iff (n : ℕ) :
    eval₁ isFormula n = 1 ↔ ∃ A : Formula, n = encFormula A := by
  refine strongRec_zero_succ (P := fun n ↦ eval₁ isFormula n = 1 ↔ ∃ A : Formula, n = encFormula A)
    n ?_ (fun m ih hPairEq hPayLt ↦ ?_)
  · constructor
    · intro h; simp only [isFormula, eval₁_cov₁, eval₂_cov_zero, eval₁] at h; omega
    · rintro ⟨A, hA⟩; cases A <;> simp only [encFormula, eval₂_pair] at hA <;> omega
  ·   constructor
      · intro h1
        rw [eval₁_isFormula_succ_unfold m] at h1
        split at h1
        · next hE =>
          have hPos : eval₁ isPos (eval₁ snd (m + 1)) = 1 := Nat.eq_one_of_mul_eq_one_right h1
          have hR := Nat.eq_one_of_mul_eq_one_left h1
          have ht1 : eval₁ isTerm (eval₁ fst (eval₁ snd (m + 1))) = 1 :=
            Nat.eq_one_of_mul_eq_one_right hR
          have ht2 : eval₁ isTerm (eval₁ snd (eval₁ snd (m + 1))) = 1 :=
            Nat.eq_one_of_mul_eq_one_left hR
          have hPayPos : 0 < eval₁ snd (m + 1) := by
            simp only [eval₁_isPos] at hPos; split at hPos <;> omega
          rcases (eval₁_isTerm_eq_one_iff _).1 ht1 with ⟨t₁, ht₁⟩
          rcases (eval₁_isTerm_eq_one_iff _).1 ht2 with ⟨t₂, ht₂⟩
          refine ⟨.eq t₁ t₂, ?_⟩
          have hEq := hPairEq.symm
          rw [hE, ← eval₂_pair_fst_snd hPayPos, ht₁, ht₂] at hEq
          exact hEq
        · split at h1
          · next hN =>
            rcases (ih _ hPayLt).1 h1 with ⟨A, hA'⟩
            refine ⟨.neg A, ?_⟩
            have hEq := hPairEq.symm
            rw [hN, hA'] at hEq
            exact hEq
          · split at h1
            · next hI =>
              have hA : eval₁ isFormula (eval₁ fst (eval₁ snd (m + 1))) = 1 :=
                Nat.eq_one_of_mul_eq_one_right h1
              have hB : eval₁ isFormula (eval₁ snd (eval₁ snd (m + 1))) = 1 :=
                Nat.eq_one_of_mul_eq_one_left h1
              have h1Lt : eval₁ fst (eval₁ snd (m + 1)) < m + 1 := by
                have := eval₁_fst_le (eval₁ snd (m + 1)); omega
              have h2Lt : eval₁ snd (eval₁ snd (m + 1)) < m + 1 := by
                have := eval₁_snd_le (eval₁ snd (m + 1)); omega
              rcases (ih _ h1Lt).1 hA with ⟨A, hA'⟩
              rcases (ih _ h2Lt).1 hB with ⟨B, hB'⟩
              have hPayPos : 0 < eval₁ snd (m + 1) := by
                by_cases hp0 : eval₁ snd (m + 1) = 0
                · rw [hp0, eval₁_fst_zero] at hA'
                  cases A <;> simp only [encFormula, eval₂_pair] at hA' <;> omega
                · omega
              refine ⟨.imp A B, ?_⟩
              have hEq := hPairEq.symm
              rw [hI, ← eval₂_pair_fst_snd hPayPos, hA', hB'] at hEq
              exact hEq
            · omega
      · rintro ⟨A, hA⟩
        rw [hA]
        have h := bra_sound (isFormula_codeFormula A) (fun _ ↦ 0)
        have hEq := bra_sound (codeFormula_eq_numeral A) (fun _ ↦ 0)
        simp only [evalFormula_eq, evalTerm_ap₁, evalTerm_numeral] at h hEq
        rwa [hEq] at h

/-- Standard-model evaluation of `codeSFun`. -/
theorem eval₁_codeSFun_eq (x : ℕ) : eval₁ codeSFun x = encFun₁ .s := by
  simp only [codeSFun, encFun₁, eval₁, eval₁_const₁]

/-- Gödel code of an equation. -/
theorem encFormula_eq (t₁ t₂ : Term) :
    encFormula (.eq t₁ t₂) = eval₂ pair tagEq (eval₂ pair (encTerm t₁) (encTerm t₂)) := rfl

/-- Gödel code of a negation. -/
theorem encFormula_neg (A : Formula) :
    encFormula (.neg A) = eval₂ pair tagNeg (encFormula A) := rfl

/-- Gödel code of an implication. -/
theorem encFormula_imp (A B : Formula) :
    encFormula (.imp A B) = eval₂ pair tagImp (eval₂ pair (encFormula A) (encFormula B)) := rfl

/-- Gödel code of `pTrue = (O = O)`. -/
theorem encFormula_pTrue : encFormula pTrue = eval₂ pair tagEq (eval₂ pair 0 0) := rfl

/-- Distinctness of equation and implication tags. -/
theorem tagEq_ne_tagImp : tagEq ≠ tagImp := by decide

/-- Distinctness of negation and implication tags. -/
theorem tagNeg_ne_tagImp : tagNeg ≠ tagImp := by decide

/-- Standard-model evaluation of `codeFalse`. -/
theorem evalTerm_codeFalse (ρ : ℕ → ℕ) : evalTerm ρ codeFalse = encFormula pFalse :=
  evalTerm_codeFormula ρ pFalse

/-- Standard-model evaluation of `isFun₁`. -/
theorem eval₁_isFun₁_eq (x : ℕ) : eval₁ isFun₁ x = if eval₁ isFun x = 1 then 1 else 0 := by
  simp only [isFun₁, eval₁, eval₂_eqb, eval₁_const₁]

/-- Standard-model evaluation of `isFun₂`. -/
theorem eval₁_isFun₂_eq (x : ℕ) : eval₁ isFun₂ x = if eval₁ isFun x = 2 then 1 else 0 := by
  simp only [isFun₂, eval₁, eval₂_eqb, eval₁_const₁]

/-- Standard-model evaluation of `isTerm` on `0`. -/
theorem eval₁_isTerm_zero : eval₁ isTerm 0 = 1 := by
  simp only [isTerm, eval₁_cov₁, eval₂_cov_zero, eval₁_const₁]

/-- Standard-model evaluation of `isFormula` on `0`. -/
theorem eval₁_isFormula_zero : eval₁ isFormula 0 = 0 := by
  simp only [isFormula, eval₁_cov₁, eval₂_cov_zero, eval₁]

end Papers.arxiv_2606_01898
