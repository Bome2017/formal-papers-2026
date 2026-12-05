module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073 (v1),
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04073.QuasiSelectionSemantics
public import Papers.arxiv_2602_04073.OrderSemantics

/-!
# Hilbert Systems for Quantified Conditional Logics

Formalizes Section 3 of Kocurek, Walsh, and Weiss (`arXiv:2602.04073v1`), defining the Hilbert
proof systems $\mathsf{QST}$, $\mathsf{QC2}$, $\mathsf{QC2_=}$, $\mathsf{QC2^v_{E/=}}$, and
$\mathsf{QC2^c_{E/=}}$, together with their outer-modal Barcan and literal-source variants,
shared propositional/conditional $\mathsf{C2}$ derivations, and the $\mathsf{MOD}$ theorem under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_04073.Formula.IsModalFreeReplacement`: capture-avoiding replacement of
  zero or more non-modal free occurrences of $t$ with $s$ in $\mathcal{L}_=$.
* `Papers.arxiv_2602_04073.QSTProves`, `Papers.arxiv_2602_04073.QSTWithoutRule17Proves`,
  `Papers.arxiv_2602_04073.QSTLiteralProves`: Stalnaker–Thomason quantified conditional logic
  $\mathsf{QST}$.
* `Papers.arxiv_2602_04073.QC2Proves`, `Papers.arxiv_2602_04073.QC2EqProves`,
  `Papers.arxiv_2602_04073.QC2ModalBFProves`, `Papers.arxiv_2602_04073.QC2EqModalBFProves`:
  globally constant quantified conditional logics.
* `Papers.arxiv_2602_04073.QC2vProves`, `Papers.arxiv_2602_04073.QC2cProves`,
  `Papers.arxiv_2602_04073.QC2vLiteralProves`, `Papers.arxiv_2602_04073.QC2cLiteralProves`:
  variable-domain and locally constant quantified conditional logics.
* `Papers.arxiv_2602_04073.C2Proves`, `Papers.arxiv_2602_04073.C2Proves.mod`: shared
  propositional conditional fragment $\mathsf{C2}$ and derivation of
  $\Box\phi \supset (\psi > \phi)$.
* `Papers.arxiv_2602_04073.dsRelFormula`: relativized descending-sequence sentence
  $\mathsf{DS}_G$.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 579–606: $\mathsf{QST}$.
* `arXiv:2602.04073v1`, `main.tex` lines 646–670: $\mathsf{QC2}$ and
  $\mathsf{QC2_=}$.
* `arXiv:2602.04073v1`, `main.tex` lines 691–709: $\mathsf{QC2^v_{E/=}}$
  and $\mathsf{QC2^c_{E/=}}$.
* `arXiv:2602.04073v1`, `main.tex` lines 728–731: $\mathsf{MOD}$ theorem
  $(\neg\phi > \bot) \supset (\psi > \phi)$.

## Formalization notes

* In `\label{def:ST}` (`main.tex` lines 590 and 593), item 8 prints $\exists x\Box(x = t)$
  (capturing $x$ when $t = x$) and item 11 prints replacement by $x$ rather than $s$; `QSTProves`
  enforces $y \neq t$ in item 8 ($y \neq x$ in item 9) and non-modal capture-avoiding replacement
  by $s$ in item 11, while `QSTLiteralProves` records the literal schemas.
* In `\label{def:QC2-v}` (`main.tex` line 694), $\mathsf{QC2^v_E}$ retains `ax:barcan-gc`
  ($\forall x(\phi > \psi) \supset (\phi > \forall x\psi)$), which is unsound over variable
  domains; `QC2vProves` and `QC2cProves` drop `ax:barcan-gc`, while `QC2vLiteralProves` and
  `QC2cLiteralProves` record the literal retention.
-/

public section

namespace Papers.arxiv_2602_04073

universe u v

/-! ### Non-Modal Variable Replacement and Modal Existence Formula -/

/-- Capture-avoiding replacement of zero or more free occurrences of variable `t` with `s` in
`φ : Formula .withEq`, where no replaced occurrence lies inside the scope of `>`. -/
inductive Formula.IsModalFreeReplacement (s t : ℕ) :
    Formula .withEq → Formula .withEq → Prop
  /-- Zero occurrences replaced (including any subformula in the scope of `>`). -/
  | refl (φ : Formula .withEq) : IsModalFreeReplacement s t φ φ
  /-- Predicate atom with zero or more occurrences of `t` replaced by `s`. -/
  | pred {n i : ℕ} {xs xs' : Fin n → ℕ}
      (hxs : ∀ k : Fin n, xs' k = xs k ∨ (xs k = t ∧ xs' k = s)) :
      IsModalFreeReplacement s t (.pred n i xs) (.pred n i xs')
  /-- Identity atom with zero or more occurrences of `t` replaced by `s`. -/
  | eqAtom {u₁ u₂ u₁' u₂' : ℕ}
      (h₁ : u₁' = u₁ ∨ (u₁ = t ∧ u₁' = s))
      (h₂ : u₂' = u₂ ∨ (u₂ = t ∧ u₂' = s)) :
      IsModalFreeReplacement s t (.extra (.eqAtom u₁ u₂)) (.extra (.eqAtom u₁' u₂'))
  /-- Congruence under negation. -/
  | neg {φ φ' : Formula .withEq} :
      IsModalFreeReplacement s t φ φ' → IsModalFreeReplacement s t (.neg φ) (.neg φ')
  /-- Congruence under material implication. -/
  | imp {φ φ' ψ ψ' : Formula .withEq} :
      IsModalFreeReplacement s t φ φ' →
        IsModalFreeReplacement s t ψ ψ' →
        IsModalFreeReplacement s t (.imp φ ψ) (.imp φ' ψ')
  /-- Congruence under universal quantification when the binder avoids both `s` and `t`. -/
  | all {z : ℕ} {φ φ' : Formula .withEq} (hzs : z ≠ s) (hzt : z ≠ t) :
      IsModalFreeReplacement s t φ φ' →
        IsModalFreeReplacement s t (.all z φ) (.all z φ')

private theorem eval_isModalFreeReplacement {D : Type*} (dom : Set D)
    (interp : ∀ n : ℕ, ℕ → Set (Fin n → D))
    (sat : VarAssignment D → Formula .withEq → Prop)
    (hpred : ∀ g n i xs, sat g (.pred n i xs) ↔ (fun k ↦ g (xs k)) ∈ interp n i)
    (heq : ∀ g u₁ u₂, sat g (.extra (.eqAtom u₁ u₂)) ↔ g u₁ = g u₂)
    (hneg : ∀ g φ, sat g (.neg φ) ↔ ¬ sat g φ)
    (himp : ∀ g φ ψ, sat g (.imp φ ψ) ↔ (sat g φ → sat g ψ))
    (hall : ∀ g z φ, sat g (.all z φ) ↔ ∀ a ∈ dom, sat (Function.update g z a) φ)
    {g : VarAssignment D} {s t : ℕ} (hst : g s = g t) {φ φ' : Formula .withEq}
    (hrep : Formula.IsModalFreeReplacement s t φ φ') :
    sat g φ ↔ sat g φ' := by
  induction hrep generalizing g with
  | refl _ => rfl
  | @pred n i xs xs' hxs =>
      have hfun : (fun k ↦ g (xs k)) = (fun k ↦ g (xs' k)) := by
        funext k
        rcases hxs k with h | ⟨rfl, rfl⟩
        · rw [h]
        · exact hst.symm
      rw [hpred, hpred, hfun]
  | @eqAtom u₁ u₂ u₁' u₂' h₁ h₂ =>
      have hu₁ : g u₁ = g u₁' := by
        rcases h₁ with rfl | ⟨rfl, rfl⟩
        · rfl
        · exact hst.symm
      have hu₂ : g u₂ = g u₂' := by
        rcases h₂ with rfl | ⟨rfl, rfl⟩
        · rfl
        · exact hst.symm
      rw [heq, heq, hu₁, hu₂]
  | neg _ ih => rw [hneg, hneg, ih hst]
  | imp _ _ ih₁ ih₂ => rw [himp, himp, ih₁ hst, ih₂ hst]
  | all hzs hzt _ ih =>
      rw [hall, hall]
      refine forall₂_congr fun a _ ↦ ih ?_
      simp [Function.update_of_ne hzs.symm, Function.update_of_ne hzt.symm, hst]

/-- Semantic soundness of `IsModalFreeReplacement` at any world of a selection model. -/
theorem SelectionModel.satisfies_of_isModalFreeReplacement
    (M : ConditionalLogic.SelectionStructure.{u, v})
    (w : M.frame.World) {g : VarAssignment M.frame.Domain} {s t : ℕ}
    (hst : g s = g t) {φ φ' : Formula .withEq}
    (hrep : Formula.IsModalFreeReplacement s t φ φ') :
    SelectionModel.Satisfies M w g φ ↔ SelectionModel.Satisfies M w g φ' :=
  eval_isModalFreeReplacement (M.frame.localDomain w) (fun n i ↦ M.interp n i w)
    (SelectionModel.Satisfies M w) (SelectionModel.satisfies_pred M w)
    (SelectionModel.satisfies_extra_eqAtom M w) (SelectionModel.satisfies_neg M w)
    (SelectionModel.satisfies_imp M w) (SelectionModel.satisfies_all M w) hst hrep

/-- Semantic soundness of `IsModalFreeReplacement` at any world of a quasi-selection model. -/
theorem QuasiSelectionModel.satisfies_of_isModalFreeReplacement
    (M : QuasiSelectionModel.{u, v} .withEq) (w : M.frame.World)
    {g : VarAssignment M.frame.Domain} {s t : ℕ} (hst : g s = g t)
    {φ φ' : Formula .withEq} (hrep : Formula.IsModalFreeReplacement s t φ φ') :
    M.Satisfies w g φ ↔ M.Satisfies w g φ' :=
  eval_isModalFreeReplacement (M.frame.localDomain w) (fun n i ↦ M.interp n i w) (M.Satisfies w)
    (M.satisfies_pred w) (M.satisfies_extra_eqAtom w) (M.satisfies_neg w) (M.satisfies_imp w)
    (M.satisfies_all w) hst hrep

/-- Semantic soundness of `IsModalFreeReplacement` at any world of an ordering model. -/
theorem OrderModel.satisfies_of_isModalFreeReplacement (M : OrderModel.{u, v})
    (w : M.frame.World) {g : VarAssignment M.frame.Domain} {s t : ℕ}
    (hst : g s = g t) {φ φ' : Formula .withEq}
    (hrep : Formula.IsModalFreeReplacement s t φ φ') :
    M.Satisfies w g φ ↔ M.Satisfies w g φ' :=
  eval_isModalFreeReplacement (M.frame.localDomain w) (fun n i ↦ M.interp n i w) (M.Satisfies w)
    (M.satisfies_pred w) (M.satisfies_extra_eqAtom w) (M.satisfies_neg w) (M.satisfies_imp w)
    (M.satisfies_all w) hst hrep

/-- Stalnaker–Thomason modal existence formula $\exists y\,\Box(y = t)$ with fresh $y = t + 1$. -/
def Formula.exBoxEq (t : ℕ) : Formula .withEq :=
  .ex (t + 1) (.nec (.eqPred (t + 1) t))

theorem Formula.exBoxEq_def (t : ℕ) :
    Formula.exBoxEq t = .ex (t + 1) (.nec (.eqPred (t + 1) t)) := by rfl

/-! ### Hilbert Systems: $\mathsf{QST}$, $\mathsf{QC2}$, $\mathsf{QC2^v}$, and $\mathsf{QC2^c}$ -/

/-- Stalnaker–Thomason quantified conditional logic $\mathsf{QST}$ in $\mathcal{L}_=$
(`\label{def:ST}`, items 1–17, using Stalnaker–Thomason's $\Box_{\mathrm{ST}}\phi \coloneqq
\neg\phi > \phi$ from Footnote 14, capture-free $y \neq t$ in item 8 and $y \neq x$ in item 9,
and non-modal replacement of $t$ by $s$ in item 11). -/
inductive QSTProves : Formula .withEq → Prop
  /-- 1. Substitution instances of propositional tautologies. -/
  | pl {φ : Formula .withEq} (h : φ.IsTautologyInstance) : QSTProves φ
  /-- 2. $\Box_{\mathrm{ST}}(\phi \supset \psi) \supset
  (\Box_{\mathrm{ST}}\phi \supset \Box_{\mathrm{ST}}\psi)$. -/
  | kNec (φ ψ : Formula .withEq) :
      QSTProves (.imp (.necST (.imp φ ψ)) (.imp (.necST φ) (.necST ψ)))
  /-- 3. $\Box_{\mathrm{ST}}(\phi \supset \psi) \supset (\phi > \psi)$. -/
  | necImpWould (φ ψ : Formula .withEq) :
      QSTProves (.imp (.necST (.imp φ ψ)) (.would φ ψ))
  /-- 4. $\Diamond_{\mathrm{ST}}\phi \supset ((\phi > \psi) \supset \neg(\phi > \neg\psi))$. -/
  | posWouldCons (φ ψ : Formula .withEq) :
      QSTProves (.imp (.posST φ) (.imp (.would φ ψ) (.neg (.would φ (.neg ψ)))))
  /-- 5. $(\phi > (\psi \vee \chi)) \supset ((\phi > \psi) \vee (\phi > \chi))$. -/
  | wouldOr (φ ψ χ : Formula .withEq) :
      QSTProves (.imp (.would φ (ψ.or χ)) ((Formula.would φ ψ).or (.would φ χ)))
  /-- 6. $(\phi > \psi) \supset (\phi \supset \psi)$. -/
  | cen (φ ψ : Formula .withEq) :
      QSTProves (.imp (.would φ ψ) (.imp φ ψ))
  /-- 7. $((\phi > \psi) \wedge (\psi > \phi)) \supset ((\phi > \chi) \supset (\psi > \chi))$. -/
  | cso (φ ψ χ : Formula .withEq) :
      QSTProves (.imp ((Formula.would φ ψ).and (.would ψ φ))
        (.imp (.would φ χ) (.would ψ χ)))
  /-- 8. $\forall x\,\phi \supset (\exists y\,\Box_{\mathrm{ST}}(y = t) \supset \phi[t/x])$
  ($y \neq t$). -/
  | allElim (x y t : ℕ) (φ : Formula .withEq) (hyt : y ≠ t) :
      QSTProves (.imp (.all x φ) (.imp (.ex y (.necST (.eqPred y t))) (φ.substSingle x t)))
  /-- 9. $\forall x\,(\exists y\,\Box_{\mathrm{ST}}(y = x) \supset \phi) \supset \forall x\,\phi$
  ($y \neq x$). -/
  | allDom (x y : ℕ) (φ : Formula .withEq) (hyx : y ≠ x) :
      QSTProves (.imp (.all x (.imp (.ex y (.necST (.eqPred y x))) φ)) (.all x φ))
  /-- 10. $s = s$. -/
  | eqRefl (s : ℕ) : QSTProves (.eqPred s s)
  /-- 11. $s = t \supset (\phi \supset \phi')$ for non-modal replacement of $t$ with $s$. -/
  | eqSubst {s t : ℕ} {φ φ' : Formula .withEq}
      (hrep : Formula.IsModalFreeReplacement s t φ φ') :
      QSTProves (.imp (.eqPred s t) (.imp φ φ'))
  /-- 12. $\Diamond_{\mathrm{ST}}(x = y) \supset \Box_{\mathrm{ST}}(x = y)$. -/
  | posEqImpNecEq (x y : ℕ) :
      QSTProves (.imp (.posST (.eqPred x y)) (.necST (.eqPred x y)))
  /-- 13. Modus ponens. -/
  | mp {φ ψ : Formula .withEq} : QSTProves φ → QSTProves (.imp φ ψ) → QSTProves ψ
  /-- 14. Conditional necessitation: from $\vdash \phi$ infer $\vdash \psi > \phi$. -/
  | cnec {φ : Formula .withEq} (ψ : Formula .withEq) :
      QSTProves φ → QSTProves (.would ψ φ)
  /-- 15. Universal generalization across material implication ($x \notin FV(\psi)$). -/
  | genImp {x : ℕ} {ψ φ : Formula .withEq} (hx : x ∉ ψ.freeVars) :
      QSTProves (.imp ψ φ) → QSTProves (.imp ψ (.all x φ))
  /-- 16. Universal generalization across right-nested conditionals ($x \notin FV(\alpha_i)$). -/
  | genNestedWould {x : ℕ} {αs : List (Formula .withEq)} {φ : Formula .withEq}
      (hx : ∀ α ∈ αs, x ∉ α.freeVars) :
      QSTProves (Formula.nestedWould αs φ) →
        QSTProves (Formula.nestedWould αs (.all x φ))
  /-- 17. From $\vdash \vec{\alpha} > (\phi > t \neq x)$ ($x \notin FV(\vec{\alpha}) \cup FV(\phi)$)
  infer $\vdash \vec{\alpha} > \neg\phi$. -/
  | irreflElim {t x : ℕ} {αs : List (Formula .withEq)} {φ : Formula .withEq}
      (hxα : ∀ α ∈ αs, x ∉ α.freeVars) (hxφ : x ∉ φ.freeVars) :
      QSTProves (Formula.nestedWould αs (.would φ (.neg (.eqPred t x)))) →
        QSTProves (Formula.nestedWould αs (.neg φ))

/-- Subsystem of `QSTProves` omitting Rule 17, used to formalize Footnote 15 (admissibility of
Rule 17 in a language without non-rigid constants). -/
inductive QSTWithoutRule17Proves : Formula .withEq → Prop
  | pl {φ : Formula .withEq} (h : φ.IsTautologyInstance) : QSTWithoutRule17Proves φ
  | kNec (φ ψ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp (.necST (.imp φ ψ)) (.imp (.necST φ) (.necST ψ)))
  | necImpWould (φ ψ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp (.necST (.imp φ ψ)) (.would φ ψ))
  | posWouldCons (φ ψ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp (.posST φ) (.imp (.would φ ψ) (.neg (.would φ (.neg ψ)))))
  | wouldOr (φ ψ χ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp (.would φ (ψ.or χ)) ((Formula.would φ ψ).or (.would φ χ)))
  | cen (φ ψ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp (.would φ ψ) (.imp φ ψ))
  | cso (φ ψ χ : Formula .withEq) :
      QSTWithoutRule17Proves (.imp ((Formula.would φ ψ).and (.would ψ φ))
        (.imp (.would φ χ) (.would ψ χ)))
  | allElim (x y t : ℕ) (φ : Formula .withEq) (hyt : y ≠ t) :
      QSTWithoutRule17Proves (.imp (.all x φ)
        (.imp (.ex y (.necST (.eqPred y t))) (φ.substSingle x t)))
  | allDom (x y : ℕ) (φ : Formula .withEq) (hyx : y ≠ x) :
      QSTWithoutRule17Proves (.imp (.all x (.imp (.ex y (.necST (.eqPred y x))) φ)) (.all x φ))
  | eqRefl (s : ℕ) : QSTWithoutRule17Proves (.eqPred s s)
  | eqSubst {s t : ℕ} {φ φ' : Formula .withEq}
      (hrep : Formula.IsModalFreeReplacement s t φ φ') :
      QSTWithoutRule17Proves (.imp (.eqPred s t) (.imp φ φ'))
  | posEqImpNecEq (x y : ℕ) :
      QSTWithoutRule17Proves (.imp (.posST (.eqPred x y)) (.necST (.eqPred x y)))
  | mp {φ ψ : Formula .withEq} :
      QSTWithoutRule17Proves φ → QSTWithoutRule17Proves (.imp φ ψ) → QSTWithoutRule17Proves ψ
  | cnec {φ : Formula .withEq} (ψ : Formula .withEq) :
      QSTWithoutRule17Proves φ → QSTWithoutRule17Proves (.would ψ φ)
  | genImp {x : ℕ} {ψ φ : Formula .withEq} (hx : x ∉ ψ.freeVars) :
      QSTWithoutRule17Proves (.imp ψ φ) → QSTWithoutRule17Proves (.imp ψ (.all x φ))
  | genNestedWould {x : ℕ} {αs : List (Formula .withEq)} {φ : Formula .withEq}
      (hx : ∀ α ∈ αs, x ∉ α.freeVars) :
      QSTWithoutRule17Proves (Formula.nestedWould αs φ) →
        QSTWithoutRule17Proves (Formula.nestedWould αs (.all x φ))

/-- Literal transcription of `\label{def:ST}` (`main.tex` lines 590 and 593) retaining
$\exists x\,\Box_{\mathrm{ST}}(x = t)$ without $x \neq t$ in item 8 and replacement by $x$ in
item 11. -/
inductive QSTLiteralProves : Formula .withEq → Prop
  | ofQST {φ : Formula .withEq} : QSTProves φ → QSTLiteralProves φ
  | allElimLiteral (x t : ℕ) (φ : Formula .withEq) :
      QSTLiteralProves (.imp (.all x φ) (.imp (.ex x (.necST (.eqPred x t))) (φ.substSingle x t)))
  | eqSubstLiteral {s t x : ℕ} {φ φ' : Formula .withEq}
      (hrep : Formula.IsModalFreeReplacement x t φ φ') :
      QSTLiteralProves (.imp (.eqPred s t) (.imp φ φ'))
  | mp {φ ψ : Formula .withEq} :
      QSTLiteralProves φ → QSTLiteralProves (.imp φ ψ) → QSTLiteralProves ψ

/-- Globally constant quantified conditional logic $\mathsf{QC2}$ in $\mathcal{L}$
(`\label{def:QC2}`, axioms 18–24 and rules 25–27). -/
inductive QC2Proves : Formula .base → Prop
  /-- 18 (`ax:PL`). Propositional tautology instances. -/
  | pl {φ : Formula .base} (h : φ.IsTautologyInstance) : QC2Proves φ
  /-- 19 (`ax:id`). $\phi > \phi$. -/
  | idAx (φ : Formula .base) : QC2Proves (.would φ φ)
  /-- 20 (`ax:cso`). $((\phi > \psi) \wedge (\psi > \phi) \wedge (\phi > \chi)) \supset
  (\psi > \chi)$. -/
  | cso (φ ψ χ : Formula .base) :
      QC2Proves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  /-- 21 (`ax:cen`). $(\phi > \psi) \supset (\phi \supset \psi)$. -/
  | cen (φ ψ : Formula .base) : QC2Proves (.imp (.would φ ψ) (.imp φ ψ))
  /-- 22 (`ax:cem`). $(\phi > \psi) \vee (\phi > \neg\psi)$. -/
  | cem (φ ψ : Formula .base) : QC2Proves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  /-- 23 (`ax:uelim-c`). $\forall x\,\phi \supset \phi[y/x]$. -/
  | allElim (x y : ℕ) (φ : Formula .base) : QC2Proves (.imp (.all x φ) (φ.substSingle x y))
  /-- 24 (`ax:barcan-gc`). $\forall x\,(\phi > \psi) \supset (\phi > \forall x\,\psi)$
  ($x \notin FV(\phi)$). -/
  | barcan {x : ℕ} {φ ψ : Formula .base} (hx : x ∉ φ.freeVars) :
      QC2Proves (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ)))
  /-- 25 (`rule:mp`). Modus ponens. -/
  | mp {φ ψ : Formula .base} : QC2Proves φ → QC2Proves (.imp φ ψ) → QC2Proves ψ
  /-- 26 (`rule:cnec`). Conditional monotonicity/agglomeration rule. -/
  | cnec (φ : Formula .base) (ψs : List (Formula .base)) (χ : Formula .base) :
      QC2Proves (.imp (Formula.conjList ψs) χ) →
        QC2Proves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  /-- 27 (`rule:uintro-c`). Universal introduction ($y \notin FV(\psi) \cup FV(\forall x\,\phi)$).
  -/
  | allIntro {x y : ℕ} {ψ φ : Formula .base}
      (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2Proves (.imp ψ (φ.substSingle x y)) → QC2Proves (.imp ψ (.all x φ))

/-- Globally constant quantified conditional logic with identity $\mathsf{QC2_=}$ in
$\mathcal{L}_=$ (`\label{def:QC2}`, axioms 18–24 and 28–30, rules 25–27). -/
inductive QC2EqProves : Formula .withEq → Prop
  | pl {φ : Formula .withEq} (h : φ.IsTautologyInstance) : QC2EqProves φ
  | idAx (φ : Formula .withEq) : QC2EqProves (.would φ φ)
  | cso (φ ψ χ : Formula .withEq) :
      QC2EqProves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula .withEq) : QC2EqProves (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula .withEq) : QC2EqProves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | allElim (x y : ℕ) (φ : Formula .withEq) : QC2EqProves (.imp (.all x φ) (φ.substSingle x y))
  | barcan {x : ℕ} {φ ψ : Formula .withEq} (hx : x ∉ φ.freeVars) :
      QC2EqProves (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ)))
  /-- 28 (`ax:reflx`). $x = x$. -/
  | eqRefl (x : ℕ) : QC2EqProves (.eqPred x x)
  /-- 29 (`ax:subid`). $x = y \supset (\phi \equiv \phi[y/x])$. -/
  | eqSubst (x y : ℕ) (φ : Formula .withEq) :
      QC2EqProves (.imp (.eqPred x y) (φ.iff (φ.substSingle x y)))
  /-- 30 (`ax:necdec`). $x \neq y \supset \Box(x \neq y)$. -/
  | necNeq (x y : ℕ) :
      QC2EqProves (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y))))
  | mp {φ ψ : Formula .withEq} : QC2EqProves φ → QC2EqProves (.imp φ ψ) → QC2EqProves ψ
  | cnec (φ : Formula .withEq) (ψs : List (Formula .withEq)) (χ : Formula .withEq) :
      QC2EqProves (.imp (Formula.conjList ψs) χ) →
        QC2EqProves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ φ : Formula .withEq}
      (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2EqProves (.imp ψ (φ.substSingle x y)) → QC2EqProves (.imp ψ (.all x φ))

/-- Outer-modal Barcan repair of $\mathsf{QC2}$ in $\mathcal{L}$, replacing `ax:barcan-gc` with
$\forall x\,\Box\phi \supset \Box\forall x\,\phi$, for which Claim 3 and
Proposition 3 hold on $\mathcal{K}$. -/
inductive QC2ModalBFProves : Formula .base → Prop
  | pl {φ : Formula .base} (h : φ.IsTautologyInstance) : QC2ModalBFProves φ
  | idAx (φ : Formula .base) : QC2ModalBFProves (.would φ φ)
  | cso (φ ψ χ : Formula .base) :
      QC2ModalBFProves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula .base) : QC2ModalBFProves (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula .base) : QC2ModalBFProves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | allElim (x y : ℕ) (φ : Formula .base) :
      QC2ModalBFProves (.imp (.all x φ) (φ.substSingle x y))
  | modalBarcan (x : ℕ) (φ : Formula .base) :
      QC2ModalBFProves (.imp (.all x (.nec φ)) (.nec (.all x φ)))
  | mp {φ ψ : Formula .base} :
      QC2ModalBFProves φ → QC2ModalBFProves (.imp φ ψ) → QC2ModalBFProves ψ
  | cnec (φ : Formula .base) (ψs : List (Formula .base)) (χ : Formula .base) :
      QC2ModalBFProves (.imp (Formula.conjList ψs) χ) →
        QC2ModalBFProves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ φ : Formula .base}
      (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2ModalBFProves (.imp ψ (φ.substSingle x y)) → QC2ModalBFProves (.imp ψ (.all x φ))

/-- Outer-modal Barcan variant of $\mathsf{QC2_=}$ in $\mathcal{L}_=$, replacing `ax:barcan-gc`
with $\forall x\,\Box\phi \supset \Box\forall x\,\phi$. -/
inductive QC2EqModalBFProves : Formula .withEq → Prop
  | pl {φ : Formula .withEq} (h : φ.IsTautologyInstance) : QC2EqModalBFProves φ
  | idAx (φ : Formula .withEq) : QC2EqModalBFProves (.would φ φ)
  | cso (φ ψ χ : Formula .withEq) :
      QC2EqModalBFProves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula .withEq) : QC2EqModalBFProves (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula .withEq) :
      QC2EqModalBFProves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | allElim (x y : ℕ) (φ : Formula .withEq) :
      QC2EqModalBFProves (.imp (.all x φ) (φ.substSingle x y))
  | modalBarcan (x : ℕ) (φ : Formula .withEq) :
      QC2EqModalBFProves (.imp (.all x (.nec φ)) (.nec (.all x φ)))
  | eqRefl (x : ℕ) : QC2EqModalBFProves (.eqPred x x)
  | eqSubst (x y : ℕ) (φ : Formula .withEq) :
      QC2EqModalBFProves (.imp (.eqPred x y) (φ.iff (φ.substSingle x y)))
  | necNeq (x y : ℕ) :
      QC2EqModalBFProves (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y))))
  | mp {φ ψ : Formula .withEq} :
      QC2EqModalBFProves φ → QC2EqModalBFProves (.imp φ ψ) → QC2EqModalBFProves ψ
  | cnec (φ : Formula .withEq) (ψs : List (Formula .withEq)) (χ : Formula .withEq) :
      QC2EqModalBFProves (.imp (Formula.conjList ψs) χ) →
        QC2EqModalBFProves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ φ : Formula .withEq}
      (hyψ : y ∉ ψ.freeVars) (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2EqModalBFProves (.imp ψ (φ.substSingle x y)) → QC2EqModalBFProves (.imp ψ (.all x φ))

/-- Extra identity axioms 28–30 present when `vs = .withEq` and empty when `vs = .withE`. -/
inductive IdentityAxiom : (vs : VarDomSig) → Formula vs.toLangSig → Prop
  | eqRefl (x : ℕ) : IdentityAxiom .withEq (.eqPred x x)
  | eqSubst (x y : ℕ) (φ : Formula .withEq) :
      IdentityAxiom .withEq (.imp (.eqPred x y) (φ.iff (φ.substSingle x y)))
  | necNeq (x y : ℕ) :
      IdentityAxiom .withEq (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y))))

/-- Variable-domain quantified conditional logics $\mathsf{QC2^v_E}$ (`vs = .withE`) and
$\mathsf{QC2^v_=}$ (`vs = .withEq`) (`\label{def:QC2-v}`, omitting `ax:barcan-gc` alongside
`ax:uelim-c` and `rule:uintro-c`). -/
inductive QC2vProves (vs : VarDomSig) : Formula vs.toLangSig → Prop
  | pl {φ : Formula vs.toLangSig} (h : φ.IsTautologyInstance) : QC2vProves vs φ
  | idAx (φ : Formula vs.toLangSig) : QC2vProves vs (.would φ φ)
  | cso (φ ψ χ : Formula vs.toLangSig) :
      QC2vProves vs (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula vs.toLangSig) : QC2vProves vs (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula vs.toLangSig) :
      QC2vProves vs ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  /-- $23^{\mathsf{v}}$ (`ax:uelim-v`). $(\forall x\,\phi \wedge E(y)) \supset \phi[y/x]$. -/
  | allElim (x y : ℕ) (φ : Formula vs.toLangSig) :
      QC2vProves vs (.imp ((Formula.all x φ).and (vs.exForm y)) (φ.substSingle x y))
  | idExtra {φ : Formula vs.toLangSig} (h : IdentityAxiom vs φ) : QC2vProves vs φ
  | mp {φ ψ : Formula vs.toLangSig} :
      QC2vProves vs φ → QC2vProves vs (.imp φ ψ) → QC2vProves vs ψ
  | cnec (φ : Formula vs.toLangSig) (ψs : List (Formula vs.toLangSig))
      (χ : Formula vs.toLangSig) :
      QC2vProves vs (.imp (Formula.conjList ψs) χ) →
        QC2vProves vs (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  /-- $27^{\mathsf{v}}$ (`rule:uintro-v`). Nested conditional universal introduction. -/
  | allIntro {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
      {φ : Formula vs.toLangSig}
      (hyα : ∀ α ∈ αs, y ∉ α.freeVars)
      (hyψ : y ∉ ψ.freeVars)
      (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2vProves vs (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
        QC2vProves vs (.imp ψ (Formula.nestedWould αs (.all x φ)))

/-- Locally constant domain quantified conditional logics $\mathsf{QC2^c_E}$ and
$\mathsf{QC2^c_=}$ (`\label{def:QC2-v}`, extending `QC2vProves` with $31^{\mathsf{c}}$ and
$32^{\mathsf{c}}$). -/
inductive QC2cProves (vs : VarDomSig) : Formula vs.toLangSig → Prop
  | pl {φ : Formula vs.toLangSig} (h : φ.IsTautologyInstance) : QC2cProves vs φ
  | idAx (φ : Formula vs.toLangSig) : QC2cProves vs (.would φ φ)
  | cso (φ ψ χ : Formula vs.toLangSig) :
      QC2cProves vs (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula vs.toLangSig) : QC2cProves vs (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula vs.toLangSig) :
      QC2cProves vs ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | allElim (x y : ℕ) (φ : Formula vs.toLangSig) :
      QC2cProves vs (.imp ((Formula.all x φ).and (vs.exForm y)) (φ.substSingle x y))
  /-- $31^{\mathsf{c}}$ (`ax:nondec`). $E(x) \supset \Box E(x)$. -/
  | nondec (x : ℕ) : QC2cProves vs (.imp (vs.exForm x) (.nec (vs.exForm x)))
  /-- $32^{\mathsf{c}}$ (`ax:noninc`). $\neg E(x) \supset \Box\neg E(x)$. -/
  | noninc (x : ℕ) : QC2cProves vs (.imp (.neg (vs.exForm x)) (.nec (.neg (vs.exForm x))))
  | idExtra {φ : Formula vs.toLangSig} (h : IdentityAxiom vs φ) : QC2cProves vs φ
  | mp {φ ψ : Formula vs.toLangSig} :
      QC2cProves vs φ → QC2cProves vs (.imp φ ψ) → QC2cProves vs ψ
  | cnec (φ : Formula vs.toLangSig) (ψs : List (Formula vs.toLangSig))
      (χ : Formula vs.toLangSig) :
      QC2cProves vs (.imp (Formula.conjList ψs) χ) →
        QC2cProves vs (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
      {φ : Formula vs.toLangSig}
      (hyα : ∀ α ∈ αs, y ∉ α.freeVars)
      (hyψ : y ∉ ψ.freeVars)
      (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2cProves vs (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
        QC2cProves vs (.imp ψ (Formula.nestedWould αs (.all x φ)))

/-- Literal transcription of `\label{def:QC2-v}` (`main.tex` line 694) retaining `ax:barcan-gc`
in $\mathsf{QC2^v_{E/=}}$. -/
inductive QC2vLiteralProves (vs : VarDomSig) : Formula vs.toLangSig → Prop
  | ofQC2v {φ : Formula vs.toLangSig} : QC2vProves vs φ → QC2vLiteralProves vs φ
  | barcan {x : ℕ} {φ ψ : Formula vs.toLangSig} (hx : x ∉ φ.freeVars) :
      QC2vLiteralProves vs (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ)))
  | mp {φ ψ : Formula vs.toLangSig} :
      QC2vLiteralProves vs φ → QC2vLiteralProves vs (.imp φ ψ) → QC2vLiteralProves vs ψ
  | cnec (φ : Formula vs.toLangSig) (ψs : List (Formula vs.toLangSig))
      (χ : Formula vs.toLangSig) :
      QC2vLiteralProves vs (.imp (Formula.conjList ψs) χ) →
        QC2vLiteralProves vs (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
      {φ : Formula vs.toLangSig}
      (hyα : ∀ α ∈ αs, y ∉ α.freeVars)
      (hyψ : y ∉ ψ.freeVars)
      (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2vLiteralProves vs
          (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
        QC2vLiteralProves vs (.imp ψ (Formula.nestedWould αs (.all x φ)))

/-- Literal transcription of `\label{def:QC2-v}` (`main.tex` lines 694 and 702) retaining
`ax:barcan-gc` in $\mathsf{QC2^c_{E/=}}$. -/
inductive QC2cLiteralProves (vs : VarDomSig) : Formula vs.toLangSig → Prop
  | ofQC2c {φ : Formula vs.toLangSig} : QC2cProves vs φ → QC2cLiteralProves vs φ
  | barcan {x : ℕ} {φ ψ : Formula vs.toLangSig} (hx : x ∉ φ.freeVars) :
      QC2cLiteralProves vs (.imp (.all x (.would φ ψ)) (.would φ (.all x ψ)))
  | mp {φ ψ : Formula vs.toLangSig} :
      QC2cLiteralProves vs φ → QC2cLiteralProves vs (.imp φ ψ) → QC2cLiteralProves vs ψ
  | cnec (φ : Formula vs.toLangSig) (ψs : List (Formula vs.toLangSig))
      (χ : Formula vs.toLangSig) :
      QC2cLiteralProves vs (.imp (Formula.conjList ψs) χ) →
        QC2cLiteralProves vs (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))
  | allIntro {x y : ℕ} {ψ : Formula vs.toLangSig} {αs : List (Formula vs.toLangSig)}
      {φ : Formula vs.toLangSig}
      (hyα : ∀ α ∈ αs, y ∉ α.freeVars)
      (hyψ : y ∉ ψ.freeVars)
      (hyφ : y ∉ (Formula.all x φ).freeVars) :
      QC2cLiteralProves vs
          (.imp ψ (Formula.nestedWould αs (.imp (vs.exForm y) (φ.substSingle x y)))) →
        QC2cLiteralProves vs (.imp ψ (Formula.nestedWould αs (.all x φ)))

/-! ### Logic Theorem Sets -/

/-- Set of theorems of $\mathsf{QST}$ in $\mathcal{L}_=$. -/
def qstLogic : Set (Formula .withEq) := {φ | QSTProves φ}

@[simp]
theorem mem_qstLogic_iff {φ : Formula .withEq} : φ ∈ qstLogic ↔ QSTProves φ := by rfl

/-- Set of theorems of $\mathsf{QC2}$ in $\mathcal{L}$. -/
def qc2Logic : Set (Formula .base) := {φ | QC2Proves φ}

@[simp]
theorem mem_qc2Logic_iff {φ : Formula .base} : φ ∈ qc2Logic ↔ QC2Proves φ := by rfl

/-- Set of theorems of $\mathsf{QC2_=}$ in $\mathcal{L}_=$. -/
def qc2EqLogic : Set (Formula .withEq) := {φ | QC2EqProves φ}

@[simp]
theorem mem_qc2EqLogic_iff {φ : Formula .withEq} : φ ∈ qc2EqLogic ↔ QC2EqProves φ := by rfl

/-- Set of theorems of the outer-modal Barcan system $\mathsf{QC2}_{\Box\mathrm{BF}}$. -/
def qc2ModalBFLogic : Set (Formula .base) := {φ | QC2ModalBFProves φ}

@[simp]
theorem mem_qc2ModalBFLogic_iff {φ : Formula .base} :
    φ ∈ qc2ModalBFLogic ↔ QC2ModalBFProves φ := by rfl

/-- Set of theorems of the outer-modal Barcan system $\mathsf{QC2}_{=,\Box\mathrm{BF}}$. -/
def qc2EqModalBFLogic : Set (Formula .withEq) := {φ | QC2EqModalBFProves φ}

@[simp]
theorem mem_qc2EqModalBFLogic_iff {φ : Formula .withEq} :
    φ ∈ qc2EqModalBFLogic ↔ QC2EqModalBFProves φ := by rfl

/-- Set of theorems of $\mathsf{QC2^v_E}$ in $\mathcal{L}_E$. -/
def qc2vELogic : Set (Formula .withE) := {φ | QC2vProves .withE φ}

@[simp]
theorem mem_qc2vELogic_iff {φ : Formula .withE} :
    φ ∈ qc2vELogic ↔ QC2vProves .withE φ := by rfl

/-- Set of theorems of $\mathsf{QC2^v_=}$ in $\mathcal{L}_=$. -/
def qc2vEqLogic : Set (Formula .withEq) := {φ | QC2vProves .withEq φ}

@[simp]
theorem mem_qc2vEqLogic_iff {φ : Formula .withEq} :
    φ ∈ qc2vEqLogic ↔ QC2vProves .withEq φ := by rfl

/-- Set of theorems of $\mathsf{QC2^c_E}$ in $\mathcal{L}_E$. -/
def qc2cELogic : Set (Formula .withE) := {φ | QC2cProves .withE φ}

@[simp]
theorem mem_qc2cELogic_iff {φ : Formula .withE} :
    φ ∈ qc2cELogic ↔ QC2cProves .withE φ := by rfl

/-- Set of theorems of $\mathsf{QC2^c_=}$ in $\mathcal{L}_=$. -/
def qc2cEqLogic : Set (Formula .withEq) := {φ | QC2cProves .withEq φ}

@[simp]
theorem mem_qc2cEqLogic_iff {φ : Formula .withEq} :
    φ ∈ qc2cEqLogic ↔ QC2cProves .withEq φ := by rfl

/-- Set of theorems of literal $\mathsf{QC2^v_E}$ retaining `ax:barcan-gc`. -/
def qc2vELiteralLogic : Set (Formula .withE) := {φ | QC2vLiteralProves .withE φ}

@[simp]
theorem mem_qc2vELiteralLogic_iff {φ : Formula .withE} :
    φ ∈ qc2vELiteralLogic ↔ QC2vLiteralProves .withE φ := by rfl

/-- Set of theorems of literal $\mathsf{QC2^v_=}$ retaining `ax:barcan-gc`. -/
def qc2vEqLiteralLogic : Set (Formula .withEq) := {φ | QC2vLiteralProves .withEq φ}

@[simp]
theorem mem_qc2vEqLiteralLogic_iff {φ : Formula .withEq} :
    φ ∈ qc2vEqLiteralLogic ↔ QC2vLiteralProves .withEq φ := by rfl

/-- Set of theorems of literal $\mathsf{QC2^c_E}$ retaining `ax:barcan-gc`. -/
def qc2cELiteralLogic : Set (Formula .withE) := {φ | QC2cLiteralProves .withE φ}

@[simp]
theorem mem_qc2cELiteralLogic_iff {φ : Formula .withE} :
    φ ∈ qc2cELiteralLogic ↔ QC2cLiteralProves .withE φ := by rfl

/-- Set of theorems of literal $\mathsf{QC2^c_=}$ retaining `ax:barcan-gc`. -/
def qc2cEqLiteralLogic : Set (Formula .withEq) := {φ | QC2cLiteralProves .withEq φ}

@[simp]
theorem mem_qc2cEqLiteralLogic_iff {φ : Formula .withEq} :
    φ ∈ qc2cEqLiteralLogic ↔ QC2cLiteralProves .withEq φ := by rfl

/-! ### Propositional Conditional Fragment $\mathsf{C2}$ and $\mathsf{MOD}$ Theorem -/

/-- Shared propositional conditional logic fragment $\mathsf{C2}$ in signature `s` (axioms 18–22
and rules 25–26 of `\label{def:QC2}`). -/
inductive C2Proves {s : LangSig} : Formula s → Prop
  | pl {φ : Formula s} (h : φ.IsTautologyInstance) : C2Proves φ
  | idAx (φ : Formula s) : C2Proves (.would φ φ)
  | cso (φ ψ χ : Formula s) :
      C2Proves (.imp ((Formula.would φ ψ).and ((Formula.would ψ φ).and (.would φ χ)))
        (.would ψ χ))
  | cen (φ ψ : Formula s) : C2Proves (.imp (.would φ ψ) (.imp φ ψ))
  | cem (φ ψ : Formula s) : C2Proves ((Formula.would φ ψ).or (.would φ (.neg ψ)))
  | mp {φ ψ : Formula s} : C2Proves φ → C2Proves (.imp φ ψ) → C2Proves ψ
  | cnec (φ : Formula s) (ψs : List (Formula s)) (χ : Formula s) :
      C2Proves (.imp (Formula.conjList ψs) χ) →
        C2Proves (.imp (Formula.conjList (ψs.map (Formula.would φ))) (.would φ χ))

/-- Five-variable propositional schema (variables `0..3` plus variable `4` mapped to
`Formula.nullaryPred 0` so `top` and `bot` elaborate definitionally). -/
inductive PForm5 : Type
  | v0 | v1 | v2 | v3
  | top | bot
  | neg (p : PForm5)
  | imp (p q : PForm5)
  | and (p q : PForm5)
  | or (p q : PForm5)
  | iff (p q : PForm5)

/-- Underlying `PForm` of a `PForm5` schema. -/
def PForm5.toPForm : PForm5 → PForm
  | .v0 => .var 0
  | .v1 => .var 1
  | .v2 => .var 2
  | .v3 => .var 3
  | .top => .imp (.var 4) (.var 4)
  | .bot => .neg (.imp (.var 4) (.var 4))
  | .neg p => .neg p.toPForm
  | .imp p q => .imp p.toPForm q.toPForm
  | .and p q => .neg (.imp p.toPForm (.neg q.toPForm))
  | .or p q => .imp (.neg p.toPForm) q.toPForm
  | .iff p q =>
      .neg (.imp (.imp p.toPForm q.toPForm) (.neg (.imp q.toPForm p.toPForm)))

/-- Direct Boolean evaluation of `PForm5` on 4 Boolean inputs. -/
@[expose]
def PForm5.eval (b₀ b₁ b₂ b₃ : Bool) : PForm5 → Bool
  | .v0 => b₀
  | .v1 => b₁
  | .v2 => b₂
  | .v3 => b₃
  | .top => true
  | .bot => false
  | .neg p => !(p.eval b₀ b₁ b₂ b₃)
  | .imp p q => !(p.eval b₀ b₁ b₂ b₃) || q.eval b₀ b₁ b₂ b₃
  | .and p q => !(!(p.eval b₀ b₁ b₂ b₃) || !(q.eval b₀ b₁ b₂ b₃))
  | .or p q => !!(p.eval b₀ b₁ b₂ b₃) || q.eval b₀ b₁ b₂ b₃
  | .iff p q =>
      !(!(!(p.eval b₀ b₁ b₂ b₃) || q.eval b₀ b₁ b₂ b₃) ||
        !(!(q.eval b₀ b₁ b₂ b₃) || p.eval b₀ b₁ b₂ b₃))

/-- Substitution function mapping `0..3` to `φ₀..φ₃` and `4..` to `Formula.nullaryPred 0`. -/
def subst5 {s : LangSig} (φ₀ φ₁ φ₂ φ₃ : Formula s) : ℕ → Formula s
  | 0 => φ₀
  | 1 => φ₁
  | 2 => φ₂
  | 3 => φ₃
  | _ => .nullaryPred 0

/-- Formula instantiated from a `PForm5` schema on `φ₀..φ₃` (exposed for direct schema
instantiation). -/
@[expose]
def PForm5.inst {s : LangSig} : PForm5 → Formula s → Formula s → Formula s → Formula s → Formula s
  | .v0, φ₀, _, _, _ => φ₀
  | .v1, _, φ₁, _, _ => φ₁
  | .v2, _, _, φ₂, _ => φ₂
  | .v3, _, _, _, φ₃ => φ₃
  | .top, _, _, _, _ => .top
  | .bot, _, _, _, _ => .bot
  | .neg p, φ₀, φ₁, φ₂, φ₃ => .neg (p.inst φ₀ φ₁ φ₂ φ₃)
  | .imp p q, φ₀, φ₁, φ₂, φ₃ => .imp (p.inst φ₀ φ₁ φ₂ φ₃) (q.inst φ₀ φ₁ φ₂ φ₃)
  | .and p q, φ₀, φ₁, φ₂, φ₃ => (p.inst φ₀ φ₁ φ₂ φ₃).and (q.inst φ₀ φ₁ φ₂ φ₃)
  | .or p q, φ₀, φ₁, φ₂, φ₃ => (p.inst φ₀ φ₁ φ₂ φ₃).or (q.inst φ₀ φ₁ φ₂ φ₃)
  | .iff p q, φ₀, φ₁, φ₂, φ₃ => (p.inst φ₀ φ₁ φ₂ φ₃).iff (q.inst φ₀ φ₁ φ₂ φ₃)

private theorem PForm5.substFormula_toPForm {s : LangSig} (p : PForm5)
    (φ₀ φ₁ φ₂ φ₃ : Formula s) :
    p.toPForm.substFormula (subst5 φ₀ φ₁ φ₂ φ₃) = p.inst φ₀ φ₁ φ₂ φ₃ := by
  induction p with
  | v0 => simp [PForm5.toPForm, subst5, PForm5.inst]
  | v1 => simp [PForm5.toPForm, subst5, PForm5.inst]
  | v2 => simp [PForm5.toPForm, subst5, PForm5.inst]
  | v3 => simp [PForm5.toPForm, subst5, PForm5.inst]
  | top => simp [PForm5.toPForm, subst5, PForm5.inst, Formula.top_def]
  | bot => simp [PForm5.toPForm, subst5, PForm5.inst, Formula.bot_def, Formula.top_def]
  | neg _ ih => simp [PForm5.toPForm, PForm5.inst, ih]
  | imp _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.inst, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.inst, Formula.and_def, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.inst, Formula.or_def, ih₁, ih₂]
  | iff _ _ ih₁ ih₂ =>
      simp [PForm5.toPForm, PForm5.inst, Formula.iff_def, Formula.and_def, ih₁, ih₂]

private theorem PForm5.toPForm_eval (p : PForm5) (v : ℕ → Bool) :
    p.toPForm.eval v = p.eval (v 0) (v 1) (v 2) (v 3) := by
  induction p with
  | v0 | v1 | v2 | v3 => simp [PForm5.toPForm, PForm5.eval]
  | top =>
      simp only [PForm5.toPForm, PForm5.eval, PForm.eval_imp, PForm.eval_var]
      cases v 4 <;> rfl
  | bot =>
      simp only [PForm5.toPForm, PForm5.eval, PForm.eval_neg, PForm.eval_imp, PForm.eval_var]
      cases v 4 <;> rfl
  | neg _ ih => simp [PForm5.toPForm, PForm5.eval, ih]
  | imp _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.eval, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.eval, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.eval, ih₁, ih₂]
  | iff _ _ ih₁ ih₂ => simp [PForm5.toPForm, PForm5.eval, ih₁, ih₂]

/-- Every truth-table tautology in `PForm5` instantiates to a `Formula.IsTautologyInstance`. -/
theorem PForm5.isTautologyInstance {s : LangSig} (p : PForm5) (φ₀ φ₁ φ₂ φ₃ : Formula s)
    (hp : ∀ b₀ b₁ b₂ b₃ : Bool, p.eval b₀ b₁ b₂ b₃ = true) :
    (p.inst φ₀ φ₁ φ₂ φ₃).IsTautologyInstance := by
  rw [Formula.isTautologyInstance_iff]
  refine ⟨p.toPForm, subst5 φ₀ φ₁ φ₂ φ₃, PForm.isTautology_iff.mpr fun v ↦ ?_,
    p.substFormula_toPForm φ₀ φ₁ φ₂ φ₃⟩
  rw [PForm5.toPForm_eval]
  exact hp (v 0) (v 1) (v 2) (v 3)

theorem C2Proves.taut4 {s : LangSig} (p : PForm5) (φ₀ φ₁ φ₂ φ₃ : Formula s)
    (hp : ∀ b₀ b₁ b₂ b₃ : Bool, p.eval b₀ b₁ b₂ b₃ = true) :
    C2Proves (p.inst φ₀ φ₁ φ₂ φ₃) :=
  .pl (p.isTautologyInstance φ₀ φ₁ φ₂ φ₃ hp)

/-- Conditional monotonicity in $\mathsf{C2}$: from $\vdash \psi \supset \chi$ infer
$\vdash (\phi > \psi) \supset (\phi > \chi)$. -/
theorem C2Proves.would_mono {s : LangSig} {ψ χ : Formula s} (φ : Formula s)
    (h : C2Proves (.imp ψ χ)) : C2Proves (.imp (.would φ ψ) (.would φ χ)) := by
  have h1 : C2Proves (.imp (Formula.conjList [ψ]) χ) := by
    rw [Formula.conjList_cons, Formula.conjList_nil]
    exact .mp h (taut4 (.imp (.imp .v0 .v1) (.imp (.and .v0 .top) .v1)) ψ χ .top .top (by decide))
  have h2 := C2Proves.cnec φ [ψ] χ h1
  rw [List.map_cons, List.map_nil, Formula.conjList_cons, Formula.conjList_nil] at h2
  exact .mp h2 (taut4 (.imp (.imp (.and .v0 .top) .v1) (.imp .v0 .v1))
    (.would φ ψ) (.would φ χ) .top .top (by decide))

/-- Conditional necessitation in $\mathsf{C2}$: from $\vdash \chi$ infer $\vdash \phi > \chi$. -/
theorem C2Proves.would_intro {s : LangSig} {χ : Formula s} (φ : Formula s)
    (h : C2Proves χ) : C2Proves (.would φ χ) := by
  have himp : C2Proves (.imp φ χ) :=
    .mp h (taut4 (.imp .v1 (.imp .v0 .v1)) φ χ .top .top (by decide))
  exact .mp (.idAx φ) (would_mono φ himp)

/-- Binary conditional agglomeration in $\mathsf{C2}$: from
$\vdash (\psi_1 \wedge \psi_2) \supset \chi$ infer
$\vdash ((\phi > \psi_1) \wedge (\phi > \psi_2)) \supset (\phi > \chi)$. -/
theorem C2Proves.would_map2 {s : LangSig} {ψ₁ ψ₂ χ : Formula s} (φ : Formula s)
    (h : C2Proves (.imp (ψ₁.and ψ₂) χ)) :
    C2Proves (.imp ((Formula.would φ ψ₁).and (.would φ ψ₂)) (.would φ χ)) := by
  have h1 : C2Proves (.imp (Formula.conjList [ψ₁, ψ₂]) χ) := by
    rw [Formula.conjList_cons, Formula.conjList_cons, Formula.conjList_nil]
    exact .mp h (taut4 (.imp (.imp (.and .v0 .v1) .v2) (.imp (.and .v0 (.and .v1 .top)) .v2))
      ψ₁ ψ₂ χ .top (by decide))
  have h2 := C2Proves.cnec φ [ψ₁, ψ₂] χ h1
  rw [List.map_cons, List.map_cons, List.map_nil, Formula.conjList_cons,
    Formula.conjList_cons, Formula.conjList_nil] at h2
  exact .mp h2 (taut4 (.imp (.imp (.and .v0 (.and .v1 .top)) .v2) (.imp (.and .v0 .v1) .v2))
    (.would φ ψ₁) (.would φ ψ₂) (.would φ χ) .top (by decide))

/-- The $\mathsf{MOD}$ theorem (`main.tex` line 730):
$\vdash_{\mathsf{C2}} (\neg\phi > \bot) \supset (\psi > \phi)$ (using `cso`, `cem`, `idAx`, and
`cnec`). -/
theorem C2Proves.mod {s : LangSig} (φ ψ : Formula s) :
    C2Proves (.imp (.nec φ) (.would ψ φ)) := by
  have h_bot_ψ : C2Proves (.imp .bot ψ) :=
    taut4 (.imp .bot .v0) ψ .top .top .top (by decide)
  have h_bot_φ : C2Proves (.imp .bot φ) :=
    taut4 (.imp .bot .v0) φ .top .top .top (by decide)
  have h1 : C2Proves (.imp (.nec φ) (.would (.neg φ) ψ)) := by
    rw [Formula.nec_def]
    exact would_mono (.neg φ) h_bot_ψ
  have h2 : C2Proves (.imp (.nec φ) (.would (.neg φ) φ)) := by
    rw [Formula.nec_def]
    exact would_mono (.neg φ) h_bot_φ
  have hcso := C2Proves.cso (.neg φ) ψ φ
  have hcem := C2Proves.cem ψ φ
  have hstep1 : C2Proves (.imp (.nec φ) (.imp (.would ψ (.neg φ)) (.would ψ φ))) := by
    have hBC : C2Proves (.imp (.nec φ) ((Formula.would (.neg φ) ψ).and (.would (.neg φ) φ))) := by
      have ht := taut4 (.imp (.imp .v0 .v1) (.imp (.imp .v0 .v2) (.imp .v0 (.and .v1 .v2))))
        (.nec φ) (.would (.neg φ) ψ) (.would (.neg φ) φ) .top (by decide)
      exact .mp h2 (.mp h1 ht)
    have hRearr : C2Proves (.imp ((Formula.would (.neg φ) ψ).and (.would (.neg φ) φ))
        (.imp (.would ψ (.neg φ)) (.would ψ φ))) := by
      have ht := taut4
        (.imp (.imp (.and .v0 (.and .v2 .v1)) .v3)
          (.imp (.and .v0 .v1) (.imp .v2 .v3)))
        (.would (.neg φ) ψ) (.would (.neg φ) φ) (.would ψ (.neg φ)) (.would ψ φ) (by decide)
      exact .mp hcso ht
    have htr := taut4 (.imp (.imp .v0 .v1) (.imp (.imp .v1 .v2) (.imp .v0 .v2)))
      (.nec φ) ((Formula.would (.neg φ) ψ).and (.would (.neg φ) φ))
      (.imp (.would ψ (.neg φ)) (.would ψ φ)) .top (by decide)
    exact .mp hRearr (.mp hBC htr)
  have hfinish := taut4
    (.imp (.or .v1 .v2) (.imp (.imp .v0 (.imp .v2 .v1)) (.imp .v0 .v1)))
    (.nec φ) (.would ψ φ) (.would ψ (.neg φ)) .top (by decide)
  exact .mp hstep1 (.mp hcem hfinish)

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2}$. -/
theorem C2Proves.toQC2 {φ : Formula .base} (h : C2Proves φ) : QC2Proves φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2_=}$. -/
theorem C2Proves.toQC2Eq {φ : Formula .withEq} (h : C2Proves φ) : QC2EqProves φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2}_{\Box\mathrm{BF}}$. -/
theorem C2Proves.toQC2ModalBF {φ : Formula .base} (h : C2Proves φ) : QC2ModalBFProves φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2}_{=,\Box\mathrm{BF}}$. -/
theorem C2Proves.toQC2EqModalBF {φ : Formula .withEq} (h : C2Proves φ) :
    QC2EqModalBFProves φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2^v_{E/=}}$. -/
theorem C2Proves.toQC2v (vs : VarDomSig) {φ : Formula vs.toLangSig} (h : C2Proves φ) :
    QC2vProves vs φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih

/-- Embedding of $\mathsf{QC2^v_{E/=}}$ into $\mathsf{QC2^c_{E/=}}$. -/
theorem QC2vProves.toQC2c {vs : VarDomSig} {φ : Formula vs.toLangSig} (h : QC2vProves vs φ) :
    QC2cProves vs φ := by
  induction h with
  | pl hp => exact .pl hp
  | idAx α => exact .idAx α
  | cso α β γ => exact .cso α β γ
  | cen α β => exact .cen α β
  | cem α β => exact .cem α β
  | allElim x y α => exact .allElim x y α
  | idExtra hex => exact .idExtra hex
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec α ψs χ _ ih => exact .cnec α ψs χ ih
  | allIntro hα hψ hφ _ ih => exact .allIntro hα hψ hφ ih

/-- Embedding of $\mathsf{C2}$ into $\mathsf{QC2^c_{E/=}}$. -/
theorem C2Proves.toQC2c (vs : VarDomSig) {φ : Formula vs.toLangSig} (h : C2Proves φ) :
    QC2cProves vs φ :=
  (h.toQC2v vs).toQC2c

/-- Embedding of `QSTWithoutRule17Proves` into `QSTProves`. -/
theorem QSTWithoutRule17Proves.toQST {φ : Formula .withEq} (h : QSTWithoutRule17Proves φ) :
    QSTProves φ := by
  induction h with
  | pl hp => exact .pl hp
  | kNec α β => exact .kNec α β
  | necImpWould α β => exact .necImpWould α β
  | posWouldCons α β => exact .posWouldCons α β
  | wouldOr α β γ => exact .wouldOr α β γ
  | cen α β => exact .cen α β
  | cso α β γ => exact .cso α β γ
  | allElim x y t α hyt => exact .allElim x y t α hyt
  | allDom x y α hyx => exact .allDom x y α hyx
  | eqRefl s => exact .eqRefl s
  | eqSubst hrep => exact .eqSubst hrep
  | posEqImpNecEq x y => exact .posEqImpNecEq x y
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec ψ _ ih => exact .cnec ψ ih
  | genImp hx _ ih => exact .genImp hx ih
  | genNestedWould hx _ ih => exact .genNestedWould hx ih

/-! ### Relativized Descending-Sequence Sentence $\mathsf{DS}_G$ -/

/-- Designated second unary predicate $G(x) \coloneqq P^1_1(x)$. -/
def Formula.predG {s : LangSig} (x : ℕ) : Formula s :=
  unaryPred 1 x

theorem Formula.predG_def {s : LangSig} (x : ℕ) :
    (predG x : Formula s) = unaryPred 1 x := by rfl

@[simp]
theorem Formula.freeVars_predG {s : LangSig} (x : ℕ) :
    (Formula.predG x : Formula s).freeVars = {x} := by
  simp [predG_def]

/-- Relativized descending-sequence sentence
$\mathsf{DS}_G \coloneqq \exists x_0\,G(x_0) \wedge \forall x_0\,(G(x_0) \supset \Diamond F(x_0))
\wedge \forall x_0\,(G(x_0) \supset \exists x_1\,(G(x_1) \wedge
((F(x_0) \vee F(x_1)) > \neg F(x_0))))$
used to witness selection-frame incompleteness for logics with conditional Barcan or locally
constant domains. -/
def dsRelFormula {s : LangSig} : Formula s :=
  (Formula.ex 0 (.predG 0)).and
    ((Formula.all 0 (.imp (.predG 0) (Formula.predF 0).pos)).and
      (Formula.all 0 (.imp (.predG 0)
        (Formula.ex 1 ((Formula.predG 1).and
          (.would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0))))))))

theorem dsRelFormula_def {s : LangSig} :
    (dsRelFormula : Formula s) =
      (Formula.ex 0 (.predG 0)).and
        ((Formula.all 0 (.imp (.predG 0) (Formula.predF 0).pos)).and
          (Formula.all 0 (.imp (.predG 0)
            (Formula.ex 1 ((Formula.predG 1).and
              (.would ((Formula.predF 0).or (.predF 1)) (.neg (.predF 0)))))))) := by rfl

@[simp]
theorem freeVars_dsRelFormula {s : LangSig} : (dsRelFormula : Formula s).freeVars = ∅ := by
  ext z
  simp [dsRelFormula_def]
  omega

@[simp]
theorem embedBase_dsRelFormula {s : LangSig} :
    (dsRelFormula : Formula .base).embedBase (s := s) = dsRelFormula := by
  simp [dsRelFormula_def, Formula.ex_def, Formula.and_def, Formula.or_def, Formula.pos_def,
    Formula.bot_def, Formula.top_def, Formula.nullaryPred_def, Formula.predF_def,
    Formula.predG_def, Formula.unaryPred_def]

@[simp]
theorem translateEToEq_dsRelFormula :
    (dsRelFormula : Formula .withE).translateEToEq = dsRelFormula := by
  simp [dsRelFormula_def, Formula.ex_def, Formula.and_def, Formula.or_def, Formula.pos_def,
    Formula.bot_def, Formula.top_def, Formula.nullaryPred_def, Formula.predF_def,
    Formula.predG_def, Formula.unaryPred_def]

end Papers.arxiv_2602_04073
