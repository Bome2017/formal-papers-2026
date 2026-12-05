module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting

/-!
# Syntax, Substitution, and $\beta$-Confluence of $\lambda P2$

This module formalizes the two-sorted de Bruijn syntax, simultaneous renaming and substitution,
one-step $\beta$-reduction, Takahashi parallel reduction, and the Church–Rosser confluence
theorem for second-order dependent type theory $\lambda P2$ under standard Lean axioms, following
Section 2 of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*
(`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.VarSort`, `LambdaP2.ExprClass`, `LambdaP2.PTerm`, `LambdaP2.IsSort`,
  `LambdaP2.PTerm.headClass`: two-sorted de Bruijn pseudo-terms, sorts, and head classification.
* `LambdaP2.PTerm.ren`, `LambdaP2.PTerm.shiftT1`, `LambdaP2.PTerm.shiftC1`,
  `LambdaP2.PTerm.subst`, `LambdaP2.PTerm.substT0`, `LambdaP2.PTerm.substC0`,
  `LambdaP2.PTerm.arrow`, `LambdaP2.PTerm.arrowTT`, `LambdaP2.PTerm.arrowTK`,
  `LambdaP2.PTerm.arrowCT`: simultaneous renaming, substitution, and non-dependent arrows.
* `LambdaP2.BetaStep`, `LambdaP2.BetaConv`, `LambdaP2.ParStep`, `LambdaP2.PTerm.completeDev`,
  `LambdaP2.isConfluent_betaStep`, `LambdaP2.isChurchRosser_betaStep`,
  `LambdaP2.pi_inj_of_betaConv`: $\beta$-reduction, conversion, confluence, and $\Pi$-injectivity.

## Source correspondence

- `arXiv:2603.04014` (v1), Section 2 (`SBpaper.tex`, lines 476–487):
  `LambdaP2.PTerm`, `LambdaP2.BetaStep`, `LambdaP2.BetaConv`, `LambdaP2.isConfluent_betaStep`,
  `LambdaP2.isChurchRosser_betaStep`.
- `arXiv:2603.04014` (v1), Section 2 (`SBpaper.tex`, lines 546–590):
  `LambdaP2.VarSort`, `LambdaP2.ExprClass`, `LambdaP2.PTerm.headClass`.

## Formalization notes

None (see `Papers/arxiv_2603_04014/Typing.lean` and `Papers/arxiv_2603_04014/README.md` for the
printed `(var)` and `(weak)` rule note).
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2

section SyntaxAndSubstitution

/-- Variable sort distinguishing term variables ($\mathrm{Var}^{\star}$) from constructor variables
($\mathrm{Var}^{\mathsf{Kind}}$). -/
inductive VarSort : Type | term | ctor deriving DecidableEq, Repr

/-- Syntactic expression classes of well-typed $\lambda P2$ expressions. -/
inductive ExprClass : Type | sortBox | kind | ctor | term deriving DecidableEq, Repr

/-- Two-sorted de Bruijn pseudo-terms of $\lambda P2$. -/
inductive PTerm : Type
  | star | box | tvar : ℕ → PTerm | cvar : ℕ → PTerm
  | pi : VarSort → PTerm → PTerm → PTerm
  | lam : VarSort → PTerm → PTerm → PTerm
  | app : PTerm → PTerm → PTerm
  deriving DecidableEq, Repr

/-- Predicate characterizing the two sorts $\star$ and $\mathsf{Kind}$ of $\lambda P2$. -/
def IsSort (s : PTerm) : Prop := s = .star ∨ s = .box

/-- Definitional expansion of `IsSort`. -/
theorem isSort_def (s : PTerm) : IsSort s = (s = .star ∨ s = .box) := rfl

@[simp, grind =] theorem isSort_iff {s : PTerm} : IsSort s ↔ s = .star ∨ s = .box := Iff.rfl
/-- $\star$ is a sort of $\lambda P2$. -/
theorem isSort_star : IsSort .star := Or.inl rfl
/-- $\mathsf{Kind}$ is a sort of $\lambda P2$. -/
theorem isSort_box : IsSort .box := Or.inr rfl

namespace PTerm

/-- Syntactic head classification of a pseudo-term into `sortBox`, `kind`, `ctor`, or `term`. -/
def headClass : PTerm → ExprClass
  | .box => .sortBox | .star => .kind | .cvar _ => .ctor | .tvar _ => .term
  | .pi _ _ B => if B.headClass = .kind then .kind else .ctor
  | .lam _ _ b => b.headClass | .app f _ => f.headClass

@[simp, grind =] theorem headClass_box : headClass .box = .sortBox := rfl
@[simp, grind =] theorem headClass_star : headClass .star = .kind := rfl
@[simp, grind =] theorem headClass_cvar (n : ℕ) : headClass (.cvar n) = .ctor := rfl
@[simp, grind =] theorem headClass_tvar (n : ℕ) : headClass (.tvar n) = .term := rfl
@[simp, grind =] theorem headClass_pi (vs : VarSort) (U B : PTerm) :
    headClass (.pi vs U B) = if B.headClass = .kind then .kind else .ctor := rfl
@[simp, grind =] theorem headClass_lam (vs : VarSort) (U b : PTerm) :
    headClass (.lam vs U b) = b.headClass := rfl
@[simp, grind =] theorem headClass_app (f a : PTerm) : headClass (.app f a) = f.headClass := rfl

/-- Lifts a variable renaming `f : ℕ → ℕ` under one binder of the same sort. -/
def liftRen (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => f n + 1

@[simp, grind =] theorem liftRen_zero (f : ℕ → ℕ) : liftRen f 0 = 0 := rfl
@[simp, grind =] theorem liftRen_succ (f : ℕ → ℕ) (n : ℕ) : liftRen f (n + 1) = f n + 1 := rfl
@[simp, grind =] theorem liftRen_id : liftRen id = id := by funext n; cases n <;> rfl
theorem liftRen_comp (f g : ℕ → ℕ) : liftRen (f ∘ g) = liftRen f ∘ liftRen g := by
  funext n; cases n <;> rfl

/-- Simultaneous two-sorted renaming on pseudo-terms. -/
def ren (ft fc : ℕ → ℕ) : PTerm → PTerm
  | .star => .star | .box => .box | .tvar n => .tvar (ft n) | .cvar n => .cvar (fc n)
  | .pi .term U T => .pi .term (U.ren ft fc) (T.ren (liftRen ft) fc)
  | .pi .ctor U T => .pi .ctor (U.ren ft fc) (T.ren ft (liftRen fc))
  | .lam .term U b => .lam .term (U.ren ft fc) (b.ren (liftRen ft) fc)
  | .lam .ctor U b => .lam .ctor (U.ren ft fc) (b.ren ft (liftRen fc))
  | .app f a => .app (f.ren ft fc) (a.ren ft fc)

@[simp, grind =] theorem ren_star (ft fc : ℕ → ℕ) : star.ren ft fc = .star := rfl
@[simp, grind =] theorem ren_box (ft fc : ℕ → ℕ) : box.ren ft fc = .box := rfl
@[simp, grind =] theorem ren_tvar (ft fc : ℕ → ℕ) (n : ℕ) : (tvar n).ren ft fc = .tvar (ft n) := rfl
@[simp, grind =] theorem ren_cvar (ft fc : ℕ → ℕ) (n : ℕ) : (cvar n).ren ft fc = .cvar (fc n) := rfl
@[simp, grind =] theorem ren_pi_term (ft fc : ℕ → ℕ) (U T : PTerm) :
    (pi .term U T).ren ft fc = .pi .term (U.ren ft fc) (T.ren (liftRen ft) fc) := rfl
@[simp, grind =] theorem ren_pi_ctor (ft fc : ℕ → ℕ) (U T : PTerm) :
    (pi .ctor U T).ren ft fc = .pi .ctor (U.ren ft fc) (T.ren ft (liftRen fc)) := rfl
@[simp, grind =] theorem ren_lam_term (ft fc : ℕ → ℕ) (U b : PTerm) :
    (lam .term U b).ren ft fc = .lam .term (U.ren ft fc) (b.ren (liftRen ft) fc) := rfl
@[simp, grind =] theorem ren_lam_ctor (ft fc : ℕ → ℕ) (U b : PTerm) :
    (lam .ctor U b).ren ft fc = .lam .ctor (U.ren ft fc) (b.ren ft (liftRen fc)) := rfl
@[simp, grind =] theorem ren_app (ft fc : ℕ → ℕ) (f a : PTerm) :
    (app f a).ren ft fc = .app (f.ren ft fc) (a.ren ft fc) := rfl

@[simp, grind =]
theorem ren_id (M : PTerm) : M.ren id id = M := by
  induction M with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT => cases vs <;> simp only [ren_pi_term, ren_pi_ctor, liftRen_id, ihU, ihT]
  | lam vs _ _ ihU ihb => cases vs <;> simp only [ren_lam_term, ren_lam_ctor, liftRen_id, ihU, ihb]
  | app _ _ ihf iha => simp only [ren_app, ihf, iha]

@[simp, grind =]
theorem ren_comp (ft₁ fc₁ ft₂ fc₂ : ℕ → ℕ) (M : PTerm) :
    (M.ren ft₂ fc₂).ren ft₁ fc₁ = M.ren (ft₁ ∘ ft₂) (fc₁ ∘ fc₂) := by
  induction M generalizing ft₁ fc₁ ft₂ fc₂ with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT =>
    cases vs <;> simp only [ren_pi_term, ren_pi_ctor, ihU, ihT, liftRen_comp]
  | lam vs _ _ ihU ihb =>
    cases vs <;> simp only [ren_lam_term, ren_lam_ctor, ihU, ihb, liftRen_comp]
  | app _ _ ihf iha => simp only [ren_app, ihf, iha]

/-- Shifts all free term variables upward by `1`. -/
def shiftT1 (M : PTerm) : PTerm := M.ren Nat.succ id
/-- Definitional expansion of `shiftT1`. -/
theorem shiftT1_def (M : PTerm) : M.shiftT1 = M.ren Nat.succ id := rfl

/-- Shifts all free constructor variables upward by `1`. -/
def shiftC1 (M : PTerm) : PTerm := M.ren id Nat.succ
/-- Definitional expansion of `shiftC1`. -/
theorem shiftC1_def (M : PTerm) : M.shiftC1 = M.ren id Nat.succ := rfl

@[simp, grind =] theorem shiftT1_star : shiftT1 .star = .star := rfl
@[simp, grind =] theorem shiftT1_box : shiftT1 .box = .box := rfl
@[simp, grind =] theorem shiftT1_tvar (n : ℕ) : shiftT1 (.tvar n) = .tvar (n + 1) := rfl
@[simp, grind =] theorem shiftT1_cvar (n : ℕ) : shiftT1 (.cvar n) = .cvar n := rfl
@[simp, grind =] theorem shiftT1_app (f a : PTerm) :
    shiftT1 (.app f a) = .app (shiftT1 f) (shiftT1 a) := rfl
@[simp, grind =] theorem shiftC1_star : shiftC1 .star = .star := rfl
@[simp, grind =] theorem shiftC1_box : shiftC1 .box = .box := rfl
@[simp, grind =] theorem shiftC1_tvar (n : ℕ) : shiftC1 (.tvar n) = .tvar n := rfl
@[simp, grind =] theorem shiftC1_cvar (n : ℕ) : shiftC1 (.cvar n) = .cvar (n + 1) := rfl
@[simp, grind =] theorem shiftC1_app (f a : PTerm) :
    shiftC1 (.app f a) = .app (shiftC1 f) (shiftC1 a) := rfl

@[simp, grind =]
theorem shiftT1_shiftC1_comm (M : PTerm) : (M.shiftC1).shiftT1 = (M.shiftT1).shiftC1 := by
  simp only [shiftT1_def, shiftC1_def, ren_comp]; rfl

@[simp, grind =]
theorem headClass_ren (ft fc : ℕ → ℕ) (M : PTerm) : (M.ren ft fc).headClass = M.headClass := by
  induction M generalizing ft fc with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ _ ihT => cases vs <;> simp only [ren_pi_term, ren_pi_ctor, headClass_pi, ihT]
  | lam vs _ _ _ ihb => cases vs <;> simp only [ren_lam_term, ren_lam_ctor, headClass_lam, ihb]
  | app _ _ ihf _ => simp only [ren_app, headClass_app, ihf]

/-- Lifts a term-variable substitution `σt` under a term binder. -/
def liftSubstT (σt : ℕ → PTerm) : ℕ → PTerm | 0 => .tvar 0 | n + 1 => (σt n).shiftT1
/-- Lifts a constructor-variable substitution `σc` under a constructor binder. -/
def liftSubstC (σc : ℕ → PTerm) : ℕ → PTerm | 0 => .cvar 0 | n + 1 => (σc n).shiftC1

@[simp, grind =] theorem liftSubstT_zero (σt : ℕ → PTerm) : liftSubstT σt 0 = .tvar 0 := rfl
@[simp, grind =] theorem liftSubstT_succ (σt : ℕ → PTerm) (n : ℕ) :
    liftSubstT σt (n + 1) = (σt n).shiftT1 := rfl
@[simp, grind =] theorem liftSubstT_tvar : liftSubstT tvar = tvar := by funext n; cases n <;> rfl
@[simp, grind =] theorem liftSubstC_zero (σc : ℕ → PTerm) : liftSubstC σc 0 = .cvar 0 := rfl
@[simp, grind =] theorem liftSubstC_succ (σc : ℕ → PTerm) (n : ℕ) :
    liftSubstC σc (n + 1) = (σc n).shiftC1 := rfl
@[simp, grind =] theorem liftSubstC_cvar : liftSubstC cvar = cvar := by funext n; cases n <;> rfl

/-- Simultaneous two-sorted substitution on pseudo-terms. -/
def subst (σt σc : ℕ → PTerm) : PTerm → PTerm
  | .star => .star | .box => .box | .tvar n => σt n | .cvar n => σc n
  | .pi .term U T => .pi .term (U.subst σt σc) (T.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1))
  | .pi .ctor U T => .pi .ctor (U.subst σt σc) (T.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc))
  | .lam .term U b => .lam .term (U.subst σt σc) (b.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1))
  | .lam .ctor U b => .lam .ctor (U.subst σt σc) (b.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc))
  | .app f a => .app (f.subst σt σc) (a.subst σt σc)

@[simp, grind =] theorem subst_star (σt σc : ℕ → PTerm) : star.subst σt σc = .star := rfl
@[simp, grind =] theorem subst_box (σt σc : ℕ → PTerm) : box.subst σt σc = .box := rfl
@[simp, grind =] theorem subst_tvar (σt σc : ℕ → PTerm) (n : ℕ) : (tvar n).subst σt σc = σt n := rfl
@[simp, grind =] theorem subst_cvar (σt σc : ℕ → PTerm) (n : ℕ) : (cvar n).subst σt σc = σc n := rfl
@[simp, grind =] theorem subst_pi_term (σt σc : ℕ → PTerm) (U T : PTerm) :
    (pi .term U T).subst σt σc =
      .pi .term (U.subst σt σc) (T.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1)) := rfl
@[simp, grind =] theorem subst_pi_ctor (σt σc : ℕ → PTerm) (U T : PTerm) :
    (pi .ctor U T).subst σt σc =
      .pi .ctor (U.subst σt σc) (T.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)) := rfl
@[simp, grind =] theorem subst_lam_term (σt σc : ℕ → PTerm) (U b : PTerm) :
    (lam .term U b).subst σt σc =
      .lam .term (U.subst σt σc) (b.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1)) := rfl
@[simp, grind =] theorem subst_lam_ctor (σt σc : ℕ → PTerm) (U b : PTerm) :
    (lam .ctor U b).subst σt σc =
      .lam .ctor (U.subst σt σc) (b.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)) := rfl
@[simp, grind =] theorem subst_app (σt σc : ℕ → PTerm) (f a : PTerm) :
    (app f a).subst σt σc = .app (f.subst σt σc) (a.subst σt σc) := rfl

@[simp, grind =]
theorem subst_id (M : PTerm) : M.subst tvar cvar = M := by
  induction M with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT =>
    cases vs
    · have hc : (fun n ↦ (cvar n).shiftT1) = cvar := rfl
      simp only [subst_pi_term, liftSubstT_tvar, hc, ihU, ihT]
    · have ht : (fun n ↦ (tvar n).shiftC1) = tvar := rfl
      simp only [subst_pi_ctor, liftSubstC_cvar, ht, ihU, ihT]
  | lam vs _ _ ihU ihb =>
    cases vs
    · have hc : (fun n ↦ (cvar n).shiftT1) = cvar := rfl
      simp only [subst_lam_term, liftSubstT_tvar, hc, ihU, ihb]
    · have ht : (fun n ↦ (tvar n).shiftC1) = tvar := rfl
      simp only [subst_lam_ctor, liftSubstC_cvar, ht, ihU, ihb]
  | app _ _ ihf iha => simp only [subst_app, ihf, iha]

@[simp, grind =]
theorem subst_ren (σt σc : ℕ → PTerm) (ft fc : ℕ → ℕ) (M : PTerm) :
    (M.ren ft fc).subst σt σc = M.subst (σt ∘ ft) (σc ∘ fc) := by
  induction M generalizing σt σc ft fc with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT =>
    cases vs <;> simp only [ren_pi_term, ren_pi_ctor, subst_pi_term, subst_pi_ctor, ihU, ihT] <;>
      (congr 1; congr 1; funext n; cases n <;> rfl)
  | lam vs _ _ ihU ihb =>
    cases vs <;>
      simp only [ren_lam_term, ren_lam_ctor, subst_lam_term, subst_lam_ctor, ihU, ihb] <;>
      (congr 1; congr 1; funext n; cases n <;> rfl)
  | app _ _ ihf iha => simp only [ren_app, subst_app, ihf, iha]

@[simp, grind =]
theorem ren_subst (ft fc : ℕ → ℕ) (σt σc : ℕ → PTerm) (M : PTerm) :
    (M.subst σt σc).ren ft fc =
      M.subst (fun n ↦ (σt n).ren ft fc) (fun n ↦ (σc n).ren ft fc) := by
  induction M generalizing ft fc σt σc with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT =>
    cases vs
    · simp only [subst_pi_term, ren_pi_term, ihU, ihT]; congr 1; congr 1
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstT_succ, shiftT1_def, ren_comp]; rfl
      · funext n; simp only [shiftT1_def, ren_comp]; rfl
    · simp only [subst_pi_ctor, ren_pi_ctor, ihU, ihT]; congr 1; congr 1
      · funext n; simp only [shiftC1_def, ren_comp]; rfl
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstC_succ, shiftC1_def, ren_comp]; rfl
  | lam vs _ _ ihU ihb =>
    cases vs
    · simp only [subst_lam_term, ren_lam_term, ihU, ihb]; congr 1; congr 1
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstT_succ, shiftT1_def, ren_comp]; rfl
      · funext n; simp only [shiftT1_def, ren_comp]; rfl
    · simp only [subst_lam_ctor, ren_lam_ctor, ihU, ihb]; congr 1; congr 1
      · funext n; simp only [shiftC1_def, ren_comp]; rfl
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstC_succ, shiftC1_def, ren_comp]; rfl
  | app _ _ ihf iha => simp only [subst_app, ren_app, ihf, iha]

@[simp, grind =]
theorem subst_subst (τt τc σt σc : ℕ → PTerm) (M : PTerm) :
    (M.subst σt σc).subst τt τc =
      M.subst (fun n ↦ (σt n).subst τt τc) (fun n ↦ (σc n).subst τt τc) := by
  induction M generalizing τt τc σt σc with
  | star | box | tvar _ | cvar _ => rfl
  | pi vs _ _ ihU ihT =>
    cases vs
    · simp only [subst_pi_term, ihU, ihT]; congr 1; congr 1
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstT_succ, shiftT1_def, subst_ren, ren_subst]; rfl
      · funext n; simp only [shiftT1_def, subst_ren, ren_subst]; rfl
    · simp only [subst_pi_ctor, ihU, ihT]; congr 1; congr 1
      · funext n; simp only [shiftC1_def, subst_ren, ren_subst]; rfl
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstC_succ, shiftC1_def, subst_ren, ren_subst]; rfl
  | lam vs _ _ ihU ihb =>
    cases vs
    · simp only [subst_lam_term, ihU, ihb]; congr 1; congr 1
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstT_succ, shiftT1_def, subst_ren, ren_subst]; rfl
      · funext n; simp only [shiftT1_def, subst_ren, ren_subst]; rfl
    · simp only [subst_lam_ctor, ihU, ihb]; congr 1; congr 1
      · funext n; simp only [shiftC1_def, subst_ren, ren_subst]; rfl
      · funext n
        cases n with
        | zero => rfl
        | succ _ => simp only [liftSubstC_succ, shiftC1_def, subst_ren, ren_subst]; rfl
  | app _ _ ihf iha => simp only [subst_app, ihf, iha]

/-- Single-variable environment replacing term index `0` by `a`. -/
def substT0Env (a : PTerm) : ℕ → PTerm | 0 => a | n + 1 => .tvar n
/-- Single-variable environment replacing constructor index `0` by `P`. -/
def substC0Env (P : PTerm) : ℕ → PTerm | 0 => P | n + 1 => .cvar n

@[simp, grind =] theorem substT0Env_zero (a : PTerm) : substT0Env a 0 = a := rfl
@[simp, grind =] theorem substT0Env_succ (a : PTerm) (n : ℕ) : substT0Env a (n + 1) = .tvar n := rfl
@[simp, grind =] theorem substC0Env_zero (P : PTerm) : substC0Env P 0 = P := rfl
@[simp, grind =] theorem substC0Env_succ (P : PTerm) (n : ℕ) : substC0Env P (n + 1) = .cvar n := rfl

/-- Term-variable $\beta$-substitution `M[x₀ := a]`. -/
def substT0 (a M : PTerm) : PTerm := M.subst (substT0Env a) cvar
/-- Definitional expansion of `substT0`. -/
theorem substT0_def (a M : PTerm) : substT0 a M = M.subst (substT0Env a) cvar := rfl

/-- Constructor-variable $\beta$-substitution `M[α₀ := P]`. -/
def substC0 (P M : PTerm) : PTerm := M.subst tvar (substC0Env P)
/-- Definitional expansion of `substC0`. -/
theorem substC0_def (P M : PTerm) : substC0 P M = M.subst tvar (substC0Env P) := rfl

@[simp, grind =] theorem substT0_star (a : PTerm) : substT0 a .star = .star := rfl
@[simp, grind =] theorem substT0_box (a : PTerm) : substT0 a .box = .box := rfl
@[simp, grind =] theorem substT0_tvar_zero (a : PTerm) : substT0 a (.tvar 0) = a := rfl
@[simp, grind =] theorem substT0_tvar_succ (a : PTerm) (n : ℕ) :
    substT0 a (.tvar (n + 1)) = .tvar n := rfl
@[simp, grind =] theorem substT0_cvar (a : PTerm) (n : ℕ) : substT0 a (.cvar n) = .cvar n := rfl
@[simp, grind =] theorem substT0_app (a f x : PTerm) :
    substT0 a (.app f x) = .app (substT0 a f) (substT0 a x) := rfl
@[simp, grind =] theorem substC0_star (P : PTerm) : substC0 P .star = .star := rfl
@[simp, grind =] theorem substC0_box (P : PTerm) : substC0 P .box = .box := rfl
@[simp, grind =] theorem substC0_tvar (P : PTerm) (n : ℕ) : substC0 P (.tvar n) = .tvar n := rfl
@[simp, grind =] theorem substC0_cvar_zero (P : PTerm) : substC0 P (.cvar 0) = P := rfl
@[simp, grind =] theorem substC0_cvar_succ (P : PTerm) (n : ℕ) :
    substC0 P (.cvar (n + 1)) = .cvar n := rfl
@[simp, grind =] theorem substC0_app (P f x : PTerm) :
    substC0 P (.app f x) = .app (substC0 P f) (substC0 P x) := rfl

@[simp, grind =]
theorem substT0_shiftT1 (a M : PTerm) : substT0 a M.shiftT1 = M := by
  simp only [substT0_def, shiftT1_def, subst_ren]; exact subst_id M

@[simp, grind =]
theorem substC0_shiftC1 (P M : PTerm) : substC0 P M.shiftC1 = M := by
  simp only [substC0_def, shiftC1_def, subst_ren]; exact subst_id M

@[simp, grind =]
theorem ren_substT0 (ft fc : ℕ → ℕ) (a M : PTerm) :
    (substT0 a M).ren ft fc = substT0 (a.ren ft fc) (M.ren (liftRen ft) fc) := by
  simp only [substT0_def, ren_subst, subst_ren]; congr 1; funext n; cases n <;> rfl

@[simp, grind =]
theorem ren_substC0 (ft fc : ℕ → ℕ) (P M : PTerm) :
    (substC0 P M).ren ft fc = substC0 (P.ren ft fc) (M.ren ft (liftRen fc)) := by
  simp only [substC0_def, ren_subst, subst_ren]; congr 1; funext n; cases n <;> rfl

@[simp, grind =]
theorem subst_substT0 (σt σc : ℕ → PTerm) (a M : PTerm) :
    (substT0 a M).subst σt σc =
      substT0 (a.subst σt σc) (M.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1)) := by
  simp only [substT0_def, subst_subst]; congr 1
  · funext n; cases n with
    | zero => rfl
    | succ k =>
      simp only [substT0Env_succ, subst_tvar, liftSubstT_succ]; exact (substT0_shiftT1 _ _).symm
  · funext n; simp only [subst_cvar]; exact (substT0_shiftT1 _ _).symm

@[simp, grind =]
theorem subst_substC0 (σt σc : ℕ → PTerm) (P M : PTerm) :
    (substC0 P M).subst σt σc =
      substC0 (P.subst σt σc) (M.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)) := by
  simp only [substC0_def, subst_subst]; congr 1
  · funext n; simp only [subst_tvar]; exact (substC0_shiftC1 _ _).symm
  · funext n; cases n with
    | zero => rfl
    | succ k =>
      simp only [substC0Env_succ, subst_cvar, liftSubstC_succ]; exact (substC0_shiftC1 _ _).symm

private lemma headClass_liftSubstT {σt : ℕ → PTerm} (ht : ∀ n, (σt n).headClass = .term) :
    ∀ n, (liftSubstT σt n).headClass = .term
  | 0 => rfl | k + 1 => by simp only [liftSubstT_succ, shiftT1_def, headClass_ren, ht]

private lemma headClass_liftSubstC {σc : ℕ → PTerm} (hc : ∀ n, (σc n).headClass = .ctor) :
    ∀ n, (liftSubstC σc n).headClass = .ctor
  | 0 => rfl | k + 1 => by simp only [liftSubstC_succ, shiftC1_def, headClass_ren, hc]

/-- Simultaneous substitution preserves `headClass` when term variables map to `.term` and
constructor variables map to `.ctor`. -/
theorem headClass_subst {σt σc : ℕ → PTerm}
    (ht : ∀ n, (σt n).headClass = .term) (hc : ∀ n, (σc n).headClass = .ctor) (M : PTerm) :
    (M.subst σt σc).headClass = M.headClass := by
  induction M generalizing σt σc with
  | star | box => rfl
  | tvar n => exact ht n
  | cvar n => exact hc n
  | pi vs _ _ _ ihT =>
    cases vs
    · have hc' : ∀ n, ((σc n).shiftT1).headClass = .ctor := fun n ↦ by
        rw [shiftT1_def, headClass_ren, hc]
      have h := ihT (headClass_liftSubstT ht) hc'
      simp only [subst_pi_term, headClass_pi, h]
    · have ht' : ∀ n, ((σt n).shiftC1).headClass = .term := fun n ↦ by
        rw [shiftC1_def, headClass_ren, ht]
      have h := ihT ht' (headClass_liftSubstC hc)
      simp only [subst_pi_ctor, headClass_pi, h]
  | lam vs _ _ _ ihb =>
    cases vs
    · have hc' : ∀ n, ((σc n).shiftT1).headClass = .ctor := fun n ↦ by
        rw [shiftT1_def, headClass_ren, hc]
      exact ihb (headClass_liftSubstT ht) hc'
    · have ht' : ∀ n, ((σt n).shiftC1).headClass = .term := fun n ↦ by
        rw [shiftC1_def, headClass_ren, ht]
      exact ihb ht' (headClass_liftSubstC hc)
  | app _ _ ihf _ => simp only [subst_app, headClass_app, ihf ht hc]

/-- Non-dependent arrow $\sigma \to T$ binding a dummy term variable. -/
def arrow (σ T : PTerm) : PTerm := .pi .term σ (shiftT1 T)
/-- Definitional expansion of `arrow`. -/
theorem arrow_def (σ T : PTerm) : arrow σ T = .pi .term σ (shiftT1 T) := rfl
/-- Non-dependent type-to-type arrow $\sigma \to \tau$. -/
def arrowTT (σ τ : PTerm) : PTerm := arrow σ τ
/-- Definitional expansion of `arrowTT`. -/
theorem arrowTT_def (σ τ : PTerm) : arrowTT σ τ = .pi .term σ (shiftT1 τ) := rfl
/-- Non-dependent type-to-kind arrow $\sigma \to B$. -/
def arrowTK (σ B : PTerm) : PTerm := arrow σ B
/-- Definitional expansion of `arrowTK`. -/
theorem arrowTK_def (σ B : PTerm) : arrowTK σ B = .pi .term σ (shiftT1 B) := rfl
/-- Non-dependent kind-to-type arrow $A \to \tau$ binding a dummy constructor variable. -/
def arrowCT (A τ : PTerm) : PTerm := .pi .ctor A (shiftC1 τ)
/-- Definitional expansion of `arrowCT`. -/
theorem arrowCT_def (A τ : PTerm) : arrowCT A τ = .pi .ctor A (shiftC1 τ) := rfl

end PTerm

end SyntaxAndSubstitution

section ReductionAndChurchRosser

open PTerm

/-- One-step $\beta$-reduction on $\lambda P2$ pseudo-terms. -/
inductive BetaStep : PTerm → PTerm → Prop
  | betaTerm (U b a : PTerm) : BetaStep (.app (.lam .term U b) a) (substT0 a b)
  | betaCtor (U b P : PTerm) : BetaStep (.app (.lam .ctor U b) P) (substC0 P b)
  | piDom (vs : VarSort) {U U' : PTerm} (T : PTerm) :
      BetaStep U U' → BetaStep (.pi vs U T) (.pi vs U' T)
  | piBody (vs : VarSort) (U : PTerm) {T T' : PTerm} :
      BetaStep T T' → BetaStep (.pi vs U T) (.pi vs U T')
  | lamDom (vs : VarSort) {U U' : PTerm} (b : PTerm) :
      BetaStep U U' → BetaStep (.lam vs U b) (.lam vs U' b)
  | lamBody (vs : VarSort) (U : PTerm) {b b' : PTerm} :
      BetaStep b b' → BetaStep (.lam vs U b) (.lam vs U b')
  | appLeft {f f' : PTerm} (a : PTerm) : BetaStep f f' → BetaStep (.app f a) (.app f' a)
  | appRight (f : PTerm) {a a' : PTerm} : BetaStep a a' → BetaStep (.app f a) (.app f a')

/-- $\beta$-conversion (`=_{\beta}`), the equivalence closure of `BetaStep`. -/
def BetaConv : PTerm → PTerm → Prop := Relation.EqvGen BetaStep
/-- Definitional expansion of `BetaConv`. -/
theorem betaConv_def : BetaConv = Relation.EqvGen BetaStep := rfl
@[simp, grind =]
theorem betaConv_iff {M N : PTerm} : BetaConv M N ↔ Relation.EqvGen BetaStep M N := Iff.rfl

/-- Reflexivity of `BetaConv`. -/
theorem BetaConv.refl (M : PTerm) : BetaConv M M := Relation.EqvGen.refl M
/-- Symmetry of `BetaConv`. -/
theorem BetaConv.symm {M N : PTerm} (h : BetaConv M N) : BetaConv N M := Relation.EqvGen.symm M N h
/-- Transitivity of `BetaConv`. -/
theorem BetaConv.trans {M N P : PTerm} (h₁ : BetaConv M N) (h₂ : BetaConv N P) : BetaConv M P :=
  Relation.EqvGen.trans M N P h₁ h₂
/-- Every one-step $\beta$-reduction yields a $\beta$-conversion. -/
theorem BetaStep.toBetaConv {M N : PTerm} (h : BetaStep M N) : BetaConv M N :=
  Relation.EqvGen.rel M N h
/-- Every multi-step $\beta$-reduction yields a $\beta$-conversion. -/
theorem betaConv_of_reflTransGen {M N : PTerm} (h : Relation.ReflTransGen BetaStep M N) :
    BetaConv M N := Relation.EqvGen.reflTransGen_le_eqvGen BetaStep M N h

private lemma betaConv_map (F : PTerm → PTerm) (hF : ∀ {M N}, BetaStep M N → BetaStep (F M) (F N))
    {M N : PTerm} (h : BetaConv M N) : BetaConv (F M) (F N) := by
  induction h with
  | rel _ _ hs => exact (hF hs).toBetaConv | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- One-step $\beta$-reduction is preserved by simultaneous renaming. -/
theorem BetaStep.ren {M N : PTerm} (ft fc : ℕ → ℕ) (h : BetaStep M N) :
    BetaStep (M.ren ft fc) (N.ren ft fc) := by
  induction h generalizing ft fc with
  | betaTerm _ _ _ => rw [ren_substT0]; exact .betaTerm _ _ _
  | betaCtor _ _ _ => rw [ren_substC0]; exact .betaCtor _ _ _
  | piDom vs _ _ ih => cases vs <;> exact .piDom _ _ (ih ft fc)
  | piBody vs _ _ ih =>
    cases vs
    · exact .piBody .term _ (ih (liftRen ft) fc)
    · exact .piBody .ctor _ (ih ft (liftRen fc))
  | lamDom vs _ _ ih => cases vs <;> exact .lamDom _ _ (ih ft fc)
  | lamBody vs _ _ ih =>
    cases vs
    · exact .lamBody .term _ (ih (liftRen ft) fc)
    · exact .lamBody .ctor _ (ih ft (liftRen fc))
  | appLeft _ _ ih => exact .appLeft _ (ih ft fc)
  | appRight _ _ ih => exact .appRight _ (ih ft fc)

/-- $\beta$-conversion is preserved by simultaneous renaming. -/
theorem BetaConv.ren {M N : PTerm} (ft fc : ℕ → ℕ) (h : BetaConv M N) :
    BetaConv (M.ren ft fc) (N.ren ft fc) := betaConv_map (PTerm.ren ft fc) (fun hs ↦ hs.ren ft fc) h
/-- $\beta$-conversion is preserved by `shiftT1`. -/
theorem BetaConv.shiftT1 {M N : PTerm} (h : BetaConv M N) : BetaConv M.shiftT1 N.shiftT1 :=
  h.ren Nat.succ id
/-- $\beta$-conversion is preserved by `shiftC1`. -/
theorem BetaConv.shiftC1 {M N : PTerm} (h : BetaConv M N) : BetaConv M.shiftC1 N.shiftC1 :=
  h.ren id Nat.succ

/-- $\beta$-conversion is a congruence for $\Pi$-types. -/
theorem BetaConv.pi {vs : VarSort} {U U' T T' : PTerm} (hU : BetaConv U U') (hT : BetaConv T T') :
    BetaConv (.pi vs U T) (.pi vs U' T') :=
  (betaConv_map (fun X ↦ .pi vs X T) (fun hs ↦ .piDom vs T hs) hU).trans
    (betaConv_map (fun Y ↦ .pi vs U' Y) (fun hs ↦ .piBody vs U' hs) hT)

/-- $\beta$-conversion is a congruence for $\lambda$-abstractions. -/
theorem BetaConv.lam {vs : VarSort} {U U' b b' : PTerm} (hU : BetaConv U U')
    (hb : BetaConv b b') : BetaConv (.lam vs U b) (.lam vs U' b') :=
  (betaConv_map (fun X ↦ .lam vs X b) (fun hs ↦ .lamDom vs b hs) hU).trans
    (betaConv_map (fun Y ↦ .lam vs U' Y) (fun hs ↦ .lamBody vs U' hs) hb)

/-- $\beta$-conversion is a congruence for application. -/
theorem BetaConv.app {f f' a a' : PTerm} (hf : BetaConv f f') (ha : BetaConv a a') :
    BetaConv (.app f a) (.app f' a') :=
  (betaConv_map (fun X ↦ .app X a) (fun hs ↦ .appLeft a hs) hf).trans
    (betaConv_map (fun Y ↦ .app f' Y) (fun hs ↦ .appRight f' hs) ha)

/-- One-step $\beta$-reduction is preserved by simultaneous substitution into the subject term. -/
theorem BetaStep.subst_left {M N : PTerm} (σt σc : ℕ → PTerm) (h : BetaStep M N) :
    BetaStep (M.subst σt σc) (N.subst σt σc) := by
  induction h generalizing σt σc with
  | betaTerm _ _ _ => rw [subst_substT0]; exact .betaTerm _ _ _
  | betaCtor _ _ _ => rw [subst_substC0]; exact .betaCtor _ _ _
  | piDom vs _ _ ih => cases vs <;> exact .piDom _ _ (ih σt σc)
  | piBody vs _ _ ih =>
    cases vs
    · exact .piBody .term _ (ih (liftSubstT σt) (fun n ↦ (σc n).shiftT1))
    · exact .piBody .ctor _ (ih (fun n ↦ (σt n).shiftC1) (liftSubstC σc))
  | lamDom vs _ _ ih => cases vs <;> exact .lamDom _ _ (ih σt σc)
  | lamBody vs _ _ ih =>
    cases vs
    · exact .lamBody .term _ (ih (liftSubstT σt) (fun n ↦ (σc n).shiftT1))
    · exact .lamBody .ctor _ (ih (fun n ↦ (σt n).shiftC1) (liftSubstC σc))
  | appLeft _ _ ih => exact .appLeft _ (ih σt σc)
  | appRight _ _ ih => exact .appRight _ (ih σt σc)

/-- $\beta$-conversion is compatible with simultaneous substitution. -/
theorem BetaConv.subst {M N : PTerm} {σt σt' σc σc' : ℕ → PTerm}
    (hM : BetaConv M N) (ht : ∀ n, BetaConv (σt n) (σt' n))
    (hc : ∀ n, BetaConv (σc n) (σc' n)) : BetaConv (M.subst σt σc) (N.subst σt' σc') := by
  have h1 := betaConv_map (PTerm.subst σt σc) (fun hs ↦ hs.subst_left σt σc) hM
  have h2 : ∀ (K : PTerm) {τt τt' τc τc' : ℕ → PTerm},
      (∀ n, BetaConv (τt n) (τt' n)) → (∀ n, BetaConv (τc n) (τc' n)) →
      BetaConv (K.subst τt τc) (K.subst τt' τc') := by
    intro K; induction K with
    | star | box => intro _ _ _ _ _ _; exact .refl _
    | tvar n => intro _ _ _ _ hτt _; exact hτt n
    | cvar n => intro _ _ _ _ _ hτc; exact hτc n
    | pi vs _ _ ihU ihT =>
      intro _ _ _ _ hτt hτc; cases vs
      · exact .pi (ihU hτt hτc)
          (ihT (fun n ↦ by cases n with | zero => exact .refl _ | succ k => exact (hτt k).shiftT1)
            (fun n ↦ (hτc n).shiftT1))
      · exact .pi (ihU hτt hτc) (ihT (fun n ↦ (hτt n).shiftC1)
          (fun n ↦ by cases n with | zero => exact .refl _ | succ k => exact (hτc k).shiftC1))
    | lam vs _ _ ihU ihb =>
      intro _ _ _ _ hτt hτc; cases vs
      · exact .lam (ihU hτt hτc)
          (ihb (fun n ↦ by cases n with | zero => exact .refl _ | succ k => exact (hτt k).shiftT1)
            (fun n ↦ (hτc n).shiftT1))
      · exact .lam (ihU hτt hτc) (ihb (fun n ↦ (hτt n).shiftC1)
          (fun n ↦ by cases n with | zero => exact .refl _ | succ k => exact (hτc k).shiftC1))
    | app _ _ ihf iha => intro _ _ _ _ hτt hτc; exact .app (ihf hτt hτc) (iha hτt hτc)
  exact h1.trans (h2 N ht hc)

/-- $\beta$-conversion is compatible with `substT0`. -/
theorem BetaConv.substT0 {a a' M M' : PTerm} (ha : BetaConv a a') (hM : BetaConv M M') :
    BetaConv (PTerm.substT0 a M) (PTerm.substT0 a' M') :=
  hM.subst (fun n ↦ by cases n with | zero => exact ha | succ _ => exact .refl _) (fun _ ↦ .refl _)

/-- $\beta$-conversion is compatible with `substC0`. -/
theorem BetaConv.substC0 {P P' M M' : PTerm} (hP : BetaConv P P') (hM : BetaConv M M') :
    BetaConv (PTerm.substC0 P M) (PTerm.substC0 P' M') :=
  hM.subst (fun _ ↦ .refl _) (fun n ↦ by cases n with | zero => exact hP | succ _ => exact .refl _)

private lemma reflTransGen_betaStep_map (F : PTerm → PTerm)
    (hF : ∀ {M N}, BetaStep M N → BetaStep (F M) (F N))
    {M N : PTerm} (h : Relation.ReflTransGen BetaStep M N) :
    Relation.ReflTransGen BetaStep (F M) (F N) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hF hs)

/-- Takahashi's parallel $\beta$-reduction on $\lambda P2$ pseudo-terms. -/
inductive ParStep : PTerm → PTerm → Prop
  | star : ParStep .star .star | box : ParStep .box .box
  | tvar (n : ℕ) : ParStep (.tvar n) (.tvar n) | cvar (n : ℕ) : ParStep (.cvar n) (.cvar n)
  | pi (vs : VarSort) {U U' T T' : PTerm} :
      ParStep U U' → ParStep T T' → ParStep (.pi vs U T) (.pi vs U' T')
  | lam (vs : VarSort) {U U' b b' : PTerm} :
      ParStep U U' → ParStep b b' → ParStep (.lam vs U b) (.lam vs U' b')
  | app {f f' a a' : PTerm} : ParStep f f' → ParStep a a' → ParStep (.app f a) (.app f' a')
  | betaTerm (U : PTerm) {b b' a a' : PTerm} :
      ParStep b b' → ParStep a a' → ParStep (.app (.lam .term U b) a) (substT0 a' b')
  | betaCtor (U : PTerm) {b b' P P' : PTerm} :
      ParStep b b' → ParStep P P' → ParStep (.app (.lam .ctor U b) P) (substC0 P' b')

/-- Parallel $\beta$-reduction is reflexive. -/
theorem ParStep.refl (M : PTerm) : ParStep M M := by
  induction M with
  | star => exact .star | box => exact .box | tvar n => exact .tvar n | cvar n => exact .cvar n
  | pi vs _ _ ihU ihT => exact .pi vs ihU ihT | lam vs _ _ ihU ihb => exact .lam vs ihU ihb
  | app _ _ ihf iha => exact .app ihf iha

/-- Every one-step $\beta$-reduction is a parallel $\beta$-reduction step. -/
theorem BetaStep.toParStep {M N : PTerm} (h : BetaStep M N) : ParStep M N := by
  induction h with
  | betaTerm U b a => exact .betaTerm U (.refl b) (.refl a)
  | betaCtor U b P => exact .betaCtor U (.refl b) (.refl P)
  | piDom vs T _ ih => exact .pi vs ih (.refl T) | piBody vs U _ ih => exact .pi vs (.refl U) ih
  | lamDom vs b _ ih => exact .lam vs ih (.refl b) | lamBody vs U _ ih => exact .lam vs (.refl U) ih
  | appLeft a _ ih => exact .app ih (.refl a) | appRight f _ ih => exact .app (.refl f) ih

/-- Every parallel $\beta$-reduction decomposes into a multi-step `BetaStep` reduction. -/
theorem ParStep.toReflTransGen_betaStep {M N : PTerm} (h : ParStep M N) :
    Relation.ReflTransGen BetaStep M N := by
  induction h with
  | star | box | tvar _ | cvar _ => exact .refl
  | pi vs _ _ ihU ihT =>
    exact (reflTransGen_betaStep_map (fun X ↦ .pi vs X _) (fun hs ↦ .piDom vs _ hs) ihU).trans
      (reflTransGen_betaStep_map (fun Y ↦ .pi vs _ Y) (fun hs ↦ .piBody vs _ hs) ihT)
  | lam vs _ _ ihU ihb =>
    exact (reflTransGen_betaStep_map (fun X ↦ .lam vs X _) (fun hs ↦ .lamDom vs _ hs) ihU).trans
      (reflTransGen_betaStep_map (fun Y ↦ .lam vs _ Y) (fun hs ↦ .lamBody vs _ hs) ihb)
  | app _ _ ihf iha =>
    exact (reflTransGen_betaStep_map (fun X ↦ .app X _) (fun hs ↦ .appLeft _ hs) ihf).trans
      (reflTransGen_betaStep_map (fun Y ↦ .app _ Y) (fun hs ↦ .appRight _ hs) iha)
  | betaTerm U _ _ ihb iha =>
    exact ((reflTransGen_betaStep_map (fun X ↦ .app X _) (fun hs ↦ .appLeft _ hs)
      (reflTransGen_betaStep_map (fun Y ↦ .lam .term U Y) (fun hs ↦ .lamBody .term U hs)
        ihb)).trans
      (reflTransGen_betaStep_map (fun Y ↦ .app _ Y) (fun hs ↦ .appRight _ hs) iha)).tail
      (.betaTerm U _ _)
  | betaCtor U _ _ ihb ihP =>
    exact ((reflTransGen_betaStep_map (fun X ↦ .app X _) (fun hs ↦ .appLeft _ hs)
      (reflTransGen_betaStep_map (fun Y ↦ .lam .ctor U Y) (fun hs ↦ .lamBody .ctor U hs)
        ihb)).trans
      (reflTransGen_betaStep_map (fun Y ↦ .app _ Y) (fun hs ↦ .appRight _ hs) ihP)).tail
      (.betaCtor U _ _)

/-- Parallel $\beta$-reduction is preserved by simultaneous renaming. -/
theorem ParStep.ren {M N : PTerm} (ft fc : ℕ → ℕ) (h : ParStep M N) :
    ParStep (M.ren ft fc) (N.ren ft fc) := by
  induction h generalizing ft fc with
  | star => exact .star | box => exact .box | tvar n => exact .tvar (ft n)
  | cvar n => exact .cvar (fc n)
  | pi vs _ _ ihU ihT =>
    cases vs
    · exact .pi .term (ihU ft fc) (ihT (liftRen ft) fc)
    · exact .pi .ctor (ihU ft fc) (ihT ft (liftRen fc))
  | lam vs _ _ ihU ihb =>
    cases vs
    · exact .lam .term (ihU ft fc) (ihb (liftRen ft) fc)
    · exact .lam .ctor (ihU ft fc) (ihb ft (liftRen fc))
  | app _ _ ihf iha => exact .app (ihf ft fc) (iha ft fc)
  | betaTerm U _ _ ihb iha =>
    rw [ren_substT0]; exact .betaTerm (U.ren ft fc) (ihb (liftRen ft) fc) (iha ft fc)
  | betaCtor U _ _ ihb ihP =>
    rw [ren_substC0]; exact .betaCtor (U.ren ft fc) (ihb ft (liftRen fc)) (ihP ft fc)

private lemma liftSubstT_parStep {σt σt' : ℕ → PTerm} (h : ∀ n, ParStep (σt n) (σt' n)) :
    ∀ n, ParStep (liftSubstT σt n) (liftSubstT σt' n)
  | 0 => .tvar 0
  | n + 1 => (h n).ren Nat.succ id

private lemma liftSubstC_parStep {σc σc' : ℕ → PTerm} (h : ∀ n, ParStep (σc n) (σc' n)) :
    ∀ n, ParStep (liftSubstC σc n) (liftSubstC σc' n)
  | 0 => .cvar 0
  | n + 1 => (h n).ren id Nat.succ

/-- Parallel $\beta$-reduction is compatible with simultaneous two-sorted substitution. -/
theorem ParStep.subst {M M' : PTerm} {σt σt' σc σc' : ℕ → PTerm}
    (hM : ParStep M M') (ht : ∀ n, ParStep (σt n) (σt' n)) (hc : ∀ n, ParStep (σc n) (σc' n)) :
    ParStep (M.subst σt σc) (M'.subst σt' σc') := by
  induction hM generalizing σt σt' σc σc' with
  | star => exact .star | box => exact .box | tvar n => exact ht n | cvar n => exact hc n
  | pi vs _ _ ihU ihT =>
    cases vs
    · exact .pi .term (ihU ht hc) (ihT (liftSubstT_parStep ht) (fun n ↦ (hc n).ren Nat.succ id))
    · exact .pi .ctor (ihU ht hc) (ihT (fun n ↦ (ht n).ren id Nat.succ) (liftSubstC_parStep hc))
  | lam vs _ _ ihU ihb =>
    cases vs
    · exact .lam .term (ihU ht hc) (ihb (liftSubstT_parStep ht) (fun n ↦ (hc n).ren Nat.succ id))
    · exact .lam .ctor (ihU ht hc) (ihb (fun n ↦ (ht n).ren id Nat.succ) (liftSubstC_parStep hc))
  | app _ _ ihf iha => exact .app (ihf ht hc) (iha ht hc)
  | betaTerm U _ _ ihb iha =>
    rw [subst_substT0]
    exact .betaTerm (U.subst σt σc)
      (ihb (liftSubstT_parStep ht) (fun n ↦ (hc n).ren Nat.succ id)) (iha ht hc)
  | betaCtor U _ _ ihb ihP =>
    rw [subst_substC0]
    exact .betaCtor (U.subst σt σc)
      (ihb (fun n ↦ (ht n).ren id Nat.succ) (liftSubstC_parStep hc)) (ihP ht hc)

/-- Parallel $\beta$-reduction is compatible with `substT0`. -/
theorem ParStep.substT0 {b b' a a' : PTerm} (hb : ParStep b b') (ha : ParStep a a') :
    ParStep (PTerm.substT0 a b) (PTerm.substT0 a' b') :=
  hb.subst (fun n ↦ by cases n with | zero => exact ha | succ k => exact .tvar k) .cvar

/-- Parallel $\beta$-reduction is compatible with `substC0`. -/
theorem ParStep.substC0 {b b' P P' : PTerm} (hb : ParStep b b') (hP : ParStep P P') :
    ParStep (PTerm.substC0 P b) (PTerm.substC0 P' b') :=
  hb.subst .tvar (fun n ↦ by cases n with | zero => exact hP | succ k => exact .cvar k)

/-- Takahashi complete development `M*` of a pseudo-term `M`. -/
def PTerm.completeDev : PTerm → PTerm
  | .star => .star | .box => .box | .tvar n => .tvar n | .cvar n => .cvar n
  | .pi vs U T => .pi vs U.completeDev T.completeDev
  | .lam vs U b => .lam vs U.completeDev b.completeDev
  | .app (.lam .term _ b) a => substT0 a.completeDev b.completeDev
  | .app (.lam .ctor _ b) P => substC0 P.completeDev b.completeDev
  | .app .star a => .app .star a.completeDev
  | .app .box a => .app .box a.completeDev
  | .app (.tvar n) a => .app (.tvar n) a.completeDev
  | .app (.cvar n) a => .app (.cvar n) a.completeDev
  | .app (.pi vs U T) a => .app (.pi vs U.completeDev T.completeDev) a.completeDev
  | .app (.app f₁ f₂) a => .app (PTerm.completeDev (.app f₁ f₂)) a.completeDev

/-- Takahashi's triangle property: every parallel reduct of `M` reduces in one parallel step to
`M.completeDev`. -/
theorem ParStep.to_completeDev {M N : PTerm} (h : ParStep M N) : ParStep N M.completeDev := by
  induction h with
  | star => exact .star | box => exact .box | tvar n => exact .tvar n | cvar n => exact .cvar n
  | pi vs _ _ ihU ihT => exact .pi vs ihU ihT | lam vs _ _ ihU ihb => exact .lam vs ihU ihb
  | betaTerm _ _ _ ihb iha => exact ihb.substT0 iha
  | betaCtor _ _ _ ihb ihP => exact ihb.substC0 ihP
  | app hf _ ihf iha =>
    cases hf with
    | lam vs _ _ =>
      cases vs with
      | term => cases ihf with | lam _ _ ihb => exact .betaTerm _ ihb iha
      | ctor => cases ihf with | lam _ _ ihb => exact .betaCtor _ ihb iha
    | _ => exact .app ihf iha

/-- Diamond property for parallel $\beta$-reduction. -/
theorem parStep_diamond {M N₁ N₂ : PTerm} (h₁ : ParStep M N₁) (h₂ : ParStep M N₂) :
    ∃ P, ParStep N₁ P ∧ ParStep N₂ P := ⟨M.completeDev, h₁.to_completeDev, h₂.to_completeDev⟩

private lemma isSemiConfluent_parStep : Relation.IsSemiConfluent ParStep := by
  intro a b c hab hac
  induction hac using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl => exact ⟨b, .refl, .single hab⟩
  | head haa₁ _ ih =>
    rcases parStep_diamond hab haa₁ with ⟨d, hbd, ha₁d⟩
    rcases ih d ha₁d with ⟨e, hde, hce⟩; exact ⟨e, .head hbd hde, hce⟩

/-- Parallel $\beta$-reduction is confluent. -/
theorem isConfluent_parStep : Relation.IsConfluent ParStep :=
  Relation.strip_lemma isSemiConfluent_parStep

/-- Multi-step `BetaStep` coincides with multi-step `ParStep`. -/
theorem reflTransGen_betaStep_iff_parStep {M N : PTerm} :
    Relation.ReflTransGen BetaStep M N ↔ Relation.ReflTransGen ParStep M N := by
  constructor
  · intro h; induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail hs.toParStep
  · intro h; induction h with
    | refl => exact .refl | tail _ hs ih => exact ih.trans hs.toReflTransGen_betaStep

/-- **Confluence of $\beta$-reduction** on $\lambda P2$ pseudo-terms. -/
theorem isConfluent_betaStep : Relation.IsConfluent BetaStep := by
  intro a b c hab hac
  rcases isConfluent_parStep a b c (reflTransGen_betaStep_iff_parStep.mp hab)
    (reflTransGen_betaStep_iff_parStep.mp hac) with ⟨d, hbd, hcd⟩
  exact ⟨d, reflTransGen_betaStep_iff_parStep.mpr hbd, reflTransGen_betaStep_iff_parStep.mpr hcd⟩

/-- **Church–Rosser theorem** for $\beta$-reduction on $\lambda P2$ pseudo-terms. -/
theorem isChurchRosser_betaStep : Relation.IsChurchRosser BetaStep :=
  isConfluent_betaStep.isChurchRosser

/-- Multi-step $\beta$-reduction starting at $\star$ stays at $\star$. -/
theorem eq_star_of_reflTransGen_betaStep {M : PTerm}
    (h : Relation.ReflTransGen BetaStep .star M) : M = .star := by
  induction h with | refl => rfl | tail _ hs ih => subst ih; cases hs

/-- Multi-step $\beta$-reduction starting at $\mathsf{Kind}$ stays at $\mathsf{Kind}$. -/
theorem eq_box_of_reflTransGen_betaStep {M : PTerm}
    (h : Relation.ReflTransGen BetaStep .box M) : M = .box := by
  induction h with | refl => rfl | tail _ hs ih => subst ih; cases hs

/-- Multi-step $\beta$-reduction preserves the outer $\Pi$-constructor. -/
theorem exists_pi_of_reflTransGen_betaStep {vs : VarSort} {U T M : PTerm}
    (h : Relation.ReflTransGen BetaStep (.pi vs U T) M) :
    ∃ U' T', M = .pi vs U' T' ∧
      Relation.ReflTransGen BetaStep U U' ∧ Relation.ReflTransGen BetaStep T T' := by
  induction h with
  | refl => exact ⟨U, T, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih with ⟨U', T', rfl, hU, hT⟩
    cases hs with
    | piDom _ _ h' => exact ⟨_, T', rfl, hU.tail h', hT⟩
    | piBody _ _ h' => exact ⟨U', _, rfl, hU, hT.tail h'⟩

/-- Multi-step $\beta$-reduction preserves the outer $\lambda$-constructor. -/
theorem exists_lam_of_reflTransGen_betaStep {vs : VarSort} {U b M : PTerm}
    (h : Relation.ReflTransGen BetaStep (.lam vs U b) M) :
    ∃ U' b', M = .lam vs U' b' ∧
      Relation.ReflTransGen BetaStep U U' ∧ Relation.ReflTransGen BetaStep b b' := by
  induction h with
  | refl => exact ⟨U, b, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih with ⟨U', b', rfl, hU, hb⟩
    cases hs with
    | lamDom _ _ h' => exact ⟨_, b', rfl, hU.tail h', hb⟩
    | lamBody _ _ h' => exact ⟨U', _, rfl, hU, hb.tail h'⟩

/-- **$\Pi$-injectivity up to $\beta$-conversion**. -/
theorem pi_inj_of_betaConv {vs₁ vs₂ : VarSort} {U₁ T₁ U₂ T₂ : PTerm}
    (h : BetaConv (.pi vs₁ U₁ T₁) (.pi vs₂ U₂ T₂)) :
    vs₁ = vs₂ ∧ BetaConv U₁ U₂ ∧ BetaConv T₁ T₂ := by
  rcases isChurchRosser_betaStep _ _ h with ⟨D, h₁, h₂⟩
  rcases exists_pi_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, hU₁, hT₁⟩
  rcases exists_pi_of_reflTransGen_betaStep h₂ with ⟨_, _, heq, hU₂, hT₂⟩; cases heq
  exact ⟨rfl, (betaConv_of_reflTransGen hU₁).trans (betaConv_of_reflTransGen hU₂).symm,
    (betaConv_of_reflTransGen hT₁).trans (betaConv_of_reflTransGen hT₂).symm⟩

/-- $\star$ and $\mathsf{Kind}$ are not $\beta$-convertible. -/
theorem not_betaConv_star_box : ¬ BetaConv .star .box := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  have h₁' := eq_star_of_reflTransGen_betaStep h₁; have h₂' := eq_box_of_reflTransGen_betaStep h₂
  rw [h₁'] at h₂'; cases h₂'

/-- A $\Pi$-expression is not $\beta$-convertible to $\star$. -/
theorem not_betaConv_pi_star (vs : VarSort) (U T : PTerm) : ¬ BetaConv (.pi vs U T) .star := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  rcases exists_pi_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, _, _⟩
  exact PTerm.noConfusion (eq_star_of_reflTransGen_betaStep h₂)

/-- A $\Pi$-expression is not $\beta$-convertible to $\mathsf{Kind}$. -/
theorem not_betaConv_pi_box (vs : VarSort) (U T : PTerm) : ¬ BetaConv (.pi vs U T) .box := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  rcases exists_pi_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, _, _⟩
  exact PTerm.noConfusion (eq_box_of_reflTransGen_betaStep h₂)

/-- A $\lambda$-abstraction is not $\beta$-convertible to $\star$. -/
theorem not_betaConv_lam_star (vs : VarSort) (U b : PTerm) : ¬ BetaConv (.lam vs U b) .star := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  rcases exists_lam_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, _, _⟩
  exact PTerm.noConfusion (eq_star_of_reflTransGen_betaStep h₂)

/-- A $\lambda$-abstraction is not $\beta$-convertible to $\mathsf{Kind}$. -/
theorem not_betaConv_lam_box (vs : VarSort) (U b : PTerm) : ¬ BetaConv (.lam vs U b) .box := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  rcases exists_lam_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, _, _⟩
  exact PTerm.noConfusion (eq_box_of_reflTransGen_betaStep h₂)

/-- A $\lambda$-abstraction is not $\beta$-convertible to a $\Pi$-expression. -/
theorem not_betaConv_lam_pi (vs₁ vs₂ : VarSort) (U₁ b U₂ T : PTerm) :
    ¬ BetaConv (.lam vs₁ U₁ b) (.pi vs₂ U₂ T) := by
  intro h; rcases isChurchRosser_betaStep _ _ h with ⟨_, h₁, h₂⟩
  rcases exists_lam_of_reflTransGen_betaStep h₁ with ⟨_, _, rfl, _, _⟩
  rcases exists_pi_of_reflTransGen_betaStep h₂ with ⟨_, _, heq, _, _⟩; cases heq

end ReductionAndChurchRosser

end LambdaP2

end Papers.arxiv_2603_04014
