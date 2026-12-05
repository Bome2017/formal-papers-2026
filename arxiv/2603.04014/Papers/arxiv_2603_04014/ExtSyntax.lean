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
# Syntax, Renaming, and Substitution for Extensions of $\lambda P2$

This module formalizes the two-sorted de Bruijn pseudo-terms, syntactic level classification, and
simultaneous renaming and substitution for second-order dependent type theory $\lambda P2$
extended with identity types, Uniqueness of Identity Proofs ($\mathsf{UIP}$), and strong
$\Sigma$-types under standard Lean axioms, following Herman Geuvers, *Non-Derivability Results in
Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.VarSort`, `LambdaP2Ext.ExprClass`, `LambdaP2Ext.ExtTerm`, `LambdaP2Ext.headClass`:
  two-sorted de Bruijn pseudo-terms with identity types (`idTy`, `refl`, `jElim`), $\mathsf{UIP}$
  (`uipAx`), and $\Sigma$-types (`sigma`, `pair`, `fst`, `snd`), with syntactic classification.
* `LambdaP2Ext.ren`, `LambdaP2Ext.subst`, `LambdaP2Ext.shiftT1`, `LambdaP2Ext.shiftC1`,
  `LambdaP2Ext.substT0`, `LambdaP2Ext.substC0`, `LambdaP2Ext.substJ`, `LambdaP2Ext.substJRefl`:
  simultaneous renaming, substitution, and $\mathsf{J}$-eliminator substitution helpers.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 2.1, `\label{def.extensions}`: `LambdaP2Ext.ExtTerm`,
  `LambdaP2Ext.ren`, `LambdaP2Ext.subst`, `LambdaP2Ext.substJ`, `LambdaP2Ext.substJRefl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

section Syntax

/-- Variable sort distinguishing term variables (`Vo`) from constructor variables (`Vc`). -/
inductive VarSort where | term | ctor deriving DecidableEq, Repr

/-- Syntactic expression class in $\lambda P2$ and its extensions: $\Box$, kinds, constructors,
and terms. -/
inductive ExprClass where | sortBox | kind | ctor | term deriving DecidableEq, Repr

/-- Two-sorted de Bruijn pseudo-terms of $\lambda P2$ extended with identity types,
$\mathsf{UIP}$, and $\Sigma$-types. -/
inductive ExtTerm where
  | star | box | tvar (n : ℕ) | cvar (n : ℕ)
  | pi (s : VarSort) (U B : ExtTerm) | lam (s : VarSort) (U b : ExtTerm) | app (f a : ExtTerm)
  | idTy (σ a b : ExtTerm) | refl | jElim (c a b q : ExtTerm) | uipAx
  | sigma (σ τ : ExtTerm) | pair (a b : ExtTerm) | fst (p : ExtTerm) | snd (p : ExtTerm)
  deriving DecidableEq, Repr

/-- Syntactic head classification of an extended pseudo-term. -/
def headClass : ExtTerm → ExprClass
  | .box => .sortBox | .star => .kind | .cvar _ => .ctor | .tvar _ => .term
  | .pi _ _ B => if headClass B = .kind then .kind else .ctor
  | .lam _ _ b => headClass b | .app f _ => headClass f | .idTy _ _ _ => .ctor
  | .refl => .term | .jElim _ _ _ _ => .term | .uipAx => .term | .sigma _ _ => .ctor
  | .pair _ _ => .term | .fst _ => .term | .snd _ => .term

/-- Definitional expansion of `headClass`. -/
theorem headClass_def (M : ExtTerm) : headClass M = match M with
    | .box => .sortBox | .star => .kind | .cvar _ => .ctor | .tvar _ => .term
    | .pi _ _ B => if headClass B = .kind then .kind else .ctor
    | .lam _ _ b => headClass b | .app f _ => headClass f | .idTy _ _ _ => .ctor
    | .refl => .term | .jElim _ _ _ _ => .term | .uipAx => .term | .sigma _ _ => .ctor
    | .pair _ _ => .term | .fst _ => .term | .snd _ => .term := by cases M <;> rfl

@[simp, grind =] theorem headClass_box : headClass .box = .sortBox := rfl
@[simp, grind =] theorem headClass_star : headClass .star = .kind := rfl
@[simp, grind =] theorem headClass_cvar (n : ℕ) : headClass (.cvar n) = .ctor := rfl
@[simp, grind =] theorem headClass_tvar (n : ℕ) : headClass (.tvar n) = .term := rfl
@[simp, grind =] theorem headClass_pi (s : VarSort) (U B : ExtTerm) :
    headClass (.pi s U B) = if headClass B = .kind then .kind else .ctor := rfl
@[simp, grind =] theorem headClass_lam (s : VarSort) (U b : ExtTerm) :
    headClass (.lam s U b) = headClass b := rfl
@[simp, grind =] theorem headClass_app (f a : ExtTerm) : headClass (.app f a) = headClass f := rfl
@[simp, grind =] theorem headClass_idTy (σ a b : ExtTerm) :
    headClass (.idTy σ a b) = .ctor := rfl
@[simp, grind =] theorem headClass_refl : headClass .refl = .term := rfl
@[simp, grind =] theorem headClass_jElim (c a b q : ExtTerm) :
    headClass (.jElim c a b q) = .term := rfl
@[simp, grind =] theorem headClass_uipAx : headClass .uipAx = .term := rfl
@[simp, grind =] theorem headClass_sigma (σ τ : ExtTerm) : headClass (.sigma σ τ) = .ctor := rfl
@[simp, grind =] theorem headClass_pair (a b : ExtTerm) : headClass (.pair a b) = .term := rfl
@[simp, grind =] theorem headClass_fst (p : ExtTerm) : headClass (.fst p) = .term := rfl
@[simp, grind =] theorem headClass_snd (p : ExtTerm) : headClass (.snd p) = .term := rfl

/-- Lifting a de Bruijn index renaming under one binder. -/
def liftRen (r : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => r n + 1
/-- Definitional expansion of `liftRen`. -/
theorem liftRen_def (r : ℕ → ℕ) (n : ℕ) :
    liftRen r n = match n with | 0 => 0 | k + 1 => r k + 1 := by cases n <;> rfl

@[simp, grind =] theorem liftRen_zero (r : ℕ → ℕ) : liftRen r 0 = 0 := rfl
@[simp, grind =] theorem liftRen_succ (r : ℕ → ℕ) (n : ℕ) : liftRen r (n + 1) = r n + 1 := rfl
@[simp, grind =] theorem liftRen_id : liftRen id = id := by funext n; cases n <;> rfl
@[simp, grind =] theorem liftRen_comp (r₁ r₂ : ℕ → ℕ) :
    liftRen (r₁ ∘ r₂) = liftRen r₁ ∘ liftRen r₂ := by funext n; cases n <;> rfl

/-- Simultaneous two-sorted de Bruijn renaming of term and constructor variables. -/
def ren (rt rc : ℕ → ℕ) : ExtTerm → ExtTerm
  | .star => .star | .box => .box | .tvar n => .tvar (rt n) | .cvar n => .cvar (rc n)
  | .pi .term U B => .pi .term (ren rt rc U) (ren (liftRen rt) rc B)
  | .pi .ctor U B => .pi .ctor (ren rt rc U) (ren rt (liftRen rc) B)
  | .lam .term U b => .lam .term (ren rt rc U) (ren (liftRen rt) rc b)
  | .lam .ctor U b => .lam .ctor (ren rt rc U) (ren rt (liftRen rc) b)
  | .app f a => .app (ren rt rc f) (ren rt rc a)
  | .idTy σ a b => .idTy (ren rt rc σ) (ren rt rc a) (ren rt rc b) | .refl => .refl
  | .jElim c a b q => .jElim (ren rt rc c) (ren rt rc a) (ren rt rc b) (ren rt rc q)
  | .uipAx => .uipAx | .sigma σ τ => .sigma (ren rt rc σ) (ren (liftRen rt) rc τ)
  | .pair a b => .pair (ren rt rc a) (ren rt rc b)
  | .fst p => .fst (ren rt rc p) | .snd p => .snd (ren rt rc p)

/-- Definitional expansion of `ren`. -/
theorem ren_def (rt rc : ℕ → ℕ) (M : ExtTerm) : ren rt rc M = match M with
    | .star => .star | .box => .box | .tvar n => .tvar (rt n) | .cvar n => .cvar (rc n)
    | .pi .term U B => .pi .term (ren rt rc U) (ren (liftRen rt) rc B)
    | .pi .ctor U B => .pi .ctor (ren rt rc U) (ren rt (liftRen rc) B)
    | .lam .term U b => .lam .term (ren rt rc U) (ren (liftRen rt) rc b)
    | .lam .ctor U b => .lam .ctor (ren rt rc U) (ren rt (liftRen rc) b)
    | .app f a => .app (ren rt rc f) (ren rt rc a)
    | .idTy σ a b => .idTy (ren rt rc σ) (ren rt rc a) (ren rt rc b) | .refl => .refl
    | .jElim c a b q => .jElim (ren rt rc c) (ren rt rc a) (ren rt rc b) (ren rt rc q)
    | .uipAx => .uipAx | .sigma σ τ => .sigma (ren rt rc σ) (ren (liftRen rt) rc τ)
    | .pair a b => .pair (ren rt rc a) (ren rt rc b)
    | .fst p => .fst (ren rt rc p) | .snd p => .snd (ren rt rc p) := by
  cases M with | pi s _ _ | lam s _ _ => (cases s <;> rfl) | _ => rfl

@[simp, grind =] theorem ren_star (rt rc : ℕ → ℕ) : ren rt rc .star = .star := rfl
@[simp, grind =] theorem ren_box (rt rc : ℕ → ℕ) : ren rt rc .box = .box := rfl
@[simp, grind =] theorem ren_tvar (rt rc : ℕ → ℕ) (n : ℕ) :
    ren rt rc (.tvar n) = .tvar (rt n) := rfl
@[simp, grind =] theorem ren_cvar (rt rc : ℕ → ℕ) (n : ℕ) :
    ren rt rc (.cvar n) = .cvar (rc n) := rfl
@[simp, grind =] theorem ren_pi_term (rt rc : ℕ → ℕ) (U B : ExtTerm) :
    ren rt rc (.pi .term U B) = .pi .term (ren rt rc U) (ren (liftRen rt) rc B) := rfl
@[simp, grind =] theorem ren_pi_ctor (rt rc : ℕ → ℕ) (U B : ExtTerm) :
    ren rt rc (.pi .ctor U B) = .pi .ctor (ren rt rc U) (ren rt (liftRen rc) B) := rfl
@[simp, grind =] theorem ren_lam_term (rt rc : ℕ → ℕ) (U b : ExtTerm) :
    ren rt rc (.lam .term U b) = .lam .term (ren rt rc U) (ren (liftRen rt) rc b) := rfl
@[simp, grind =] theorem ren_lam_ctor (rt rc : ℕ → ℕ) (U b : ExtTerm) :
    ren rt rc (.lam .ctor U b) = .lam .ctor (ren rt rc U) (ren rt (liftRen rc) b) := rfl
@[simp, grind =] theorem ren_app (rt rc : ℕ → ℕ) (f a : ExtTerm) :
    ren rt rc (.app f a) = .app (ren rt rc f) (ren rt rc a) := rfl
@[simp, grind =] theorem ren_idTy (rt rc : ℕ → ℕ) (σ a b : ExtTerm) :
    ren rt rc (.idTy σ a b) = .idTy (ren rt rc σ) (ren rt rc a) (ren rt rc b) := rfl
@[simp, grind =] theorem ren_refl (rt rc : ℕ → ℕ) : ren rt rc .refl = .refl := rfl
@[simp, grind =] theorem ren_jElim (rt rc : ℕ → ℕ) (c a b q : ExtTerm) :
    ren rt rc (.jElim c a b q) = .jElim (ren rt rc c) (ren rt rc a) (ren rt rc b) (ren rt rc q) :=
  rfl
@[simp, grind =] theorem ren_uipAx (rt rc : ℕ → ℕ) : ren rt rc .uipAx = .uipAx := rfl
@[simp, grind =] theorem ren_sigma (rt rc : ℕ → ℕ) (σ τ : ExtTerm) :
    ren rt rc (.sigma σ τ) = .sigma (ren rt rc σ) (ren (liftRen rt) rc τ) := rfl
@[simp, grind =] theorem ren_pair (rt rc : ℕ → ℕ) (a b : ExtTerm) :
    ren rt rc (.pair a b) = .pair (ren rt rc a) (ren rt rc b) := rfl
@[simp, grind =] theorem ren_fst (rt rc : ℕ → ℕ) (p : ExtTerm) :
    ren rt rc (.fst p) = .fst (ren rt rc p) := rfl
@[simp, grind =] theorem ren_snd (rt rc : ℕ → ℕ) (p : ExtTerm) :
    ren rt rc (.snd p) = .snd (ren rt rc p) := rfl

/-- Shifting all free term variables up by 1. -/
def shiftT1 (M : ExtTerm) : ExtTerm := ren Nat.succ id M
/-- Definitional expansion of `shiftT1`. -/
theorem shiftT1_def (M : ExtTerm) : shiftT1 M = ren Nat.succ id M := rfl
/-- Shifting all free constructor variables up by 1. -/
def shiftC1 (M : ExtTerm) : ExtTerm := ren id Nat.succ M
/-- Definitional expansion of `shiftC1`. -/
theorem shiftC1_def (M : ExtTerm) : shiftC1 M = ren id Nat.succ M := rfl

@[simp, grind =] theorem ren_id (M : ExtTerm) : ren id id M = M := by
  induction M with | pi s _ _ _ _ | lam s _ _ _ _ => cases s <;> simp_all | _ => simp_all

@[simp, grind =] theorem ren_comp (rt₁ rc₁ rt₂ rc₂ : ℕ → ℕ) (M : ExtTerm) :
    ren rt₁ rc₁ (ren rt₂ rc₂ M) = ren (rt₁ ∘ rt₂) (rc₁ ∘ rc₂) M := by
  induction M generalizing rt₁ rc₁ rt₂ rc₂ with
  | pi s _ _ _ _ | lam s _ _ _ _ => cases s <;> simp_all | _ => simp_all

/-- Extensionality for `ren`. -/
theorem ren_ext {rt₁ rt₂ rc₁ rc₂ : ℕ → ℕ} (ht : ∀ n, rt₁ n = rt₂ n) (hc : ∀ n, rc₁ n = rc₂ n)
    (M : ExtTerm) : ren rt₁ rc₁ M = ren rt₂ rc₂ M := by rw [funext ht, funext hc]

/-- `shiftT1` and `shiftC1` commute. -/
theorem shiftT1_shiftC1_comm (M : ExtTerm) : shiftT1 (shiftC1 M) = shiftC1 (shiftT1 M) := by
  simp [shiftT1_def, shiftC1_def]

@[simp, grind =] theorem headClass_ren (rt rc : ℕ → ℕ) (M : ExtTerm) :
    headClass (ren rt rc M) = headClass M := by
  induction M generalizing rt rc with
  | pi s _ _ _ ihB | lam s _ _ _ ihB => cases s <;> simp [ihB] | _ => simp_all

@[simp, grind =] theorem headClass_shiftT1 (M : ExtTerm) : headClass (shiftT1 M) = headClass M :=
  headClass_ren Nat.succ id M
@[simp, grind =] theorem headClass_shiftC1 (M : ExtTerm) : headClass (shiftC1 M) = headClass M :=
  headClass_ren id Nat.succ M

/-- Lifting a term-variable substitution under one term binder. -/
def liftSubstT (s : ℕ → ExtTerm) : ℕ → ExtTerm
  | 0 => .tvar 0 | n + 1 => shiftT1 (s n)
/-- Definitional expansion of `liftSubstT`. -/
theorem liftSubstT_def (s : ℕ → ExtTerm) (n : ℕ) :
    liftSubstT s n = match n with | 0 => .tvar 0 | k + 1 => shiftT1 (s k) := by cases n <;> rfl

@[simp, grind =] theorem liftSubstT_zero (s : ℕ → ExtTerm) : liftSubstT s 0 = .tvar 0 := rfl
@[simp, grind =] theorem liftSubstT_succ (s : ℕ → ExtTerm) (n : ℕ) :
    liftSubstT s (n + 1) = shiftT1 (s n) := rfl

/-- Lifting a constructor-variable substitution under one constructor binder. -/
def liftSubstC (s : ℕ → ExtTerm) : ℕ → ExtTerm
  | 0 => .cvar 0 | n + 1 => shiftC1 (s n)
/-- Definitional expansion of `liftSubstC`. -/
theorem liftSubstC_def (s : ℕ → ExtTerm) (n : ℕ) :
    liftSubstC s n = match n with | 0 => .cvar 0 | k + 1 => shiftC1 (s k) := by cases n <;> rfl

@[simp, grind =] theorem liftSubstC_zero (s : ℕ → ExtTerm) : liftSubstC s 0 = .cvar 0 := rfl
@[simp, grind =] theorem liftSubstC_succ (s : ℕ → ExtTerm) (n : ℕ) :
    liftSubstC s (n + 1) = shiftC1 (s n) := rfl

/-- Simultaneous two-sorted de Bruijn substitution of term and constructor variables. -/
def subst (st sc : ℕ → ExtTerm) : ExtTerm → ExtTerm
  | .star => .star | .box => .box | .tvar n => st n | .cvar n => sc n
  | .pi .term U B => .pi .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) B)
  | .pi .ctor U B => .pi .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) B)
  | .lam .term U b => .lam .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) b)
  | .lam .ctor U b => .lam .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) b)
  | .app f a => .app (subst st sc f) (subst st sc a)
  | .idTy σ a b => .idTy (subst st sc σ) (subst st sc a) (subst st sc b) | .refl => .refl
  | .jElim c a b q => .jElim (subst st sc c) (subst st sc a) (subst st sc b) (subst st sc q)
  | .uipAx => .uipAx
  | .sigma σ τ => .sigma (subst st sc σ) (subst (liftSubstT st) (shiftT1 ∘ sc) τ)
  | .pair a b => .pair (subst st sc a) (subst st sc b)
  | .fst p => .fst (subst st sc p) | .snd p => .snd (subst st sc p)

/-- Definitional expansion of `subst`. -/
theorem subst_def (st sc : ℕ → ExtTerm) (M : ExtTerm) : subst st sc M = match M with
    | .star => .star | .box => .box | .tvar n => st n | .cvar n => sc n
    | .pi .term U B => .pi .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) B)
    | .pi .ctor U B => .pi .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) B)
    | .lam .term U b => .lam .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) b)
    | .lam .ctor U b => .lam .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) b)
    | .app f a => .app (subst st sc f) (subst st sc a)
    | .idTy σ a b => .idTy (subst st sc σ) (subst st sc a) (subst st sc b) | .refl => .refl
    | .jElim c a b q => .jElim (subst st sc c) (subst st sc a) (subst st sc b) (subst st sc q)
    | .uipAx => .uipAx
    | .sigma σ τ => .sigma (subst st sc σ) (subst (liftSubstT st) (shiftT1 ∘ sc) τ)
    | .pair a b => .pair (subst st sc a) (subst st sc b)
    | .fst p => .fst (subst st sc p) | .snd p => .snd (subst st sc p) := by
  cases M with | pi s _ _ | lam s _ _ => (cases s <;> rfl) | _ => rfl

@[simp, grind =] theorem subst_star (st sc : ℕ → ExtTerm) : subst st sc .star = .star := rfl
@[simp, grind =] theorem subst_box (st sc : ℕ → ExtTerm) : subst st sc .box = .box := rfl
@[simp, grind =] theorem subst_tvar (st sc : ℕ → ExtTerm) (n : ℕ) : subst st sc (.tvar n) = st n :=
  rfl
@[simp, grind =] theorem subst_cvar (st sc : ℕ → ExtTerm) (n : ℕ) : subst st sc (.cvar n) = sc n :=
  rfl
@[simp, grind =] theorem subst_pi_term (st sc : ℕ → ExtTerm) (U B : ExtTerm) :
    subst st sc (.pi .term U B) =
      .pi .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) B) := rfl
@[simp, grind =] theorem subst_pi_ctor (st sc : ℕ → ExtTerm) (U B : ExtTerm) :
    subst st sc (.pi .ctor U B) =
      .pi .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) B) := rfl
@[simp, grind =] theorem subst_lam_term (st sc : ℕ → ExtTerm) (U b : ExtTerm) :
    subst st sc (.lam .term U b) =
      .lam .term (subst st sc U) (subst (liftSubstT st) (shiftT1 ∘ sc) b) := rfl
@[simp, grind =] theorem subst_lam_ctor (st sc : ℕ → ExtTerm) (U b : ExtTerm) :
    subst st sc (.lam .ctor U b) =
      .lam .ctor (subst st sc U) (subst (shiftC1 ∘ st) (liftSubstC sc) b) := rfl
@[simp, grind =] theorem subst_app (st sc : ℕ → ExtTerm) (f a : ExtTerm) :
    subst st sc (.app f a) = .app (subst st sc f) (subst st sc a) := rfl
@[simp, grind =] theorem subst_idTy (st sc : ℕ → ExtTerm) (σ a b : ExtTerm) :
    subst st sc (.idTy σ a b) = .idTy (subst st sc σ) (subst st sc a) (subst st sc b) := rfl
@[simp, grind =] theorem subst_refl (st sc : ℕ → ExtTerm) : subst st sc .refl = .refl := rfl
@[simp, grind =] theorem subst_jElim (st sc : ℕ → ExtTerm) (c a b q : ExtTerm) :
    subst st sc (.jElim c a b q) =
      .jElim (subst st sc c) (subst st sc a) (subst st sc b) (subst st sc q) := rfl
@[simp, grind =] theorem subst_uipAx (st sc : ℕ → ExtTerm) : subst st sc .uipAx = .uipAx := rfl
@[simp, grind =] theorem subst_sigma (st sc : ℕ → ExtTerm) (σ τ : ExtTerm) :
    subst st sc (.sigma σ τ) = .sigma (subst st sc σ) (subst (liftSubstT st) (shiftT1 ∘ sc) τ) :=
  rfl
@[simp, grind =] theorem subst_pair (st sc : ℕ → ExtTerm) (a b : ExtTerm) :
    subst st sc (.pair a b) = .pair (subst st sc a) (subst st sc b) := rfl
@[simp, grind =] theorem subst_fst (st sc : ℕ → ExtTerm) (p : ExtTerm) :
    subst st sc (.fst p) = .fst (subst st sc p) := rfl
@[simp, grind =] theorem subst_snd (st sc : ℕ → ExtTerm) (p : ExtTerm) :
    subst st sc (.snd p) = .snd (subst st sc p) := rfl

/-- Single term-variable substitution at de Bruijn index 0. -/
def substT0 (a M : ExtTerm) : ExtTerm :=
  subst (fun n ↦ match n with | 0 => a | k + 1 => .tvar k) .cvar M
/-- Definitional expansion of `substT0`. -/
theorem substT0_def (a M : ExtTerm) :
    substT0 a M = subst (fun n ↦ match n with | 0 => a | k + 1 => .tvar k) .cvar M := rfl

/-- Single constructor-variable substitution at de Bruijn index 0. -/
def substC0 (P M : ExtTerm) : ExtTerm :=
  subst .tvar (fun n ↦ match n with | 0 => P | k + 1 => .cvar k) M
/-- Definitional expansion of `substC0`. -/
theorem substC0_def (P M : ExtTerm) :
    substC0 P M = subst .tvar (fun n ↦ match n with | 0 => P | k + 1 => .cvar k) M := rfl

/-- Three-variable term substitution `τ[x := a, y := b, p := q]` for the $\mathsf{J}$-rule
motive $\Gamma, x : \sigma, y : \sigma, p : x =^\sigma y \vdash \tau : \star$. -/
def substJ (a b q τ : ExtTerm) : ExtTerm :=
  subst (fun n ↦ match n with | 0 => q | 1 => b | 2 => a | k + 3 => .tvar k) .cvar τ
/-- Definitional expansion of `substJ`. -/
theorem substJ_def (a b q τ : ExtTerm) : substJ a b q τ =
    subst (fun n ↦ match n with | 0 => q | 1 => b | 2 => a | k + 3 => .tvar k) .cvar τ := rfl

/-- Diagonal reflexivity substitution `τ[x := z, y := z, p := refl]` inside
$\Pi z : \sigma.\, \tau[x := z, y := z, p := \mathsf{refl}]$, where `z` is `tvar 0`. -/
def substJRefl (τ : ExtTerm) : ExtTerm :=
  subst (fun n ↦ match n with | 0 => .refl | 1 => .tvar 0 | 2 => .tvar 0 | k + 3 => .tvar (k + 1))
    .cvar τ
/-- Definitional expansion of `substJRefl`. -/
theorem substJRefl_def (τ : ExtTerm) : substJRefl τ = subst
    (fun n ↦ match n with | 0 => .refl | 1 => .tvar 0 | 2 => .tvar 0 | k + 3 => .tvar (k + 1))
    .cvar τ := rfl

/-- Extensionality for `subst`. -/
theorem subst_ext {st₁ st₂ sc₁ sc₂ : ℕ → ExtTerm} (ht : ∀ n, st₁ n = st₂ n)
    (hc : ∀ n, sc₁ n = sc₂ n) (M : ExtTerm) : subst st₁ sc₁ M = subst st₂ sc₂ M := by
  rw [funext ht, funext hc]

@[simp, grind =] theorem subst_id (M : ExtTerm) : subst .tvar .cvar M = M := by
  have h1 : liftSubstT .tvar = .tvar := by funext n; cases n <;> rfl
  have h2 : liftSubstC .cvar = .cvar := by funext n; cases n <;> rfl
  have h3 : shiftT1 ∘ .cvar = .cvar := rfl
  have h4 : shiftC1 ∘ .tvar = .tvar := rfl
  induction M with
  | pi s _ _ ihU ihB | lam s _ _ ihU ihB => cases s <;> simp [h1, h2, h3, h4, ihU, ihB]
  | sigma _ _ ihσ ihτ => simp [h1, h3, ihσ, ihτ]
  | _ => simp_all

@[simp, grind =] theorem subst_ren (st sc : ℕ → ExtTerm) (rt rc : ℕ → ℕ) (M : ExtTerm) :
    subst st sc (ren rt rc M) = subst (st ∘ rt) (sc ∘ rc) M := by
  induction M generalizing st sc rt rc with
  | pi s _ B ihU ihB | lam s _ B ihU ihB =>
    cases s <;> simp only [ren, subst, ihU, ihB] <;> congr 1 <;>
      exact subst_ext (fun n ↦ by cases n <;> rfl) (fun n ↦ by cases n <;> rfl) B
  | sigma _ τ ihσ ihτ =>
    simp only [ren, subst, ihσ, ihτ]; congr 1
    exact subst_ext (fun n ↦ by cases n <;> rfl) (fun _ ↦ rfl) τ
  | _ => simp_all

@[simp, grind =] theorem ren_subst (rt rc : ℕ → ℕ) (st sc : ℕ → ExtTerm) (M : ExtTerm) :
    ren rt rc (subst st sc M) = subst (ren rt rc ∘ st) (ren rt rc ∘ sc) M := by
  have h1 (rt rc : ℕ → ℕ) (st : ℕ → ExtTerm) :
      ren (liftRen rt) rc ∘ liftSubstT st = liftSubstT (ren rt rc ∘ st) := by
    funext n; cases n with | zero => rfl | succ k =>
      simp only [Function.comp_apply, liftSubstT, shiftT1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st k)
  have h2 (rt rc : ℕ → ℕ) (sc : ℕ → ExtTerm) :
      ren rt (liftRen rc) ∘ liftSubstC sc = liftSubstC (ren rt rc ∘ sc) := by
    funext n; cases n with | zero => rfl | succ k =>
      simp only [Function.comp_apply, liftSubstC, shiftC1_def, ren_comp]
      exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc k)
  have h3 (rt rc : ℕ → ℕ) (sc : ℕ → ExtTerm) :
      ren (liftRen rt) rc ∘ (shiftT1 ∘ sc) = shiftT1 ∘ (ren rt rc ∘ sc) := by
    funext n; simp only [Function.comp_apply, shiftT1_def, ren_comp]
    exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc n)
  have h4 (rt rc : ℕ → ℕ) (st : ℕ → ExtTerm) :
      ren rt (liftRen rc) ∘ (shiftC1 ∘ st) = shiftC1 ∘ (ren rt rc ∘ st) := by
    funext n; simp only [Function.comp_apply, shiftC1_def, ren_comp]
    exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st n)
  induction M generalizing rt rc st sc with
  | pi s _ _ ihU ihB | lam s _ _ ihU ihB => cases s <;> simp [ihU, ihB, h1, h2, h3, h4]
  | sigma _ _ ihσ ihτ => simp [ihσ, ihτ, h1, h3]
  | _ => simp_all

@[simp, grind =] theorem subst_comp (st₁ sc₁ st₂ sc₂ : ℕ → ExtTerm) (M : ExtTerm) :
    subst st₁ sc₁ (subst st₂ sc₂ M) = subst (subst st₁ sc₁ ∘ st₂) (subst st₁ sc₁ ∘ sc₂) M := by
  have h1 (st₁ sc₁ st₂ : ℕ → ExtTerm) :
      subst (liftSubstT st₁) (shiftT1 ∘ sc₁) ∘ liftSubstT st₂ =
        liftSubstT (subst st₁ sc₁ ∘ st₂) := by
    funext n; cases n with | zero => rfl | succ k =>
      simp only [Function.comp_apply, liftSubstT, shiftT1_def, subst_ren, ren_subst]
      exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st₂ k)
  have h2 (st₁ sc₁ sc₂ : ℕ → ExtTerm) :
      subst (shiftC1 ∘ st₁) (liftSubstC sc₁) ∘ liftSubstC sc₂ =
        liftSubstC (subst st₁ sc₁ ∘ sc₂) := by
    funext n; cases n with | zero => rfl | succ k =>
      simp only [Function.comp_apply, liftSubstC, shiftC1_def, subst_ren, ren_subst]
      exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc₂ k)
  have h3 (st₁ sc₁ sc₂ : ℕ → ExtTerm) :
      subst (liftSubstT st₁) (shiftT1 ∘ sc₁) ∘ (shiftT1 ∘ sc₂) =
        shiftT1 ∘ (subst st₁ sc₁ ∘ sc₂) := by
    funext n; simp only [Function.comp_apply, shiftT1_def, subst_ren, ren_subst]
    exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc₂ n)
  have h4 (st₁ sc₁ st₂ : ℕ → ExtTerm) :
      subst (shiftC1 ∘ st₁) (liftSubstC sc₁) ∘ (shiftC1 ∘ st₂) =
        shiftC1 ∘ (subst st₁ sc₁ ∘ st₂) := by
    funext n; simp only [Function.comp_apply, shiftC1_def, subst_ren, ren_subst]
    exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st₂ n)
  induction M generalizing st₁ sc₁ st₂ sc₂ with
  | pi s _ _ ihU ihB | lam s _ _ ihU ihB => cases s <;> simp [ihU, ihB, h1, h2, h3, h4]
  | sigma _ _ ihσ ihτ => simp [ihσ, ihτ, h1, h3]
  | _ => simp_all

/-- Renaming is a special case of substitution. -/
theorem ren_eq_subst (rt rc : ℕ → ℕ) (M : ExtTerm) :
    ren rt rc M = subst (.tvar ∘ rt) (.cvar ∘ rc) M := by
  rw [← subst_id (ren rt rc M), subst_ren]

@[simp, grind =] theorem substT0_shiftT1 (a M : ExtTerm) : substT0 a (shiftT1 M) = M := by
  simp only [substT0_def, shiftT1_def, subst_ren]
  exact (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) M).trans (subst_id M)

@[simp, grind =] theorem substC0_shiftC1 (P M : ExtTerm) : substC0 P (shiftC1 M) = M := by
  simp only [substC0_def, shiftC1_def, subst_ren]
  exact (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) M).trans (subst_id M)

/-- Renaming commutes with `substT0`. -/
theorem ren_substT0 (rt rc : ℕ → ℕ) (a M : ExtTerm) :
    ren rt rc (substT0 a M) = substT0 (ren rt rc a) (ren (liftRen rt) rc M) := by
  simp only [substT0_def, ren_subst, subst_ren]
  exact subst_ext (fun n ↦ by cases n <;> rfl) (fun _ ↦ rfl) M

/-- Renaming commutes with `substC0`. -/
theorem ren_substC0 (rt rc : ℕ → ℕ) (P M : ExtTerm) :
    ren rt rc (substC0 P M) = substC0 (ren rt rc P) (ren rt (liftRen rc) M) := by
  simp only [substC0_def, ren_subst, subst_ren]
  exact subst_ext (fun _ ↦ rfl) (fun n ↦ by cases n <;> rfl) M

/-- Simultaneous substitution commutes with `substT0`. -/
theorem subst_substT0 (st sc : ℕ → ExtTerm) (a M : ExtTerm) :
    subst st sc (substT0 a M) =
      substT0 (subst st sc a) (subst (liftSubstT st) (shiftT1 ∘ sc) M) := by
  simp only [substT0_def, subst_comp]
  refine subst_ext (fun n ↦ ?_) (fun n ↦ (substT0_shiftT1 _ (sc n)).symm) M
  cases n with | zero => rfl | succ k => exact (substT0_shiftT1 _ (st k)).symm

/-- Simultaneous substitution commutes with `substC0`. -/
theorem subst_substC0 (st sc : ℕ → ExtTerm) (P M : ExtTerm) :
    subst st sc (substC0 P M) =
      substC0 (subst st sc P) (subst (shiftC1 ∘ st) (liftSubstC sc) M) := by
  simp only [substC0_def, subst_comp]
  refine subst_ext (fun n ↦ (substC0_shiftC1 _ (st n)).symm) (fun n ↦ ?_) M
  cases n with | zero => rfl | succ k => exact (substC0_shiftC1 _ (sc k)).symm

@[simp, grind =] theorem substT0_substJRefl (a τ : ExtTerm) :
    substT0 a (substJRefl τ) = substJ a a .refl τ := by
  simp only [substT0_def, substJRefl_def, substJ_def, subst_comp]
  exact subst_ext (fun n ↦ by match n with | 0 | 1 | 2 | _ + 3 => rfl) (fun _ ↦ rfl) τ

/-- Renaming commutes with `substJ`. -/
theorem ren_substJ (rt rc : ℕ → ℕ) (a b q τ : ExtTerm) :
    ren rt rc (substJ a b q τ) =
      substJ (ren rt rc a) (ren rt rc b) (ren rt rc q)
        (ren (liftRen (liftRen (liftRen rt))) rc τ) := by
  simp only [substJ_def, ren_subst, subst_ren]
  exact subst_ext (fun n ↦ by match n with | 0 | 1 | 2 | _ + 3 => rfl) (fun _ ↦ rfl) τ

/-- Renaming commutes with `substJRefl`. -/
theorem ren_substJRefl (rt rc : ℕ → ℕ) (τ : ExtTerm) :
    ren (liftRen rt) rc (substJRefl τ) =
      substJRefl (ren (liftRen (liftRen (liftRen rt))) rc τ) := by
  simp only [substJRefl_def, ren_subst, subst_ren]
  exact subst_ext (fun n ↦ by match n with | 0 | 1 | 2 | _ + 3 => rfl) (fun _ ↦ rfl) τ

/-- Simultaneous substitution commutes with `substJ`. -/
theorem subst_substJ (st sc : ℕ → ExtTerm) (a b q τ : ExtTerm) :
    subst st sc (substJ a b q τ) =
      substJ (subst st sc a) (subst st sc b) (subst st sc q)
        (subst (liftSubstT (liftSubstT (liftSubstT st)))
          (shiftT1 ∘ shiftT1 ∘ shiftT1 ∘ sc) τ) := by
  simp only [substJ_def, subst_comp]
  refine subst_ext (fun n ↦ ?_) (fun n ↦ ?_) τ
  · match n with
    | 0 | 1 | 2 => rfl
    | k + 3 =>
      simp only [Function.comp_apply, liftSubstT, shiftT1_def, ren_comp, subst_ren]
      exact ((subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st k)).trans (subst_id (st k))).symm
  · simp only [Function.comp_apply, shiftT1_def, ren_comp, subst_ren]
    exact ((subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc n)).trans (subst_id (sc n))).symm

/-- Simultaneous substitution commutes with `substJRefl`. -/
theorem subst_substJRefl (st sc : ℕ → ExtTerm) (τ : ExtTerm) :
    subst (liftSubstT st) (shiftT1 ∘ sc) (substJRefl τ) =
      substJRefl (subst (liftSubstT (liftSubstT (liftSubstT st)))
        (shiftT1 ∘ shiftT1 ∘ shiftT1 ∘ sc) τ) := by
  simp only [substJRefl_def, subst_comp]
  refine subst_ext (fun n ↦ ?_) (fun n ↦ ?_) τ
  · match n with
    | 0 | 1 | 2 => rfl
    | k + 3 =>
      simp only [Function.comp_apply, subst, liftSubstT, shiftT1_def, ren_comp, subst_ren]
      rw [ren_eq_subst]; exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (st k)
  · simp only [Function.comp_apply, subst, shiftT1_def, ren_comp, subst_ren]
    rw [ren_eq_subst]; exact subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) (sc n)

/-- Substitution preserves `headClass` whenever term variables map to terms and constructor
variables map to constructors. -/
theorem headClass_subst {st sc : ℕ → ExtTerm}
    (ht : ∀ n, headClass (st n) = .term) (hc : ∀ n, headClass (sc n) = .ctor) (M : ExtTerm) :
    headClass (subst st sc M) = headClass M := by
  induction M generalizing st sc with
  | tvar n => exact ht n | cvar n => exact hc n
  | pi s _ _ _ ihB =>
    cases s
    · simp only [subst, headClass]; rw [ihB (fun n ↦ by cases n <;> simp [ht]) (by simp [hc])]
    · simp only [subst, headClass]; rw [ihB (by simp [ht]) (fun n ↦ by cases n <;> simp [hc])]
  | lam s _ _ _ ihb =>
    cases s
    · exact ihb (fun n ↦ by cases n <;> simp [ht]) (by simp [hc])
    · exact ihb (by simp [ht]) (fun n ↦ by cases n <;> simp [hc])
  | app _ _ ihf _ => exact ihf ht hc | _ => rfl

/-- Term substitution at index 0 preserves `headClass` when `a` has class `term`. -/
theorem headClass_substT0 {a : ExtTerm} (ha : headClass a = .term) (M : ExtTerm) :
    headClass (substT0 a M) = headClass M :=
  headClass_subst (fun n ↦ by cases n <;> simp [ha]) (fun _ ↦ rfl) M

/-- Constructor substitution at index 0 preserves `headClass` when `P` has class `ctor`. -/
theorem headClass_substC0 {P : ExtTerm} (hP : headClass P = .ctor) (M : ExtTerm) :
    headClass (substC0 P M) = headClass M :=
  headClass_subst (fun _ ↦ rfl) (fun n ↦ by cases n <;> simp [hP]) M

/-- `substJ` preserves `headClass` when `a`, `b`, `q` have class `term`. -/
theorem headClass_substJ {a b q : ExtTerm} (ha : headClass a = .term)
    (hb : headClass b = .term) (hq : headClass q = .term) (τ : ExtTerm) :
    headClass (substJ a b q τ) = headClass τ :=
  headClass_subst
    (fun n ↦ by match n with | 0 => exact hq | 1 => exact hb | 2 => exact ha | _ + 3 => rfl)
    (fun _ ↦ rfl) τ

@[simp, grind =] theorem headClass_substJRefl (τ : ExtTerm) :
    headClass (substJRefl τ) = headClass τ :=
  headClass_subst (fun n ↦ by match n with | 0 | 1 | 2 | _ + 3 => rfl) (fun _ ↦ rfl) τ

end Syntax

end LambdaP2Ext

end Papers.arxiv_2603_04014
