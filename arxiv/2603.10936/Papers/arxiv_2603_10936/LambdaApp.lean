module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10936.Defs
public import Papers.arxiv_2603_10936.SequenceDefs
public import Papers.arxiv_2603_10936.Theorems
public import Papers.arxiv_2603_10936.Hierarchy
public import Papers.arxiv_2603_10936.WellFoundedness

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Application to Untyped Lambda Calculus via Nested Types

Formalizes Section 6 (`Applications.tex`) of Sam Arkle and Andrew Polonsky,
*A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`). Untyped λ-terms are
encoded via the Bird–Paterson–Altenkirch–Reus nested-type functor `Lam : Type u → Type (u + 1)`,
using its higher-order induction combinator `Lam.rec` for inductive proofs and polymorphic
structural recursion for computable renaming, parallel and single-variable substitution, decidable
equality, complete development, and single-step β-reducts.

## Main declarations

* `Lam`, `Lam.map`, `Lam.liftSubst`, `Lam.subst`, `subst0`, `BetaStep`, `Lam.reducts`,
  `ParBeta`, `completeDev`.
* `betaStep_isFinitelyBranching`, `betaStep_decidable`, `decPredMin_beta`,
  `decidable_isNormalForm_betaStep`, `betaStep_wn_of_sn`, `BetaStep.stepOrNormalForm`,
  `BetaStep.normalFormOfSn`.
* `parBeta_completeDev`, `betaStep_isConfluent`, `betaStep_isChurchRosser`,
  `betaStep_hasConvNormalFormProp`, `betaStep_hasUniqueNormalFormConv`,
  `betaStep_equational_consistency`.
* `betaStep_wfNotions_tfae`, `betaStep_wfAcc_iff_wfSeq`, `betaStep_wfAccNeg_iff_wfSeqNeg`,
  `betaStep_wfMinNeg_iff_wfAccNeg`, `betaStep_wfMinDNENeg_iff_wfAccNeg`,
  `betaStep_accCor_of_weakDecAcc`, `betaStep_wfWeakNotions_tfae_of_weakDecAcc`,
  `betaStep_wfAcc_iff_wfMinDNENeg_of_accDNE`, `omegaTerm_betaStep_self`, `omegaTerm_not_sn`,
  `betaStep_id_app_var`, `betaStep_bool_var_not_eqvGen`.

## Source correspondence

* `Applications.tex:11-27`: nested-type λ-terms `Lam`, functorial renaming `Lam.map`,
  parallel substitution `Lam.subst` (`Lam.subst_comp`, `subst_subst0`).
* `Applications.tex:34-47`: single-step β-reduction `BetaStep`, `decPredMin_beta`,
  `decidable_isNormalForm_betaStep` (`dec NF_β`), `betaStep_wn_of_sn` and
  `BetaStep.normalFormOfSn` (`SN → WN`), `betaStep_isConfluent`, `betaStep_isChurchRosser`, and
  `betaStep_equational_consistency` (`CR → UN^=`), and `betaStep_wfNotions_tfae` /
  `betaStep_wfAcc_iff_wfSeq` / `betaStep_wfAccNeg_iff_wfSeqNeg` /
  `betaStep_wfWeakNotions_tfae_of_weakDecAcc` / `betaStep_wfAcc_iff_wfMinDNENeg_of_accDNE`
  (Section 5 well-foundedness equivalences for `flip BetaStep`).
-/

public section

namespace Papers.arxiv_2603_10936

universe u

section NestedLambdaTerms

/-- Untyped λ-terms with free variables in `X` via the nested-type encoding, where `abs` binds
`none : Option X` (placed in `Type (u + 1)` in Lean 4 because `X : Type u` varies
polymorphically). -/
inductive Lam : Type u → Type (u + 1)
  /-- Free variable occurrence. -/ | var {X : Type u} : X → Lam X
  /-- Term application. -/ | app {X : Type u} : Lam X → Lam X → Lam X
  /-- Lambda abstraction binding `none : Option X`. -/ | abs {X : Type u} : Lam (Option X) → Lam X

/-- Computable structural decidable equality on `Lam X` via polymorphic structural recursion. -/
def Lam.decEq : ∀ {X : Type u} [DecidableEq X] (s t : Lam X), Decidable (s = t)
  | _, _, .var x, .var y =>
    if h : x = y then isTrue (congrArg Lam.var h)
    else isFalse fun e ↦ by cases e; exact h rfl
  | _, _, .app s₁ s₂, .app t₁ t₂ =>
    match Lam.decEq s₁ t₁, Lam.decEq s₂ t₂ with
    | isTrue h₁, isTrue h₂ => isTrue (congrArg₂ Lam.app h₁ h₂)
    | isFalse h₁, _ => isFalse fun e ↦ by cases e; exact h₁ rfl
    | _, isFalse h₂ => isFalse fun e ↦ by cases e; exact h₂ rfl
  | _, _, .abs m, .abs n =>
    match Lam.decEq m n with
    | isTrue h => isTrue (congrArg Lam.abs h)
    | isFalse h => isFalse fun e ↦ by cases e; exact h rfl
  | _, _, .var _, .app _ _ | _, _, .var _, .abs _ | _, _, .app _ _, .var _
  | _, _, .app _ _, .abs _ | _, _, .abs _, .var _ | _, _, .abs _, .app _ _ =>
    isFalse fun e ↦ by cases e

/-- Computable `DecidableEq` instance on `Lam X` when `X` has `DecidableEq`. -/
instance instDecidableEqLam {X : Type u} [DecidableEq X] : DecidableEq (Lam X) :=
  Lam.decEq

/-- Functorial renaming `Lam.map` on `Lam`. -/
def Lam.map : ∀ {X Y : Type u}, (X → Y) → Lam X → Lam Y
  | _, _, f, .var x => .var (f x)
  | _, _, f, .app t₁ t₂ => .app (Lam.map f t₁) (Lam.map f t₂)
  | _, _, f, .abs m => .abs (Lam.map (Option.map f) m)

/-- Computation equation for `Lam.map` on variables. -/
@[simp, constructive_zf] theorem Lam.map_var {X Y : Type u} (f : X → Y) (x : X) :
    Lam.map f (.var x) = .var (f x) := by rfl

/-- Computation equation for `Lam.map` on applications. -/
@[simp, constructive_zf] theorem Lam.map_app {X Y : Type u} (f : X → Y) (t₁ t₂ : Lam X) :
    Lam.map f (.app t₁ t₂) = .app (Lam.map f t₁) (Lam.map f t₂) := by rfl

/-- Computation equation for `Lam.map` on abstractions. -/
@[simp, constructive_zf] theorem Lam.map_abs {X Y : Type u} (f : X → Y) (m : Lam (Option X)) :
    Lam.map f (.abs m) = .abs (Lam.map (Option.map f) m) := by rfl

/-- Pointwise congruence for `Lam.map`. -/
@[constructive_zf] theorem Lam.map_congr {X Y : Type u} {f g : X → Y} (h : ∀ x, f x = g x)
    (t : Lam X) : Lam.map f t = Lam.map g t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B : Type u} {f g : A → B}, (∀ x, f x = g x) → Lam.map f s = Lam.map g s)
    (fun x _ _ _ hfg ↦ by simp only [Lam.map_var, hfg x])
    (fun _ _ ih₁ ih₂ _ _ _ hfg ↦ by simp only [Lam.map_app, ih₁ hfg, ih₂ hfg])
    (fun _ ih _ _ _ hfg ↦ by
      simp only [Lam.map_abs]
      exact congrArg Lam.abs (ih fun o ↦ by cases o <;> simp [hfg]))
    X t Y f g h

/-- Functorial identity law for `Lam.map`. -/
@[simp, constructive_zf] theorem Lam.map_id {X : Type u} (t : Lam X) : Lam.map id t = t := by
  refine @Lam.rec (fun A s ↦ ∀ f : A → A, (∀ x, f x = x) → Lam.map f s = s)
    (fun x f hf ↦ by simp only [Lam.map_var, hf x])
    (fun _ _ ih₁ ih₂ f hf ↦ by simp only [Lam.map_app, ih₁ f hf, ih₂ f hf])
    (fun _ ih f hf ↦ by
      simp only [Lam.map_abs]
      exact congrArg Lam.abs (ih (Option.map f) fun o ↦ by cases o <;> simp [hf]))
    X t id fun _ ↦ rfl

/-- Functorial composition law for `Lam.map`. -/
@[simp, constructive_zf] theorem Lam.map_comp {X Y Z : Type u} (g : Y → Z) (f : X → Y)
    (t : Lam X) : Lam.map g (Lam.map f t) = Lam.map (g ∘ f) t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B C : Type u} (g : B → C) (f : A → B),
      Lam.map g (Lam.map f s) = Lam.map (g ∘ f) s)
    (fun _ _ _ _ _ ↦ by simp only [Lam.map_var]; rfl)
    (fun _ _ ih₁ ih₂ _ _ g' f' ↦ by simp only [Lam.map_app, ih₁ g' f', ih₂ g' f'])
    (fun m ih _ _ g' f' ↦ by
      simp only [Lam.map_abs]; rw [ih (Option.map g') (Option.map f')]
      exact congrArg Lam.abs (Lam.map_congr (fun o ↦ by cases o <;> rfl) m))
    X t Y Z g f

/-- Lifting a parallel substitution `X → Lam Y` under a λ-binder (`none ↦ var none`,
`some x ↦ map some (σ x)`). -/
def Lam.liftSubst {X Y : Type u} (σ : X → Lam Y) : Option X → Lam (Option Y)
  | none => .var none
  | some x => Lam.map some (σ x)

/-- Computation equation for `Lam.liftSubst` on `none`. -/
@[simp, constructive_zf] theorem Lam.liftSubst_none {X Y : Type u} (σ : X → Lam Y) :
    Lam.liftSubst σ none = .var none := by rfl

/-- Computation equation for `Lam.liftSubst` on `some x`. -/
@[simp, constructive_zf] theorem Lam.liftSubst_some {X Y : Type u} (σ : X → Lam Y) (x : X) :
    Lam.liftSubst σ (some x) = Lam.map some (σ x) := by rfl

/-- Parallel substitution `Lam.subst` on `Lam`. -/
def Lam.subst : ∀ {X Y : Type u}, (X → Lam Y) → Lam X → Lam Y
  | _, _, σ, .var x => σ x
  | _, _, σ, .app t₁ t₂ => .app (Lam.subst σ t₁) (Lam.subst σ t₂)
  | _, _, σ, .abs m => .abs (Lam.subst (Lam.liftSubst σ) m)

/-- Computation equation for `Lam.subst` on variables. -/
@[simp, constructive_zf] theorem Lam.subst_var {X Y : Type u} (σ : X → Lam Y) (x : X) :
    Lam.subst σ (.var x) = σ x := by rfl

/-- Computation equation for `Lam.subst` on applications. -/
@[simp, constructive_zf] theorem Lam.subst_app {X Y : Type u} (σ : X → Lam Y) (t₁ t₂ : Lam X) :
    Lam.subst σ (.app t₁ t₂) = .app (Lam.subst σ t₁) (Lam.subst σ t₂) := by rfl

/-- Computation equation for `Lam.subst` on abstractions. -/
@[simp, constructive_zf] theorem Lam.subst_abs {X Y : Type u} (σ : X → Lam Y)
    (m : Lam (Option X)) : Lam.subst σ (.abs m) = .abs (Lam.subst (Lam.liftSubst σ) m) := by rfl

/-- Pointwise congruence for `Lam.subst`. -/
@[constructive_zf] theorem Lam.subst_congr {X Y : Type u} {σ τ : X → Lam Y}
    (h : ∀ x, σ x = τ x) (t : Lam X) : Lam.subst σ t = Lam.subst τ t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B : Type u} {σ τ : A → Lam B}, (∀ x, σ x = τ x) →
      Lam.subst σ s = Lam.subst τ s)
    (fun x _ _ _ hστ ↦ by simp only [Lam.subst_var, hστ x])
    (fun _ _ ih₁ ih₂ _ _ _ hστ ↦ by simp only [Lam.subst_app, ih₁ hστ, ih₂ hστ])
    (fun _ ih _ _ _ hστ ↦ by
      simp only [Lam.subst_abs]
      exact congrArg Lam.abs (ih fun o ↦ by cases o <;> simp [hστ]))
    X t Y σ τ h

/-- Left-unit (identity) law for `Lam.subst`. -/
@[simp, constructive_zf] theorem Lam.subst_id {X : Type u} (t : Lam X) :
    Lam.subst Lam.var t = t := by
  refine @Lam.rec (fun A s ↦ ∀ σ : A → Lam A, (∀ x, σ x = .var x) → Lam.subst σ s = s)
    (fun x σ hσ ↦ by simp only [Lam.subst_var, hσ x])
    (fun _ _ ih₁ ih₂ σ hσ ↦ by simp only [Lam.subst_app, ih₁ σ hσ, ih₂ σ hσ])
    (fun _ ih σ hσ ↦ by
      simp only [Lam.subst_abs]
      exact congrArg Lam.abs (ih (Lam.liftSubst σ) fun o ↦ by cases o <;> simp [hσ]))
    X t Lam.var fun _ ↦ rfl

/-- Interaction of `Lam.subst` after `Lam.map`. -/
@[constructive_zf] theorem Lam.subst_map {X Y Z : Type u} (σ : Y → Lam Z) (f : X → Y)
    (t : Lam X) : Lam.subst σ (Lam.map f t) = Lam.subst (σ ∘ f) t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B C : Type u} (σ : B → Lam C) (f : A → B),
      Lam.subst σ (Lam.map f s) = Lam.subst (σ ∘ f) s)
    (fun _ _ _ _ _ ↦ by simp only [Lam.map_var, Lam.subst_var]; rfl)
    (fun _ _ ih₁ ih₂ _ _ σ' f' ↦ by
      simp only [Lam.map_app, Lam.subst_app, ih₁ σ' f', ih₂ σ' f'])
    (fun m ih _ _ σ' f' ↦ by
      simp only [Lam.map_abs, Lam.subst_abs]; rw [ih (Lam.liftSubst σ') (Option.map f')]
      exact congrArg Lam.abs (Lam.subst_congr (fun o ↦ by cases o <;> rfl) m))
    X t Y Z σ f

/-- Interaction of `Lam.map` after `Lam.subst`. -/
@[constructive_zf] theorem Lam.map_subst {X Y Z : Type u} (f : Y → Z) (σ : X → Lam Y)
    (t : Lam X) : Lam.map f (Lam.subst σ t) = Lam.subst (Lam.map f ∘ σ) t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B C : Type u} (f : B → C) (σ : A → Lam B),
      Lam.map f (Lam.subst σ s) = Lam.subst (Lam.map f ∘ σ) s)
    (fun _ _ _ _ _ ↦ by simp only [Lam.subst_var]; rfl)
    (fun _ _ ih₁ ih₂ _ _ f' σ' ↦ by
      simp only [Lam.subst_app, Lam.map_app, ih₁ f' σ', ih₂ f' σ'])
    (fun m ih _ _ f' σ' ↦ by
      simp only [Lam.subst_abs, Lam.map_abs]; rw [ih (Option.map f') (Lam.liftSubst σ')]
      refine congrArg Lam.abs (Lam.subst_congr (fun o ↦ ?_) m)
      cases o with
      | none => simp only [Function.comp_apply, Lam.liftSubst_none, Lam.map_var]; rfl
      | some x =>
        simp only [Function.comp_apply, Lam.liftSubst_some, Lam.map_comp]
        exact Lam.map_congr (fun _ ↦ rfl) _)
    X t Y Z f σ

/-- Associativity (composition) law for `Lam.subst`. -/
@[constructive_zf] theorem Lam.subst_comp {X Y Z : Type u} (τ : Y → Lam Z) (σ : X → Lam Y)
    (t : Lam X) : Lam.subst τ (Lam.subst σ t) = Lam.subst (fun x ↦ Lam.subst τ (σ x)) t := by
  refine @Lam.rec
    (fun A s ↦ ∀ {B C : Type u} (τ : B → Lam C) (σ : A → Lam B),
      Lam.subst τ (Lam.subst σ s) = Lam.subst (fun x ↦ Lam.subst τ (σ x)) s)
    (fun _ _ _ _ _ ↦ by simp only [Lam.subst_var])
    (fun _ _ ih₁ ih₂ _ _ τ' σ' ↦ by simp only [Lam.subst_app, ih₁ τ' σ', ih₂ τ' σ'])
    (fun m ih _ _ τ' σ' ↦ by
      simp only [Lam.subst_abs]; rw [ih (Lam.liftSubst τ') (Lam.liftSubst σ')]
      refine congrArg Lam.abs (Lam.subst_congr (fun o ↦ ?_) m)
      cases o with
      | none => simp only [Lam.liftSubst_none, Lam.subst_var]
      | some x =>
        simp only [Lam.liftSubst_some, Lam.subst_map, Lam.map_subst]
        exact Lam.subst_congr (fun _ ↦ rfl) _)
    X t Y Z τ σ

/-- Environment substituting `n` for `none` and keeping `some x` as `.var x`. -/
def subst0Env {X : Type u} (n : Lam X) : Option X → Lam X
  | none => n
  | some x => .var x

/-- Computation equation for `subst0Env` on `none`. -/
@[simp, constructive_zf] theorem subst0Env_none {X : Type u} (n : Lam X) :
    subst0Env n none = n := by rfl

/-- Computation equation for `subst0Env` on `some x`. -/
@[simp, constructive_zf] theorem subst0Env_some {X : Type u} (n : Lam X) (x : X) :
    subst0Env n (some x) = .var x := by rfl

/-- Single-variable β-substitution `m[none := n]`. -/
def subst0 {X : Type u} (n : Lam X) (m : Lam (Option X)) : Lam X :=
  Lam.subst (subst0Env n) m

/-- Definitional unfolding of `subst0`. -/
@[constructive_zf] theorem subst0_def {X : Type u} (n : Lam X) (m : Lam (Option X)) :
    subst0 n m = Lam.subst (subst0Env n) m := by rw [subst0]

/-- Single-variable substitution on the bound variable `none`. -/
@[simp, constructive_zf] theorem subst0_var_none {X : Type u} (n : Lam X) :
    subst0 n (.var none) = n := by rw [subst0_def, Lam.subst_var, subst0Env_none]

/-- Single-variable substitution on a free variable `some x`. -/
@[simp, constructive_zf] theorem subst0_var_some {X : Type u} (n : Lam X) (x : X) :
    subst0 n (.var (some x)) = .var x := by rw [subst0_def, Lam.subst_var, subst0Env_some]

/-- Single-variable substitution commutes with application. -/
@[simp, constructive_zf] theorem subst0_app {X : Type u} (n : Lam X) (m₁ m₂ : Lam (Option X)) :
    subst0 n (.app m₁ m₂) = .app (subst0 n m₁) (subst0 n m₂) := by
  rw [subst0_def, Lam.subst_app, subst0_def, subst0_def]

/-- Single-variable substitution commutes with λ-abstraction. -/
@[simp, constructive_zf] theorem subst0_abs {X : Type u} (n : Lam X)
    (m : Lam (Option (Option X))) :
    subst0 n (.abs m) = .abs (Lam.subst (Lam.liftSubst (subst0Env n)) m) := by
  rw [subst0_def, Lam.subst_abs]

/-- Interaction between renaming and single-variable substitution. -/
@[constructive_zf] theorem subst0_map {X Y : Type u} (f : X → Y) (n : Lam X)
    (m : Lam (Option X)) :
    Lam.map f (subst0 n m) = subst0 (Lam.map f n) (Lam.map (Option.map f) m) := by
  rw [subst0_def, subst0_def, Lam.map_subst, Lam.subst_map]
  exact Lam.subst_congr (fun o ↦ by cases o <;> simp) m

/-- Categorical substitution lemma: parallel substitution distributes over single-variable
substitution. -/
@[constructive_zf] theorem subst_subst0 {X Y : Type u} (σ : X → Lam Y) (n : Lam X)
    (m : Lam (Option X)) :
    Lam.subst σ (subst0 n m) = subst0 (Lam.subst σ n) (Lam.subst (Lam.liftSubst σ) m) := by
  rw [subst0_def, subst0_def, Lam.subst_comp, Lam.subst_comp]
  refine Lam.subst_congr (fun o ↦ ?_) m
  cases o with
  | none => simp only [subst0Env_none, Lam.liftSubst_none, Lam.subst_var]
  | some x =>
    simp only [subst0Env_some, Lam.subst_var, Lam.liftSubst_some, Lam.subst_map]
    exact ((Lam.subst_congr (fun _ ↦ subst0Env_some _ _) (σ x)).trans
      (Lam.subst_id (σ x))).symm

end NestedLambdaTerms

section BetaReductionAndARS

/-- Single-step β-reduction on `Lam X`, closed under applications and λ-abstractions. -/
inductive BetaStep : ∀ {X : Type u}, Lam X → Lam X → Prop
  /-- Top-level β-contraction `(λ m) n →_β m[none := n]`. -/
  | beta {X : Type u} (m : Lam (Option X)) (n : Lam X) :
      BetaStep (.app (.abs m) n) (subst0 n m)
  /-- Congruence in the left subterm of an application. -/
  | appLeft {X : Type u} {m m' n : Lam X} :
      BetaStep m m' → BetaStep (.app m n) (.app m' n)
  /-- Congruence in the right subterm of an application. -/
  | appRight {X : Type u} {m n n' : Lam X} :
      BetaStep n n' → BetaStep (.app m n) (.app m n')
  /-- Congruence under a λ-abstraction (shifting the variable domain from `X` to `Option X`). -/
  | abs {X : Type u} {m m' : Lam (Option X)} :
      BetaStep m m' → BetaStep (.abs m) (.abs m')

/-- Every variable term `.var x` is a β-normal form. -/
@[constructive_zf] theorem var_isNormalForm {X : Type u} (x : X) :
    Relation.IsNormalForm (BetaStep (X := X)) (.var x) :=
  fun _ h ↦ by cases h

/-- Computable finite list enumerating all one-step β-reducts of `t : Lam X`. -/
def Lam.reducts : ∀ {X : Type u}, Lam X → List (Lam X)
  | _, .var _ => []
  | _, .app t₁ t₂ =>
    (match t₁ with | .abs m => [subst0 t₂ m] | _ => []) ++
    (Lam.reducts t₁).map (fun t₁' ↦ .app t₁' t₂) ++
    (Lam.reducts t₂).map (fun t₂' ↦ .app t₁ t₂')
  | _, .abs m => (Lam.reducts m).map Lam.abs

/-- Computation equation for `Lam.reducts` on variables. -/
@[simp, constructive_zf] theorem Lam.reducts_var {X : Type u} (x : X) :
    Lam.reducts (.var x) = [] := by rfl

/-- Computation equation for `Lam.reducts` on abstractions. -/
@[simp, constructive_zf] theorem Lam.reducts_abs {X : Type u} (m : Lam (Option X)) :
    Lam.reducts (.abs m) = (Lam.reducts m).map Lam.abs := by rfl

/-- Computation equation for `Lam.reducts` on applications. -/
@[simp, constructive_zf] theorem Lam.reducts_app {X : Type u} (t₁ t₂ : Lam X) :
    Lam.reducts (.app t₁ t₂) =
      (match t₁ with | .abs m => [subst0 t₂ m] | _ => []) ++
      (Lam.reducts t₁).map (fun t₁' ↦ .app t₁' t₂) ++
      (Lam.reducts t₂).map (fun t₂' ↦ .app t₁ t₂') := by rfl

/-- Exact membership characterization: `u ∈ Lam.reducts t ↔ BetaStep t u`. -/
@[constructive_zf] theorem mem_reducts_iff {X : Type u} {t u : Lam X} :
    u ∈ Lam.reducts t ↔ BetaStep t u := by
  constructor
  · refine @Lam.rec (fun A s ↦ ∀ u₀ : Lam A, u₀ ∈ Lam.reducts s → BetaStep s u₀)
      (fun x u₀ h ↦ by simp only [Lam.reducts_var, List.not_mem_nil] at h)
      (fun t₁ t₂ ih₁ ih₂ u₀ h ↦ ?_) (fun m ih u₀ h ↦ ?_) X t u
    · simp only [Lam.reducts_app, List.mem_append, List.mem_map] at h
      rcases h with (hbeta | ⟨t₁', ht₁', rfl⟩) | ⟨t₂', ht₂', rfl⟩
      · cases t₁ with
        | var _ | app _ _ => simp only [List.not_mem_nil] at hbeta
        | abs m => simp only [List.mem_singleton] at hbeta; subst hbeta; exact .beta m t₂
      · exact .appLeft (ih₁ t₁' ht₁')
      · exact .appRight (ih₂ t₂' ht₂')
    · simp only [Lam.reducts_abs, List.mem_map] at h
      rcases h with ⟨m', hm', rfl⟩; exact .abs (ih m' hm')
  · intro h
    induction h with
    | beta _ _ =>
      simp only [Lam.reducts_app, List.mem_append, List.mem_singleton]
      exact Or.inl (Or.inl trivial)
    | appLeft _ ih =>
      simp only [Lam.reducts_app, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨_, ih, rfl⟩)
    | appRight _ ih =>
      simp only [Lam.reducts_app, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih, rfl⟩
    | abs _ ih =>
      simp only [Lam.reducts_abs, List.mem_map]; exact ⟨_, ih, rfl⟩

/-- Single-step β-reduction is constructively finitely branching (`FB`) without needing
`DecidableEq X`. -/
@[constructive_zf] theorem betaStep_isFinitelyBranching {X : Type u} :
    IsFinitelyBranching (BetaStep (X := X)) :=
  isFinitelyBranching_iff.mpr fun t ↦
    isFinitelyBranchingAt_iff.mpr ⟨Lam.reducts t, fun _ h ↦ mem_reducts_iff.mpr h⟩

/-- Single-step β-reduction is constructively decidable whenever `X` has `DecidableEq`. -/
@[instance_reducible]
def betaStep_decidable {X : Type u} [DecidableEq X] : DecidableRel (BetaStep (X := X)) :=
  fun t u ↦ decidable_of_iff (u ∈ Lam.reducts t) mem_reducts_iff

/-- Characterization of β-normal forms by emptiness of `Lam.reducts`. -/
@[constructive_zf] theorem isNormalForm_betaStep_iff_isEmpty_reducts {X : Type u} {t : Lam X} :
    Relation.IsNormalForm (BetaStep (X := X)) t ↔ (Lam.reducts t).isEmpty = true := by
  rw [Relation.isNormalForm_iff]
  cases h : Lam.reducts t with
  | nil =>
    exact ⟨fun _ ↦ rfl, fun _ u htu ↦ List.not_mem_nil (h ▸ mem_reducts_iff.mpr htu)⟩
  | cons u _ =>
    exact ⟨fun hnf ↦ False.elim (hnf u (mem_reducts_iff.mp (h ▸ List.mem_cons_self))),
      fun hem ↦ Bool.noConfusion hem⟩

/-- Computable `DecidablePred` instance for β-normal forms. -/
instance instDecidablePredIsNormalFormBetaStep {X : Type u} :
    DecidablePred (Relation.IsNormalForm (BetaStep (X := X))) :=
  fun t ↦ decidable_of_iff ((Lam.reducts t).isEmpty = true)
    isNormalForm_betaStep_iff_isEmpty_reducts.symm

/-- Decidability of minimal/normal forms (`IsPredMinDec (flip BetaStep)`) derived from
`betaStep_decidable` and `betaStep_isFinitelyBranching` via
`isPredMinDec_flip_of_decidable_of_fb`. -/
@[constructive_zf] theorem decPredMin_beta {X : Type u} (hX : DecidableEq X) :
    IsPredMinDec (flip (BetaStep (X := X))) :=
  isPredMinDec_flip_of_decidable_of_fb (@betaStep_decidable X hX) betaStep_isFinitelyBranching

/-- Constructive decidability of being a β-normal form (`dec NF_β`), derived from
`decPredMin_beta`. -/
@[constructive_zf] theorem decidable_isNormalForm_betaStep {X : Type u} (hX : DecidableEq X)
    (t : Lam X) :
    Relation.IsNormalForm (BetaStep (X := X)) t ∨
      ¬ Relation.IsNormalForm (BetaStep (X := X)) t :=
  (isPredMinDec_iff.mp (decPredMin_beta hX) t).elim
    (fun ⟨_, htu⟩ ↦ Or.inr fun hnf ↦ hnf _ htu) Or.inl

/-- Constructive `SN → WN` for β-reduction, derived directly from
`wn_of_decidable_of_fb_of_sn`. -/
@[constructive_zf] theorem betaStep_wn_of_sn {X : Type u} (hX : DecidableEq X) {t : Lam X}
    (hsn : IsStronglyNormalizingAt (BetaStep (X := X)) t) :
    IsWeaklyNormalizingAt (BetaStep (X := X)) t :=
  wn_of_decidable_of_fb_of_sn (@betaStep_decidable X hX) betaStep_isFinitelyBranching t hsn

/-- Computable one-step β-reduction or normal-form witness on `Lam X`. -/
@[constructive_zf] def BetaStep.stepOrNormalForm {X : Type u} (t : Lam X) :
    {u : Lam X // BetaStep t u} ⊕' Relation.IsNormalForm (BetaStep (X := X)) t :=
  match h : Lam.reducts t with
  | [] => .inr (isNormalForm_betaStep_iff_isEmpty_reducts.mpr (by rw [h]; rfl))
  | u :: _ => .inl ⟨u, mem_reducts_iff.mp (h ▸ List.mem_cons_self)⟩

@[constructive_zf] private theorem accSubtypeSN {X : Type u} {s : Lam X}
    (h : Acc (flip (BetaStep (X := X))) s)
    (hs : IsStronglyNormalizingAt (BetaStep (X := X)) s) :
    Acc (fun a b : {z : Lam X // IsStronglyNormalizingAt (BetaStep (X := X)) z} ↦
      BetaStep b.1 a.1) ⟨s, hs⟩ := by
  revert hs
  induction h with
  | intro x _ ih =>
    intro hx
    refine @Acc.intro {z : Lam X // IsStronglyNormalizingAt (BetaStep (X := X)) z} _ ⟨x, hx⟩ ?_
    rintro ⟨u, hu⟩ hxu
    exact ih u hxu hu

@[constructive_zf] private theorem reflTransGen_of_subtype {α : Type u} {P : α → Prop}
    {r : α → α → Prop} {a b : {z : α // P z}}
    (h : Relation.ReflTransGen (fun x y : {z : α // P z} ↦ r x.1 y.1) a b) :
    Relation.ReflTransGen r a.1 b.1 := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail hbc

/-- Computable normal form of a strongly normalizing λ-term via `normalFormOfStep` and
`BetaStep.stepOrNormalForm`. -/
@[constructive_zf] def BetaStep.normalFormOfSn {X : Type u} {t : Lam X}
    (hsn : IsStronglyNormalizingAt (BetaStep (X := X)) t) :
    {n : Lam X // Relation.HasNormalForm (BetaStep (X := X)) t n} :=
  let SNTerm := {z : Lam X // IsStronglyNormalizingAt (BetaStep (X := X)) z}
  let rSN : SNTerm → SNTerm → Prop := fun a b ↦ BetaStep a.1 b.1
  let hterm : Relation.IsTerminating rSN :=
    WellFounded.intro fun a ↦ accSubtypeSN (isStronglyNormalizingAt_iff.mp a.2) a.2
  let stepSN : ∀ a : SNTerm, {b : SNTerm // rSN a b} ⊕' Relation.IsNormalForm rSN a :=
    fun ⟨s, hs⟩ ↦
      match BetaStep.stepOrNormalForm s with
      | .inl ⟨u, hsu⟩ => .inl ⟨⟨u, isStronglyNormalizingAt_iff_forall.mp hs u hsu⟩, hsu⟩
      | .inr hnf => .inr fun ⟨u, _⟩ hsu ↦ hnf u hsu
  let ⟨⟨n, hnSN⟩, htn, hn⟩ := normalFormOfStep hterm stepSN ⟨t, hsn⟩
  ⟨n, reflTransGen_of_subtype htn,
    fun u hnu ↦ hn ⟨u, isStronglyNormalizingAt_iff_forall.mp hnSN u hnu⟩ hnu⟩

end BetaReductionAndARS

section ParallelBetaAndConfluence

/-- Parallel β-reduction on `Lam X` (Takahashi's simultaneous redex contraction). -/
inductive ParBeta : ∀ {X : Type u}, Lam X → Lam X → Prop
  /-- Reflexivity on variables. -/
  | var {X : Type u} (x : X) : ParBeta (.var x) (.var x)
  /-- Parallel reduction on applications. -/
  | app {X : Type u} {m m' n n' : Lam X} :
      ParBeta m m' → ParBeta n n' → ParBeta (.app m n) (.app m' n')
  /-- Parallel reduction under a λ-abstraction. -/
  | abs {X : Type u} {m m' : Lam (Option X)} :
      ParBeta m m' → ParBeta (.abs m) (.abs m')
  /-- Simultaneous β-contraction with parallel reductions in body and argument. -/
  | beta {X : Type u} {m m' : Lam (Option X)} {n n' : Lam X} :
      ParBeta m m' → ParBeta n n' → ParBeta (.app (.abs m) n) (subst0 n' m')

/-- Parallel β-reduction is reflexive. -/
@[constructive_zf] theorem parBeta_refl {X : Type u} (t : Lam X) : ParBeta t t :=
  @Lam.rec (fun _ s ↦ ParBeta s s)
    (fun x ↦ .var x) (fun _ _ ih₁ ih₂ ↦ .app ih₁ ih₂) (fun _ ih ↦ .abs ih) X t

/-- Every single-step β-reduction is a parallel β-reduction. -/
@[constructive_zf] theorem parBeta_of_betaStep {X : Type u} {t t' : Lam X} (h : BetaStep t t') :
    ParBeta t t' := by
  induction h with
  | beta m n => exact .beta (parBeta_refl m) (parBeta_refl n)
  | appLeft _ ih => exact .app ih (parBeta_refl _)
  | appRight _ ih => exact .app (parBeta_refl _) ih
  | abs _ ih => exact .abs ih

@[constructive_zf] private theorem betaStep_reflTransGen_appLeft {X : Type u} {m m' n : Lam X}
    (h : Relation.ReflTransGen (BetaStep (X := X)) m m') :
    Relation.ReflTransGen (BetaStep (X := X)) (.app m n) (.app m' n) := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.appLeft hbc)

@[constructive_zf] private theorem betaStep_reflTransGen_appRight {X : Type u} {m n n' : Lam X}
    (h : Relation.ReflTransGen (BetaStep (X := X)) n n') :
    Relation.ReflTransGen (BetaStep (X := X)) (.app m n) (.app m n') := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.appRight hbc)

@[constructive_zf] private theorem betaStep_reflTransGen_abs {X : Type u}
    {m m' : Lam (Option X)} (h : Relation.ReflTransGen (BetaStep (X := Option X)) m m') :
    Relation.ReflTransGen (BetaStep (X := X)) (.abs m) (.abs m') := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.tail (.abs hbc)

/-- Every parallel β-reduction embeds into multi-step β-reduction. -/
@[constructive_zf] theorem reflTransGen_betaStep_of_parBeta {X : Type u} {t t' : Lam X}
    (h : ParBeta t t') : Relation.ReflTransGen (BetaStep (X := X)) t t' := by
  induction h with
  | var _ => exact .refl
  | app _ _ ih₁ ih₂ =>
    exact (betaStep_reflTransGen_appLeft ih₁).trans (betaStep_reflTransGen_appRight ih₂)
  | abs _ ih => exact betaStep_reflTransGen_abs ih
  | beta _ _ ih₁ ih₂ =>
    exact ((betaStep_reflTransGen_appLeft (betaStep_reflTransGen_abs ih₁)).trans
      (betaStep_reflTransGen_appRight ih₂)).tail (.beta _ _)

/-- Renaming preserves parallel β-reduction. -/
@[constructive_zf] theorem ParBeta.map {X : Type u} {m m' : Lam X} (h : ParBeta m m') :
    ∀ {Y : Type u} (f : X → Y), ParBeta (Lam.map f m) (Lam.map f m') := by
  induction h with
  | var x => intro _ f; simp only [Lam.map_var]; exact .var (f x)
  | app _ _ ih₁ ih₂ => intro _ f; simp only [Lam.map_app]; exact .app (ih₁ f) (ih₂ f)
  | abs _ ih => intro _ f; simp only [Lam.map_abs]; exact .abs (ih (Option.map f))
  | beta _ _ ihm ihn =>
    intro _ f; simp only [Lam.map_app, Lam.map_abs]; rw [subst0_map]
    exact .beta (ihm (Option.map f)) (ihn f)

@[constructive_zf] private lemma parBeta_liftSubst {X Y : Type u} {σ τ : X → Lam Y}
    (hστ : ∀ x, ParBeta (σ x) (τ x)) :
    ∀ o : Option X, ParBeta (Lam.liftSubst σ o) (Lam.liftSubst τ o)
  | none => by simp only [Lam.liftSubst_none]; exact .var none
  | some x => by simp only [Lam.liftSubst_some]; exact (hστ x).map some

/-- Parallel substitution preserves parallel β-reduction. -/
@[constructive_zf] theorem ParBeta.subst {X : Type u} {m m' : Lam X} (h : ParBeta m m') :
    ∀ {Y : Type u} {σ τ : X → Lam Y}, (∀ x, ParBeta (σ x) (τ x)) →
      ParBeta (Lam.subst σ m) (Lam.subst τ m') := by
  induction h with
  | var x => intro _ _ _ hστ; simp only [Lam.subst_var]; exact hστ x
  | app _ _ ih₁ ih₂ =>
    intro _ _ _ hστ; simp only [Lam.subst_app]; exact .app (ih₁ hστ) (ih₂ hστ)
  | abs _ ih =>
    intro _ _ _ hστ; simp only [Lam.subst_abs]; exact .abs (ih (parBeta_liftSubst hστ))
  | beta _ _ ihm ihn =>
    intro _ _ _ hστ; simp only [Lam.subst_app, Lam.subst_abs]; rw [subst_subst0]
    exact .beta (ihm (parBeta_liftSubst hστ)) (ihn hστ)

/-- Single-variable substitution preserves parallel β-reduction. -/
@[constructive_zf] theorem ParBeta.subst0 {X : Type u} {m m' : Lam (Option X)} {n n' : Lam X}
    (hm : ParBeta m m') (hn : ParBeta n n') : ParBeta (subst0 n m) (subst0 n' m') := by
  rw [subst0_def, subst0_def]; exact hm.subst fun | none => hn | some x => .var x

/-- Takahashi's complete development of `t : Lam X`, contracting every β-redex in `t` at once. -/
def completeDev : ∀ {X : Type u}, Lam X → Lam X
  | _, .var x => .var x
  | _, .app (.abs m) n => subst0 (completeDev n) (completeDev m)
  | _, .app t₁ t₂ => .app (completeDev t₁) (completeDev t₂)
  | _, .abs m => .abs (completeDev m)

/-- Computation equation for `completeDev` on variables. -/
@[simp, constructive_zf] theorem completeDev_var {X : Type u} (x : X) :
    completeDev (.var x) = .var x := by rfl

/-- Computation equation for `completeDev` on abstractions. -/
@[simp, constructive_zf] theorem completeDev_abs {X : Type u} (m : Lam (Option X)) :
    completeDev (.abs m) = .abs (completeDev m) := by rfl

/-- Computation equation for `completeDev` on a variable-headed application. -/
@[simp, constructive_zf] theorem completeDev_app_var {X : Type u} (x : X) (n : Lam X) :
    completeDev (.app (.var x) n) = .app (.var x) (completeDev n) := by rfl

/-- Computation equation for `completeDev` on a nested application. -/
@[simp, constructive_zf] theorem completeDev_app_app {X : Type u} (a b n : Lam X) :
    completeDev (.app (.app a b) n) = .app (completeDev (.app a b)) (completeDev n) := by rfl

/-- Computation equation for `completeDev` on a β-redex `.app (.abs m) n`. -/
@[simp, constructive_zf] theorem completeDev_app_abs {X : Type u} (m : Lam (Option X))
    (n : Lam X) : completeDev (.app (.abs m) n) = subst0 (completeDev n) (completeDev m) := by rfl

/-- Takahashi's triangle lemma: every parallel β-reduct of `m` reduces in one parallel step to
`completeDev m`. -/
@[constructive_zf] theorem parBeta_completeDev {X : Type u} {m m' : Lam X} (h : ParBeta m m') :
    ParBeta m' (completeDev m) := by
  induction h with
  | var x => simp only [completeDev_var]; exact .var x
  | abs _ ih => simp only [completeDev_abs]; exact .abs ih
  | beta _ _ ihm ihn => simp only [completeDev_app_abs]; exact ihm.subst0 ihn
  | @app _ m₁ m₁' n₁ n₁' hm hn ihm ihn =>
    cases m₁ with
    | var x => simp only [completeDev_app_var]; exact .app ihm ihn
    | app a b => simp only [completeDev_app_app]; exact .app ihm ihn
    | abs m₀ =>
      simp only [completeDev_app_abs]
      cases hm with
      | abs hm₀ =>
        simp only [completeDev_abs] at ihm
        cases ihm with
        | abs ihm₀ => exact .beta ihm₀ ihn

/-- Diamond property for parallel β-reduction via `completeDev`. -/
@[constructive_zf] theorem parBeta_diamond {X : Type u} {t u v : Lam X}
    (htu : ParBeta t u) (htv : ParBeta t v) : ∃ w, ParBeta u w ∧ ParBeta v w :=
  ⟨completeDev t, parBeta_completeDev htu, parBeta_completeDev htv⟩

/-- Parallel β-reduction is subcommutative (`IsSubcommutative`), hence confluent by
`isSubcommutative_imp_isConfluent`. -/
@[constructive_zf] theorem parBeta_isSubcommutative {X : Type u} :
    IsSubcommutative (ParBeta (X := X)) :=
  isSubcommutative_iff.mpr fun _ ↦ isSubcommutativeAt_iff.mpr fun _ _ htv htu ↦
    ⟨completeDev _, .single (parBeta_completeDev htv), .single (parBeta_completeDev htu)⟩

/-- Parallel β-reduction is globally confluent. -/
@[constructive_zf] theorem parBeta_isConfluent {X : Type u} :
    Relation.IsConfluent (ParBeta (X := X)) :=
  isSubcommutative_imp_isConfluent parBeta_isSubcommutative

@[constructive_zf] private theorem reflTransGen_parBeta_of_betaStep {X : Type u} {a b : Lam X}
    (h : Relation.ReflTransGen (BetaStep (X := X)) a b) :
    Relation.ReflTransGen (ParBeta (X := X)) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (parBeta_of_betaStep hbc)

@[constructive_zf] private theorem reflTransGen_betaStep_of_parBeta_star {X : Type u}
    {a b : Lam X} (h : Relation.ReflTransGen (ParBeta (X := X)) a b) :
    Relation.ReflTransGen (BetaStep (X := X)) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (reflTransGen_betaStep_of_parBeta hbc)

/-- Church–Rosser / confluence of single-step β-reduction (`CR`). -/
@[constructive_zf] theorem betaStep_isConfluent {X : Type u} :
    Relation.IsConfluent (BetaStep (X := X)) := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := parBeta_isConfluent a b c
    (reflTransGen_parBeta_of_betaStep hab) (reflTransGen_parBeta_of_betaStep hac)
  exact ⟨d, reflTransGen_betaStep_of_parBeta_star hbd, reflTransGen_betaStep_of_parBeta_star hcd⟩

/-- Church–Rosser property (`Relation.IsChurchRosser`) for single-step β-reduction. -/
@[constructive_zf] theorem betaStep_isChurchRosser {X : Type u} :
    Relation.IsChurchRosser (BetaStep (X := X)) := by
  intro a b h
  induction h with
  | refl x => exact ⟨x, .refl, .refl⟩
  | rel x y hxy => exact ⟨y, .single hxy, .refl⟩
  | symm _ _ _ ih =>
    obtain ⟨z, hxz, hyz⟩ := ih
    exact ⟨z, hyz, hxz⟩
  | trans _ y _ _ _ ih1 ih2 =>
    obtain ⟨u, hxu, hyu⟩ := ih1
    obtain ⟨v, hyv, hzv⟩ := ih2
    obtain ⟨w, huw, hvw⟩ := betaStep_isConfluent y u v hyu hyv
    exact ⟨w, hxu.trans huw, hzv.trans hvw⟩

/-- Conversion normal form property `NP^=` for β-reduction, deduced via `Theorems.lean`. -/
@[constructive_zf] theorem betaStep_hasConvNormalFormProp {X : Type u} :
    HasConvNormalFormProp (BetaStep (X := X)) :=
  isConfluent_imp_hasConvNormalFormProp betaStep_isConfluent

/-- Unique normal forms up to conversion (`CR → UN^=`) for single-step β-reduction. -/
@[constructive_zf] theorem betaStep_hasUniqueNormalFormConv {X : Type u} :
    HasUniqueNormalFormConv (BetaStep (X := X)) :=
  hasConvNormalFormProp_imp_hasUniqueNormalFormConv betaStep_hasConvNormalFormProp

/-- Distinct β-normal forms are not β-convertible (`CR → UN^=`). -/
@[constructive_zf] theorem betaStep_normalForm_ne_not_eqvGen {X : Type u} {m n : Lam X}
    (hm : Relation.IsNormalForm (BetaStep (X := X)) m)
    (hn : Relation.IsNormalForm (BetaStep (X := X)) n) (hne : m ≠ n) :
    ¬ Relation.EqvGen (BetaStep (X := X)) m n := fun heqv ↦
  hne (hasUniqueNormalFormConvAt_iff.mp
    (hasUniqueNormalFormConv_iff.mp betaStep_hasUniqueNormalFormConv m) hm n hn heqv)

/-- Equational consistency of the untyped λ-calculus: distinct free variables are never
β-convertible. -/
@[constructive_zf] theorem betaStep_equational_consistency {X : Type u} {x y : X} (hxy : x ≠ y) :
    ¬ Relation.EqvGen (BetaStep (X := X)) (.var x) (.var y) :=
  betaStep_normalForm_ne_not_eqvGen (var_isNormalForm x) (var_isNormalForm y)
    fun e ↦ by cases e; exact hxy rfl

end ParallelBetaAndConfluence

section WellFoundednessCollapse

/-- Converse single-step β-reduction is constructively decidable (`RDec`) when `X` has
`DecidableEq`. -/
@[constructive_zf] theorem betaStep_flip_rDec {X : Type u} (hX : DecidableEq X) :
    RDec (flip (BetaStep (X := X))) :=
  rDec_iff.mpr fun a b ↦
    match @betaStep_decidable X hX b a with | isTrue h => Or.inl h | isFalse h => Or.inr h

/-- Converse single-step β-reduction satisfies predecessor-finite branching (`FBPred`) via
`betaStep_isFinitelyBranching`. -/
@[constructive_zf] theorem betaStep_flip_fbPred {X : Type u} :
    FBPred (flip (BetaStep (X := X))) :=
  fbPred_iff.mpr betaStep_isFinitelyBranching

/-- Constructive equivalence `WFAcc ↔ WFInd` for `flip BetaStep`. -/
@[constructive_zf] theorem betaStep_wfAcc_iff_wfInd {X : Type u} :
    WFAcc (flip (BetaStep (X := X))) ↔ WFInd (flip (BetaStep (X := X))) :=
  wfAcc_iff_wfInd

/-- Constructive implication `WFAcc → WFSeq` for `flip BetaStep`, via
`wfAcc_and_rDec_imp_wfSeq`. -/
@[constructive_zf] theorem betaStep_wfAcc_imp_wfSeq {X : Type u} (hX : DecidableEq X) :
    WFAcc (flip (BetaStep (X := X))) → WFSeq (flip (BetaStep (X := X))) :=
  fun hacc ↦ wfAcc_and_rDec_imp_wfSeq hacc (betaStep_flip_rDec hX)

/-- Constructive implication `WFMinDNENeg → WFAccNeg` for `flip BetaStep`, via
`wfMinDNENeg_and_fbPred_imp_wfAccNeg`. -/
@[constructive_zf] theorem betaStep_wfMinDNENeg_imp_wfAccNeg {X : Type u} :
    WFMinDNENeg (flip (BetaStep (X := X))) → WFAccNeg (flip (BetaStep (X := X))) :=
  fun hmin ↦ wfMinDNENeg_and_fbPred_imp_wfAccNeg hmin betaStep_flip_fbPred

/-- Constructive `WFAcc → WFCorNeg` for `flip BetaStep`, via `wfAcc_imp_wfCorNeg`. -/
@[constructive_zf] theorem betaStep_wfAcc_imp_wfCorNeg {X : Type u} :
    WFAcc (flip (BetaStep (X := X))) → WFCorNeg (flip (BetaStep (X := X))) :=
  wfAcc_imp_wfCorNeg

/-- Constructive `WFAccNeg → WFSeqNeg` for `flip BetaStep`, via `wfAccNeg_imp_wfSeqNeg`. -/
@[constructive_zf] theorem betaStep_wfAccNeg_imp_wfSeqNeg {X : Type u} :
    WFAccNeg (flip (BetaStep (X := X))) → WFSeqNeg (flip (BetaStep (X := X))) :=
  wfAccNeg_imp_wfSeqNeg

/-- Full equivalence of all eleven well-foundedness properties for `flip BetaStep`, via
`wfNotions_tfae`. -/
theorem betaStep_wfNotions_tfae {X : Type u} :
    let r := flip (BetaStep (X := X))
    List.TFAE
      [WFAcc r, WFInd r, WFCor r, WFMin r, WFMinDNE r, WFSeq r,
       WFAccNeg r, WFCorNeg r, WFMinNeg r, WFMinDNENeg r, WFSeqNeg r] :=
  wfNotions_tfae (flip (BetaStep (X := X)))

/-- Equivalence `WFAcc ↔ WFSeq` for `flip BetaStep`. -/
theorem betaStep_wfAcc_iff_wfSeq {X : Type u} (hX : DecidableEq X) :
    WFAcc (flip (BetaStep (X := X))) ↔ WFSeq (flip (BetaStep (X := X))) :=
  ⟨betaStep_wfAcc_imp_wfSeq hX, (betaStep_wfNotions_tfae.out 1 6).mpr⟩

/-- Equivalence `WFAccNeg ↔ WFSeqNeg` for `flip BetaStep`. -/
theorem betaStep_wfAccNeg_iff_wfSeqNeg {X : Type u} :
    WFAccNeg (flip (BetaStep (X := X))) ↔ WFSeqNeg (flip (BetaStep (X := X))) :=
  ⟨betaStep_wfAccNeg_imp_wfSeqNeg, (betaStep_wfNotions_tfae.out 7 11).mpr⟩

/-- Constructive equivalence `WFMinNeg ↔ WFAccNeg` for `flip BetaStep`. -/
@[constructive_zf] theorem betaStep_wfMinNeg_iff_wfAccNeg {X : Type u} :
    WFMinNeg (flip (BetaStep (X := X))) ↔ WFAccNeg (flip (BetaStep (X := X))) :=
  ⟨fun h ↦ betaStep_wfMinDNENeg_imp_wfAccNeg (wfMinNeg_imp_wfMinDNENeg h), wfAccNeg_imp_wfMinNeg⟩

/-- Constructive equivalence `WFMinDNENeg ↔ WFAccNeg` for `flip BetaStep`. -/
@[constructive_zf] theorem betaStep_wfMinDNENeg_iff_wfAccNeg {X : Type u} :
    WFMinDNENeg (flip (BetaStep (X := X))) ↔ WFAccNeg (flip (BetaStep (X := X))) :=
  ⟨betaStep_wfMinDNENeg_imp_wfAccNeg, wfAccNeg_imp_wfMinDNENeg⟩

/-- Under `WeakDecAcc (flip BetaStep)` and `DecidableEq X`, accessibility is constructively
coreductive (`AccCor (flip BetaStep)`). -/
@[constructive_zf] theorem betaStep_accCor_of_weakDecAcc {X : Type u} (hX : DecidableEq X)
    (hwda : WeakDecAcc (flip (BetaStep (X := X)))) : AccCor (flip (BetaStep (X := X))) :=
  accCor_of_fbPred_of_rDec_of_weakDecAcc betaStep_flip_fbPred (betaStep_flip_rDec hX) hwda

/-- Constructive 4-way equivalence of weak well-foundedness properties for `flip BetaStep`
under `WeakDecAcc`. -/
@[constructive_zf] theorem betaStep_wfWeakNotions_tfae_of_weakDecAcc {X : Type u}
    (hX : DecidableEq X) (hwda : WeakDecAcc (flip (BetaStep (X := X)))) :
    let r := flip (BetaStep (X := X))
    List.TFAE [WFAccNeg r, WFCorNeg r, WFMinNeg r, WFMinDNENeg r] :=
  wfWeakNotions_tfae_of_accCor_constructive (betaStep_accCor_of_weakDecAcc hX hwda)

/-- Constructive 5-way collapse of `WFAcc`, `WFInd`, `WFAccNeg`, `WFMinNeg`, and `WFMinDNENeg`
for `flip BetaStep` under `AccDNE`. -/
@[constructive_zf] theorem betaStep_wfAcc_iff_wfMinDNENeg_of_accDNE {X : Type u}
    (hdne : AccDNE (flip (BetaStep (X := X)))) :
    let r := flip (BetaStep (X := X))
    List.TFAE [WFAcc r, WFInd r, WFAccNeg r, WFMinNeg r, WFMinDNENeg r] := by
  intro r
  refine List.tfae_of_forall (b := WFAcc r) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, wfAcc_iff_wfInd.symm,
    ⟨fun h ↦ wfAccNeg_and_accDNE_imp_wfAcc h hdne, wfAcc_imp_wfAccNeg⟩,
    ⟨fun h ↦ wfAccNeg_and_accDNE_imp_wfAcc (betaStep_wfMinNeg_iff_wfAccNeg.mp h) hdne,
      fun h ↦ betaStep_wfMinNeg_iff_wfAccNeg.mpr (wfAcc_imp_wfAccNeg h)⟩,
    ⟨fun h ↦ wfAccNeg_and_accDNE_imp_wfAcc (betaStep_wfMinDNENeg_iff_wfAccNeg.mp h) hdne,
      fun h ↦ betaStep_wfMinDNENeg_iff_wfAccNeg.mpr (wfAcc_imp_wfAccNeg h)⟩]

end WellFoundednessCollapse

section Witnesses

/-- The self-application term `ω = λ x. x x` in `Lam X`. -/
def omegaHalf {X : Type u} : Lam X := .abs (.app (.var none) (.var none))

/-- The diverging term `Ω = (λ x. x x) (λ x. x x)` in `Lam X`. -/
def omegaTerm {X : Type u} : Lam X := .app omegaHalf omegaHalf

/-- Self-reduction witness: `Ω` β-reduces to itself in one step. -/
@[constructive_zf] theorem omegaTerm_betaStep_self {X : Type u} :
    BetaStep (omegaTerm (X := X)) omegaTerm := by
  have h : subst0 (omegaHalf (X := X)) (.app (.var none) (.var none)) = omegaTerm := by
    simp only [subst0_app, subst0_var_none, omegaTerm]
  change BetaStep (.app (.abs (.app (.var none) (.var none))) omegaHalf) omegaTerm
  rw [← h]; exact .beta (.app (.var none) (.var none)) omegaHalf

/-- Non-termination witness: `Ω` is not strongly normalizing under `BetaStep`. -/
@[constructive_zf] theorem omegaTerm_not_sn {X : Type u} :
    ¬ IsStronglyNormalizingAt (BetaStep (X := X)) omegaTerm := by
  intro hsn
  have hloop : ∀ t : Lam X, Acc (flip (BetaStep (X := X))) t → t = omegaTerm → False := by
    intro t ht; induction ht with
    | intro x _ ih => rintro rfl; exact ih omegaTerm omegaTerm_betaStep_self rfl
  exact hloop omegaTerm (isStronglyNormalizingAt_iff.mp hsn) rfl

/-- Closed non-termination witness on `Lam PEmpty`: `Ω →_β Ω`. -/
@[constructive_zf] theorem omegaPEmpty_betaStep_self :
    BetaStep (omegaTerm (X := PEmpty)) omegaTerm := omegaTerm_betaStep_self

/-- Closed non-termination witness on `Lam PEmpty`: `Ω` is not strongly normalizing. -/
@[constructive_zf] theorem omegaPEmpty_not_sn :
    ¬ IsStronglyNormalizingAt (BetaStep (X := PEmpty)) omegaTerm := omegaTerm_not_sn

/-- Non-vacuity normalization witness: `(λ x. x) y →_β y`. -/
@[constructive_zf] theorem betaStep_id_app_var {X : Type u} (y : X) :
    BetaStep (.app (.abs (.var none)) (.var y)) (.var y) := by
  simpa only [subst0_var_none] using BetaStep.beta (.var none) (.var y)

/-- Non-vacuity strong-normalization witness: `(λ x. x) y` is strongly normalizing. -/
@[constructive_zf] theorem isStronglyNormalizingAt_id_app_var {X : Type u} (y : X) :
    IsStronglyNormalizingAt (BetaStep (X := X)) (.app (.abs (.var none)) (.var y)) := by
  refine isStronglyNormalizingAt_iff_forall.mpr fun u hu ↦ ?_
  cases hu with
  | beta =>
    rw [subst0_var_none]
    exact isStronglyNormalizingAt_of_isNormalForm (var_isNormalForm y)
  | appLeft h₁ => cases h₁ with | abs h₀ => cases h₀
  | appRight h₂ => cases h₂

/-- Non-vacuity weak-normalization witness: `(λ x. x) y` is weakly normalizing. -/
@[constructive_zf] theorem isWeaklyNormalizingAt_id_app_var {X : Type u} (hX : DecidableEq X)
    (y : X) : IsWeaklyNormalizingAt (BetaStep (X := X)) (.app (.abs (.var none)) (.var y)) :=
  betaStep_wn_of_sn hX (isStronglyNormalizingAt_id_app_var y)

/-- Equational-consistency witness on `Lam Bool`: `.var false` and `.var true` are not
β-convertible. -/
@[constructive_zf] theorem betaStep_bool_var_not_eqvGen :
    ¬ Relation.EqvGen (BetaStep (X := Bool)) (.var false) (.var true) :=
  betaStep_equational_consistency Bool.false_ne_true

end Witnesses

end Papers.arxiv_2603_10936
