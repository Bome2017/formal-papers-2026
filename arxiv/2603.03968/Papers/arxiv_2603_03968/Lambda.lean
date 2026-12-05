module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murdoch J. Gabbay, Orestis Melkonian,
   "Nominal techniques as an Agda library", arXiv:2603.03968, https://arxiv.org/abs/2603.03968.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Cslib.Foundations.Syntax.HasSubstitution
public import Papers.arxiv_2603_03968.Nominal
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image

/-!
# Untyped λ-Calculus Case Study (`arXiv:2603.03968`)

This module formalizes the untyped λ-calculus case study from Section "Case study"
(`main.tex`, lines 1392–1753) of Murdoch J. Gabbay and
Orestis Melkonian, *Nominal techniques as an Agda library* (`arXiv:2603.03968`):

- Nominal λ-terms `Term Atom` using `Abs Atom (Term Atom)` for abstraction (`main.tex`,
  lines 1412–1496), with computable decidable equality and a structural induction principle.
- Structurally recursive swapping `swapTerm` (`↔Term`, lines 1448–1470) together with unconditional
  proofs of `SwapLaws Atom (Term Atom)` and `FinitelySupported Atom (Term Atom)` (discharging the
  postulates of lines 1622–1631).
- Freshness-quantified α-equivalence `AlphaEquiv` (`_≈_`, lines 1542–1600), wired into
  `Cslib.HasAlphaEquiv` and `Setoid (Term Atom)` (discharging `ISetoid Term` and `SetoidLaws Term`,
  lines 1610–1619), plus equivariance, free-variable preservation, semantic finite support, the
  Gabbay–Pitts characterization of abstraction equivalence, and a concrete witness showing total
  concretion does not preserve `AlphaEquiv` at non-fresh atoms (lines 1333–1335).
- Terminating nominal capture-avoiding substitution `subst` (`_[_≔_]`, lines 1662–1742), wired into
  `Cslib.HasSubstitution`, together with equivariance modulo `AlphaEquiv`, α-congruence,
  fresh-binder unfolding, free-variable calculation, renaming, and the Barendregt substitution
  lemma (`subst_comm`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_03968

universe u

/-! ## Syntax, Structural Induction, Decidable Equality, and Size -/

/-- Untyped λ-calculus terms parameterized by an abstract atom type `Atom`
(`Term` in `main.tex`, lines 1412–1440). -/
inductive Term (Atom : Type u) : Type u where
  /-- Variable (`\`_`). -/
  | var (x : Atom)
  /-- Application (`_·_`). -/
  | app (L M : Term Atom)
  /-- Abstraction (`ƛ_ : Abs Term → Term`). -/
  | lam (f : Abs Atom (Term Atom))

/-- Smart constructor matching Agda's `pattern ƛ_⇒_ x y = ƛ abs x y`
(`main.tex`, lines 1488–1496). -/
abbrev Term.lamAbs {Atom : Type u} (x : Atom) (body : Term Atom) : Term Atom :=
  Term.lam ⟨x, body⟩

/-- Structural induction principle for the nested inductive type `Term`. -/
theorem Term.ind {Atom : Type u} {motive : Term Atom → Prop}
    (var : ∀ x, motive (.var x))
    (app : ∀ L M, motive L → motive M → motive (.app L M))
    (lam : ∀ (c : Atom) (body : Term Atom), motive body → motive (.lam ⟨c, body⟩)) :
    ∀ t, motive t
  | .var x => var x
  | .app L M => app L M (Term.ind var app lam L) (Term.ind var app lam M)
  | .lam ⟨c, body⟩ => lam c body (Term.ind var app lam body)

/-- Computable decidable equality on `Term Atom`. -/
@[expose]
def Term.decEq {Atom : Type u} [DecidableEq Atom] : (t₁ t₂ : Term Atom) → Decidable (t₁ = t₂)
  | .var x, .var y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' ↦ h (Term.var.inj h'))
  | .app L₁ M₁, .app L₂ M₂ =>
    match Term.decEq L₁ L₂, Term.decEq M₁ M₂ with
    | isTrue hL, isTrue hM => isTrue (hL ▸ hM ▸ rfl)
    | isFalse hL, _ => isFalse (fun h ↦ hL (Term.app.inj h).1)
    | _, isFalse hM => isFalse (fun h ↦ hM (Term.app.inj h).2)
  | .lam ⟨c₁, b₁⟩, .lam ⟨c₂, b₂⟩ =>
    if hc : c₁ = c₂ then
      match Term.decEq b₁ b₂ with
      | isTrue hb => isTrue (hc ▸ hb ▸ rfl)
      | isFalse hb => isFalse (fun h ↦ hb (congrArg Abs.body (Term.lam.inj h)))
    else isFalse (fun h ↦ hc (congrArg Abs.atom (Term.lam.inj h)))
  | .var _, .app _ _ | .var _, .lam _ | .app _ _, .var _ | .app _ _, .lam _
  | .lam _, .var _ | .lam _, .app _ _ => isFalse (fun h ↦ by cases h)

/-- Computable `DecidableEq` instance for `Term Atom`. -/
instance instDecidableEqTerm {Atom : Type u} [DecidableEq Atom] : DecidableEq (Term Atom) :=
  Term.decEq

/-- Structural size of a λ-term (invariant under atom swapping). -/
@[expose]
def Term.size {Atom : Type u} : Term Atom → ℕ
  | .var _ => 1
  | .app L M => 1 + L.size + M.size
  | .lam f => 1 + f.body.size

@[simp]
theorem Term.size_var {Atom : Type u} (x : Atom) : (Term.var x).size = 1 :=
  rfl

@[simp]
theorem Term.size_app {Atom : Type u} (L M : Term Atom) :
    (Term.app L M).size = 1 + L.size + M.size :=
  rfl

@[simp]
theorem Term.size_lam {Atom : Type u} (f : Abs Atom (Term Atom)) :
    (Term.lam f).size = 1 + f.body.size :=
  rfl

/-! ## Swapping (`↔Term`) and Finite Support -/

/-- Atom swapping on `Term` (`↔Term` in `main.tex`,
lines 1448–1470), defined by direct structural recursion without any termination pragma. -/
@[expose]
def swapTerm {Atom : Type u} [DecidableEq Atom] (a b : Atom) : Term Atom → Term Atom
  | .var x => .var (Swap.swap a b x)
  | .app L M => .app (swapTerm a b L) (swapTerm a b M)
  | .lam ⟨c, body⟩ => .lam ⟨Swap.swap a b c, swapTerm a b body⟩

/-- `Swap` instance on `Term Atom`. -/
instance instSwapTerm {Atom : Type u} [DecidableEq Atom] : Swap Atom (Term Atom) where
  swap := swapTerm

@[simp]
theorem swap_term_var {Atom : Type u} [DecidableEq Atom] (a b x : Atom) :
    Swap.swap a b (Term.var x) = Term.var (Swap.swap a b x) :=
  rfl

@[simp]
theorem swap_term_app {Atom : Type u} [DecidableEq Atom] (a b : Atom) (L M : Term Atom) :
    Swap.swap a b (Term.app L M) = Term.app (Swap.swap a b L) (Swap.swap a b M) :=
  rfl

@[simp]
theorem swap_term_lam {Atom : Type u} [DecidableEq Atom]
    (a b : Atom) (f : Abs Atom (Term Atom)) :
    Swap.swap a b (Term.lam f) = Term.lam (Swap.swap a b f) := by
  rcases f with ⟨c, body⟩
  rfl

/-- Atom swapping preserves structural term size. -/
@[simp]
theorem size_swapTerm {Atom : Type u} [DecidableEq Atom] (a b : Atom) (t : Term Atom) :
    (Swap.swap a b t).size = t.size := by
  induction t using Term.ind with
  | var _ => rfl
  | app _ _ ihL ihM => simp [ihL, ihM]
  | lam c body ih => simpa [Term.size] using ih

/-- Concreting an abstraction preserves the size of its body. -/
@[simp]
theorem size_conc {Atom : Type u} [DecidableEq Atom]
    (f : Abs Atom (Term Atom)) (z : Atom) :
    (conc f z).size = f.body.size :=
  size_swapTerm z f.atom f.body

/-- Unconditional proof of `SwapLaws Atom (Term Atom)`, discharging the postulate of
`main.tex` (lines 1622–1625). -/
instance instSwapLawsTerm {Atom : Type u} [DecidableEq Atom] : SwapLaws Atom (Term Atom) where
  swap_id a t := by
    induction t using Term.ind with
    | var x => simp
    | app L M ihL ihM => simp [ihL, ihM]
    | lam c body ih => simp [ih]
  swap_rev a b t := by
    induction t using Term.ind with
    | var x => simp [Equiv.swap_comm]
    | app L M ihL ihM => simp [ihL, ihM]
    | lam c body ih => simp [Equiv.swap_comm, ih]
  swap_sym a b t := by
    induction t using Term.ind with
    | var x => simp [Equiv.swap_comm]
    | app L M ihL ihM => simp [ihL, ihM]
    | lam c body ih => simp [Equiv.swap_comm, ih]
  swap_swap a b c d t := by
    induction t using Term.ind with
    | var x => exact congrArg Term.var (SwapLaws.swap_swap a b c d x)
    | app L M ihL ihM =>
      rw [swap_term_app, swap_term_app, swap_term_app, swap_term_app, ihL, ihM]
    | lam e body ih =>
      rw [swap_term_lam, swap_term_lam, swap_term_lam, swap_term_lam, swap_abs_mk, swap_abs_mk,
        swap_abs_mk, swap_abs_mk]
      exact congrArg Term.lam (Abs.ext (SwapLaws.swap_swap a b c d e) ih)

/-- All atoms (both free and bound) occurring syntactically in a λ-term. -/
@[expose]
def Term.atoms {Atom : Type u} [DecidableEq Atom] : Term Atom → Finset Atom
  | .var x => {x}
  | .app L M => L.atoms ∪ M.atoms
  | .lam ⟨c, body⟩ => insert c body.atoms

/-- Free atoms occurring in a λ-term. -/
@[expose]
def Term.fv {Atom : Type u} [DecidableEq Atom] : Term Atom → Finset Atom
  | .var x => {x}
  | .app L M => L.fv ∪ M.fv
  | .lam ⟨c, body⟩ => body.fv.erase c

@[simp]
theorem Term.atoms_var {Atom : Type u} [DecidableEq Atom] (x : Atom) :
    (Term.var x).atoms = {x} :=
  rfl

@[simp]
theorem Term.atoms_app {Atom : Type u} [DecidableEq Atom] (L M : Term Atom) :
    (Term.app L M).atoms = L.atoms ∪ M.atoms :=
  rfl

@[simp]
theorem Term.atoms_lam {Atom : Type u} [DecidableEq Atom] (f : Abs Atom (Term Atom)) :
    (Term.lam f).atoms = insert f.atom f.body.atoms := by
  rcases f with ⟨c, body⟩
  rfl

@[simp]
theorem Term.fv_var {Atom : Type u} [DecidableEq Atom] (x : Atom) :
    (Term.var x).fv = {x} :=
  rfl

@[simp]
theorem Term.fv_app {Atom : Type u} [DecidableEq Atom] (L M : Term Atom) :
    (Term.app L M).fv = L.fv ∪ M.fv :=
  rfl

@[simp]
theorem Term.fv_lam {Atom : Type u} [DecidableEq Atom] (f : Abs Atom (Term Atom)) :
    (Term.lam f).fv = f.body.fv.erase f.atom := by
  rcases f with ⟨c, body⟩
  rfl

/-- Unconditional proof of `FinitelySupported Atom (Term Atom)`, discharging the postulate of
`main.tex` (lines 1628–1631). -/
instance instFinitelySupportedTerm {Atom : Type u} [DecidableEq Atom] :
    FinitelySupported Atom (Term Atom) where
  supp := Term.atoms
  supports_supp t := Supports.intro fun a b ha hb ↦ by
    induction t using Term.ind with
    | var x =>
      simp only [Term.atoms_var, Finset.mem_singleton] at ha hb
      rw [swap_term_var, swap_atom_eq, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm ha)]
    | app L M ihL ihM =>
      simp only [Term.atoms_app, Finset.mem_union, not_or] at ha hb
      rw [swap_term_app, ihL ha.1 hb.1, ihM ha.2 hb.2]
    | lam c body ih =>
      simp only [Term.atoms_lam, Finset.mem_insert, not_or] at ha hb
      rw [swap_term_lam, swap_abs_mk, swap_atom_eq,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hb.1) (Ne.symm ha.1), ih ha.2 hb.2]

@[simp]
theorem supp_term_eq_atoms {Atom : Type u} [DecidableEq Atom] (t : Term Atom) :
    FinitelySupported.supp (Atom := Atom) t = t.atoms :=
  rfl

/-- Every free atom of a term belongs to its syntactic support. -/
theorem fv_subset_supp {Atom : Type u} [DecidableEq Atom] (t : Term Atom) :
    t.fv ⊆ FinitelySupported.supp (Atom := Atom) t := by
  induction t using Term.ind with
  | var x => exact Finset.Subset.refl _
  | app L M ihL ihM => exact Finset.union_subset_union ihL ihM
  | lam c body ih =>
    intro x hx
    simp only [Term.fv_lam, Finset.mem_erase] at hx
    exact Finset.mem_insert_of_mem (ih hx.2)

/-- Syntactic support is equivariant under swapping. -/
theorem supp_swapTerm {Atom : Type u} [DecidableEq Atom] (a b : Atom) (t : Term Atom) :
    FinitelySupported.supp (Atom := Atom) (Swap.swap a b t) =
      (FinitelySupported.supp (Atom := Atom) t).image (Equiv.swap a b) := by
  induction t using Term.ind with
  | var x => simp
  | app L M ihL ihM =>
    simp only [supp_term_eq_atoms] at ihL ihM ⊢
    simp [Finset.image_union, ihL, ihM]
  | lam c body ih =>
    simp only [supp_term_eq_atoms] at ih ⊢
    simp [Finset.image_insert, ih]

/-- Free variables are equivariant under swapping. -/
theorem fv_swapTerm {Atom : Type u} [DecidableEq Atom] (a b : Atom) (t : Term Atom) :
    (Swap.swap a b t).fv = t.fv.image (Equiv.swap a b) := by
  induction t using Term.ind with
  | var x => simp
  | app L M ihL ihM => simp [Finset.image_union, ihL, ihM]
  | lam c body ih =>
    simp only [swap_term_lam, swap_abs_mk, swap_atom_eq, Term.fv_lam, ih]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      refine ⟨y, ⟨?_, hy⟩, rfl⟩
      intro hyeq
      exact hx (congrArg (Equiv.swap a b) hyeq)
    · rintro ⟨y, ⟨hyc, hy⟩, rfl⟩
      refine ⟨?_, y, hy, rfl⟩
      intro heq
      exact hyc ((Equiv.swap a b).injective heq)

/-- Free variables of concreting an abstraction `f` at `z`. -/
theorem fv_conc {Atom : Type u} [DecidableEq Atom]
    (f : Abs Atom (Term Atom)) (z : Atom) :
    (conc f z).fv = f.body.fv.image (Equiv.swap z f.atom) :=
  fv_swapTerm z f.atom f.body

/-- Swapping `b` and `a` on `conc f a` for fresh `a ∉ supp f` recovers `conc f b`. -/
theorem swap_conc_of_notMem_supp {Atom : Type u} [DecidableEq Atom]
    {f : Abs Atom (Term Atom)} {a b : Atom}
    (ha : a ∉ FinitelySupported.supp (Atom := Atom) f)
    (hb : b ∉ FinitelySupported.supp (Atom := Atom) f) :
    Swap.swap b a (conc f a) = conc f b := by
  rcases f with ⟨c, body⟩
  simp only [supp_abs_mk, Finset.mem_insert, not_or] at ha hb
  rw [conc_equivariant, swap_atom_eq, Equiv.swap_apply_right, swap_abs_mk, swap_atom_eq,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hb.1) (Ne.symm ha.1),
    (FinitelySupported.supports_supp (Atom := Atom) body).elim ha.2 hb.2]

/-! ## Freshness-Quantified α-Equivalence (`_≈_`) -/

/-- α-equivalence on nominal λ-terms (`_≈_` in `main.tex`,
lines 1542–1600), with abstraction rule `zeta` quantified over all atoms outside a finite set
(equivalent to `И (fun x ↦ AlphaEquiv (conc f x) (conc g x))`). -/
inductive AlphaEquiv {Atom : Type u} [DecidableEq Atom] :
    Term Atom → Term Atom → Prop where
  /-- Variables are α-equivalent iff identical (`ν≈`). -/
  | nu {x : Atom} : AlphaEquiv (.var x) (.var x)
  /-- Congruence for application (`ξ≈`). -/
  | xi {L L' M M' : Term Atom} :
      AlphaEquiv L L' → AlphaEquiv M M' → AlphaEquiv (.app L M) (.app L' M')
  /-- Freshness-quantified abstraction equivalence (`ζ≈`). -/
  | zeta {f g : Abs Atom (Term Atom)} (s : Finset Atom) :
      (∀ x, x ∉ s → AlphaEquiv (conc f x) (conc g x)) →
      AlphaEquiv (.lam f) (.lam g)

/-- Canonical `Cslib.HasAlphaEquiv` instance for nominal λ-terms. -/
instance instHasAlphaEquivTerm {Atom : Type u} [DecidableEq Atom] :
    Cslib.HasAlphaEquiv (Term Atom) where
  AlphaEquiv := AlphaEquiv

/-- Exact constructor matching `ζ≈ : И (λ x → conc f x ≈ conc g x) → ƛ f ≈ ƛ g`
(`main.tex`, lines 1581–1599). -/
theorem AlphaEquiv.zeta_of_new {Atom : Type u} [DecidableEq Atom]
    {f g : Abs Atom (Term Atom)} (h : New (fun x ↦ AlphaEquiv (conc f x) (conc g x))) :
    AlphaEquiv (.lam f) (.lam g) := by
  rcases h.elim with ⟨s, hs⟩
  exact AlphaEquiv.zeta s hs

/-- Inversion characterization for abstraction α-equivalence via `New` (`И`). -/
theorem AlphaEquiv.lam_iff {Atom : Type u} [DecidableEq Atom]
    (f g : Abs Atom (Term Atom)) :
    AlphaEquiv (.lam f) (.lam g) ↔ New (fun x ↦ AlphaEquiv (conc f x) (conc g x)) := by
  constructor
  · intro h
    cases h with
    | zeta s hs => exact New.intro s hs
  · exact AlphaEquiv.zeta_of_new

/-- Inversion characterization for variable α-equivalence. -/
theorem AlphaEquiv.var_iff {Atom : Type u} [DecidableEq Atom] (x y : Atom) :
    AlphaEquiv (.var x) (.var y) ↔ x = y := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact AlphaEquiv.nu

/-- Inversion characterization for application α-equivalence. -/
theorem AlphaEquiv.app_iff {Atom : Type u} [DecidableEq Atom] (L L' M M' : Term Atom) :
    AlphaEquiv (.app L M) (.app L' M') ↔ AlphaEquiv L L' ∧ AlphaEquiv M M' := by
  constructor
  · intro h
    cases h with
    | xi hL hM => exact ⟨hL, hM⟩
  · rintro ⟨hL, hM⟩
    exact AlphaEquiv.xi hL hM

/-- Reflexivity of `AlphaEquiv`. -/
theorem AlphaEquiv.refl {Atom : Type u} [DecidableEq Atom] (t : Term Atom) :
    AlphaEquiv t t := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n → AlphaEquiv u u from
    h t.size t (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x => exact AlphaEquiv.nu
    | app L M =>
      simp only [Term.size_app] at hu
      exact AlphaEquiv.xi (ih L (by omega)) (ih M (by omega))
    | lam f =>
      simp only [Term.size_lam] at hu
      refine AlphaEquiv.zeta ∅ fun z _ ↦ ih (conc f z) ?_
      rw [size_conc]
      omega

/-- Symmetry of `AlphaEquiv`. -/
theorem AlphaEquiv.symm {Atom : Type u} [DecidableEq Atom] {t₁ t₂ : Term Atom}
    (h : AlphaEquiv t₁ t₂) : AlphaEquiv t₂ t₁ := by
  induction h with
  | nu => exact AlphaEquiv.nu
  | xi _ _ ihL ihM => exact AlphaEquiv.xi ihL ihM
  | zeta s _ ih => exact AlphaEquiv.zeta s fun x hx ↦ ih x hx

/-- Transitivity of `AlphaEquiv`. -/
theorem AlphaEquiv.trans {Atom : Type u} [DecidableEq Atom] {t₁ t₂ t₃ : Term Atom}
    (h₁ : AlphaEquiv t₁ t₂) (h₂ : AlphaEquiv t₂ t₃) : AlphaEquiv t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | nu => exact h₂
  | xi _ _ ihL ihM =>
    cases h₂ with
    | xi hL' hM' => exact AlphaEquiv.xi (ihL hL') (ihM hM')
  | zeta s₁ _ ih =>
    cases h₂ with
    | zeta s₂ h₂' =>
      refine AlphaEquiv.zeta (s₁ ∪ s₂) fun x hx ↦ ?_
      rw [Finset.mem_union] at hx
      push Not at hx
      exact ih x hx.1 (h₂' x hx.2)

/-- `AlphaEquiv` is an equivalence relation (`SetoidLaws Term` in
`main.tex`, lines 1616–1619). -/
theorem AlphaEquiv.equivalence (Atom : Type u) [DecidableEq Atom] :
    Equivalence (AlphaEquiv (Atom := Atom)) :=
  ⟨AlphaEquiv.refl, AlphaEquiv.symm, AlphaEquiv.trans⟩

/-- Unconditional `Setoid (Term Atom)` instance discharging `ISetoid Term` and `SetoidLaws Term`
(`main.tex`, lines 1610–1619). -/
instance instSetoidTerm {Atom : Type u} [DecidableEq Atom] : Setoid (Term Atom) where
  r := AlphaEquiv
  iseqv := AlphaEquiv.equivalence Atom

/-- Equivariance of `AlphaEquiv`: swapping preserves α-equivalence. -/
theorem AlphaEquiv.swap {Atom : Type u} [DecidableEq Atom] {t₁ t₂ : Term Atom}
    (a b : Atom) (h : AlphaEquiv t₁ t₂) :
    AlphaEquiv (Swap.swap a b t₁) (Swap.swap a b t₂) := by
  induction h with
  | nu => exact AlphaEquiv.nu
  | xi _ _ ihL ihM => exact AlphaEquiv.xi ihL ihM
  | zeta s _ ih =>
    refine AlphaEquiv.zeta (s.image (Equiv.swap a b)) fun y hy ↦ ?_
    have hy' : Equiv.swap a b y ∉ s := fun hmem ↦
      hy (Finset.mem_image.mpr ⟨Equiv.swap a b y, hmem, Equiv.swap_apply_self a b y⟩)
    have hstep := ih (Equiv.swap a b y) hy'
    rw [conc_equivariant, conc_equivariant, swap_atom_eq, Equiv.swap_apply_self] at hstep
    exact hstep

/-- Congruence for abstraction under an identical bound atom. -/
theorem AlphaEquiv.lam_congr_same {Atom : Type u} [DecidableEq Atom]
    (z : Atom) {M N : Term Atom} (h : AlphaEquiv M N) :
    AlphaEquiv (.lam ⟨z, M⟩) (.lam ⟨z, N⟩) :=
  AlphaEquiv.zeta ∅ fun w _ ↦ h.swap w z

/-- α-equivalent terms have equal structural size. -/
theorem AlphaEquiv.size_eq {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : AlphaEquiv t₁ t₂) : t₁.size = t₂.size := by
  induction h with
  | nu => rfl
  | xi _ _ ihL ihM => simp [ihL, ihM]
  | zeta s _ ih =>
    let z := Cslib.HasFresh.fresh s
    have hsz := ih z (Cslib.HasFresh.fresh_notMem s)
    simp only [size_conc] at hsz
    simp [hsz]

/-- α-equivalent terms have identical free variables. -/
theorem AlphaEquiv.fv_eq {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : AlphaEquiv t₁ t₂) : t₁.fv = t₂.fv := by
  induction h with
  | nu => rfl
  | xi _ _ ihL ihM => simp [ihL, ihM]
  | zeta s _ ih =>
    rename_i f g _
    let z := Cslib.HasFresh.fresh (insert f.atom (insert g.atom (s ∪ f.body.fv ∪ g.body.fv)))
    have hz : z ∉ insert f.atom (insert g.atom (s ∪ f.body.fv ∪ g.body.fv)) :=
      Cslib.HasFresh.fresh_notMem _
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    rcases hz with ⟨hzf, hzg, ⟨hzs, hzfbody⟩, hzgbody⟩
    have hfv : (conc f z).fv = (conc g z).fv := ih z hzs
    rw [fv_conc, fv_conc] at hfv
    ext x
    simp only [Term.fv_lam, Finset.mem_erase]
    have hmem : ∀ (u : Abs Atom (Term Atom)),
        z ≠ u.atom → z ∉ u.body.fv →
        ((x ≠ u.atom ∧ x ∈ u.body.fv) ↔
          (x ≠ z ∧ x ∈ u.body.fv.image (Equiv.swap z u.atom))) := by
      intro u hzu hzub
      constructor
      · rintro ⟨hxu, hxb⟩
        refine ⟨fun hxz ↦ hzub (hxz ▸ hxb), Finset.mem_image.mpr ⟨x, hxb, ?_⟩⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun hxz ↦ hzub (hxz ▸ hxb)) hxu
      · rintro ⟨hxz, hximg⟩
        rcases Finset.mem_image.mp hximg with ⟨y, hy, hyx⟩
        by_cases hyu : y = u.atom
        · subst hyu
          rw [Equiv.swap_apply_right] at hyx
          exact absurd hyx.symm hxz
        · have hyz : y ≠ z := fun h ↦ hzub (h ▸ hy)
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyu] at hyx
          subst hyx
          exact ⟨hyu, hy⟩
    rw [hmem f hzf hzfbody, hmem g hzg hzgbody, hfv]

/-- **Semantic finite support**: swapping two atoms outside `t.fv` preserves `t` up to
α-equivalence. -/
theorem AlphaEquiv.swap_of_notMem_fv {Atom : Type u} [DecidableEq Atom]
    {t : Term Atom} {a b : Atom} (ha : a ∉ t.fv) (hb : b ∉ t.fv) :
    AlphaEquiv (Swap.swap a b t) t := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      ∀ {c d : Atom}, c ∉ u.fv → d ∉ u.fv → AlphaEquiv (Swap.swap c d u) u from
    h t.size t (le_refl _) ha hb
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu c d hc hd
    cases u with
    | var x =>
      simp only [Term.fv_var, Finset.mem_singleton] at hc hd
      rw [swap_term_var, swap_atom_eq, Equiv.swap_apply_of_ne_of_ne (Ne.symm hc) (Ne.symm hd)]
      exact AlphaEquiv.nu
    | app L M =>
      simp only [Term.size_app] at hu
      simp only [Term.fv_app, Finset.mem_union, not_or] at hc hd
      exact AlphaEquiv.xi (ih L (by omega) hc.1 hd.1) (ih M (by omega) hc.2 hd.2)
    | lam f =>
      simp only [Term.size_lam] at hu
      simp only [Term.fv_lam, Finset.mem_erase, not_and] at hc hd
      rw [swap_term_lam]
      refine AlphaEquiv.zeta (insert c (insert d (insert f.atom f.body.fv))) fun z hz ↦ ?_
      simp only [Finset.mem_insert, not_or] at hz
      rcases hz with ⟨hzc, hzd, hzf, hzfbody⟩
      have hsw_z : Swap.swap c d z = z := by
        rw [swap_atom_eq]
        exact Equiv.swap_apply_of_ne_of_ne hzc hzd
      have hconc : conc (Swap.swap c d f) z = Swap.swap c d (conc f z) := by
        rw [conc_equivariant, hsw_z]
      rw [hconc]
      have hcz : c ∉ (conc f z).fv := by
        rw [fv_conc, Finset.mem_image]
        rintro ⟨y, hy, hyc⟩
        by_cases hyf : y = f.atom
        · subst hyf
          rw [Equiv.swap_apply_right] at hyc
          exact hzc hyc
        · have hyz : y ≠ z := fun h ↦ hzfbody (h ▸ hy)
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hyc
          subst hyc
          exact hc hyf hy
      have hdz : d ∉ (conc f z).fv := by
        rw [fv_conc, Finset.mem_image]
        rintro ⟨y, hy, hyd⟩
        by_cases hyf : y = f.atom
        · subst hyf
          rw [Equiv.swap_apply_right] at hyd
          exact hzd hyd
        · have hyz : y ≠ z := fun h ↦ hzfbody (h ▸ hy)
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hyd
          subst hyd
          exact hd hyf hy
      exact ih (conc f z) (by rw [size_conc]; omega) hcz hdz

/-- **Some/Any elimination for abstraction α-equivalence**: if `lam f ≈ lam g`, then
`conc f z ≈ conc g z` for *every* atom `z` not free in `lam f`. -/
theorem AlphaEquiv.conc_of_notMem_fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {f g : Abs Atom (Term Atom)} (h : AlphaEquiv (.lam f) (.lam g))
    {z : Atom} (hz : z ∉ (Term.lam f).fv) :
    AlphaEquiv (conc f z) (conc g z) := by
  have hzg : z ∉ (Term.lam g).fv := by rwa [← h.fv_eq]
  cases h with
  | zeta s hs =>
    let w := Cslib.HasFresh.fresh
      (insert z (insert f.atom (insert g.atom (s ∪ f.body.fv ∪ g.body.fv))))
    have hw : w ∉ insert z (insert f.atom (insert g.atom (s ∪ f.body.fv ∪ g.body.fv))) :=
      Cslib.HasFresh.fresh_notMem _
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hw
    rcases hw with ⟨_, hwf, hwg, ⟨hws, hwfbody⟩, hwgbody⟩
    have hstep : AlphaEquiv (Swap.swap z w (conc f w)) (Swap.swap z w (conc g w)) :=
      (hs w hws).swap z w
    have hside : ∀ (u : Abs Atom (Term Atom)),
        z ∉ (Term.lam u).fv → w ≠ u.atom → w ∉ u.body.fv →
        AlphaEquiv (Swap.swap z w (conc u w)) (conc u z) := by
      intro u hzu hwu hwub
      rcases u with ⟨c, body⟩
      simp only [conc_mk]
      rw [SwapLaws.swap_swap z w w c body, swap_atom_eq, swap_atom_eq, Equiv.swap_apply_right]
      by_cases hzc : z = c
      · subst hzc
        rw [Equiv.swap_apply_left, swap_involutive, SwapLaws.swap_id]
        exact AlphaEquiv.refl _
      · have hzb : z ∉ body.fv := by
          simp only [Term.fv_lam, Finset.mem_erase, not_and] at hzu
          exact hzu hzc
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hzc) (Ne.symm hwu)]
        exact (AlphaEquiv.swap_of_notMem_fv hzb hwub).swap z c
    exact (hside f hz hwf hwfbody).symm.trans (hstep.trans (hside g hzg hwg hwgbody))

/-- α-renaming of a bound variable to a fresh atom (`b ∉ M.fv`). -/
theorem AlphaEquiv.lam_swap_fresh {Atom : Type u} [DecidableEq Atom]
    {a b : Atom} {M : Term Atom} (hb : b ∉ M.fv) :
    AlphaEquiv (.lam ⟨a, M⟩) (.lam ⟨b, Swap.swap b a M⟩) := by
  by_cases hab : a = b
  · subst hab
    rw [SwapLaws.swap_id]
    exact AlphaEquiv.refl _
  · refine AlphaEquiv.zeta (insert a (insert b M.fv)) fun z hz ↦ ?_
    simp only [Finset.mem_insert, not_or] at hz
    rcases hz with ⟨hza, hzb, hzM⟩
    simp only [conc_mk]
    have h1 : Swap.swap z b (Swap.swap b a M) = Swap.swap z a (Swap.swap z b M) := by
      rw [SwapLaws.swap_swap z b b a M, swap_atom_eq, swap_atom_eq, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hza) hab]
    rw [h1]
    exact ((AlphaEquiv.swap_of_notMem_fv hzM hb).swap z a).symm

/-- Classic Gabbay–Pitts characterization of abstraction α-equivalence. -/
theorem AlphaEquiv.lam_iff_gabbay_pitts {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a b : Atom) (M N : Term Atom) :
    AlphaEquiv (.lam ⟨a, M⟩) (.lam ⟨b, N⟩) ↔
      (a = b ∧ AlphaEquiv M N) ∨ (a ∉ N.fv ∧ AlphaEquiv M (Swap.swap a b N)) := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab
      left
      refine ⟨rfl, ?_⟩
      have ha : a ∉ (Term.lam ⟨a, M⟩).fv := by simp
      simpa using h.conc_of_notMem_fv ha
    · right
      have ha_not_f : a ∉ (Term.lam ⟨a, M⟩).fv := by simp
      have ha_not_g : a ∉ (Term.lam ⟨b, N⟩).fv := by rwa [← h.fv_eq]
      simp only [Term.fv_lam, Finset.mem_erase, not_and] at ha_not_g
      refine ⟨ha_not_g hab, ?_⟩
      simpa using h.conc_of_notMem_fv ha_not_f
  · rintro (⟨rfl, hMN⟩ | ⟨haN, hMN⟩)
    · exact AlphaEquiv.zeta ∅ fun z _ ↦ hMN.swap z a
    · have h1 : AlphaEquiv (.lam ⟨a, M⟩) (.lam ⟨a, Swap.swap a b N⟩) :=
        AlphaEquiv.zeta ∅ fun z _ ↦ hMN.swap z a
      exact h1.trans (AlphaEquiv.lam_swap_fresh haN).symm

/-- **Non-preservation of `AlphaEquiv` by total concretion at non-fresh atoms**
(confirming `main.tex`, lines 1333–1335: concretion is total on raw
`Abs`, whereas on α-equivalence classes it is only well-defined for fresh atoms). -/
theorem not_conc_preserves_alphaEquiv_general :
    ∃ (f g : Abs ℕ (Term ℕ)) (z : ℕ),
      AlphaEquiv (.lam f) (.lam g) ∧ ¬ AlphaEquiv (conc f z) (conc g z) := by
  refine ⟨⟨0, .var 2⟩, ⟨1, .var 2⟩, 2, ?_, ?_⟩
  · refine AlphaEquiv.zeta {0, 1, 2} fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [conc_mk, swap_term_var, swap_atom_eq,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2.2) (by decide : (2 : ℕ) ≠ 0),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hx.2.2) (by decide : (2 : ℕ) ≠ 1)]
    exact AlphaEquiv.nu
  · intro h
    simp only [conc_mk, swap_term_var, swap_atom_eq, Equiv.swap_apply_left] at h
    cases h

/-! ## Nominal Capture-Avoiding Substitution (`_[_≔_]`) -/

/-- Capture-avoiding nominal substitution (`_[_≔_]` in
`main.tex`, lines 1662–1742), proved terminating via `Term.size`. -/
@[expose]
def subst {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t : Term Atom) (a : Atom) (N : Term Atom) : Term Atom :=
  match t with
  | .var x => if x = a then N else .var x
  | .app L M => .app (subst L a N) (subst M a N)
  | .lam f =>
      let z := freshAtom Atom
        (insert a (FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) N))
      .lam ⟨z, subst (conc f z) a N⟩
termination_by t.size
decreasing_by
  · simp [Term.size]; omega
  · simp [Term.size]
  · simp [size_conc]

/-- Canonical `Cslib.HasSubstitution` instance for nominal λ-terms. -/
instance instHasSubstitutionTerm {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Cslib.HasSubstitution (Term Atom) Atom (Term Atom) where
  subst := subst

@[simp]
theorem subst_var {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (x a : Atom) (N : Term Atom) :
    subst (.var x) a N = if x = a then N else .var x := by
  rw [subst]

@[simp]
theorem subst_app {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (L M : Term Atom) (a : Atom) (N : Term Atom) :
    subst (.app L M) a N = .app (subst L a N) (subst M a N) := by
  rw [subst]

/-- Unfolding equation for `subst` on an abstraction. -/
theorem subst_lam {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (f : Abs Atom (Term Atom)) (a : Atom) (N : Term Atom) :
    subst (.lam f) a N =
      .lam ⟨freshAtom Atom (insert a (FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) N)),
        subst (conc f
          (freshAtom Atom (insert a (FinitelySupported.supp (Atom := Atom) f ∪
            FinitelySupported.supp (Atom := Atom) N))))
          a N⟩ := by
  rw [subst]

/-- **Equivariance of nominal substitution modulo α-equivalence**:
`swap c d (t[a := N]) ≈ (swap c d t)[swap c d a := swap c d N]`. -/
theorem subst_equivariant {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (c d : Atom) (t : Term Atom) (a : Atom) (N : Term Atom) :
    AlphaEquiv (Swap.swap c d (subst t a N))
      (subst (Swap.swap c d t) (Swap.swap c d a) (Swap.swap c d N)) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      ∀ (p q a' : Atom) (N' : Term Atom),
        AlphaEquiv (Swap.swap p q (subst u a' N'))
          (subst (Swap.swap p q u) (Swap.swap p q a') (Swap.swap p q N')) from
    h t.size t (le_refl _) c d a N
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu p q a' N'
    cases u with
    | var x =>
      simp only [subst_var, swap_term_var]
      by_cases hxa : x = a'
      · subst hxa
        simp [AlphaEquiv.refl]
      · have hne : Swap.swap p q x ≠ Swap.swap p q a' := fun heq ↦
          hxa (swap_injective p q heq)
        simp only [hxa, hne, ↓reduceIte]
        exact AlphaEquiv.refl _
    | app L M =>
      simp only [Term.size_app] at hu
      simp only [subst_app, swap_term_app]
      exact AlphaEquiv.xi (ih L (by omega) p q a' N') (ih M (by omega) p q a' N')
    | lam f =>
      simp only [Term.size_lam] at hu
      rw [subst_lam, swap_term_lam, swap_term_lam, subst_lam]
      let z := freshAtom Atom
        (insert a' (FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) N'))
      let f' := Swap.swap p q f
      let a'' := Swap.swap p q a'
      let N'' := Swap.swap p q N'
      let z' := freshAtom Atom
        (insert a'' (FinitelySupported.supp (Atom := Atom) f' ∪
          FinitelySupported.supp (Atom := Atom) N''))
      have hz : z ∉ insert a' (FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) N') :=
        freshAtom_notMem_supp _
      have hz' : z' ∉ insert a'' (FinitelySupported.supp (Atom := Atom) f' ∪
          FinitelySupported.supp (Atom := Atom) N'') :=
        freshAtom_notMem_supp _
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz hz'
      have hsz_f : (conc f z).size ≤ n := by rw [size_conc]; omega
      have hsz_f' : (conc f' z').size ≤ n := by
        rw [size_conc]
        change (Swap.swap p q f.body).size ≤ n
        rw [size_swapTerm]
        omega
      have hsz_swz : (conc f' (Swap.swap p q z)).size ≤ n := by
        rw [size_conc]
        change (Swap.swap p q f.body).size ≤ n
        rw [size_swapTerm]
        omega
      have hsupp_f' : FinitelySupported.supp (Atom := Atom) f' =
          (FinitelySupported.supp (Atom := Atom) f).image (Equiv.swap p q) := by
        rcases f with ⟨e, body⟩
        simp only [f', swap_abs_mk, supp_abs_mk, swap_atom_eq, Finset.image_insert]
        rw [supp_swapTerm]
      have hswz_not_a'' : Swap.swap p q z ≠ a'' := fun heq ↦
        hz.1 (swap_injective p q heq)
      have hswz_not_f' : Swap.swap p q z ∉ FinitelySupported.supp (Atom := Atom) f' := by
        rw [hsupp_f', Finset.mem_image]
        rintro ⟨y, hy, heq⟩
        exact hz.2.1 ((Equiv.swap p q).injective heq ▸ hy)
      have hswz_not_N'' : Swap.swap p q z ∉ FinitelySupported.supp (Atom := Atom) N'' := by
        rw [supp_swapTerm, Finset.mem_image]
        rintro ⟨y, hy, heq⟩
        exact hz.2.2 ((Equiv.swap p q).injective heq ▸ hy)
      refine AlphaEquiv.zeta
        (insert a'' (FinitelySupported.supp (Atom := Atom) f' ∪
          FinitelySupported.supp (Atom := Atom) N'')) fun w hw ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hw
      have hL1 : AlphaEquiv
          (conc (Swap.swap p q ⟨z, subst (conc f z) a' N'⟩) w)
          (Swap.swap w (Swap.swap p q z) (subst (conc f' (Swap.swap p q z)) a'' N'')) := by
        simp only [swap_abs_mk, conc_mk]
        have hstep := (ih (conc f z) hsz_f p q a' N').swap w (Swap.swap p q z)
        rwa [conc_equivariant] at hstep
      have hL2 : AlphaEquiv
          (Swap.swap w (Swap.swap p q z) (subst (conc f' (Swap.swap p q z)) a'' N''))
          (subst (conc f' w) a'' N'') := by
        have hstep := ih (conc f' (Swap.swap p q z)) hsz_swz w (Swap.swap p q z) a'' N''
        have ha_fix : Swap.swap w (Swap.swap p q z) a'' = a'' := by
          rw [swap_atom_eq]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw.1) (Ne.symm hswz_not_a'')
        have hN_fix : Swap.swap w (Swap.swap p q z) N'' = N'' :=
          (FinitelySupported.supports_supp (Atom := Atom) N'').elim hswz_not_N'' hw.2.2
        have hc_fix : Swap.swap w (Swap.swap p q z) (conc f' (Swap.swap p q z)) = conc f' w :=
          swap_conc_of_notMem_supp hswz_not_f' hw.2.1
        rwa [ha_fix, hN_fix, hc_fix] at hstep
      have hR : AlphaEquiv
          (conc ⟨z', subst (conc f' z') a'' N''⟩ w)
          (subst (conc f' w) a'' N'') := by
        simp only [conc_mk]
        have hstep := ih (conc f' z') hsz_f' w z' a'' N''
        have ha_fix : Swap.swap w z' a'' = a'' := by
          rw [swap_atom_eq]
          exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw.1) (Ne.symm hz'.1)
        have hN_fix : Swap.swap w z' N'' = N'' :=
          (FinitelySupported.supports_supp (Atom := Atom) N'').elim hz'.2.2 hw.2.2
        have hc_fix : Swap.swap w z' (conc f' z') = conc f' w :=
          swap_conc_of_notMem_supp hz'.2.1 hw.2.1
        rwa [ha_fix, hN_fix, hc_fix] at hstep
      exact (hL1.trans hL2).trans hR.symm

/-- Unfolding `subst` on an abstraction at any atom `z` avoiding `a`, `supp f`, and `supp N`. -/
theorem subst_lam_fresh_supp {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (f : Abs Atom (Term Atom)) (a z : Atom) (N : Term Atom)
    (hza : z ≠ a)
    (hzf : z ∉ FinitelySupported.supp (Atom := Atom) f)
    (hzN : z ∉ FinitelySupported.supp (Atom := Atom) N) :
    AlphaEquiv (subst (.lam f) a N) (.lam ⟨z, subst (conc f z) a N⟩) := by
  rw [subst_lam]
  let z₀ := freshAtom Atom
    (insert a (FinitelySupported.supp (Atom := Atom) f ∪
      FinitelySupported.supp (Atom := Atom) N))
  have hz₀ : z₀ ∉ insert a (FinitelySupported.supp (Atom := Atom) f ∪
      FinitelySupported.supp (Atom := Atom) N) :=
    freshAtom_notMem_supp _
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz₀
  refine AlphaEquiv.zeta
    (insert a (FinitelySupported.supp (Atom := Atom) f ∪
      FinitelySupported.supp (Atom := Atom) N)) fun w hw ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hw
  have hstep : ∀ (u : Atom), u ≠ a →
      u ∉ FinitelySupported.supp (Atom := Atom) f →
      u ∉ FinitelySupported.supp (Atom := Atom) N →
      AlphaEquiv (conc ⟨u, subst (conc f u) a N⟩ w) (subst (conc f w) a N) := by
    intro u hua huf huN
    simp only [conc_mk]
    have heq := subst_equivariant w u (conc f u) a N
    have ha_fix : Swap.swap w u a = a := by
      rw [swap_atom_eq]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw.1) (Ne.symm hua)
    have hN_fix : Swap.swap w u N = N :=
      (FinitelySupported.supports_supp (Atom := Atom) N).elim huN hw.2.2
    have hc_fix : Swap.swap w u (conc f u) = conc f w := swap_conc_of_notMem_supp huf hw.2.1
    rwa [ha_fix, hN_fix, hc_fix] at heq
  exact (hstep z₀ hz₀.1 hz₀.2.1 hz₀.2.2).trans (hstep z hza hzf hzN).symm

/-- Free variables of a substituted term. -/
theorem fv_subst {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t : Term Atom) (a : Atom) (N : Term Atom) :
    (subst t a N).fv = if a ∈ t.fv then t.fv.erase a ∪ N.fv else t.fv := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      (subst u a N).fv = if a ∈ u.fv then u.fv.erase a ∪ N.fv else u.fv from
    h t.size t (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x =>
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa, Ne.symm hxa]
    | app L M =>
      simp only [Term.size_app] at hu
      rw [subst_app, Term.fv_app, ih L (by omega), ih M (by omega), Term.fv_app]
      by_cases hL : a ∈ L.fv <;> by_cases hM : a ∈ M.fv
      · simp [hL, hM, Finset.erase_union_distrib, Finset.union_assoc]
      · simp only [hL, hM, ↓reduceIte, Finset.mem_union, or_false]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro ((⟨hxa, hxL⟩ | hxN) | hxM)
          · exact Or.inl ⟨hxa, Or.inl hxL⟩
          · exact Or.inr hxN
          · exact Or.inl ⟨fun h ↦ hM (h ▸ hxM), Or.inr hxM⟩
        · rintro (⟨hxa, hxL | hxM⟩ | hxN)
          · exact Or.inl (Or.inl ⟨hxa, hxL⟩)
          · exact Or.inr hxM
          · exact Or.inl (Or.inr hxN)
      · simp only [hL, hM, ↓reduceIte, Finset.mem_union, false_or]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (hxL | ⟨hxa, hxM⟩ | hxN)
          · exact Or.inl ⟨fun h ↦ hL (h ▸ hxL), Or.inl hxL⟩
          · exact Or.inl ⟨hxa, Or.inr hxM⟩
          · exact Or.inr hxN
        · rintro (⟨hxa, hxL | hxM⟩ | hxN)
          · exact Or.inl hxL
          · exact Or.inr (Or.inl ⟨hxa, hxM⟩)
          · exact Or.inr (Or.inr hxN)
      · simp [hL, hM]
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      rw [subst_lam]
      set z := freshAtom Atom
        (insert a (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
          FinitelySupported.supp (Atom := Atom) N))
      have hz : z ∉ insert a
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N) :=
        freshAtom_notMem_supp _
      simp only [Finset.mem_insert, Finset.mem_union, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, ⟨_, hzfbody⟩, hzN⟩
      have hzfbody_fv : z ∉ body.fv := fun h ↦ hzfbody (fv_subset_supp body h)
      have hzN_fv : z ∉ N.fv := fun h ↦ hzN (fv_subset_supp N h)
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega)
      rw [Term.fv_lam, Term.fv_lam, hih, fv_conc]
      have hmem_img : ∀ x : Atom,
          x ∈ (body.fv.image (Equiv.swap z c)).erase z ↔ x ∈ body.fv.erase c := by
        intro x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hxz, y, hy, rfl⟩
          have hyz : y ≠ z := fun h ↦ hzfbody_fv (h ▸ hy)
          have hyf : y ≠ c := by
            intro h
            subst h
            rw [Equiv.swap_apply_right] at hxz
            exact hxz rfl
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf]
          exact ⟨hyf, hy⟩
        · rintro ⟨hxf, hxb⟩
          have hxz : x ≠ z := fun h ↦ hzfbody_fv (h ▸ hxb)
          exact ⟨hxz, x, hxb, Equiv.swap_apply_of_ne_of_ne hxz hxf⟩
      have ha_iff : a ∈ body.fv.image (Equiv.swap z c) ↔ a ∈ body.fv.erase c := by
        have h1 := hmem_img a
        simpa [Finset.mem_erase, Ne.symm hza] using h1
      by_cases ha : a ∈ body.fv.erase c
      · have ha' : a ∈ body.fv.image (Equiv.swap z c) := ha_iff.mpr ha
        simp only [ha, ha', ↓reduceIte]
        ext x
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hxz, ⟨hxa, hximg⟩ | hxN⟩
          · exact Or.inl ⟨hxa, (Finset.mem_erase.mp ((hmem_img x).mp
              (Finset.mem_erase.mpr ⟨hxz, hximg⟩)))⟩
          · exact Or.inr hxN
        · rintro (⟨hxa, hxc, hxb⟩ | hxN)
          · have h1 := Finset.mem_erase.mp ((hmem_img x).mpr (Finset.mem_erase.mpr ⟨hxc, hxb⟩))
            exact ⟨h1.1, Or.inl ⟨hxa, h1.2⟩⟩
          · exact ⟨fun h ↦ hzN_fv (h ▸ hxN), Or.inr hxN⟩
      · have ha' : a ∉ body.fv.image (Equiv.swap z c) := fun h ↦ ha (ha_iff.mp h)
        simp only [ha, ha', ↓reduceIte]
        ext x
        exact hmem_img x

/-- **α-congruence of nominal substitution**: substituting α-equivalent terms into α-equivalent
terms produces α-equivalent results. -/
theorem subst_congr {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ N₁ N₂ : Term Atom} {a : Atom}
    (ht : AlphaEquiv t₁ t₂) (hN : AlphaEquiv N₁ N₂) :
    AlphaEquiv (subst t₁ a N₁) (subst t₂ a N₂) := by
  suffices h : ∀ (n : ℕ) (u₁ u₂ : Term Atom), u₁.size ≤ n →
      AlphaEquiv u₁ u₂ → AlphaEquiv (subst u₁ a N₁) (subst u₂ a N₂) from
    h t₁.size t₁ t₂ (le_refl _) ht
  intro n
  induction n with
  | zero =>
    intro u₁ _ hu₁ _
    cases u₁ <;> simp [Term.size] at hu₁
  | succ n ih =>
    intro u₁ u₂ hu₁ h12
    cases h12 with
    | nu =>
      rename_i x
      simp only [subst_var]
      split_ifs
      · exact hN
      · exact AlphaEquiv.nu
    | xi hL hM =>
      simp only [Term.size_app] at hu₁
      simp only [subst_app]
      exact AlphaEquiv.xi (ih _ _ (by omega) hL) (ih _ _ (by omega) hM)
    | zeta s hs =>
      rename_i f g
      simp only [Term.size_lam] at hu₁
      let z := Cslib.HasFresh.fresh
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N₁ ∪
          FinitelySupported.supp (Atom := Atom) N₂))
      have hz := Cslib.HasFresh.fresh_notMem
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N₁ ∪
          FinitelySupported.supp (Atom := Atom) N₂))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨hza, ⟨⟨⟨hzs, hzf⟩, hzg⟩, hzN₁⟩, hzN₂⟩
      have h1 := subst_lam_fresh_supp f a z N₁ hza hzf hzN₁
      have h2 := subst_lam_fresh_supp g a z N₂ hza hzg hzN₂
      have hbody : AlphaEquiv (subst (conc f z) a N₁) (subst (conc g z) a N₂) :=
        ih (conc f z) (conc g z) (by rw [size_conc]; omega) (hs z hzs)
      have hmid : AlphaEquiv (.lam ⟨z, subst (conc f z) a N₁⟩)
          (.lam ⟨z, subst (conc g z) a N₂⟩) :=
        AlphaEquiv.zeta ∅ fun w _ ↦ hbody.swap w z
      exact h1.trans (hmid.trans h2.symm)

/-- Unfolding `subst` on an abstraction at any atom `z` fresh for `a`, `lam f`, and `N` (using
free variables rather than syntactic support). -/
theorem subst_lam_fresh {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (f : Abs Atom (Term Atom)) (a z : Atom) (N : Term Atom)
    (hza : z ≠ a) (hzf : z ∉ (Term.lam f).fv) (hzN : z ∉ N.fv) :
    AlphaEquiv (subst (.lam f) a N) (.lam ⟨z, subst (conc f z) a N⟩) := by
  let w := Cslib.HasFresh.fresh
    (insert a (insert z (FinitelySupported.supp (Atom := Atom) f ∪
      FinitelySupported.supp (Atom := Atom) N)))
  have hw := Cslib.HasFresh.fresh_notMem
    (insert a (insert z (FinitelySupported.supp (Atom := Atom) f ∪
      FinitelySupported.supp (Atom := Atom) N)))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hw
  rcases hw with ⟨hwa, hwz, hwf, hwN⟩
  have h1 := subst_lam_fresh_supp f a w N hwa hwf hwN
  refine h1.trans ?_
  have hw_not_fv_body : w ∉ (subst (conc f z) a N).fv := by
    rw [fv_subst]
    have hwN' : w ∉ N.fv := fun h ↦ hwN (fv_subset_supp N h)
    have hwf' : w ∉ (conc f z).fv := by
      rcases f with ⟨c, body⟩
      simp only [supp_abs_mk, Finset.mem_insert, not_or] at hwf
      have hwfbody' : w ∉ body.fv := fun h ↦ hwf.2 (fv_subset_supp body h)
      rw [fv_conc, Finset.mem_image]
      rintro ⟨y, hy, hyw⟩
      by_cases hyf : y = c
      · subst hyf
        rw [Equiv.swap_apply_right] at hyw
        exact hwz hyw.symm
      · by_cases hyz : y = z
        · subst hyz
          rw [Equiv.swap_apply_left] at hyw
          exact hwf.1 hyw.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hyw
          exact hwfbody' (hyw ▸ hy)
    split_ifs
    · simp [hwN', hwf']
    · exact hwf'
  have hren := (AlphaEquiv.lam_swap_fresh (a := z) (b := w) hw_not_fv_body).symm
  refine (AlphaEquiv.zeta ∅ fun u _ ↦ ?_).trans hren
  simp only [conc_mk]
  have hconc_eq : AlphaEquiv (conc f w) (Swap.swap w z (conc f z)) := by
    have hren_f : AlphaEquiv (.lam f) (.lam ⟨z, conc f z⟩) := by
      rcases f with ⟨c, body⟩
      by_cases hzc : z = c
      · subst hzc
        simp [AlphaEquiv.refl]
      · simp only [Term.fv_lam, Finset.mem_erase, not_and] at hzf
        exact AlphaEquiv.lam_swap_fresh (hzf hzc)
    have hwf_fv : w ∉ (Term.lam f).fv := by
      rcases f with ⟨c, body⟩
      simp only [supp_abs_mk, Finset.mem_insert, not_or] at hwf
      simp only [Term.fv_lam, Finset.mem_erase, not_and]
      intro _ h
      exact hwf.2 (fv_subset_supp body h)
    simpa [conc_mk] using hren_f.conc_of_notMem_fv hwf_fv
  have hsub1 : AlphaEquiv (subst (conc f w) a N) (subst (Swap.swap w z (conc f z)) a N) :=
    subst_congr hconc_eq (AlphaEquiv.refl N)
  have hsub2 : AlphaEquiv (Swap.swap w z (subst (conc f z) a N))
      (subst (Swap.swap w z (conc f z)) a N) := by
    have heq := subst_equivariant w z (conc f z) a N
    have ha_fix : Swap.swap w z a = a := by
      rw [swap_atom_eq]
      exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hwa) (Ne.symm hza)
    have hN_fix : AlphaEquiv (Swap.swap w z N) N :=
      AlphaEquiv.swap_of_notMem_fv (fun h ↦ hwN (fv_subset_supp N h)) hzN
    rw [ha_fix] at heq
    exact heq.trans (subst_congr (AlphaEquiv.refl _) hN_fix)
  exact (hsub1.trans hsub2.symm).swap u w

/-- Direct substitution under a binder `c` distinct from `a` and not free in `N`. -/
theorem subst_lam_of_notMem {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {c a : Atom} {M N : Term Atom} (hca : c ≠ a) (hcN : c ∉ N.fv) :
    AlphaEquiv (subst (.lam ⟨c, M⟩) a N) (.lam ⟨c, subst M a N⟩) := by
  have hc_fv : c ∉ (Term.lam ⟨c, M⟩).fv := by simp
  simpa using subst_lam_fresh ⟨c, M⟩ a c N hca hc_fv hcN

/-- Substituting for a variable not occurring free leaves the term α-equivalent to itself. -/
theorem subst_of_notMem_fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t N : Term Atom} {a : Atom} (ha : a ∉ t.fv) :
    AlphaEquiv (subst t a N) t := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      a ∉ u.fv → AlphaEquiv (subst u a N) u from
    h t.size t (le_refl _) ha
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu hau
    cases u with
    | var x =>
      simp only [Term.fv_var, Finset.mem_singleton] at hau
      simp [Ne.symm hau, AlphaEquiv.refl]
    | app L M =>
      simp only [Term.size_app] at hu
      simp only [Term.fv_app, Finset.mem_union, not_or] at hau
      rw [subst_app]
      exact AlphaEquiv.xi (ih L (by omega) hau.1) (ih M (by omega) hau.2)
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh
        (insert a (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
          FinitelySupported.supp (Atom := Atom) N))
      have hz : z ∉ insert a
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N) :=
        Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, Finset.mem_union, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, ⟨hzf, hzfbody⟩, hzN⟩
      have h1 := subst_lam_fresh_supp ⟨c, body⟩ a z N hza
        (by rw [supp_abs_mk, Finset.mem_insert]; push Not; exact ⟨hzf, hzfbody⟩) hzN
      have haz : a ∉ (conc ⟨c, body⟩ z).fv := by
        rw [fv_conc, Finset.mem_image]
        rintro ⟨y, hy, hya⟩
        simp only [Term.fv_lam, Finset.mem_erase, not_and] at hau
        by_cases hyf : y = c
        · subst hyf
          rw [Equiv.swap_apply_right] at hya
          exact hza hya
        · have hyz : y ≠ z := fun h ↦ hzfbody (fv_subset_supp body (h ▸ hy))
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hya
          subst hya
          exact hau hyf hy
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega) haz
      have hren : AlphaEquiv (.lam ⟨z, conc ⟨c, body⟩ z⟩) (.lam ⟨c, body⟩) :=
        (AlphaEquiv.lam_swap_fresh (fun h ↦ hzfbody (fv_subset_supp body h))).symm
      exact h1.trans ((AlphaEquiv.lam_congr_same z hih).trans hren)

/-- Substituting for the bound variable of an abstraction leaves it α-equivalent to itself. -/
theorem subst_lam_same {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a : Atom) (M N : Term Atom) :
    AlphaEquiv (subst (.lam ⟨a, M⟩) a N) (.lam ⟨a, M⟩) :=
  subst_of_notMem_fv (by simp)

/-- Substituting a variable for itself is the identity up to α-equivalence. -/
theorem subst_var_self {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t : Term Atom) (a : Atom) :
    AlphaEquiv (subst t a (.var a)) t := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      AlphaEquiv (subst u a (.var a)) u from
    h t.size t (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x =>
      by_cases hxa : x = a
      · subst hxa; simp [AlphaEquiv.refl]
      · simp [hxa, AlphaEquiv.refl]
    | app L M =>
      simp only [Term.size_app] at hu
      rw [subst_app]
      exact AlphaEquiv.xi (ih L (by omega)) (ih M (by omega))
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh
        (insert a (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom))))
      have hz : z ∉ insert a
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom))) :=
        Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, hzf, hzfbody⟩
      have h1 := subst_lam_fresh_supp ⟨c, body⟩ a z (.var a) hza
        (by rw [supp_abs_mk, Finset.mem_insert]; push Not; exact ⟨hzf, hzfbody⟩) (by simp [hza])
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega)
      have hren : AlphaEquiv (.lam ⟨z, conc ⟨c, body⟩ z⟩) (.lam ⟨c, body⟩) :=
        (AlphaEquiv.lam_swap_fresh (fun h ↦ hzfbody (fv_subset_supp body h))).symm
      exact h1.trans ((AlphaEquiv.lam_congr_same z hih).trans hren)

/-- Substituting a fresh variable `b ∉ t.fv` for `a` agrees with swapping `b` and `a`. -/
theorem subst_var_fresh {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t : Term Atom} {a b : Atom} (hb : b ∉ t.fv) :
    AlphaEquiv (subst t a (.var b)) (Swap.swap b a t) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      b ∉ u.fv → AlphaEquiv (subst u a (.var b)) (Swap.swap b a u) from
    h t.size t (le_refl _) hb
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu hbu
    cases u with
    | var x =>
      simp only [Term.fv_var, Finset.mem_singleton] at hbu
      rw [subst_var, swap_term_var, swap_atom_eq]
      by_cases hxa : x = a
      · subst hxa
        simp [AlphaEquiv.refl]
      · simp [hxa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbu) hxa, AlphaEquiv.refl]
    | app L M =>
      simp only [Term.size_app] at hu
      simp only [Term.fv_app, Finset.mem_union, not_or] at hbu
      rw [subst_app, swap_term_app]
      exact AlphaEquiv.xi (ih L (by omega) hbu.1) (ih M (by omega) hbu.2)
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh
        (insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)))))
      have hz : z ∉ insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)))) :=
        Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, hzb, hzf, hzfbody⟩
      have h1 := subst_lam_fresh_supp ⟨c, body⟩ a z (.var b) hza
        (by rw [supp_abs_mk, Finset.mem_insert]; push Not; exact ⟨hzf, hzfbody⟩) (by simp [hzb])
      have hbz : b ∉ (conc ⟨c, body⟩ z).fv := by
        rw [fv_conc, Finset.mem_image]
        rintro ⟨y, hy, hyb⟩
        simp only [Term.fv_lam, Finset.mem_erase, not_and] at hbu
        by_cases hyf : y = c
        · subst hyf
          rw [Equiv.swap_apply_right] at hyb
          exact hzb hyb
        · have hyz : y ≠ z := fun h ↦ hzfbody (fv_subset_supp body (h ▸ hy))
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hyb
          subst hyb
          exact hbu hyf hy
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega) hbz
      have hsw_z : Equiv.swap b a z = z := Equiv.swap_apply_of_ne_of_ne hzb hza
      have hren : AlphaEquiv (.lam ⟨z, Swap.swap b a (conc ⟨c, body⟩ z)⟩)
          (Swap.swap b a (.lam ⟨c, body⟩)) := by
        rw [swap_term_lam]
        have hstep : AlphaEquiv (.lam ⟨z, conc ⟨c, body⟩ z⟩) (.lam ⟨c, body⟩) :=
          (AlphaEquiv.lam_swap_fresh (fun h ↦ hzfbody (fv_subset_supp body h))).symm
        simpa [swap_abs_mk, hsw_z] using hstep.swap b a
      exact h1.trans ((AlphaEquiv.lam_congr_same z hih).trans hren)

/-- Sequential renaming elimination: if `b ∉ M.fv`, then `(M[a := var b])[b := N] ≈ M[a := N]`. -/
theorem subst_subst_of_notMem_fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {M N : Term Atom} {a b : Atom} (hb : b ∉ M.fv) :
    AlphaEquiv (subst (subst M a (.var b)) b N) (subst M a N) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      b ∉ u.fv → AlphaEquiv (subst (Swap.swap b a u) b N) (subst u a N) from
    (subst_congr (a := b) (subst_var_fresh (a := a) hb) (AlphaEquiv.refl N)).trans
      (h M.size M (le_refl _) hb)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu hbu
    cases u with
    | var x =>
      simp only [Term.fv_var, Finset.mem_singleton] at hbu
      rw [swap_term_var, subst_var, subst_var, swap_atom_eq]
      by_cases hxa : x = a
      · subst hxa; simp [AlphaEquiv.refl]
      · simp [hxa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbu) hxa, Ne.symm hbu, AlphaEquiv.refl]
    | app L M' =>
      simp only [Term.size_app] at hu
      simp only [Term.fv_app, Finset.mem_union, not_or] at hbu
      rw [swap_term_app, subst_app, subst_app]
      exact AlphaEquiv.xi (ih L (by omega) hbu.1) (ih M' (by omega) hbu.2)
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh
        (insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N)))
      have hz : z ∉ insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N)) :=
        Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, Finset.mem_union, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, hzb, ⟨_, hzfbody⟩, hzN⟩
      have hsw_z : Swap.swap b a z = z := by
        rw [swap_atom_eq]
        exact Equiv.swap_apply_of_ne_of_ne hzb hza
      have hzf_fv : z ∉ (Term.lam ⟨c, body⟩).fv := by
        simp only [Term.fv_lam, Finset.mem_erase, not_and]
        intro _ h
        exact hzfbody (fv_subset_supp body h)
      have hzN_fv : z ∉ N.fv := fun h ↦ hzN (fv_subset_supp N h)
      have hzf'_fv : z ∉ (Term.lam (Swap.swap b a ⟨c, body⟩)).fv := by
        rw [← swap_term_lam, fv_swapTerm, Finset.mem_image]
        rintro ⟨y, hy, hyz⟩
        have hy_eq : y = z := by
          have := congrArg (Equiv.swap b a) hyz
          simpa [Equiv.swap_apply_of_ne_of_ne hzb hza] using this
        exact hzf_fv (hy_eq ▸ hy)
      rw [swap_term_lam]
      have hL := subst_lam_fresh (Swap.swap b a ⟨c, body⟩) b z N hzb hzf'_fv hzN_fv
      have hR := subst_lam_fresh ⟨c, body⟩ a z N hza hzf_fv hzN_fv
      have hconc : conc (Swap.swap b a ⟨c, body⟩) z = Swap.swap b a (conc ⟨c, body⟩ z) := by
        rw [conc_equivariant, hsw_z]
      have hbz : b ∉ (conc ⟨c, body⟩ z).fv := by
        rw [fv_conc, Finset.mem_image]
        rintro ⟨y, hy, hyb⟩
        simp only [Term.fv_lam, Finset.mem_erase, not_and] at hbu
        by_cases hyf : y = c
        · subst hyf
          rw [Equiv.swap_apply_right] at hyb
          exact hzb hyb
        · have hyz : y ≠ z := fun h ↦ hzfbody (fv_subset_supp body (h ▸ hy))
          rw [Equiv.swap_apply_of_ne_of_ne hyz hyf] at hyb
          subst hyb
          exact hbu hyf hy
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega) hbz
      rw [hconc] at hL
      exact hL.trans ((AlphaEquiv.lam_congr_same z hih).trans hR.symm)

/-- **Barendregt Substitution Lemma**: if `a ≠ b` and `a ∉ L.fv`, then
`(M[a := N])[b := L] ≈ (M[b := L])[a := N[b := L]]`. -/
theorem subst_comm {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (M N L : Term Atom) {a b : Atom} (hab : a ≠ b) (haL : a ∉ L.fv) :
    AlphaEquiv (subst (subst M a N) b L) (subst (subst M b L) a (subst N b L)) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      AlphaEquiv (subst (subst u a N) b L) (subst (subst u b L) a (subst N b L)) from
    h M.size M (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp [Term.size] at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x =>
      by_cases hxa : x = a
      · subst hxa
        simp [hab, AlphaEquiv.refl]
      · by_cases hxb : x = b
        · subst hxb
          simp only [subst_var, hxa, ↓reduceIte]
          exact (subst_of_notMem_fv haL).symm
        · simp [hxa, hxb, AlphaEquiv.refl]
    | app P Q =>
      simp only [Term.size_app] at hu
      simp only [subst_app]
      exact AlphaEquiv.xi (ih P (by omega)) (ih Q (by omega))
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh
        (insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N ∪
            FinitelySupported.supp (Atom := Atom) L)))
      have hz : z ∉ insert a (insert b
          (FinitelySupported.supp (Atom := Atom) (⟨c, body⟩ : Abs Atom (Term Atom)) ∪
            FinitelySupported.supp (Atom := Atom) N ∪
            FinitelySupported.supp (Atom := Atom) L)) :=
        Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, Finset.mem_union, supp_abs_mk, not_or] at hz
      rcases hz with ⟨hza, hzb, ⟨⟨_, hzfbody⟩, hzN⟩, hzL⟩
      have hzf_fv : z ∉ (Term.lam ⟨c, body⟩).fv := by
        simp only [Term.fv_lam, Finset.mem_erase, not_and]
        intro _ h
        exact hzfbody (fv_subset_supp body h)
      have hzN_fv : z ∉ N.fv := fun h ↦ hzN (fv_subset_supp N h)
      have hzL_fv : z ∉ L.fv := fun h ↦ hzL (fv_subset_supp L h)
      have hzNL_fv : z ∉ (subst N b L).fv := by
        rw [fv_subst]
        split_ifs
        · simp [hzN_fv, hzL_fv]
        · exact hzN_fv
      have h1 : AlphaEquiv (subst (subst (.lam ⟨c, body⟩) a N) b L)
          (.lam ⟨z, subst (subst (conc ⟨c, body⟩ z) a N) b L⟩) := by
        have hstep1 := subst_lam_fresh ⟨c, body⟩ a z N hza hzf_fv hzN_fv
        have hstep2 := subst_congr (a := b) hstep1 (AlphaEquiv.refl L)
        exact hstep2.trans (subst_lam_of_notMem hzb hzL_fv)
      have h2 : AlphaEquiv (subst (subst (.lam ⟨c, body⟩) b L) a (subst N b L))
          (.lam ⟨z, subst (subst (conc ⟨c, body⟩ z) b L) a (subst N b L)⟩) := by
        have hstep1 := subst_lam_fresh ⟨c, body⟩ b z L hzb hzf_fv hzL_fv
        have hstep2 := subst_congr (a := a) hstep1 (AlphaEquiv.refl (subst N b L))
        exact hstep2.trans (subst_lam_of_notMem hza hzNL_fv)
      have hih := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega)
      exact h1.trans ((AlphaEquiv.lam_congr_same z hih).trans h2.symm)

end Papers.arxiv_2603_03968
