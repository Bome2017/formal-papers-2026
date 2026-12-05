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

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic
public import Papers.arxiv_2603_03968.Lambda
import Cslib.Languages.LambdaCalculus.Named.Untyped.Properties
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image

/-!
# Reduction Semantics, β-Confluence, Quotient Nominal Set & `Cslib` Bridge (`arXiv:2603.03968`)

This module completes the untyped λ-calculus case study of Murdoch J. Gabbay and Orestis Melkonian,
*Nominal techniques as an Agda library* (`arXiv:2603.03968`,
`main.tex`, lines 1643–1753):

- **Bridge to `Cslib.Languages.LambdaCalculus.Named.Untyped`**: an explicit equivalence
  `termEquivCslib : Term Atom ≃ Cslib.LambdaCalculus.Named.Untyped.Term Atom` preserving free
  variables and syntactic atoms, proving 1:1 agreement between our `И`-quantified nominal
  `AlphaEquiv` and `Cslib`'s named `AlphaEquiv`, and α-agreement between our nominal `subst` and
  `Cslib`'s capture-avoiding `subst`.
- **Quotient nominal set `QuotTerm Atom`**: α-equivalence classes equipped with `Swap`, `SwapLaws`,
  `FinitelySupported` with exact least support `QuotTerm.fv` (`a ∈ q.fv ↔ ¬ Fresh a q`), and
  strictly equivariant total substitution `QuotTerm.subst`.
- **PLFA `Untyped` call-by-value semantics**: `IsValue`, `CBVStep`, closedness preservation,
  progress (`cbv_progress`), determinism modulo α-equivalence (`cbv_determinism`), and
  equivariance modulo α-equivalence.
- **Full β-reduction and Church–Rosser confluence**: `BetaStep`, `BetaStepAlpha`, `BetaMultiAlpha`,
  Takahashi parallel reduction `ParRed` with complete development `completeDev`,
  `Relation.Diamond ParRed`, and full β-confluence and Church–Rosser on both raw terms modulo
  α-equivalence (`BetaMultiAlpha`) and α-equivalence classes (`QuotBetaStep`).
- **Concrete intended-domain witnesses**: non-degenerate examples on `Atom = ℕ` (`I`, `K`, `S`, `ω`,
  non-trivial α-equivalence, genuine capture avoidance, CBV evaluation, and β-confluence).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_03968

universe u

/-! ## Bridge to `Cslib.Languages.LambdaCalculus.Named.Untyped` -/

/-- Translate a nominal `Term Atom` into `Cslib.LambdaCalculus.Named.Untyped.Term Atom`. -/
@[expose]
def toCslibTerm {Atom : Type u} :
    Term Atom → Cslib.LambdaCalculus.Named.Untyped.Term Atom
  | .var x => .var x
  | .app L M => .app (toCslibTerm L) (toCslibTerm M)
  | .lam ⟨c, body⟩ => .abs c (toCslibTerm body)

/-- Translate `Cslib.LambdaCalculus.Named.Untyped.Term Atom` into a nominal `Term Atom`. -/
@[expose]
def ofCslibTerm {Atom : Type u} :
    Cslib.LambdaCalculus.Named.Untyped.Term Atom → Term Atom
  | .var x => .var x
  | .app L M => .app (ofCslibTerm L) (ofCslibTerm M)
  | .abs c body => .lam ⟨c, ofCslibTerm body⟩

/-- Left inverse of `toCslibTerm`. -/
theorem ofCslibTerm_toCslibTerm {Atom : Type u} (t : Term Atom) :
    ofCslibTerm (toCslibTerm t) = t := by
  induction t using Term.ind with
  | var _ => rfl
  | app _ _ ihL ihM => simp [toCslibTerm, ofCslibTerm, ihL, ihM]
  | lam c body ih => simp [toCslibTerm, ofCslibTerm, ih]

/-- Right inverse of `toCslibTerm`. -/
theorem toCslibTerm_ofCslibTerm {Atom : Type u}
    (t : Cslib.LambdaCalculus.Named.Untyped.Term Atom) :
    toCslibTerm (ofCslibTerm t) = t := by
  induction t with
  | var _ => rfl
  | app _ _ ihL ihM => simp [toCslibTerm, ofCslibTerm, ihL, ihM]
  | abs c body ih => simp [toCslibTerm, ofCslibTerm, ih]

/-- Explicit equivalence between our nominal `Term Atom` and
`Cslib.LambdaCalculus.Named.Untyped.Term Atom`. -/
@[expose, simps]
def termEquivCslib {Atom : Type u} :
    Term Atom ≃ Cslib.LambdaCalculus.Named.Untyped.Term Atom where
  toFun := toCslibTerm
  invFun := ofCslibTerm
  left_inv := ofCslibTerm_toCslibTerm
  right_inv := toCslibTerm_ofCslibTerm

/-- `toCslibTerm` preserves free variables. -/
theorem fv_toCslibTerm {Atom : Type u} [DecidableEq Atom] (t : Term Atom) :
    (toCslibTerm t).fv = t.fv := by
  induction t using Term.ind with
  | var _ => rfl
  | app _ _ ihL ihM => simp [toCslibTerm, ihL, ihM]
  | lam c body ih =>
    simp [toCslibTerm, ih, Finset.sdiff_singleton_eq_erase]

/-- `toCslibTerm` preserves the set of all occurring variables (`vars = atoms`). -/
theorem vars_toCslibTerm {Atom : Type u} [DecidableEq Atom] (t : Term Atom) :
    (toCslibTerm t).vars = t.atoms := by
  induction t using Term.ind with
  | var _ => rfl
  | app _ _ ihL ihM => simp [toCslibTerm, ihL, ihM]
  | lam c body ih =>
    simp [toCslibTerm, ih, Finset.union_singleton]

private theorem toCslibTerm_swap_eq_rename {Atom : Type u} [DecidableEq Atom]
    (t : Term Atom) {a z : Atom} (hz : z ∉ t.atoms) :
    toCslibTerm (Swap.swap z a t) = (toCslibTerm t).rename a z := by
  induction t using Term.ind with
  | var x =>
    simp only [Term.atoms_var, Finset.mem_singleton] at hz
    by_cases hxa : x = a
    · subst hxa; simp [toCslibTerm]
    · simp [toCslibTerm, hxa, Equiv.swap_apply_of_ne_of_ne (Ne.symm hz) hxa]
  | app L M ihL ihM =>
    simp only [Term.atoms_app, Finset.mem_union, not_or] at hz
    simp [toCslibTerm, ihL hz.1, ihM hz.2]
  | lam c body ih =>
    simp only [Term.atoms_lam, Finset.mem_insert, not_or] at hz
    by_cases hca : c = a
    · subst hca; simp [toCslibTerm, ih hz.2]
    · simp [toCslibTerm, hca, Equiv.swap_apply_of_ne_of_ne (Ne.symm hz.1) hca, ih hz.2]

/-- **1:1 agreement of α-equivalence**: our `И`-quantified nominal `AlphaEquiv` coincides exactly
with `Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv` via `toCslibTerm`. -/
theorem alphaEquiv_iff_cslib {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t₁ t₂ : Term Atom) :
    AlphaEquiv t₁ t₂ ↔
      Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv (toCslibTerm t₁) (toCslibTerm t₂) := by
  constructor
  · intro h
    induction h with
    | nu => exact Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.var
    | xi _ _ ihL ihM => exact Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.app ihL ihM
    | zeta s _ ih =>
      rename_i f g _
      rcases f with ⟨a, M⟩
      rcases g with ⟨b, N⟩
      set y := Cslib.HasFresh.fresh (s ∪ M.atoms ∪ N.atoms ∪ {a, b})
      have hy : y ∉ s ∪ M.atoms ∪ N.atoms ∪ {a, b} := Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rcases hy with ⟨⟨⟨hys, hyM⟩, hyN⟩, hya, hyb⟩
      have hbody := ih y hys
      simp only [conc_mk] at hbody
      rw [toCslibTerm_swap_eq_rename M hyM, toCslibTerm_swap_eq_rename N hyN] at hbody
      refine Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.abs ?_ hbody
      rw [vars_toCslibTerm, vars_toCslibTerm]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨⟨hyM, hyN⟩, hya, hyb⟩
  · intro h
    suffices h' : ∀ (u₁ u₂ : Cslib.LambdaCalculus.Named.Untyped.Term Atom),
        Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv u₁ u₂ →
        AlphaEquiv (ofCslibTerm u₁) (ofCslibTerm u₂) by
      simpa [ofCslibTerm_toCslibTerm] using h' (toCslibTerm t₁) (toCslibTerm t₂) h
    intro u₁ u₂ h12
    induction h12 with
    | var => exact AlphaEquiv.nu
    | app _ _ ihL ihM => exact AlphaEquiv.xi ihL ihM
    | abs hy _ ih =>
      rename_i y x₁ x₂ m₁ m₂ _
      have hm₁_vars : (ofCslibTerm m₁).atoms = m₁.vars := by
        rw [← vars_toCslibTerm, toCslibTerm_ofCslibTerm]
      have hm₂_vars : (ofCslibTerm m₂).atoms = m₂.vars := by
        rw [← vars_toCslibTerm, toCslibTerm_ofCslibTerm]
      have hy' : y ∉ (ofCslibTerm m₁).atoms ∪ (ofCslibTerm m₂).atoms ∪ {x₁, x₂} := by
        rw [hm₁_vars, hm₂_vars]
        exact hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      rcases hy' with ⟨⟨hyM, hyN⟩, _, _⟩
      have hm₁ : ofCslibTerm (m₁.rename x₁ y) = Swap.swap y x₁ (ofCslibTerm m₁) := by
        have := toCslibTerm_swap_eq_rename (ofCslibTerm m₁) (a := x₁) hyM
        rw [toCslibTerm_ofCslibTerm] at this
        exact (congrArg ofCslibTerm this.symm).trans (ofCslibTerm_toCslibTerm _)
      have hm₂ : ofCslibTerm (m₂.rename x₂ y) = Swap.swap y x₂ (ofCslibTerm m₂) := by
        have := toCslibTerm_swap_eq_rename (ofCslibTerm m₂) (a := x₂) hyN
        rw [toCslibTerm_ofCslibTerm] at this
        exact (congrArg ofCslibTerm this.symm).trans (ofCslibTerm_toCslibTerm _)
      rw [hm₁, hm₂] at ih
      have h1 : AlphaEquiv (.lam ⟨x₁, ofCslibTerm m₁⟩)
          (.lam ⟨y, Swap.swap y x₁ (ofCslibTerm m₁)⟩) :=
        AlphaEquiv.lam_swap_fresh (fun h ↦ hyM (fv_subset_supp _ h))
      have h2 : AlphaEquiv (.lam ⟨x₂, ofCslibTerm m₂⟩)
          (.lam ⟨y, Swap.swap y x₂ (ofCslibTerm m₂)⟩) :=
        AlphaEquiv.lam_swap_fresh (fun h ↦ hyN (fv_subset_supp _ h))
      exact h1.trans ((AlphaEquiv.lam_congr_same y ih).trans h2.symm)

/-- **Agreement of capture-avoiding substitution**: our nominal `subst` agrees up to α-equivalence
with `Cslib.LambdaCalculus.Named.Untyped.Term.subst`. -/
theorem toCslibTerm_subst_alphaEquiv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t : Term Atom) (a : Atom) (N : Term Atom) :
    Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv
      (toCslibTerm (subst t a N))
      ((toCslibTerm t).subst a (toCslibTerm N)) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv
        (toCslibTerm (subst u a N))
        ((toCslibTerm u).subst a (toCslibTerm N)) from
    h t.size t (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x =>
      by_cases hxa : x = a
      · subst hxa
        simpa [toCslibTerm] using
          Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.refl (toCslibTerm N)
      · simpa [toCslibTerm, hxa] using
          Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.refl
            (Cslib.LambdaCalculus.Named.Untyped.Term.var x)
    | app L M =>
      simp only [Term.size_app] at hu
      simpa [toCslibTerm] using
        Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.app
          (ih L (by omega)) (ih M (by omega))
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      set z := Cslib.HasFresh.fresh (insert a (insert c (body.atoms ∪ N.atoms)))
      have hz : z ∉ insert a (insert c (body.atoms ∪ N.atoms)) := Cslib.HasFresh.fresh_notMem _
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨hza, hzc, hzbody, hzN⟩
      have h1 : AlphaEquiv (subst (.lam ⟨c, body⟩) a N) (.lam ⟨z, subst (conc ⟨c, body⟩ z) a N⟩) :=
        subst_lam_fresh_supp ⟨c, body⟩ a z N hza
          (by rw [supp_abs_mk, Finset.mem_insert]; push Not; exact ⟨hzc, hzbody⟩) hzN
      have h1c := (alphaEquiv_iff_cslib _ _).mp h1
      have hbody := ih (conc ⟨c, body⟩ z) (by simp only [size_conc]; omega)
      have hren : toCslibTerm (conc ⟨c, body⟩ z) = (toCslibTerm body).rename c z :=
        toCslibTerm_swap_eq_rename body hzbody
      rw [hren] at hbody
      have h2 : Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv
          (toCslibTerm (.lam ⟨z, subst (conc ⟨c, body⟩ z) a N⟩))
          (.abs z (((toCslibTerm body).rename c z).subst a (toCslibTerm N))) := by
        have hbody' : AlphaEquiv (subst (conc ⟨c, body⟩ z) a N)
            (ofCslibTerm (((toCslibTerm body).rename c z).subst a (toCslibTerm N))) := by
          rw [alphaEquiv_iff_cslib, toCslibTerm_ofCslibTerm]
          exact hbody
        have hlam := (alphaEquiv_iff_cslib _ _).mp (AlphaEquiv.lam_congr_same z hbody')
        simpa [toCslibTerm, toCslibTerm_ofCslibTerm] using hlam
      have h3 : Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv
          ((toCslibTerm (.lam ⟨c, body⟩)).subst a (toCslibTerm N))
          (.abs z (((toCslibTerm body).rename c z).subst a (toCslibTerm N))) := by
        simp only [toCslibTerm]
        have hzcs : z ∉ (toCslibTerm body).vars ∪ (toCslibTerm N).vars ∪ {a, c} := by
          rw [vars_toCslibTerm, vars_toCslibTerm]
          simp [hzbody, hzN, hza, hzc]
        exact Cslib.LambdaCalculus.Named.Untyped.Term.subst.abs_fresh hzcs
      exact Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.trans h1c
        (Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.trans h2
          (Cslib.LambdaCalculus.Named.Untyped.Term.AlphaEquiv.symm h3))

/-! ## Nominal Set of α-Equivalence Classes (`QuotTerm`) -/

/-- α-equivalence classes of nominal λ-terms. -/
abbrev QuotTerm (Atom : Type u) [DecidableEq Atom] : Type u :=
  Quotient (instSetoidTerm (Atom := Atom))

/-- Descended atom swapping on α-equivalence classes `QuotTerm Atom`. -/
@[expose]
def QuotTerm.swap {Atom : Type u} [DecidableEq Atom] (a b : Atom) :
    QuotTerm Atom → QuotTerm Atom :=
  Quotient.map (Swap.swap a b) fun _ _ h ↦ h.swap a b

/-- `Swap` instance on `QuotTerm Atom`. -/
instance instSwapQuotTerm {Atom : Type u} [DecidableEq Atom] : Swap Atom (QuotTerm Atom) where
  swap := QuotTerm.swap

@[simp]
theorem QuotTerm.swap_mk {Atom : Type u} [DecidableEq Atom] (a b : Atom) (t : Term Atom) :
    Swap.swap a b (Quotient.mk (instSetoidTerm (Atom := Atom)) t) =
      Quotient.mk (instSetoidTerm (Atom := Atom)) (Swap.swap a b t) :=
  rfl

/-- `SwapLaws` on α-equivalence classes `QuotTerm Atom`. -/
instance instSwapLawsQuotTerm {Atom : Type u} [DecidableEq Atom] :
    SwapLaws Atom (QuotTerm Atom) where
  swap_id a q := Quotient.inductionOn q fun t ↦ congrArg Quotient.mk'' (SwapLaws.swap_id a t)
  swap_rev a b q := Quotient.inductionOn q fun t ↦ congrArg Quotient.mk'' (SwapLaws.swap_rev a b t)
  swap_sym a b q := Quotient.inductionOn q fun t ↦ congrArg Quotient.mk'' (SwapLaws.swap_sym a b t)
  swap_swap a b c d q :=
    Quotient.inductionOn q fun t ↦ congrArg Quotient.mk'' (SwapLaws.swap_swap a b c d t)

/-- Well-defined free-variable set on α-equivalence classes `QuotTerm Atom`. -/
@[expose]
def QuotTerm.fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    QuotTerm Atom → Finset Atom :=
  Quotient.lift Term.fv fun _ _ h ↦ h.fv_eq

@[simp]
theorem QuotTerm.fv_mk {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] (t : Term Atom) :
    QuotTerm.fv (Quotient.mk (instSetoidTerm (Atom := Atom)) t) = t.fv :=
  rfl

/-- `FinitelySupported` on `QuotTerm Atom` with `supp = QuotTerm.fv`. -/
instance instFinitelySupportedQuotTerm {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    FinitelySupported Atom (QuotTerm Atom) where
  supp := QuotTerm.fv
  supports_supp q := Supports.intro fun a b ha hb ↦ by
    refine Quotient.inductionOn q (fun t ha hb ↦ ?_) ha hb
    exact Quotient.sound (AlphaEquiv.swap_of_notMem_fv hb ha)

/-- On α-equivalence classes `QuotTerm Atom`, `QuotTerm.fv` is the **exact least support**:
an atom is fresh for `q` iff it does not belong to `q.fv`. -/
theorem QuotTerm.fresh_iff_notMem_fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a : Atom) (q : QuotTerm Atom) :
    Fresh a q ↔ a ∉ q.fv := by
  constructor
  · intro hfresh ha
    rcases hfresh.elim with ⟨s, hs⟩
    let b := Cslib.HasFresh.fresh (insert a (s ∪ q.fv))
    have hb := Cslib.HasFresh.fresh_notMem (insert a (s ∪ q.fv))
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hb
    rcases hb with ⟨_, hbs, hbq⟩
    have hfix : Swap.swap b a q = q := hs b hbs
    have hfv_eq : (Swap.swap b a q).fv = q.fv := congrArg QuotTerm.fv hfix
    have hfv_swap : (Swap.swap b a q).fv = q.fv.image (Equiv.swap b a) := by
      refine Quotient.inductionOn q fun t ↦ ?_
      exact fv_swapTerm b a t
    have hb_in : b ∈ q.fv := by
      rw [← hfv_eq, hfv_swap]
      exact Finset.mem_image.mpr ⟨a, ha, Equiv.swap_apply_right b a⟩
    exact hbq hb_in
  · intro ha
    exact fresh_of_notMem_supports (FinitelySupported.supports_supp (Atom := Atom) q) ha

/-- Well-defined capture-avoiding substitution on α-equivalence classes `QuotTerm Atom`. -/
@[expose]
def QuotTerm.subst {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (q : QuotTerm Atom) (a : Atom) (r : QuotTerm Atom) : QuotTerm Atom :=
  Quotient.map₂ (fun t N ↦ Papers.arxiv_2603_03968.subst t a N)
    (fun _ _ ht _ _ hN ↦ subst_congr ht hN) q r

@[simp]
theorem QuotTerm.subst_mk {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t N : Term Atom) (a : Atom) :
    QuotTerm.subst (Quotient.mk (instSetoidTerm (Atom := Atom)) t) a
      (Quotient.mk (instSetoidTerm (Atom := Atom)) N) =
      Quotient.mk (instSetoidTerm (Atom := Atom)) (Papers.arxiv_2603_03968.subst t a N) :=
  rfl

/-- Substitution on α-equivalence classes is **strictly equivariant** (with literal equality `=`).
-/
theorem QuotTerm.subst_equivariant {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (c d : Atom) (q r : QuotTerm Atom) (a : Atom) :
    Swap.swap c d (q.subst a r) =
      (Swap.swap c d q).subst (Swap.swap c d a) (Swap.swap c d r) := by
  refine Quotient.inductionOn₂ q r fun t N ↦ ?_
  exact Quotient.sound (Papers.arxiv_2603_03968.subst_equivariant c d t a N)

/-! ## PLFA `Untyped` Call-by-Value Evaluation -/

/-- Values in the untyped λ-calculus (abstractions), matching PLFA `Untyped`
(`main.tex`, line 1644). -/
inductive IsValue {Atom : Type u} : Term Atom → Prop where
  /-- Every λ-abstraction is a value. -/
  | lam (f : Abs Atom (Term Atom)) : IsValue (.lam f)

/-- Single-step call-by-value β-reduction (`CBVStep`), matching PLFA `Untyped`. -/
inductive CBVStep {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Term Atom → Term Atom → Prop where
  /-- Reduce the function position of an application (`ξ₁`). -/
  | xi1 {L L' M : Term Atom} : CBVStep L L' → CBVStep (.app L M) (.app L' M)
  /-- Reduce the argument position once the function is a value (`ξ₂`). -/
  | xi2 {V M M' : Term Atom} : IsValue V → CBVStep M M' → CBVStep (.app V M) (.app V M')
  /-- Call-by-value β-contraction when the argument is a value (`β`). -/
  | beta {f : Abs Atom (Term Atom)} {V : Term Atom} :
      IsValue V → CBVStep (.app (.lam f) V) (subst f.body f.atom V)

/-- Values do not take a call-by-value step. -/
theorem not_cbvStep_of_isValue {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {V t' : Term Atom} (hV : IsValue V) (hstep : CBVStep V t') : False := by
  cases hV
  cases hstep

/-- `IsValue` is invariant under α-equivalence. -/
theorem IsValue.of_alphaEquiv {Atom : Type u} [DecidableEq Atom] {t₁ t₂ : Term Atom}
    (h : AlphaEquiv t₁ t₂) (hv : IsValue t₁) : IsValue t₂ := by
  cases hv
  cases h
  exact IsValue.lam _

/-- Call-by-value reduction does not introduce new free variables. -/
theorem cbvStep_fv_subset {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : CBVStep t₁ t₂) : t₂.fv ⊆ t₁.fv := by
  induction h with
  | xi1 _ ih => exact Finset.union_subset_union_left ih
  | xi2 _ _ ih => exact Finset.union_subset_union_right ih
  | beta _ =>
    rename_i f V _
    rw [fv_subst]
    split_ifs with hf
    · exact Finset.union_subset Finset.subset_union_left Finset.subset_union_right
    · intro x hx
      by_cases hxf : x = f.atom
      · subst hxf
        exact absurd hx hf
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxf, hx⟩)

/-- **PLFA `Untyped` Progress**: every closed term (`t.fv = ∅`) is either a value or can take a
call-by-value reduction step. -/
theorem cbv_progress {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t : Term Atom} (hclosed : t.fv = ∅) :
    IsValue t ∨ ∃ t', CBVStep t t' := by
  induction t using Term.ind with
  | var x =>
    exfalso
    have hx : x ∈ (Term.var x).fv := by simp
    rw [hclosed] at hx
    exact Finset.notMem_empty x hx
  | lam c body _ => exact Or.inl (IsValue.lam ⟨c, body⟩)
  | app L M ihL ihM =>
    simp only [Term.fv_app, Finset.union_eq_empty] at hclosed
    rcases ihL hclosed.1 with hVL | ⟨L', hstepL⟩
    · rcases ihM hclosed.2 with hVM | ⟨M', hstepM⟩
      · cases hVL with
        | lam f => exact Or.inr ⟨subst f.body f.atom M, CBVStep.beta hVM⟩
      · exact Or.inr ⟨.app L M', CBVStep.xi2 hVL hstepM⟩
    · exact Or.inr ⟨.app L' M, CBVStep.xi1 hstepL⟩

/-- Substituting for a freshly concreted binder agrees up to α-equivalence with substituting for
the original binder. -/
theorem subst_conc_of_notMem_fv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {f : Abs Atom (Term Atom)} {z : Atom} {N : Term Atom}
    (hz : z ∉ (Term.lam f).fv) :
    AlphaEquiv (subst (conc f z) z N) (subst f.body f.atom N) := by
  rcases f with ⟨a, body⟩
  by_cases hza : z = a
  · subst hza
    simp [AlphaEquiv.refl]
  · simp only [Term.fv_lam, Finset.mem_erase, not_and] at hz
    have hzb : z ∉ body.fv := hz hza
    exact (subst_congr (a := z) (subst_var_fresh hzb).symm (AlphaEquiv.refl N)).trans
      (subst_subst_of_notMem_fv hzb)

/-- **Determinism of call-by-value evaluation modulo α-equivalence**. -/
theorem cbv_determinism {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ t₁' t₂' : Term Atom}
    (hα : AlphaEquiv t₁ t₂) (h₁ : CBVStep t₁ t₁') (h₂ : CBVStep t₂ t₂') :
    AlphaEquiv t₁' t₂' := by
  induction h₁ generalizing t₂ t₂' with
  | xi1 hL ih =>
    cases hα with
    | xi hLα hMα =>
      cases h₂ with
      | xi1 hL₂ => exact AlphaEquiv.xi (ih hLα hL₂) hMα
      | xi2 hV₂ _ =>
        exact absurd hL (not_cbvStep_of_isValue (hV₂.of_alphaEquiv hLα.symm))
      | beta _ =>
        exact absurd hL (not_cbvStep_of_isValue ((IsValue.lam _).of_alphaEquiv hLα.symm))
  | xi2 hV hM ih =>
    cases hα with
    | xi hLα hMα =>
      cases h₂ with
      | xi1 hL₂ =>
        exact absurd hL₂ (not_cbvStep_of_isValue (hV.of_alphaEquiv hLα))
      | xi2 _ hM₂ => exact AlphaEquiv.xi hLα (ih hMα hM₂)
      | beta hV₂ =>
        exact absurd hM (not_cbvStep_of_isValue (hV₂.of_alphaEquiv hMα.symm))
  | @beta f V hV =>
    cases hα with
    | xi hLα hMα =>
      cases h₂ with
      | xi1 hL₂ =>
        exact absurd hL₂ (not_cbvStep_of_isValue ((IsValue.lam f).of_alphaEquiv hLα))
      | xi2 _ hM₂ =>
        exact absurd hM₂ (not_cbvStep_of_isValue (hV.of_alphaEquiv hMα))
      | @beta g V₂ _ =>
        let z := Cslib.HasFresh.fresh ((Term.lam f).fv ∪ (Term.lam g).fv)
        have hz := Cslib.HasFresh.fresh_notMem ((Term.lam f).fv ∪ (Term.lam g).fv)
        simp only [Finset.mem_union, not_or] at hz
        have hconc := hLα.conc_of_notMem_fv hz.1
        have hsub := subst_congr (a := z) hconc hMα
        exact (subst_conc_of_notMem_fv hz.1).symm.trans
          (hsub.trans (subst_conc_of_notMem_fv hz.2))

/-- Call-by-value reduction is equivariant modulo α-equivalence. -/
theorem cbvStep_equivariant {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a b : Atom) {t₁ t₂ : Term Atom} (h : CBVStep t₁ t₂) :
    ∃ t₂', CBVStep (Swap.swap a b t₁) t₂' ∧ AlphaEquiv (Swap.swap a b t₂) t₂' := by
  induction h with
  | xi1 _ ih =>
    rcases ih with ⟨L'', hstep, hα⟩
    exact ⟨.app L'' _, CBVStep.xi1 hstep, AlphaEquiv.xi hα (AlphaEquiv.refl _)⟩
  | xi2 hV _ ih =>
    rcases ih with ⟨M'', hstep, hα⟩
    cases hV
    exact ⟨.app _ M'', CBVStep.xi2 (IsValue.lam _) hstep, AlphaEquiv.xi (AlphaEquiv.refl _) hα⟩
  | @beta f V hV =>
    cases hV
    refine ⟨subst (Swap.swap a b f.body) (Swap.swap a b f.atom) (Swap.swap a b _),
      CBVStep.beta (IsValue.lam _), ?_⟩
    exact subst_equivariant a b f.body f.atom _

/-! ## Full β-Reduction, Takahashi Parallel Reduction, and Church–Rosser Confluence -/

/-- Full single-step β-reduction on nominal λ-terms. -/
inductive BetaStep {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Term Atom → Term Atom → Prop where
  /-- β-contraction. -/
  | beta {f : Abs Atom (Term Atom)} {N : Term Atom} :
      BetaStep (.app (.lam f) N) (subst f.body f.atom N)
  /-- Congruence in the left subterm of application. -/
  | appL {L L' M : Term Atom} : BetaStep L L' → BetaStep (.app L M) (.app L' M)
  /-- Congruence in the right subterm of application. -/
  | appR {L M M' : Term Atom} : BetaStep M M' → BetaStep (.app L M) (.app L M')
  /-- Congruence under a λ-abstraction. -/
  | lam {c : Atom} {M M' : Term Atom} :
      BetaStep M M' → BetaStep (.lam ⟨c, M⟩) (.lam ⟨c, M'⟩)

/-- Single-step full β-reduction modulo α-equivalence. -/
def BetaStepAlpha {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t₁ t₂ : Term Atom) : Prop :=
  ∃ t₁' t₂', AlphaEquiv t₁ t₁' ∧ BetaStep t₁' t₂' ∧ AlphaEquiv t₂' t₂

/-- One-step relation combining `BetaStepAlpha` and `AlphaEquiv`. -/
def BetaOrAlpha {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t₁ t₂ : Term Atom) : Prop :=
  BetaStepAlpha t₁ t₂ ∨ AlphaEquiv t₁ t₂

/-- Multi-step full β-reduction modulo α-equivalence. -/
def BetaMultiAlpha {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (t₁ t₂ : Term Atom) : Prop :=
  Relation.ReflTransGen BetaOrAlpha t₁ t₂

/-- `BetaStepAlpha` is closed under α-equivalence on both sides. -/
theorem BetaStepAlpha.congr {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₀ t₁ t₂ t₃ : Term Atom}
    (h01 : AlphaEquiv t₀ t₁) (h12 : BetaStepAlpha t₁ t₂) (h23 : AlphaEquiv t₂ t₃) :
    BetaStepAlpha t₀ t₃ := by
  rcases h12 with ⟨u₁, u₂, hu₁, hstep, hu₂⟩
  exact ⟨u₁, u₂, h01.trans hu₁, hstep, hu₂.trans h23⟩

/-- Congruence of `BetaStepAlpha` under a λ-abstraction. -/
theorem BetaStepAlpha.lam {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (c : Atom) {M M' : Term Atom} (h : BetaStepAlpha M M') :
    BetaStepAlpha (.lam ⟨c, M⟩) (.lam ⟨c, M'⟩) := by
  rcases h with ⟨u₁, u₂, h1, hstep, h2⟩
  exact ⟨.lam ⟨c, u₁⟩, .lam ⟨c, u₂⟩, AlphaEquiv.lam_congr_same c h1, BetaStep.lam hstep,
    AlphaEquiv.lam_congr_same c h2⟩

/-- `BetaStepAlpha` is equivariant under atom swapping. -/
theorem BetaStepAlpha.swap {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a b : Atom) {t₁ t₂ : Term Atom} (h : BetaStepAlpha t₁ t₂) :
    BetaStepAlpha (Swap.swap a b t₁) (Swap.swap a b t₂) := by
  have hstep : ∀ {u v : Term Atom}, BetaStep u v →
      BetaStepAlpha (Swap.swap a b u) (Swap.swap a b v) := by
    intro u v huv
    induction huv with
    | beta =>
      rename_i f N
      refine ⟨.app (.lam (Swap.swap a b f)) (Swap.swap a b N),
        subst (Swap.swap a b f.body) (Swap.swap a b f.atom) (Swap.swap a b N),
        AlphaEquiv.refl _, BetaStep.beta, (subst_equivariant a b f.body f.atom N).symm⟩
    | appL _ ih =>
      rcases ih with ⟨u₁, u₂, h1, hs, h2⟩
      exact ⟨.app u₁ _, .app u₂ _, AlphaEquiv.xi h1 (AlphaEquiv.refl _), BetaStep.appL hs,
        AlphaEquiv.xi h2 (AlphaEquiv.refl _)⟩
    | appR _ ih =>
      rcases ih with ⟨u₁, u₂, h1, hs, h2⟩
      exact ⟨.app _ u₁, .app _ u₂, AlphaEquiv.xi (AlphaEquiv.refl _) h1, BetaStep.appR hs,
        AlphaEquiv.xi (AlphaEquiv.refl _) h2⟩
    | lam _ ih =>
      rename_i c _ _ _
      exact BetaStepAlpha.lam (Swap.swap a b c) ih
  rcases h with ⟨u₁, u₂, h1, hs, h2⟩
  exact (hstep hs).congr (h1.swap a b) (h2.swap a b)

/-- Takahashi parallel reduction on nominal λ-terms, absorbing α-equivalence cleanly. -/
inductive ParRed {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Term Atom → Term Atom → Prop where
  /-- Variables reduce to themselves. -/
  | var {x : Atom} : ParRed (.var x) (.var x)
  /-- Parallel reduction in both parts of an application. -/
  | app {L L' M M' : Term Atom} :
      ParRed L L' → ParRed M M' → ParRed (.app L M) (.app L' M')
  /-- Parallel reduction under a λ-abstraction, quantified over co-finitely many atoms. -/
  | lam {f g : Abs Atom (Term Atom)} (s : Finset Atom) :
      (∀ z, z ∉ s → ParRed (conc f z) (conc g z)) → ParRed (.lam f) (.lam g)
  /-- Parallel β-contraction (up to α-equivalence on the result). -/
  | beta {f g : Abs Atom (Term Atom)} {N N' R : Term Atom} (s : Finset Atom) :
      (∀ z, z ∉ s → ParRed (conc f z) (conc g z)) →
      ParRed N N' →
      AlphaEquiv (subst g.body g.atom N') R →
      ParRed (.app (.lam f) N) R

/-- Every α-equivalence is a parallel reduction step. -/
theorem ParRed.of_alphaEquiv {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : AlphaEquiv t₁ t₂) : ParRed t₁ t₂ := by
  induction h with
  | nu => exact ParRed.var
  | xi _ _ ihL ihM => exact ParRed.app ihL ihM
  | zeta s _ ih => exact ParRed.lam s ih

/-- Reflexivity of `ParRed`. -/
theorem ParRed.refl {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] (t : Term Atom) :
    ParRed t t :=
  ParRed.of_alphaEquiv (AlphaEquiv.refl t)

/-- Equivariance of `ParRed`. -/
theorem ParRed.swap {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a b : Atom) {t₁ t₂ : Term Atom} (h : ParRed t₁ t₂) :
    ParRed (Swap.swap a b t₁) (Swap.swap a b t₂) := by
  induction h with
  | var => exact ParRed.var
  | app _ _ ihL ihM => exact ParRed.app ihL ihM
  | lam s _ ih =>
    refine ParRed.lam (s.image (Equiv.swap a b)) fun y hy ↦ ?_
    have hy' : Equiv.swap a b y ∉ s := fun hmem ↦
      hy (Finset.mem_image.mpr ⟨Equiv.swap a b y, hmem, Equiv.swap_apply_self a b y⟩)
    have hstep := ih (Equiv.swap a b y) hy'
    rw [conc_equivariant, conc_equivariant, swap_atom_eq, Equiv.swap_apply_self] at hstep
    exact hstep
  | beta s _ _ hR ihf ihN =>
    rename_i f g N N' R _ _
    refine ParRed.beta (f := Swap.swap a b f) (g := Swap.swap a b g)
      (s.image (Equiv.swap a b)) (fun y hy ↦ ?_) ihN ?_
    · have hy' : Equiv.swap a b y ∉ s := fun hmem ↦
        hy (Finset.mem_image.mpr ⟨Equiv.swap a b y, hmem, Equiv.swap_apply_self a b y⟩)
      have hstep := ihf (Equiv.swap a b y) hy'
      rw [conc_equivariant, conc_equivariant, swap_atom_eq, Equiv.swap_apply_self] at hstep
      exact hstep
    · exact (subst_equivariant a b g.body g.atom N').symm.trans (hR.swap a b)

/-- `ParRed` is closed under α-equivalence on the right. -/
theorem ParRed.congr_right {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ t₃ : Term Atom} (h₁ : ParRed t₁ t₂) (h₂ : AlphaEquiv t₂ t₃) : ParRed t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | var =>
    cases h₂
    exact ParRed.var
  | app _ _ ihL ihM =>
    cases h₂ with
    | xi hL hM => exact ParRed.app (ihL hL) (ihM hM)
  | lam s _ ih =>
    cases h₂ with
    | zeta s₂ h₂' =>
      refine ParRed.lam (s ∪ s₂) fun z hz ↦ ?_
      rw [Finset.mem_union] at hz
      push Not at hz
      exact ih z hz.1 (h₂' z hz.2)
  | beta s hf hN hR _ _ =>
    exact ParRed.beta s hf hN (hR.trans h₂)

/-- `ParRed` is closed under α-equivalence on the left. -/
theorem ParRed.congr_left {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₀ t₁ t₂ : Term Atom} (h₀ : AlphaEquiv t₀ t₁) (h₁ : ParRed t₁ t₂) : ParRed t₀ t₂ := by
  induction h₁ generalizing t₀ with
  | var =>
    cases h₀
    exact ParRed.var
  | app _ _ ihL ihM =>
    cases h₀ with
    | xi hL hM => exact ParRed.app (ihL hL) (ihM hM)
  | lam s _ ih =>
    cases h₀ with
    | zeta s₀ h₀' =>
      refine ParRed.lam (s₀ ∪ s) fun z hz ↦ ?_
      rw [Finset.mem_union] at hz
      push Not at hz
      exact ih z hz.2 (h₀' z hz.1)
  | beta s _ _ hR ihf ihN =>
    cases h₀ with
    | xi hL hN₀ =>
      cases hL with
      | zeta s₀ h₀' =>
        refine ParRed.beta (s₀ ∪ s) (fun z hz ↦ ?_) (ihN hN₀) hR
        rw [Finset.mem_union] at hz
        push Not at hz
        exact ihf z hz.2 (h₀' z hz.1)

/-- **Substitution Lemma for `ParRed`**: parallel reduction is preserved by substitution. -/
theorem ParRed.subst {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {M M' N N' : Term Atom} {a : Atom}
    (hM : ParRed M M') (hN : ParRed N N') :
    ParRed (Papers.arxiv_2603_03968.subst M a N) (Papers.arxiv_2603_03968.subst M' a N') := by
  suffices h : ∀ (n : ℕ) (u u' : Term Atom), u.size ≤ n →
      ParRed u u' → ParRed (Papers.arxiv_2603_03968.subst u a N)
        (Papers.arxiv_2603_03968.subst u' a N') from
    h M.size M M' (le_refl _) hM
  intro n
  induction n with
  | zero =>
    intro u _ hu _
    cases u <;> simp at hu
  | succ n ih =>
    intro u u' hu huu'
    cases huu' with
    | var =>
      rename_i x
      simp only [subst_var]
      split_ifs
      · exact hN
      · exact ParRed.var
    | app hL hP =>
      simp only [Term.size_app] at hu
      simp only [subst_app]
      exact ParRed.app (ih _ _ (by omega) hL) (ih _ _ (by omega) hP)
    | lam s hf =>
      rename_i f g
      simp only [Term.size_lam] at hu
      let z := Cslib.HasFresh.fresh
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N ∪
          FinitelySupported.supp (Atom := Atom) N'))
      have hz := Cslib.HasFresh.fresh_notMem
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N ∪
          FinitelySupported.supp (Atom := Atom) N'))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨hza, ⟨⟨⟨hzs, hzf⟩, hzg⟩, hzN⟩, hzN'⟩
      have h1 := subst_lam_fresh_supp f a z N hza hzf hzN
      have h2 := subst_lam_fresh_supp g a z N' hza hzg hzN'
      have hbody := ih (conc f z) (conc g z) (by rw [size_conc]; omega) (hf z hzs)
      have hmid : ParRed (.lam ⟨z, Papers.arxiv_2603_03968.subst (conc f z) a N⟩)
          (.lam ⟨z, Papers.arxiv_2603_03968.subst (conc g z) a N'⟩) :=
        ParRed.lam ∅ fun w _ ↦ hbody.swap w z
      exact (hmid.congr_left h1).congr_right h2.symm
    | @beta f g P P' R s hf hP hR =>
      simp only [Term.size_app, Term.size_lam] at hu
      let z := Cslib.HasFresh.fresh
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N ∪
          FinitelySupported.supp (Atom := Atom) N'))
      have hz := Cslib.HasFresh.fresh_notMem
        (insert a (s ∪ FinitelySupported.supp (Atom := Atom) f ∪
          FinitelySupported.supp (Atom := Atom) g ∪
          FinitelySupported.supp (Atom := Atom) N ∪
          FinitelySupported.supp (Atom := Atom) N'))
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
      rcases hz with ⟨hza, ⟨⟨⟨hzs, hzf⟩, hzg⟩, hzN⟩, hzN'⟩
      have h1 := subst_lam_fresh_supp f a z N hza hzf hzN
      have hbody := ih (conc f z) (conc g z) (by rw [size_conc]; omega) (hf z hzs)
      have harg := ih P P' (by omega) hP
      have hzg_fv : z ∉ (Term.lam g).fv := by
        rcases g with ⟨c, body⟩
        simp only [supp_abs_mk, Finset.mem_insert, not_or] at hzg
        simp only [Term.fv_lam, Finset.mem_erase, not_and]
        intro _ hmem
        exact hzg.2 (fv_subset_supp body hmem)
      have hzN'_fv : z ∉ N'.fv := fun h ↦ hzN' (fv_subset_supp N' h)
      have hcomm : AlphaEquiv
          (Papers.arxiv_2603_03968.subst
            (Papers.arxiv_2603_03968.subst (conc g z) a N') z
            (Papers.arxiv_2603_03968.subst P' a N'))
          (Papers.arxiv_2603_03968.subst u' a N') := by
        have hstep1 := (subst_comm (conc g z) P' N' hza hzN'_fv).symm
        have hstep2 := subst_congr (a := a) (subst_conc_of_notMem_fv (N := P') hzg_fv)
          (AlphaEquiv.refl N')
        have hstep3 := subst_congr (a := a) hR (AlphaEquiv.refl N')
        exact hstep1.trans (hstep2.trans hstep3)
      have hbeta : ParRed
          (.app (.lam ⟨z, Papers.arxiv_2603_03968.subst (conc f z) a N⟩)
            (Papers.arxiv_2603_03968.subst P a N))
          (Papers.arxiv_2603_03968.subst u' a N') :=
        ParRed.beta (g := ⟨z, Papers.arxiv_2603_03968.subst (conc g z) a N'⟩)
          ∅ (fun w _ ↦ hbody.swap w z) harg hcomm
      rw [subst_app]
      exact hbeta.congr_left (AlphaEquiv.xi h1 (AlphaEquiv.refl _))

/-- Complete development (`t*`) contracting all β-redexes present in `t` simultaneously. -/
@[expose]
def completeDev {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Term Atom → Term Atom
  | .var x => .var x
  | .lam ⟨c, body⟩ => .lam ⟨c, completeDev body⟩
  | .app (.lam ⟨c, body⟩) N => subst (completeDev body) c (completeDev N)
  | .app L M => .app (completeDev L) (completeDev M)

/-- Complete development is equivariant modulo α-equivalence. -/
theorem completeDev_equivariant {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (a b : Atom) (t : Term Atom) :
    AlphaEquiv (Swap.swap a b (completeDev t)) (completeDev (Swap.swap a b t)) := by
  suffices h : ∀ (n : ℕ) (u : Term Atom), u.size ≤ n →
      AlphaEquiv (Swap.swap a b (completeDev u)) (completeDev (Swap.swap a b u)) from
    h t.size t (le_refl _)
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u <;> simp at hu
  | succ n ih =>
    intro u hu
    cases u with
    | var x => exact AlphaEquiv.nu
    | lam f =>
      rcases f with ⟨c, body⟩
      simp only [Term.size_lam] at hu
      exact AlphaEquiv.lam_congr_same (Swap.swap a b c) (ih body (by omega))
    | app L M =>
      simp only [Term.size_app] at hu
      cases L with
      | var x =>
        simp only [completeDev, swap_term_app, swap_term_var]
        exact AlphaEquiv.xi AlphaEquiv.nu (ih M (by omega))
      | app P Q =>
        simp only [completeDev, swap_term_app]
        exact AlphaEquiv.xi (ih (.app P Q) (by omega)) (ih M (by omega))
      | lam f =>
        rcases f with ⟨c, body⟩
        simp only [Term.size_lam] at hu
        simp only [completeDev, swap_term_app, swap_term_lam, swap_abs_mk]
        exact (subst_equivariant a b (completeDev body) c (completeDev M)).trans
          (subst_congr (a := Swap.swap a b c) (ih body (by omega)) (ih M (by omega)))

/-- **Takahashi's Triangle Property**: every parallel reduction `t₁ ⇒ t₂` extends to
`t₂ ⇒ completeDev t₁`. -/
theorem ParRed.triangle {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : ParRed t₁ t₂) :
    ParRed t₂ (completeDev t₁) := by
  induction h with
  | var => exact ParRed.var
  | lam s _ ih =>
    rename_i f g _
    rcases f with ⟨c, body⟩
    refine ParRed.lam s fun z hz ↦ ?_
    have hstep := ih z hz
    have hdev : AlphaEquiv (completeDev (conc ⟨c, body⟩ z))
        (conc ⟨c, completeDev body⟩ z) := by
      simp only [conc_mk]
      exact (completeDev_equivariant z c body).symm
    exact hstep.congr_right hdev
  | app hL _ ihL ihM =>
    rename_i L L' M M' _
    cases L with
    | var x => exact ParRed.app ihL ihM
    | app P Q => exact ParRed.app ihL ihM
    | lam f =>
      rcases f with ⟨c, body⟩
      cases hL with
      | lam _ _ =>
        rename_i g _ _
        cases ihL with
        | lam s' hfg =>
          exact ParRed.beta s' hfg ihM (AlphaEquiv.refl _)
  | beta s _ _ hR ihf ihN =>
    rename_i f g N N' R _ _
    rcases f with ⟨c, body⟩
    let z := Cslib.HasFresh.fresh
      (s ∪ (Term.lam g).fv ∪ (Term.lam ⟨c, completeDev body⟩).fv)
    have hz := Cslib.HasFresh.fresh_notMem
      (s ∪ (Term.lam g).fv ∪ (Term.lam ⟨c, completeDev body⟩).fv)
    simp only [Finset.mem_union, not_or] at hz
    rcases hz with ⟨⟨hzs, hzg⟩, hzfdev⟩
    have hbody : ParRed (conc g z) (conc ⟨c, completeDev body⟩ z) := by
      have hdev : AlphaEquiv (completeDev (conc ⟨c, body⟩ z))
          (conc ⟨c, completeDev body⟩ z) := by
        simp only [conc_mk]
        exact (completeDev_equivariant z c body).symm
      exact (ihf z hzs).congr_right hdev
    have hsub := ParRed.subst (a := z) hbody ihN
    have hL : AlphaEquiv R (Papers.arxiv_2603_03968.subst (conc g z) z N') :=
      hR.symm.trans (subst_conc_of_notMem_fv hzg).symm
    have hR' : AlphaEquiv
        (Papers.arxiv_2603_03968.subst (conc ⟨c, completeDev body⟩ z) z (completeDev N))
        (completeDev (.app (.lam ⟨c, body⟩) N)) :=
      subst_conc_of_notMem_fv hzfdev
    exact (hsub.congr_left hL).congr_right hR'

/-- **Diamond Property for `ParRed`**. -/
theorem parRed_diamond (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.Diamond (ParRed (Atom := Atom)) := by
  intro t t₁ t₂ h₁ h₂
  exact ⟨completeDev t, h₁.triangle, h₂.triangle⟩

/-- **Confluence of `ParRed`** (via `Cslib`'s `Relation.Diamond.to_confluent`). -/
theorem parRed_confluent (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.Confluent (ParRed (Atom := Atom)) :=
  Relation.Diamond.to_confluent (parRed_diamond Atom)

/-- Every single-step `BetaStep` is a `ParRed` step. -/
theorem BetaStep.to_parRed {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : BetaStep t₁ t₂) : ParRed t₁ t₂ := by
  induction h with
  | beta => exact ParRed.beta ∅ (fun _ _ ↦ ParRed.refl _) (ParRed.refl _) (AlphaEquiv.refl _)
  | appL _ ih => exact ParRed.app ih (ParRed.refl _)
  | appR _ ih => exact ParRed.app (ParRed.refl _) ih
  | lam _ ih => exact ParRed.lam ∅ fun z _ ↦ ih.swap z _

/-- Every `BetaOrAlpha` step is a `ParRed` step. -/
theorem BetaOrAlpha.to_parRed {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : BetaOrAlpha t₁ t₂) : ParRed t₁ t₂ := by
  rcases h with ⟨u₁, u₂, h1, hs, h2⟩ | hα
  · exact (hs.to_parRed.congr_left h1).congr_right h2
  · exact ParRed.of_alphaEquiv hα

private theorem betaMultiAlpha_appL {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {L L' M : Term Atom} (h : BetaMultiAlpha L L') :
    BetaMultiAlpha (.app L M) (.app L' M) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    rcases hstep with ⟨u₁, u₂, h1, hs, h2⟩ | hα
    · exact Or.inl ⟨.app u₁ M, .app u₂ M, AlphaEquiv.xi h1 (AlphaEquiv.refl M),
        BetaStep.appL hs, AlphaEquiv.xi h2 (AlphaEquiv.refl M)⟩
    · exact Or.inr (AlphaEquiv.xi hα (AlphaEquiv.refl M))

private theorem betaMultiAlpha_appR {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {L M M' : Term Atom} (h : BetaMultiAlpha M M') :
    BetaMultiAlpha (.app L M) (.app L M') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    rcases hstep with ⟨u₁, u₂, h1, hs, h2⟩ | hα
    · exact Or.inl ⟨.app L u₁, .app L u₂, AlphaEquiv.xi (AlphaEquiv.refl L) h1,
        BetaStep.appR hs, AlphaEquiv.xi (AlphaEquiv.refl L) h2⟩
    · exact Or.inr (AlphaEquiv.xi (AlphaEquiv.refl L) hα)

private theorem betaMultiAlpha_lam_same {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    (c : Atom) {M M' : Term Atom} (h : BetaMultiAlpha M M') :
    BetaMultiAlpha (.lam ⟨c, M⟩) (.lam ⟨c, M'⟩) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    rcases hstep with hβ | hα
    · exact Or.inl (BetaStepAlpha.lam c hβ)
    · exact Or.inr (AlphaEquiv.lam_congr_same c hα)

/-- Every `ParRed` step decomposes into `BetaMultiAlpha`. -/
theorem ParRed.to_betaMultiAlpha {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom]
    {t₁ t₂ : Term Atom} (h : ParRed t₁ t₂) : BetaMultiAlpha t₁ t₂ := by
  induction h with
  | var => exact Relation.ReflTransGen.refl
  | app _ _ ihL ihM =>
    exact (betaMultiAlpha_appL ihL).trans (betaMultiAlpha_appR ihM)
  | lam s _ ih =>
    rename_i f g _
    rcases f with ⟨a, M⟩
    rcases g with ⟨b, N⟩
    let z := Cslib.HasFresh.fresh (s ∪ M.fv ∪ N.fv)
    have hz := Cslib.HasFresh.fresh_notMem (s ∪ M.fv ∪ N.fv)
    simp only [Finset.mem_union, not_or] at hz
    rcases hz with ⟨⟨hzs, hzM⟩, hzN⟩
    have h1 : BetaMultiAlpha (.lam ⟨a, M⟩) (.lam ⟨z, conc ⟨a, M⟩ z⟩) :=
      Relation.ReflTransGen.single (Or.inr (AlphaEquiv.lam_swap_fresh hzM))
    have h2 : BetaMultiAlpha (.lam ⟨z, conc ⟨a, M⟩ z⟩) (.lam ⟨z, conc ⟨b, N⟩ z⟩) :=
      betaMultiAlpha_lam_same z (ih z hzs)
    have h3 : BetaMultiAlpha (.lam ⟨z, conc ⟨b, N⟩ z⟩) (.lam ⟨b, N⟩) :=
      Relation.ReflTransGen.single (Or.inr (AlphaEquiv.lam_swap_fresh hzN).symm)
    exact (h1.trans h2).trans h3
  | beta s _ _ hR ihf ihN =>
    rename_i f g N N' R _ _
    rcases f with ⟨a, M⟩
    rcases g with ⟨b, M'⟩
    let z := Cslib.HasFresh.fresh (s ∪ M.fv ∪ M'.fv)
    have hz := Cslib.HasFresh.fresh_notMem (s ∪ M.fv ∪ M'.fv)
    simp only [Finset.mem_union, not_or] at hz
    rcases hz with ⟨⟨hzs, hzM⟩, hzM'⟩
    have hlam : BetaMultiAlpha (.lam ⟨a, M⟩) (.lam ⟨b, M'⟩) := by
      have h1 : BetaMultiAlpha (.lam ⟨a, M⟩) (.lam ⟨z, conc ⟨a, M⟩ z⟩) :=
        Relation.ReflTransGen.single (Or.inr (AlphaEquiv.lam_swap_fresh hzM))
      have h2 : BetaMultiAlpha (.lam ⟨z, conc ⟨a, M⟩ z⟩) (.lam ⟨z, conc ⟨b, M'⟩ z⟩) :=
        betaMultiAlpha_lam_same z (ihf z hzs)
      have h3 : BetaMultiAlpha (.lam ⟨z, conc ⟨b, M'⟩ z⟩) (.lam ⟨b, M'⟩) :=
        Relation.ReflTransGen.single (Or.inr (AlphaEquiv.lam_swap_fresh hzM').symm)
      exact (h1.trans h2).trans h3
    have happ : BetaMultiAlpha (.app (.lam ⟨a, M⟩) N) (.app (.lam ⟨b, M'⟩) N') :=
      (betaMultiAlpha_appL hlam).trans (betaMultiAlpha_appR ihN)
    have hstep : BetaOrAlpha (.app (.lam ⟨b, M'⟩) N') R :=
      Or.inl ⟨.app (.lam ⟨b, M'⟩) N', Papers.arxiv_2603_03968.subst M' b N',
        AlphaEquiv.refl _, BetaStep.beta, hR⟩
    exact happ.tail hstep

/-- Exact coincidence of reflexive-transitive closures:
`BetaMultiAlpha t₁ t₂ ↔ Relation.ReflTransGen ParRed t₁ t₂`. -/
theorem betaMultiAlpha_iff_reflTransGen_parRed {Atom : Type u} [DecidableEq Atom]
    [Cslib.HasFresh Atom] (t₁ t₂ : Term Atom) :
    BetaMultiAlpha t₁ t₂ ↔ Relation.ReflTransGen ParRed t₁ t₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail hstep.to_parRed
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.trans hstep.to_betaMultiAlpha

/-- **Full β-Confluence modulo α-equivalence** (`main.tex`,
lines 1748–1750): `BetaOrAlpha` is confluent. -/
theorem betaOrAlpha_confluent (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.Confluent (BetaOrAlpha (Atom := Atom)) := by
  intro t t₁ t₂ h₁ h₂
  have hp₁ := (betaMultiAlpha_iff_reflTransGen_parRed t t₁).mp h₁
  have hp₂ := (betaMultiAlpha_iff_reflTransGen_parRed t t₂).mp h₂
  rcases parRed_confluent Atom hp₁ hp₂ with ⟨t₃, h13, h23⟩
  exact ⟨t₃, (betaMultiAlpha_iff_reflTransGen_parRed t₁ t₃).mpr h13,
    (betaMultiAlpha_iff_reflTransGen_parRed t₂ t₃).mpr h23⟩

/-- **Church–Rosser Theorem modulo α-equivalence**. -/
theorem betaOrAlpha_churchRosser (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.ChurchRosser (BetaOrAlpha (Atom := Atom)) :=
  (Relation.confluent_iff_churchRosser (r := BetaOrAlpha (Atom := Atom))).mp
    (betaOrAlpha_confluent Atom)

/-- Full single-step β-reduction descended to α-equivalence classes `QuotTerm Atom`. -/
def QuotBetaStep {Atom : Type u} [DecidableEq Atom] [Cslib.HasFresh Atom] :
    QuotTerm Atom → QuotTerm Atom → Prop :=
  Quotient.lift₂ BetaStepAlpha fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h.congr h₁.symm h₂, fun h ↦ h.congr h₁ h₂.symm⟩

private theorem quotBetaStep_reflTransGen_iff {Atom : Type u} [DecidableEq Atom]
    [Cslib.HasFresh Atom] (t₁ t₂ : Term Atom) :
    Relation.ReflTransGen QuotBetaStep
      (Quotient.mk (instSetoidTerm (Atom := Atom)) t₁)
      (Quotient.mk (instSetoidTerm (Atom := Atom)) t₂) ↔
      BetaMultiAlpha t₁ t₂ := by
  constructor
  · intro h
    generalize hq₁ : Quotient.mk (instSetoidTerm (Atom := Atom)) t₁ = q₁ at h
    generalize hq₂ : Quotient.mk (instSetoidTerm (Atom := Atom)) t₂ = q₂ at h
    induction h generalizing t₁ t₂ with
    | refl =>
      have hα : AlphaEquiv t₁ t₂ := Quotient.exact (hq₁.trans hq₂.symm)
      exact Relation.ReflTransGen.single (Or.inr hα)
    | @tail qm qn _ hstep ih =>
      refine Quotient.inductionOn qm (fun m ih hstep ↦ ?_) ih hstep
      subst hq₂
      have hm : BetaMultiAlpha t₁ m := ih t₁ m hq₁ rfl
      have hβ : BetaStepAlpha m t₂ := hstep
      exact hm.tail (Or.inl hβ)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with hβ | hα
      · exact ih.tail hβ
      · have hq : Quotient.mk (instSetoidTerm (Atom := Atom)) _ =
            Quotient.mk (instSetoidTerm (Atom := Atom)) _ := Quotient.sound hα
        rwa [hq] at ih

/-- **Full β-Confluence on α-equivalence classes `QuotTerm Atom`**. -/
theorem quotBetaStep_confluent (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.Confluent (QuotBetaStep (Atom := Atom)) := by
  intro q q₁ q₂ h₁ h₂
  refine Quotient.inductionOn₃ q q₁ q₂ (fun t t₁ t₂ h₁ h₂ ↦ ?_) h₁ h₂
  have hm₁ := (quotBetaStep_reflTransGen_iff t t₁).mp h₁
  have hm₂ := (quotBetaStep_reflTransGen_iff t t₂).mp h₂
  rcases betaOrAlpha_confluent Atom hm₁ hm₂ with ⟨t₃, h13, h23⟩
  exact ⟨Quotient.mk (instSetoidTerm (Atom := Atom)) t₃,
    (quotBetaStep_reflTransGen_iff t₁ t₃).mpr h13,
    (quotBetaStep_reflTransGen_iff t₂ t₃).mpr h23⟩

/-- **Church–Rosser Theorem on α-equivalence classes `QuotTerm Atom`**. -/
theorem quotBetaStep_churchRosser (Atom : Type u) [DecidableEq Atom] [Cslib.HasFresh Atom] :
    Relation.ChurchRosser (QuotBetaStep (Atom := Atom)) :=
  (Relation.confluent_iff_churchRosser (r := QuotBetaStep (Atom := Atom))).mp
    (quotBetaStep_confluent Atom)

/-! ## Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete intended-domain witness on `Atom = ℕ`: standard combinators `I`, `K`, and `ω`,
non-trivial α-equivalence (`λ0. λ1. 0 · 1 ≈ λ2. λ3. 2 · 3`), genuine capture-avoiding substitution
(`(λ0. 0 · 1)[1 := 0] ≈ λ2. 2 · 0` and not `λ0. 0 · 0`), and a call-by-value β-step
`(K · I) → (λ1. I)`. -/
theorem nominal_lambda_nonvacuity_witness :
    let combI : Term ℕ := Term.lamAbs 0 (.var 0)
    let combK : Term ℕ := Term.lamAbs 0 (Term.lamAbs 1 (.var 0))
    let appLam1 : Term ℕ := Term.lamAbs 0 (Term.lamAbs 1 (.app (.var 0) (.var 1)))
    let appLam2 : Term ℕ := Term.lamAbs 2 (Term.lamAbs 3 (.app (.var 2) (.var 3)))
    let capSrc : Term ℕ := Term.lamAbs 0 (.app (.var 0) (.var 1))
    let capExpected : Term ℕ := Term.lamAbs 2 (.app (.var 2) (.var 0))
    let capWrong : Term ℕ := Term.lamAbs 0 (.app (.var 0) (.var 0))
    AlphaEquiv appLam1 appLam2 ∧
    AlphaEquiv (subst capSrc 1 (.var 0)) capExpected ∧
    ¬ AlphaEquiv (subst capSrc 1 (.var 0)) capWrong ∧
    (∃ t', CBVStep (.app combK combI) t' ∧ AlphaEquiv t' (Term.lamAbs 1 combI)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Non-trivial α-equivalence `λ0. λ1. 0 · 1 ≈ λ2. λ3. 2 · 3`
    have h1 : AlphaEquiv (Term.lamAbs 0 (Term.lamAbs 1 (.app (.var 0) (.var 1))))
        (Term.lamAbs 2 (Swap.swap 2 0 (Term.lamAbs 1 (.app (.var 0) (.var 1))))) :=
      AlphaEquiv.lam_swap_fresh (by decide)
    have hinner : AlphaEquiv (Term.lamAbs 1 (.app (.var 2) (.var 1)))
        (Term.lamAbs 3 (Swap.swap 3 1 (.app (.var 2) (.var 1)))) :=
      AlphaEquiv.lam_swap_fresh (by decide)
    have hinner' : AlphaEquiv (Term.lamAbs 1 (.app (.var 2) (.var 1)))
        (Term.lamAbs 3 (.app (.var 2) (.var 3))) := by
      simpa [Equiv.swap_apply_def] using hinner
    have h1' : AlphaEquiv (Term.lamAbs 0 (Term.lamAbs 1 (.app (.var 0) (.var 1))))
        (Term.lamAbs 2 (Term.lamAbs 1 (.app (.var 2) (.var 1)))) := by
      simpa [Equiv.swap_apply_def] using h1
    exact h1'.trans (AlphaEquiv.lam_congr_same 2 hinner')
  · -- Capture-avoiding substitution `(λ0. 0 · 1)[1 := 0] ≈ λ2. 2 · 0`
    have hsub := subst_lam_fresh (f := ⟨0, .app (.var 0) (.var 1)⟩) 1 2 (.var 0)
      (by decide) (by decide) (by decide)
    simpa [conc_mk, Equiv.swap_apply_def] using hsub
  · -- Capturing result `λ0. 0 · 0` is NOT α-equivalent (free variables differ: `{0}` vs `∅`)
    intro hbad
    have hfv := hbad.fv_eq
    have hfv_lhs : (subst (Term.lamAbs 0 (.app (.var 0) (.var 1))) 1 (.var 0)).fv = {0} := by
      rw [fv_subst]
      decide
    have hfv_rhs : (Term.lamAbs 0 (.app (.var 0) (.var 0))).fv = ∅ := by decide
    rw [hfv_lhs, hfv_rhs] at hfv
    exact Finset.singleton_ne_empty (0 : ℕ) hfv
  · -- Call-by-value β-step `K · I → (λ1. I)`
    refine ⟨subst (Term.lamAbs 1 (.var 0)) 0 (Term.lamAbs 0 (.var 0)),
      CBVStep.beta (IsValue.lam _), ?_⟩
    have hsub := subst_lam_of_notMem (c := 1) (a := 0) (M := .var 0)
      (N := Term.lamAbs 0 (.var 0)) (by decide) (by decide)
    simpa using hsub

end Papers.arxiv_2603_03968
