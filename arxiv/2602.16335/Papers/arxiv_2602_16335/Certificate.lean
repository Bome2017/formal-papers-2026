module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ratschan, Anggha Nugraha, Mikoláš
   Janota, Marek Dančo, "Inductive Satisfiability Certification for Universal Quantifiers and
   Uninterpreted Function Symbols", arXiv:2602.16335, https://arxiv.org/abs/2602.16335. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.RelClasses
public import Mathlib.Order.SetNotation

import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.WellFounded

/-!
# Satisfiability Certificates for Universal Formulas with Uninterpreted Functions

This module formalizes Section 5 (`sec:certificate`) of Stefan Ratschan, Anggha Nugraha,
Mikoláš Janota, and Marek Dančo, *Inductive Satisfiability Certification for Universal Quantifiers
and Uninterpreted Function Symbols* (`arXiv:2602.16335`).

## Main definitions

- `BgSig`: canonical background theory signature on domain sort `D` and codomain sort `D'`.
- `DomTerm`, `CodTerm`, `QFFormula`, `UniversalFormula`: two-sorted first-order syntax for formulas
  `F ∧ ∀ x̄. Q` where uninterpreted function arguments contain no uninterpreted function symbols of
  non-zero arity (`main.tex:282-285`, `394-397`).
- `Cell`: ground cells `c` and `f(n₁, …, nₖ)` (`def:cell`, `main.tex:402-404`).
- `Interp`, `CellInterp`: full interpretations and partial cell interpretations with compatibility
  and satisfaction (`main.tex:408-413`).
- `PreSatCert`: pre-satisfiability certificate (`def:pre-sat-cert`, `main.tex:419-427`).
- `relevantCells`: relevant cell set `Γ_{I,z}(φ)` (`main.tex:431-434`).
- `SatCert`: satisfiability certificate (`def:certificate`, `main.tex:438-451`).
- `ConstructiveSatCert`, `ConstructiveSatCert.val`: constructive propagators and recursive model
  evaluation function `val(u)` (`main.tex:511-528`).

## Main results

- `SatCert.inst_lt_of_mem_relevant`: recursive monotonicity along `≺`
  (Property 1 / `prop:recmonot`, `main.tex:531-534`).
- `SatCert.valCallRel_wellFounded`: termination of the recursive evaluation function `val`
  (Property 2, `main.tex:537-539`).
- `ConstructiveSatCert.val_eq_of_mem_dom`, `ConstructiveSatCert.val_eq_default`,
  `ConstructiveSatCert.val_eq_propFn`, `ConstructiveSatCert.val_satisfies`: defining recursion and
  model soundness of `val`.
- `satCert_implies_satisfiable`: every universal formula admitting a satisfiability certificate is
  satisfiable (Theorem 1 / `thm:certThenSat`, `main.tex:494-496`).
-/

public section

namespace Papers.arxiv_2602_16335

universe u w uC uF

/-! ### Two-sorted first-order syntax and semantics -/

/-- Canonical background theory signature with interpreted functions and relations over domain
sort `D` and codomain sort `D'`. -/
structure BgSig (D D' : Type u) where
  /-- Interpreted `n`-ary function symbols on the domain sort `D`. -/
  domFunc : ℕ → Type w
  /-- Canonical interpretation of domain function symbols. -/
  evalDomFunc : ∀ {n : ℕ}, domFunc n → (Fin n → D) → D
  /-- Interpreted function symbols taking `n` domain arguments and `r` codomain arguments to
  `D'`. -/
  codFunc : ℕ → ℕ → Type w
  /-- Canonical interpretation of codomain function symbols. -/
  evalCodFunc : ∀ {n r : ℕ}, codFunc n r → (Fin n → D) → (Fin r → D') → D'
  /-- Interpreted relation symbols taking `n` domain arguments and `r` codomain arguments. -/
  rel : ℕ → ℕ → Type w
  /-- Canonical interpretation of relation symbols. -/
  evalRel : ∀ {n r : ℕ}, rel n r → (Fin n → D) → (Fin r → D') → Prop

/-- Domain-sorted terms with `m` quantified variables; arguments of uninterpreted functions belong
to this sort and therefore contain no uninterpreted function symbols of non-zero arity. -/
inductive DomTerm {D D' : Type u} (bg : BgSig.{u, w} D D') (C : Type uC) (m : ℕ) where
  /-- Quantified variable `x_i`. -/
  | var (i : Fin m) : DomTerm bg C m
  /-- Interpreted constant `d̂` denoting `d ∈ D`. -/
  | lit (d : D) : DomTerm bg C m
  /-- Uninterpreted domain-sorted constant symbol. -/
  | const (c : C) : DomTerm bg C m
  /-- Application of an interpreted background domain function symbol. -/
  | bgFunc {n : ℕ} (g : bg.domFunc n) (ts : Fin n → DomTerm bg C m) : DomTerm bg C m

/-- Codomain-sorted terms with `m` quantified variables; uninterpreted function symbols take
domain-sorted argument terms only. -/
inductive CodTerm {D D' : Type u} (bg : BgSig.{u, w} D D') (C : Type uC) (F : ℕ → Type uF)
    (m : ℕ) where
  /-- Interpreted constant denoting `d' ∈ D'`. -/
  | lit (d' : D') : CodTerm bg C F m
  /-- Application `f(t₁, …, tₖ)` of a `k`-ary uninterpreted function symbol. -/
  | ufApp {k : ℕ} (f : F k) (ts : Fin k → DomTerm bg C m) : CodTerm bg C F m
  /-- Application of an interpreted background codomain function symbol. -/
  | bgFunc {n r : ℕ} (g : bg.codFunc n r) (ds : Fin n → DomTerm bg C m)
      (cs : Fin r → CodTerm bg C F m) : CodTerm bg C F m

/-- Quantifier-free two-sorted first-order formulas with `m` free variables. -/
inductive QFFormula {D D' : Type u} (bg : BgSig.{u, w} D D') (C : Type uC) (F : ℕ → Type uF)
    (m : ℕ) where
  /-- Logical falsehood `⊥`. -/
  | falsum : QFFormula bg C F m
  /-- Logical truth `⊤`. -/
  | verum : QFFormula bg C F m
  /-- Equality on the domain sort. -/
  | eqDom (t₁ t₂ : DomTerm bg C m) : QFFormula bg C F m
  /-- Equality on the codomain sort. -/
  | eqCod (t₁ t₂ : CodTerm bg C F m) : QFFormula bg C F m
  /-- Interpreted background relation applied to domain and codomain terms. -/
  | rel {n r : ℕ} (R : bg.rel n r) (ds : Fin n → DomTerm bg C m)
      (cs : Fin r → CodTerm bg C F m) : QFFormula bg C F m
  /-- Negation `¬ φ`. -/
  | not (φ : QFFormula bg C F m) : QFFormula bg C F m
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : QFFormula bg C F m) : QFFormula bg C F m
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : QFFormula bg C F m) : QFFormula bg C F m
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : QFFormula bg C F m) : QFFormula bg C F m

/-- Formula of the form `F ∧ ∀ x̄. Q` (`eq:main-fragment`, `main.tex:282-285`), where `ground`
is quantifier-free and closed and `body` is quantifier-free in `m` universally quantified
variables. -/
@[ext]
structure UniversalFormula {D D' : Type u} (bg : BgSig.{u, w} D D') (C : Type uC)
    (F : ℕ → Type uF) (m : ℕ) where
  /-- Quantifier-free ground part `F`. -/
  ground : QFFormula bg C F 0
  /-- Quantifier-free universally quantified body `Q`. -/
  body : QFFormula bg C F m

/-! ### Cells and interpretations -/

/-- A cell (`def:cell`, `main.tex:402-404`): either an uninterpreted domain constant `c` or a
ground application `f(n₁, …, nₖ)` with `nᵢ ∈ D`. -/
inductive Cell (D : Type u) (C : Type uC) (F : ℕ → Type uF) where
  /-- Zero-ary domain-sorted uninterpreted constant cell `c`. -/
  | const (c : C) : Cell D C F
  /-- Ground function-application cell `f(n₁, …, nₖ)`. -/
  | app {k : ℕ} (f : F k) (args : Fin k → D) : Cell D C F

/-- Value sort associated with a cell (`D` for domain constants, `D'` for function applications). -/
@[expose] def Cell.Val (D D' : Type u) {C : Type uC} {F : ℕ → Type uF} :
    Cell D C F → Type u
  | .const _ => D
  | .app _ _ => D'

/-- A full interpretation `ℐ` assigning values to all uninterpreted constants and function
symbols over the canonical background models `(D, D')`. -/
@[ext]
structure Interp (D D' : Type u) (C : Type uC) (F : ℕ → Type uF) where
  /-- Value of each uninterpreted domain constant. -/
  evalConst : C → D
  /-- Interpretation of each `k`-ary uninterpreted function symbol. -/
  evalFun : ∀ {k : ℕ}, F k → (Fin k → D) → D'

/-- Evaluate a full interpretation `ℐ` on a cell `u`. -/
@[expose] def Interp.evalCell {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (ℐ : Interp D D' C F) : (u : Cell D C F) → u.Val D D'
  | .const c => ℐ.evalConst c
  | .app f args => ℐ.evalFun f args

@[simp]
theorem Interp.evalCell_const {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (ℐ : Interp D D' C F) (c : C) : ℐ.evalCell (.const c) = ℐ.evalConst c :=
  rfl

@[simp]
theorem Interp.evalCell_app {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (ℐ : Interp D D' C F) {k : ℕ} (f : F k) (args : Fin k → D) :
    ℐ.evalCell (.app f args) = ℐ.evalFun f args :=
  rfl

/-- Construct a full interpretation from a total assignment on all cells. -/
@[expose] def Interp.ofCellFun {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (g : (u : Cell D C F) → u.Val D D') : Interp D D' C F where
  evalConst c := g (.const c)
  evalFun f args := g (.app f args)

@[simp]
theorem Interp.evalCell_ofCellFun {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (g : (u : Cell D C F) → u.Val D D') (u : Cell D C F) :
    (Interp.ofCellFun g).evalCell u = g u := by
  cases u <;> rfl

/-- Evaluate a domain term under full interpretation `ℐ` and variable assignment `z`. -/
def DomTerm.eval {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) : DomTerm bg C m → D
  | .var i => z i
  | .lit d => d
  | .const c => ℐ.evalConst c
  | .bgFunc g ts => bg.evalDomFunc g (fun i ↦ (ts i).eval ℐ z)

@[simp]
theorem DomTerm.eval_var {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (i : Fin m) :
    (DomTerm.var i : DomTerm bg C m).eval ℐ z = z i := by
  simp only [DomTerm.eval]

@[simp]
theorem DomTerm.eval_lit {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (d : D) :
    (DomTerm.lit d : DomTerm bg C m).eval ℐ z = d := by
  simp only [DomTerm.eval]

@[simp]
theorem DomTerm.eval_const {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (c : C) :
    (DomTerm.const c : DomTerm bg C m).eval ℐ z = ℐ.evalConst c := by
  simp only [DomTerm.eval]

@[simp]
theorem DomTerm.eval_bgFunc {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (g : bg.domFunc n)
    (ts : Fin n → DomTerm bg C m) :
    (DomTerm.bgFunc g ts).eval ℐ z = bg.evalDomFunc g (fun i ↦ (ts i).eval ℐ z) := by
  simp only [DomTerm.eval]

/-- Evaluate a codomain term under full interpretation `ℐ` and variable assignment `z`. -/
def CodTerm.eval {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) : CodTerm bg C F m → D'
  | .lit d' => d'
  | .ufApp f ts => ℐ.evalFun f (fun i ↦ (ts i).eval ℐ z)
  | .bgFunc g ds cs =>
      bg.evalCodFunc g (fun i ↦ (ds i).eval ℐ z) (fun j ↦ (cs j).eval ℐ z)

@[simp]
theorem CodTerm.eval_lit {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (d' : D') :
    (CodTerm.lit d' : CodTerm bg C F m).eval ℐ z = d' := by
  simp only [CodTerm.eval]

@[simp]
theorem CodTerm.eval_ufApp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m k : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (f : F k)
    (ts : Fin k → DomTerm bg C m) :
    (CodTerm.ufApp f ts).eval ℐ z = ℐ.evalFun f (fun i ↦ (ts i).eval ℐ z) := by
  simp only [CodTerm.eval]

@[simp]
theorem CodTerm.eval_bgFunc {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (g : bg.codFunc n r)
    (ds : Fin n → DomTerm bg C m) (cs : Fin r → CodTerm bg C F m) :
    (CodTerm.bgFunc g ds cs).eval ℐ z =
      bg.evalCodFunc g (fun i ↦ (ds i).eval ℐ z) (fun j ↦ (cs j).eval ℐ z) := by
  simp only [CodTerm.eval]

/-- Evaluate a quantifier-free formula under full interpretation `ℐ` and variable assignment `z`. -/
def QFFormula.eval {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) : QFFormula bg C F m → Prop
  | .falsum => False
  | .verum => True
  | .eqDom t₁ t₂ => t₁.eval ℐ z = t₂.eval ℐ z
  | .eqCod t₁ t₂ => t₁.eval ℐ z = t₂.eval ℐ z
  | .rel R ds cs => bg.evalRel R (fun i ↦ (ds i).eval ℐ z) (fun j ↦ (cs j).eval ℐ z)
  | .not φ => ¬ φ.eval ℐ z
  | .and φ ψ => φ.eval ℐ z ∧ ψ.eval ℐ z
  | .or φ ψ => φ.eval ℐ z ∨ ψ.eval ℐ z
  | .imp φ ψ => φ.eval ℐ z → ψ.eval ℐ z

@[simp]
theorem QFFormula.eval_falsum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) :
    (QFFormula.falsum : QFFormula bg C F m).eval ℐ z ↔ False := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_verum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) :
    (QFFormula.verum : QFFormula bg C F m).eval ℐ z ↔ True := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_eqDom {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (t₁ t₂ : DomTerm bg C m) :
    (QFFormula.eqDom t₁ t₂).eval ℐ z ↔ t₁.eval ℐ z = t₂.eval ℐ z := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_eqCod {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (t₁ t₂ : CodTerm bg C F m) :
    (QFFormula.eqCod t₁ t₂).eval ℐ z ↔ t₁.eval ℐ z = t₂.eval ℐ z := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_rel {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (R : bg.rel n r)
    (ds : Fin n → DomTerm bg C m) (cs : Fin r → CodTerm bg C F m) :
    (QFFormula.rel R ds cs).eval ℐ z ↔
      bg.evalRel R (fun i ↦ (ds i).eval ℐ z) (fun j ↦ (cs j).eval ℐ z) := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_not {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (φ : QFFormula bg C F m) :
    (QFFormula.not φ).eval ℐ z ↔ ¬ φ.eval ℐ z := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_and {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (φ ψ : QFFormula bg C F m) :
    (QFFormula.and φ ψ).eval ℐ z ↔ φ.eval ℐ z ∧ ψ.eval ℐ z := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_or {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (φ ψ : QFFormula bg C F m) :
    (QFFormula.or φ ψ).eval ℐ z ↔ φ.eval ℐ z ∨ ψ.eval ℐ z := by
  simp only [QFFormula.eval]

@[simp]
theorem QFFormula.eval_imp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D)
    (φ ψ : QFFormula bg C F m) :
    (QFFormula.imp φ ψ).eval ℐ z ↔ (φ.eval ℐ z → ψ.eval ℐ z) := by
  simp only [QFFormula.eval]

/-- Semantics of a universal formula `F ∧ ∀ x̄. Q` under full interpretation `ℐ`. -/
def UniversalFormula.SatisfiedBy {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) (ℐ : Interp D D' C F) : Prop :=
  φ.ground.eval ℐ Fin.elim0 ∧ ∀ z : Fin m → D, φ.body.eval ℐ z

/-- A universal formula `φ` is satisfiable iff some full interpretation `ℐ` satisfies it. -/
def UniversalFormula.IsSatisfiable {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) : Prop :=
  ∃ ℐ : Interp D D' C F, φ.SatisfiedBy ℐ

theorem UniversalFormula.satisfiedBy_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) (ℐ : Interp D D' C F) :
    φ.SatisfiedBy ℐ ↔ φ.ground.eval ℐ Fin.elim0 ∧ ∀ z : Fin m → D, φ.body.eval ℐ z :=
  Iff.rfl

theorem UniversalFormula.isSatisfiable_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) :
    φ.IsSatisfiable ↔ ∃ ℐ : Interp D D' C F, φ.SatisfiedBy ℐ :=
  Iff.rfl

/-! ### Syntactic substitution `s[x̄ ← ẑ]` and symbol/argument extraction -/

/-- Substitute interpreted constants `z : Fin m → D` for all quantified variables in a domain
term (`t[x̄ ← ẑ]`). -/
def DomTerm.subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m : ℕ}
    (z : Fin m → D) : DomTerm bg C m → DomTerm bg C 0
  | .var i => .lit (z i)
  | .lit d => .lit d
  | .const c => .const c
  | .bgFunc g ts => .bgFunc g (fun i ↦ (ts i).subst z)

/-- Substitute interpreted constants `z : Fin m → D` for all quantified variables in a codomain
term. -/
def CodTerm.subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (z : Fin m → D) : CodTerm bg C F m → CodTerm bg C F 0
  | .lit d' => .lit d'
  | .ufApp f ts => .ufApp f (fun i ↦ (ts i).subst z)
  | .bgFunc g ds cs => .bgFunc g (fun i ↦ (ds i).subst z) (fun j ↦ (cs j).subst z)

/-- Substitute interpreted constants `z : Fin m → D` for all quantified variables in a
quantifier-free formula (`Q[x̄ ← ẑ]`). -/
def QFFormula.subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (z : Fin m → D) : QFFormula bg C F m → QFFormula bg C F 0
  | .falsum => .falsum
  | .verum => .verum
  | .eqDom t₁ t₂ => .eqDom (t₁.subst z) (t₂.subst z)
  | .eqCod t₁ t₂ => .eqCod (t₁.subst z) (t₂.subst z)
  | .rel R ds cs => .rel R (fun i ↦ (ds i).subst z) (fun j ↦ (cs j).subst z)
  | .not φ => .not (φ.subst z)
  | .and φ ψ => .and (φ.subst z) (ψ.subst z)
  | .or φ ψ => .or (φ.subst z) (ψ.subst z)
  | .imp φ ψ => .imp (φ.subst z) (ψ.subst z)

@[simp]
theorem DomTerm.eval_subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (t : DomTerm bg C m) :
    (t.subst z).eval ℐ Fin.elim0 = t.eval ℐ z := by
  induction t with
  | var i => simp only [DomTerm.subst, DomTerm.eval_lit, DomTerm.eval_var]
  | lit d => simp only [DomTerm.subst, DomTerm.eval_lit]
  | const c => simp only [DomTerm.subst, DomTerm.eval_const]
  | bgFunc g ts ih =>
    simp only [DomTerm.subst, DomTerm.eval_bgFunc]
    exact congrArg (bg.evalDomFunc g) (funext ih)

@[simp]
theorem CodTerm.eval_subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (t : CodTerm bg C F m) :
    (t.subst z).eval ℐ Fin.elim0 = t.eval ℐ z := by
  induction t with
  | lit d' => simp only [CodTerm.subst, CodTerm.eval_lit]
  | ufApp f ts =>
    simp only [CodTerm.subst, CodTerm.eval_ufApp]
    exact congrArg (ℐ.evalFun f) (funext fun i ↦ DomTerm.eval_subst ℐ z (ts i))
  | bgFunc g ds cs ih =>
    simp only [CodTerm.subst, CodTerm.eval_bgFunc]
    exact congrArg₂ (bg.evalCodFunc g) (funext fun i ↦ DomTerm.eval_subst ℐ z (ds i)) (funext ih)

@[simp]
theorem QFFormula.eval_subst {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (ℐ : Interp D D' C F) (z : Fin m → D) (φ : QFFormula bg C F m) :
    (φ.subst z).eval ℐ Fin.elim0 ↔ φ.eval ℐ z := by
  induction φ with
  | falsum => simp only [QFFormula.subst, QFFormula.eval_falsum]
  | verum => simp only [QFFormula.subst, QFFormula.eval_verum]
  | eqDom t₁ t₂ => simp only [QFFormula.subst, QFFormula.eval_eqDom, DomTerm.eval_subst]
  | eqCod t₁ t₂ => simp only [QFFormula.subst, QFFormula.eval_eqCod, CodTerm.eval_subst]
  | rel R ds cs =>
    simp only [QFFormula.subst, QFFormula.eval_rel]
    have hd : (fun i ↦ ((ds i).subst z).eval ℐ Fin.elim0) = (fun i ↦ (ds i).eval ℐ z) :=
      funext fun i ↦ DomTerm.eval_subst ℐ z (ds i)
    have hc : (fun j ↦ ((cs j).subst z).eval ℐ Fin.elim0) = (fun j ↦ (cs j).eval ℐ z) :=
      funext fun j ↦ CodTerm.eval_subst ℐ z (cs j)
    rw [hd, hc]
  | not φ ih => simp only [QFFormula.subst, QFFormula.eval_not, ih]
  | and φ ψ ihφ ihψ => simp only [QFFormula.subst, QFFormula.eval_and, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [QFFormula.subst, QFFormula.eval_or, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [QFFormula.subst, QFFormula.eval_imp, ihφ, ihψ]

/-- Set of uninterpreted domain constants occurring in a domain term. -/
def DomTerm.consts {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m : ℕ} :
    DomTerm bg C m → Set C
  | .var _ => ∅
  | .lit _ => ∅
  | .const c => {c}
  | .bgFunc _ ts => ⋃ i, (ts i).consts

/-- Set of uninterpreted domain constants occurring in a codomain term. -/
def CodTerm.consts {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} : CodTerm bg C F m → Set C
  | .lit _ => ∅
  | .ufApp _ ts => ⋃ i, (ts i).consts
  | .bgFunc _ ds cs => (⋃ i, (ds i).consts) ∪ (⋃ j, (cs j).consts)

/-- Set of uninterpreted domain constants occurring in a quantifier-free formula. -/
def QFFormula.consts {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} : QFFormula bg C F m → Set C
  | .falsum => ∅
  | .verum => ∅
  | .eqDom t₁ t₂ => t₁.consts ∪ t₂.consts
  | .eqCod t₁ t₂ => t₁.consts ∪ t₂.consts
  | .rel _ ds cs => (⋃ i, (ds i).consts) ∪ (⋃ j, (cs j).consts)
  | .not φ => φ.consts
  | .and φ ψ => φ.consts ∪ ψ.consts
  | .or φ ψ => φ.consts ∪ ψ.consts
  | .imp φ ψ => φ.consts ∪ ψ.consts

/-- Set of uninterpreted function applications `(k, f, ts)` occurring in a codomain term
(`args(t, f)`). -/
def CodTerm.ufApps {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} : CodTerm bg C F m → Set (Σ k : ℕ, F k × (Fin k → DomTerm bg C m))
  | .lit _ => ∅
  | .ufApp f ts => {⟨_, f, ts⟩}
  | .bgFunc _ _ cs => ⋃ j, (cs j).ufApps

/-- Set of uninterpreted function applications `(k, f, ts)` occurring in a quantifier-free formula
(`args(Q, f)`). -/
def QFFormula.ufApps {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} : QFFormula bg C F m → Set (Σ k : ℕ, F k × (Fin k → DomTerm bg C m))
  | .falsum => ∅
  | .verum => ∅
  | .eqDom _ _ => ∅
  | .eqCod t₁ t₂ => t₁.ufApps ∪ t₂.ufApps
  | .rel _ _ cs => ⋃ j, (cs j).ufApps
  | .not φ => φ.ufApps
  | .and φ ψ => φ.ufApps ∪ ψ.ufApps
  | .or φ ψ => φ.ufApps ∪ ψ.ufApps
  | .imp φ ψ => φ.ufApps ∪ ψ.ufApps

@[simp]
theorem QFFormula.ufApps_imp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.imp φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_eqDom {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (t₁ t₂ : DomTerm bg C m) :
    (QFFormula.eqDom (F := F) t₁ t₂).ufApps = ∅ := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_eqCod {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (t₁ t₂ : CodTerm bg C F m) :
    (QFFormula.eqCod t₁ t₂).ufApps = t₁.ufApps ∪ t₂.ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_rel {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (R : bg.rel n r) (ds : Fin n → DomTerm bg C m)
    (cs : Fin r → CodTerm bg C F m) :
    (QFFormula.rel R ds cs).ufApps = ⋃ j, (cs j).ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_not {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : QFFormula bg C F m) :
    (QFFormula.not φ).ufApps = φ.ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_and {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.and φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_or {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.or φ ψ).ufApps = φ.ufApps ∪ ψ.ufApps := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_falsum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} :
    (QFFormula.falsum : QFFormula bg C F m).ufApps = ∅ := by
  simp only [QFFormula.ufApps]

@[simp]
theorem QFFormula.ufApps_verum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} :
    (QFFormula.verum : QFFormula bg C F m).ufApps = ∅ := by
  simp only [QFFormula.ufApps]

@[simp]
theorem CodTerm.ufApps_lit {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (d' : D') :
    (CodTerm.lit d' : CodTerm bg C F m).ufApps = ∅ := by
  simp only [CodTerm.ufApps]

@[simp]
theorem CodTerm.ufApps_ufApp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m k : ℕ} (f : F k) (ts : Fin k → DomTerm bg C m) :
    (CodTerm.ufApp f ts : CodTerm bg C F m).ufApps = {⟨k, f, ts⟩} := by
  simp only [CodTerm.ufApps]

@[simp]
theorem CodTerm.ufApps_bgFunc {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (g : bg.codFunc n r) (ds : Fin n → DomTerm bg C m)
    (cs : Fin r → CodTerm bg C F m) :
    (CodTerm.bgFunc g ds cs).ufApps = ⋃ j, (cs j).ufApps := by
  simp only [CodTerm.ufApps]

@[simp]
theorem CodTerm.consts_lit {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (d' : D') :
    (CodTerm.lit d' : CodTerm bg C F m).consts = ∅ := by
  simp only [CodTerm.consts]

@[simp]
theorem CodTerm.consts_ufApp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m k : ℕ} (f : F k) (ts : Fin k → DomTerm bg C m) :
    (CodTerm.ufApp f ts : CodTerm bg C F m).consts = ⋃ i, (ts i).consts := by
  simp only [CodTerm.consts]

@[simp]
theorem CodTerm.consts_bgFunc {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (g : bg.codFunc n r) (ds : Fin n → DomTerm bg C m)
    (cs : Fin r → CodTerm bg C F m) :
    (CodTerm.bgFunc g ds cs).consts = (⋃ i, (ds i).consts) ∪ (⋃ j, (cs j).consts) := by
  simp only [CodTerm.consts]

@[simp]
theorem QFFormula.consts_falsum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} :
    (QFFormula.falsum : QFFormula bg C F m).consts = ∅ := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_verum {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} :
    (QFFormula.verum : QFFormula bg C F m).consts = ∅ := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_eqDom {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (t₁ t₂ : DomTerm bg C m) :
    (QFFormula.eqDom (F := F) t₁ t₂).consts = t₁.consts ∪ t₂.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_eqCod {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (t₁ t₂ : CodTerm bg C F m) :
    (QFFormula.eqCod t₁ t₂).consts = t₁.consts ∪ t₂.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_imp {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.imp φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_and {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.and φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_or {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ ψ : QFFormula bg C F m) :
    (QFFormula.or φ ψ).consts = φ.consts ∪ ψ.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_not {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : QFFormula bg C F m) :
    (QFFormula.not φ).consts = φ.consts := by
  simp only [QFFormula.consts]

@[simp]
theorem QFFormula.consts_rel {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m n r : ℕ} (R : bg.rel n r) (ds : Fin n → DomTerm bg C m)
    (cs : Fin r → CodTerm bg C F m) :
    (QFFormula.rel R ds cs).consts = (⋃ i, (ds i).consts) ∪ (⋃ j, (cs j).consts) := by
  simp only [QFFormula.consts]

@[simp]
theorem DomTerm.consts_var {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m : ℕ}
    (i : Fin m) : (DomTerm.var i : DomTerm bg C m).consts = ∅ := by
  simp only [DomTerm.consts]

@[simp]
theorem DomTerm.consts_lit {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m : ℕ}
    (d : D) : (DomTerm.lit d : DomTerm bg C m).consts = ∅ := by
  simp only [DomTerm.consts]

@[simp]
theorem DomTerm.consts_const {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m : ℕ}
    (c : C) : (DomTerm.const c : DomTerm bg C m).consts = {c} := by
  simp only [DomTerm.consts]

@[simp]
theorem DomTerm.consts_bgFunc {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {m n : ℕ}
    (g : bg.domFunc n) (ts : Fin n → DomTerm bg C m) :
    (DomTerm.bgFunc g ts).consts = ⋃ i, (ts i).consts := by
  simp only [DomTerm.consts]

/-! ### Partial cell interpretations and satisfaction (Definitions 2–5) -/

/-- A cell interpretation (`main.tex:408-410`): a partial function assigning values to cells. -/
@[ext]
structure CellInterp (D D' : Type u) (C : Type uC) (F : ℕ → Type uF) where
  /-- Partial assignment mapping each cell `u` to `some v` or `none`. -/
  toFun : (u : Cell D C F) → Option (u.Val D D')

/-- The domain `def(I)` of cells on which cell interpretation `I` is defined (`main.tex:412`). -/
def CellInterp.dom {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I : CellInterp D D' C F) : Set (Cell D C F) :=
  { u | (I.toFun u).isSome }

theorem CellInterp.mem_dom_iff {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    {I : CellInterp D D' C F} {u : Cell D C F} :
    u ∈ I.dom ↔ ∃ v : u.Val D D', I.toFun u = some v := by
  simp only [CellInterp.dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- A cell interpretation has finite domain (`main.tex:415`). -/
def CellInterp.IsFinite {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I : CellInterp D D' C F) : Prop :=
  I.dom.Finite

theorem CellInterp.isFinite_iff {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I : CellInterp D D' C F) : I.IsFinite ↔ I.dom.Finite := Iff.rfl

/-- Compatibility of a cell interpretation `I` with a full interpretation `ℐ`
(`main.tex:408-410`): `I` and `ℐ` agree on all cells in `def(I)`. -/
def CellInterp.Compatible {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I : CellInterp D D' C F) (ℐ : Interp D D' C F) : Prop :=
  ∀ (u : Cell D C F) (v : u.Val D D'), I.toFun u = some v → ℐ.evalCell u = v

theorem CellInterp.compatible_iff {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I : CellInterp D D' C F) (ℐ : Interp D D' C F) :
    I.Compatible ℐ ↔ ∀ (u : Cell D C F) (v : u.Val D D'), I.toFun u = some v → ℐ.evalCell u = v :=
  Iff.rfl

/-- Pointwise override `I.override J` (preferring `I` where defined; equals the disjoint union
`I ∪ J` whenever `Disjoint I.dom J.dom`). -/
def CellInterp.override {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I J : CellInterp D D' C F) : CellInterp D D' C F where
  toFun u := (I.toFun u).or (J.toFun u)

theorem CellInterp.override_toFun {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (I J : CellInterp D D' C F) (u : Cell D C F) :
    (I.override J).toFun u = (I.toFun u).or (J.toFun u) := by
  simp only [CellInterp.override]

theorem CellInterp.override_compatible_of_disjoint {D D' : Type u} {C : Type uC}
    {F : ℕ → Type uF} {I J : CellInterp D D' C F} (hdisj : Disjoint I.dom J.dom)
    {ℐ : Interp D D' C F} :
    (I.override J).Compatible ℐ ↔ I.Compatible ℐ ∧ J.Compatible ℐ := by
  constructor
  · intro h
    refine ⟨fun u v hv ↦ h u v ?_, fun u v hv ↦ h u v ?_⟩
    · simp only [CellInterp.override, hv, Option.some_or]
    · have hnone : I.toFun u = none := by
        cases hI : I.toFun u with
        | none => rfl
        | some w =>
          exfalso
          exact Set.disjoint_left.mp hdisj
            (CellInterp.mem_dom_iff.mpr ⟨w, hI⟩)
            (CellInterp.mem_dom_iff.mpr ⟨v, hv⟩)
      simp only [CellInterp.override, hnone, Option.none_or, hv]
  · rintro ⟨hI, hJ⟩ u v hv
    simp only [CellInterp.override] at hv
    cases hIu : I.toFun u with
    | some w =>
      simp only [hIu, Option.some_or, Option.some.injEq] at hv
      exact hv ▸ hI u w hIu
    | none =>
      simp only [hIu, Option.none_or] at hv
      exact hJ u v hv

/-- The empty cell interpretation, undefined on all cells. -/
def CellInterp.empty (D D' : Type u) (C : Type uC) (F : ℕ → Type uF) : CellInterp D D' C F where
  toFun _ := none

@[simp]
theorem CellInterp.toFun_empty (D D' : Type u) (C : Type uC) (F : ℕ → Type uF)
    (u : Cell D C F) : (CellInterp.empty D D' C F).toFun u = none := by
  simp only [CellInterp.empty]

@[simp]
theorem CellInterp.dom_empty (D D' : Type u) (C : Type uC) (F : ℕ → Type uF) :
    (CellInterp.empty D D' C F).dom = ∅ := by
  ext u
  simp [CellInterp.dom, CellInterp.empty]

@[simp]
theorem CellInterp.compatible_empty {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    (ℐ : Interp D D' C F) : (CellInterp.empty D D' C F).Compatible ℐ := by
  intro u v hv
  simp [CellInterp.empty] at hv

/-- Every cell interpretation can be extended to a compatible full interpretation when `D` and
`D'` are nonempty. -/
theorem CellInterp.exists_compatible {D D' : Type u} {C : Type uC} {F : ℕ → Type uF}
    [Nonempty D] [Nonempty D'] (I : CellInterp D D' C F) :
    ∃ ℐ : Interp D D' C F, I.Compatible ℐ := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨d₀'⟩ := ‹Nonempty D'›
  refine ⟨Interp.ofCellFun fun u ↦ match u, I.toFun u with
    | _, some v => v
    | .const _, none => d₀
    | .app _ _, none => d₀', ?_⟩
  intro u v hv
  rw [Interp.evalCell_ofCellFun]
  cases u <;> simp [hv]

/-- Semantic determinacy `I(t) = d ≠ ⊥` for a closed domain term `t` (`main.tex:412`): every
full interpretation compatible with `I` evaluates `t` to `d` (and at least one compatible
interpretation exists). -/
def CellInterp.DomTermDet {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} (I : CellInterp D D' C F) (t : DomTerm bg C 0) (d : D) : Prop :=
  (∃ ℐ : Interp D D' C F, I.Compatible ℐ) ∧
    ∀ ℐ : Interp D D' C F, I.Compatible ℐ → t.eval ℐ Fin.elim0 = d

theorem CellInterp.domTermDet_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} (I : CellInterp D D' C F) (t : DomTerm bg C 0) (d : D) :
    I.DomTermDet t d ↔
      (∃ ℐ : Interp D D' C F, I.Compatible ℐ) ∧
        ∀ ℐ : Interp D D' C F, I.Compatible ℐ → t.eval ℐ Fin.elim0 = d :=
  Iff.rfl

theorem CellInterp.DomTermDet.unique {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {I : CellInterp D D' C F} {t : DomTerm bg C 0} {d₁ d₂ : D}
    (h₁ : I.DomTermDet t d₁) (h₂ : I.DomTermDet t d₂) : d₁ = d₂ := by
  obtain ⟨ℐ, hℐ⟩ := h₁.1
  exact (h₁.2 ℐ hℐ).symm.trans (h₂.2 ℐ hℐ)

/-- Evaluation `I(t)` of a closed domain term under `I`, returning `some d` if `I(t) = d` uniquely
for all compatible interpretations and `none` (`⊥`) otherwise (`main.tex:412`). -/
noncomputable def CellInterp.evalDomTerm {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} (I : CellInterp D D' C F) (t : DomTerm bg C 0) : Option D := by
  classical
  exact if h : ∃ d : D, I.DomTermDet t d then some h.choose else none

theorem CellInterp.evalDomTerm_eq_some_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {I : CellInterp D D' C F} {t : DomTerm bg C 0} {d : D} :
    I.evalDomTerm t = some d ↔ I.DomTermDet t d := by
  classical
  simp only [CellInterp.evalDomTerm]
  constructor
  · intro h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    exact h ▸ hex.choose_spec
  · intro hd
    have hex : ∃ d' : D, I.DomTermDet t d' := ⟨d, hd⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (hex.choose_spec.unique hd)

/-- Satisfaction `I ⊨ φ` of a closed quantifier-free formula by a cell interpretation `I`
(`main.tex:413`): every full interpretation compatible with `I` satisfies `φ`. -/
def CellInterp.SatisfiesQF {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} (I : CellInterp D D' C F) (φ : QFFormula bg C F 0) : Prop :=
  ∀ ℐ : Interp D D' C F, I.Compatible ℐ → φ.eval ℐ Fin.elim0

theorem CellInterp.satisfiesQF_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} (I : CellInterp D D' C F) (φ : QFFormula bg C F 0) :
    I.SatisfiesQF φ ↔ ∀ ℐ : Interp D D' C F, I.Compatible ℐ → φ.eval ℐ Fin.elim0 :=
  Iff.rfl

/-- A pre-satisfiability certificate of `φ = F ∧ ∀ x̄. Q` (`def:pre-sat-cert`,
`main.tex:419-427`): a cell interpretation `I` satisfying `F` and determining all argument terms
of uninterpreted function symbols in `Q` for every instantiation `z ∈ D^m`. -/
structure PreSatCert {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (φ : UniversalFormula bg C F m) where
  /-- Underlying cell interpretation `I`. -/
  interp : CellInterp D D' C F
  /-- `I ⊨ F`. -/
  satisfies_ground : interp.SatisfiesQF φ.ground
  /-- For every `z ∈ D^m` and every argument term `t` of an uninterpreted function symbol in `Q`,
  `I(t[x̄ ← ẑ]) ≠ ⊥`. -/
  args_determined : ∀ (z : Fin m → D) {k : ℕ} (f : F k) (ts : Fin k → DomTerm bg C m),
    ⟨k, f, ts⟩ ∈ φ.body.ufApps → ∀ i : Fin k, ∃ d : D, interp.DomTermDet ((ts i).subst z) d

/-- The unique value `I(t[x̄ ← ẑ])` determined by a pre-satisfiability certificate for an argument
term `t` of an uninterpreted function application in `Q`. -/
noncomputable def PreSatCert.evalArg {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} {φ : UniversalFormula bg C F m} (pre : PreSatCert φ)
    (z : Fin m → D) {k : ℕ} {f : F k} {ts : Fin k → DomTerm bg C m}
    (hmem : ⟨k, f, ts⟩ ∈ φ.body.ufApps) (i : Fin k) : D :=
  (pre.args_determined z f ts hmem i).choose

theorem PreSatCert.evalArg_spec {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} {φ : UniversalFormula bg C F m} (pre : PreSatCert φ)
    (z : Fin m → D) {k : ℕ} {f : F k} {ts : Fin k → DomTerm bg C m}
    (hmem : ⟨k, f, ts⟩ ∈ φ.body.ufApps) (i : Fin k) :
    pre.interp.DomTermDet ((ts i).subst z) (pre.evalArg z hmem i) :=
  (pre.args_determined z f ts hmem i).choose_spec

/-- The set of relevant cells `Γ_{I,z}(φ)` (`main.tex:431-434`): all ground cells `f(I(t[x̄ ← ẑ]))`
arising from uninterpreted function symbols (and uninterpreted constants) in `Q` at instantiation
`z`. -/
def relevantCells {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (φ : UniversalFormula bg C F m) (pre : PreSatCert φ) (z : Fin m → D) :
    Set (Cell D C F) :=
  { u | (∃ c ∈ φ.body.consts, u = .const c) ∨
        ∃ (k : ℕ) (f : F k) (ts : Fin k → DomTerm bg C m) (hmem : ⟨k, f, ts⟩ ∈ φ.body.ufApps),
          u = .app f (fun i ↦ pre.evalArg z hmem i) }

theorem mem_relevantCells_iff {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) (pre : PreSatCert φ)
    (z : Fin m → D) (u : Cell D C F) :
    u ∈ relevantCells φ pre z ↔
      (∃ c ∈ φ.body.consts, u = .const c) ∨
        ∃ (k : ℕ) (f : F k) (ts : Fin k → DomTerm bg C m) (hmem : ⟨k, f, ts⟩ ∈ φ.body.ufApps),
          u = .app f (fun i ↦ pre.evalArg z hmem i) :=
  Iff.rfl

/-- A satisfiability certificate for `φ = F ∧ ∀ x̄. Q` (`def:certificate`, `main.tex:438-451`). -/
structure SatCert {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF}
    {m : ℕ} (φ : UniversalFormula bg C F m) where
  /-- Pre-satisfiability certificate `I` of `φ`. -/
  preCert : PreSatCert φ
  /-- Strict well-order relation `≺` on `D^m`. -/
  lt : (Fin m → D) → (Fin m → D) → Prop
  /-- Proof that `lt` is a strict well-order on `D^m`. -/
  isWellOrder : IsWellOrder (Fin m → D) lt
  /-- Propagated cells `X_z` for each instantiation `z ∈ D^m`. -/
  propCells : (Fin m → D) → Set (Cell D C F)
  /-- `X_z ⊆ Γ_{I,z}(φ)`. -/
  propCells_subset : ∀ z, propCells z ⊆ relevantCells φ preCert z
  /-- `X_z ∩ def(I) = ∅`. -/
  propCells_disjoint_dom : ∀ z, Disjoint (propCells z) preCert.interp.dom
  /-- `X_z ∩ ⋃_{z' ≺ z} Γ_{I,z'}(φ) = ∅`. -/
  propCells_disjoint_prev :
    ∀ z z', lt z' z → Disjoint (propCells z) (relevantCells φ preCert z')
  /-- Satisfiability propagator: for every assignment `I'` to `(Γ_{I,z}(φ) \ def(I)) \ X_z`,
  there exists an assignment `IX` to `X_z` such that `I ∪ I' ∪ IX ⊨ Q[x̄ ← ẑ]`. -/
  propagator : ∀ (z : Fin m → D) (I' : CellInterp D D' C F),
    I'.dom = (relevantCells φ preCert z \ preCert.interp.dom) \ propCells z →
    ∃ IX : CellInterp D D' C F,
      IX.dom = propCells z ∧
      ((preCert.interp.override I').override IX).SatisfiesQF (φ.body.subst z)

/-! ### Uniqueness of `inst(u)`, recursive monotonicity (Property 1), and termination (Property 2)
-/

section CertProperties

variable {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC} {F : ℕ → Type uF} {m : ℕ}
variable {φ : UniversalFormula bg C F m}

/-- Every cell `u` belongs to at most one propagated cell set `X_z` (`main.tex:521`). -/
theorem SatCert.propCells_unique (cert : SatCert φ) {u : Cell D C F} {z₁ z₂ : Fin m → D}
    (h₁ : u ∈ cert.propCells z₁) (h₂ : u ∈ cert.propCells z₂) : z₁ = z₂ := by
  by_cases hlt : cert.lt z₁ z₂
  · exfalso
    exact Set.disjoint_left.mp (cert.propCells_disjoint_prev z₂ z₁ hlt) h₂
      (cert.propCells_subset z₁ h₁)
  · by_cases hgt : cert.lt z₂ z₁
    · exfalso
      exact Set.disjoint_left.mp (cert.propCells_disjoint_prev z₁ z₂ hgt) h₁
        (cert.propCells_subset z₂ h₂)
    · exact cert.isWellOrder.trichotomous z₁ z₂ hlt hgt

/-- The partial function `inst(u)` (`main.tex:521`): returns `some z` for the unique `z` with
`u ∈ X_z`, or `none` if no such `z` exists. -/
noncomputable def SatCert.inst (cert : SatCert φ) (u : Cell D C F) : Option (Fin m → D) := by
  classical
  exact if h : ∃ z, u ∈ cert.propCells z then some h.choose else none

theorem SatCert.inst_eq_some_iff (cert : SatCert φ) {u : Cell D C F} {z : Fin m → D} :
    cert.inst u = some z ↔ u ∈ cert.propCells z := by
  classical
  simp only [SatCert.inst]
  constructor
  · intro h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    exact h ▸ hex.choose_spec
  · intro hu
    have hex : ∃ z', u ∈ cert.propCells z' := ⟨z, hu⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (cert.propCells_unique hex.choose_spec hu)

theorem SatCert.inst_eq_none_iff (cert : SatCert φ) {u : Cell D C F} :
    cert.inst u = none ↔ ∀ z, u ∉ cert.propCells z := by
  classical
  simp only [SatCert.inst]
  constructor
  · intro h z hz
    have hex : ∃ z', u ∈ cert.propCells z' := ⟨z, hz⟩
    simp only [hex, ↓reduceDIte] at h
    simp at h
  · intro h
    have hnot : ¬ ∃ z, u ∈ cert.propCells z := fun ⟨z, hz⟩ ↦ h z hz
    simp only [hnot, ↓reduceDIte]

/-- Core monotonicity step: any cell `v ∈ (Γ_{I,z}(φ) \ def(I)) \ X_z` with `inst(v) = some zv`
satisfies `zv ≺ z`. -/
theorem SatCert.inst_lt_of_mem_relevant_at (cert : SatCert φ) {v : Cell D C F}
    {zu zv : Fin m → D}
    (hv_mem : v ∈ (relevantCells φ cert.preCert zu \ cert.preCert.interp.dom) \ cert.propCells zu)
    (hv : cert.inst v = some zv) :
    cert.lt zv zu := by
  have hv_prop : v ∈ cert.propCells zv := cert.inst_eq_some_iff.mp hv
  have hv_rel : v ∈ relevantCells φ cert.preCert zu := hv_mem.1.1
  have hv_not_zu : v ∉ cert.propCells zu := hv_mem.2
  have hne : zv ≠ zu := fun heq ↦ hv_not_zu (heq ▸ hv_prop)
  by_cases hlt : cert.lt zv zu
  · exact hlt
  · by_cases hgt : cert.lt zu zv
    · exfalso
      exact Set.disjoint_left.mp (cert.propCells_disjoint_prev zv zu hgt) hv_prop hv_rel
    · exact absurd (cert.isWellOrder.trichotomous zv zu hlt hgt) hne

/-- **Property 1 (`prop:recmonot`, `main.tex:531-534`)**: if `inst(u) ≠ ⊥` and
`v ∈ (Γ_{I,inst(u)}(φ) \ def(I)) \ X_{inst(u)}` has `inst(v) ≠ ⊥`, then
`inst(v) ≺ inst(u)`. -/
theorem SatCert.inst_lt_of_mem_relevant (cert : SatCert φ) {u v : Cell D C F}
    (hu : (cert.inst u).isSome) (hv : (cert.inst v).isSome)
    (hv_mem : v ∈ (relevantCells φ cert.preCert ((cert.inst u).get hu) \
      cert.preCert.interp.dom) \ cert.propCells ((cert.inst u).get hu)) :
    cert.lt ((cert.inst v).get hv) ((cert.inst u).get hu) :=
  cert.inst_lt_of_mem_relevant_at hv_mem (Option.some_get hv).symm

/-- Direct recursive call relation for `val(u)` (`main.tex:524-528`): `valCallRel v u` holds when
computing `val(u)` makes a direct recursive call to `val(v)`. -/
def SatCert.valCallRel (cert : SatCert φ) (v u : Cell D C F) : Prop :=
  u ∉ cert.preCert.interp.dom ∧
    ∃ z : Fin m → D, cert.inst u = some z ∧
      v ∈ (relevantCells φ cert.preCert z \ cert.preCert.interp.dom) \ cert.propCells z

/-- Well-founded rank order on `Option (Fin m → D)` placing `none` strictly below every `some z`
and ordering `some z₁ < some z₂` by `cert.lt z₁ z₂`. -/
private def optLt (lt : (Fin m → D) → (Fin m → D) → Prop) :
    Option (Fin m → D) → Option (Fin m → D) → Prop
  | none, some _ => True
  | some z₁, some z₂ => lt z₁ z₂
  | _, none => False

private theorem optLt_wellFounded {lt : (Fin m → D) → (Fin m → D) → Prop}
    (hwf : WellFounded lt) : WellFounded (optLt lt) := by
  refine WellFounded.intro fun o ↦ ?_
  cases o with
  | none =>
    exact Acc.intro none fun y hy ↦ by cases y <;> cases hy
  | some z =>
    induction z using hwf.induction with
    | h z ih =>
      refine Acc.intro (some z) fun y hy ↦ ?_
      cases y with
      | none => exact Acc.intro none fun w hw ↦ by cases w <;> cases hw
      | some z' => exact ih z' hy

/-- **Property 2 (`main.tex:537-539`)**: the recursive call graph of the model evaluation program
`val` is well-founded, hence `val` terminates on every cell. -/
theorem SatCert.valCallRel_wellFounded (cert : SatCert φ) : WellFounded cert.valCallRel := by
  let measure : Cell D C F → Option (Fin m → D) := fun u ↦ cert.inst u
  refine Subrelation.wf (r := InvImage (optLt cert.lt) measure) ?_
    (InvImage.wf measure (optLt_wellFounded cert.isWellOrder.wf))
  intro v u hcall
  obtain ⟨_, zu, hu, hv_mem⟩ := hcall
  change optLt cert.lt (cert.inst v) (cert.inst u)
  rw [hu]
  cases hv : cert.inst v with
  | none => trivial
  | some zv => exact cert.inst_lt_of_mem_relevant_at hv_mem hv

/-! ### Constructive propagators, recursive evaluation `val`, and Theorem 1 (`thm:certThenSat`) -/

/-- A satisfiability certificate equipped with constructive propagator functions `propFn`
(`main.tex:511-512`), assigning concrete values to all cells in `X_z` given values on
`(Γ_{I,z}(φ) \ def(I)) \ X_z`. -/
structure ConstructiveSatCert {D D' : Type u} {bg : BgSig.{u, w} D D'} {C : Type uC}
    {F : ℕ → Type uF} {m : ℕ} (φ : UniversalFormula bg C F m) extends SatCert φ where
  /-- Constructive propagator producing an assignment on `X_z` from any assignment `I'` on
  `(Γ_{I,z}(φ) \ def(I)) \ X_z`. -/
  propFn : ∀ (z : Fin m → D) (I' : CellInterp D D' C F),
    I'.dom = (relevantCells φ preCert z \ preCert.interp.dom) \ propCells z → CellInterp D D' C F
  /-- The propagator output is defined precisely on `X_z`. -/
  propFn_dom : ∀ z I' hI', (propFn z I' hI').dom = propCells z
  /-- The propagator output satisfies `Q[x̄ ← ẑ]` together with `I` and `I'`. -/
  propFn_satisfies : ∀ z I' hI',
    ((preCert.interp.override I').override (propFn z I' hI')).SatisfiesQF (φ.body.subst z)

/-- Restrict a cell-valued function defined on a subset `S` of cells to a partial
`CellInterp`. -/
noncomputable def CellInterp.ofSubsetFun {S : Set (Cell D C F)}
    (f : (v : Cell D C F) → v ∈ S → v.Val D D') : CellInterp D D' C F where
  toFun v := by
    classical
    exact if hv : v ∈ S then some (f v hv) else none

theorem CellInterp.ofSubsetFun_dom {S : Set (Cell D C F)}
    (f : (v : Cell D C F) → v ∈ S → v.Val D D') :
    (CellInterp.ofSubsetFun f).dom = S := by
  classical
  ext v
  simp only [CellInterp.dom, CellInterp.ofSubsetFun, Set.mem_ofPred_eq]
  split_ifs with hv <;> simp [hv]

/-- The recursive model evaluation function `val(u) : C(D) → D ∪ D'` (`main.tex:523-528`), defined
by well-founded recursion using Property 2 (`valCallRel_wellFounded`). -/
noncomputable def ConstructiveSatCert.val (ccert : ConstructiveSatCert φ)
    (d₀ : D) (d₀' : D') (u : Cell D C F) : u.Val D D' :=
  ccert.toSatCert.valCallRel_wellFounded.fix (C := fun u ↦ u.Val D D') (fun u rec ↦
    if hI : (ccert.preCert.interp.toFun u).isSome then
      (ccert.preCert.interp.toFun u).get hI
    else if hinst : (ccert.toSatCert.inst u).isSome then
      let z := (ccert.toSatCert.inst u).get hinst
      let S := (relevantCells φ ccert.preCert z \ ccert.preCert.interp.dom) \ ccert.propCells z
      have huNotDom : u ∉ ccert.preCert.interp.dom := by
        simpa [CellInterp.dom] using hI
      have hinstEq : ccert.toSatCert.inst u = some z := (Option.some_get hinst).symm
      let I' : CellInterp D D' C F :=
        CellInterp.ofSubsetFun (S := S) fun v hv ↦ rec v ⟨huNotDom, z, hinstEq, hv⟩
      let IX := ccert.propFn z I' (CellInterp.ofSubsetFun_dom _)
      have huX : (IX.toFun u).isSome := by
        have hmem : u ∈ IX.dom := by
          rw [ccert.propFn_dom]
          exact ccert.toSatCert.inst_eq_some_iff.mp hinstEq
        simpa [CellInterp.dom] using hmem
      (IX.toFun u).get huX
    else
      match u with
      | .const _ => d₀
      | .app _ _ => d₀') u

/-- Unfolding equation for `val` when `u ∈ def(I)` (`main.tex:525`). -/
theorem ConstructiveSatCert.val_eq_of_mem_dom (ccert : ConstructiveSatCert φ)
    (d₀ : D) (d₀' : D') {u : Cell D C F} {x : u.Val D D'}
    (hI : ccert.preCert.interp.toFun u = some x) :
    ccert.val d₀ d₀' u = x := by
  rw [ConstructiveSatCert.val, WellFounded.fix_eq]
  have hSome : (ccert.preCert.interp.toFun u).isSome = true := by simp [hI]
  rw [dite_eq_left_of_eq_true (eq_true hSome)]
  simp [hI]

/-- Unfolding equation for `val` when `u ∉ def(I)` and `inst(u) = none` (`main.tex:526`). -/
theorem ConstructiveSatCert.val_eq_default (ccert : ConstructiveSatCert φ)
    (d₀ : D) (d₀' : D') {u : Cell D C F}
    (hI : ccert.preCert.interp.toFun u = none) (hinst : ccert.toSatCert.inst u = none) :
    ccert.val d₀ d₀' u = match u with | .const _ => d₀ | .app _ _ => d₀' := by
  rw [ConstructiveSatCert.val, WellFounded.fix_eq]
  have hNotI : ¬ ((ccert.preCert.interp.toFun u).isSome = true) := by simp [hI]
  have hNotInst : ¬ ((ccert.toSatCert.inst u).isSome = true) := by simp [hinst]
  rw [dite_eq_right_of_eq_false (eq_false hNotI), dite_eq_right_of_eq_false (eq_false hNotInst)]
  cases u <;> rfl

private theorem ofSubsetFun_eq {S₁ S₂ : Set (Cell D C F)} (hS : S₁ = S₂)
    (f₁ : (v : Cell D C F) → v ∈ S₁ → v.Val D D')
    (f₂ : (v : Cell D C F) → v ∈ S₂ → v.Val D D')
    (hf : ∀ v h1 h2, f₁ v h1 = f₂ v h2) :
    CellInterp.ofSubsetFun f₁ = CellInterp.ofSubsetFun f₂ := by
  subst hS
  apply CellInterp.ext
  funext v
  classical
  simp only [CellInterp.ofSubsetFun]
  split_ifs with hv
  · exact congrArg some (hf v hv hv)
  · rfl

private theorem propFn_get_congr (ccert : ConstructiveSatCert φ) {z₁ z₂ : Fin m → D}
    (hz : z₁ = z₂) {I₁' I₂' : CellInterp D D' C F} (hI' : I₁' = I₂')
    (h1 : I₁'.dom =
      (relevantCells φ ccert.preCert z₁ \ ccert.preCert.interp.dom) \ ccert.propCells z₁)
    (h2 : I₂'.dom =
      (relevantCells φ ccert.preCert z₂ \ ccert.preCert.interp.dom) \ ccert.propCells z₂)
    {u : Cell D C F}
    (hu1 : ((ccert.propFn z₁ I₁' h1).toFun u).isSome)
    (hu2 : ((ccert.propFn z₂ I₂' h2).toFun u).isSome) :
    ((ccert.propFn z₁ I₁' h1).toFun u).get hu1 = ((ccert.propFn z₂ I₂' h2).toFun u).get hu2 := by
  subst hz
  subst hI'
  rfl

/-- Unfolding equation for `val` when `u ∉ def(I)` and `inst(u) = some z` (`main.tex:527`). -/
theorem ConstructiveSatCert.val_eq_propFn (ccert : ConstructiveSatCert φ)
    (d₀ : D) (d₀' : D') {u : Cell D C F} {z : Fin m → D}
    (hI : ccert.preCert.interp.toFun u = none) (hinst : ccert.toSatCert.inst u = some z) :
    let S := (relevantCells φ ccert.preCert z \ ccert.preCert.interp.dom) \ ccert.propCells z
    let I' : CellInterp D D' C F := CellInterp.ofSubsetFun (S := S) fun v _ ↦ ccert.val d₀ d₀' v
    let IX := ccert.propFn z I' (CellInterp.ofSubsetFun_dom _)
    IX.toFun u = some (ccert.val d₀ d₀' u) := by
  intro S I' IX
  have huX : (IX.toFun u).isSome := by
    have hmem : u ∈ IX.dom := by
      rw [ccert.propFn_dom]
      exact ccert.toSatCert.inst_eq_some_iff.mp hinst
    simpa [CellInterp.dom] using hmem
  have hval : ccert.val d₀ d₀' u = (IX.toFun u).get huX := by
    rw [ConstructiveSatCert.val, WellFounded.fix_eq]
    have hNotI : ¬ ((ccert.preCert.interp.toFun u).isSome = true) := by simp [hI]
    have hSomeInst : (ccert.toSatCert.inst u).isSome = true := by simp [hinst]
    rw [dite_eq_right_of_eq_false (eq_false hNotI), dite_eq_left_of_eq_true (eq_true hSomeInst)]
    have hz : (ccert.toSatCert.inst u).get hSomeInst = z := by simp [hinst]
    refine propFn_get_congr ccert hz ?_ _ _ _ _
    exact ofSubsetFun_eq (by rw [hz]) _ _ fun v _ _ ↦ rfl
  rw [hval]
  exact (Option.some_get huX).symm

/-- The full interpretation constructed by `ConstructiveSatCert.val` is compatible with the
pre-satisfiability certificate `I` and satisfies `φ` (`main.tex:523-528`). -/
theorem ConstructiveSatCert.val_satisfies (ccert : ConstructiveSatCert φ)
    (d₀ : D) (d₀' : D') :
    let ℐ := Interp.ofCellFun (ccert.val d₀ d₀')
    ccert.preCert.interp.Compatible ℐ ∧ φ.SatisfiedBy ℐ := by
  intro ℐ
  have hcompatI : ccert.preCert.interp.Compatible ℐ := by
    intro u v hv
    rw [Interp.evalCell_ofCellFun]
    exact ccert.val_eq_of_mem_dom d₀ d₀' hv
  refine ⟨hcompatI, ccert.preCert.satisfies_ground ℐ hcompatI, fun z ↦ ?_⟩
  let S := (relevantCells φ ccert.preCert z \ ccert.preCert.interp.dom) \ ccert.propCells z
  let I' : CellInterp D D' C F := CellInterp.ofSubsetFun (S := S) fun v _ ↦ ccert.val d₀ d₀' v
  let IX := ccert.propFn z I' (CellInterp.ofSubsetFun_dom _)
  have hI'_dom : I'.dom = S := CellInterp.ofSubsetFun_dom _
  have hIX_dom : IX.dom = ccert.propCells z := ccert.propFn_dom z I' hI'_dom
  have hdisj1 : Disjoint ccert.preCert.interp.dom I'.dom := by
    rw [hI'_dom]
    exact Set.disjoint_left.mpr fun u hu hS ↦ hS.1.2 hu
  have hdisj2 : Disjoint (ccert.preCert.interp.override I').dom IX.dom := by
    rw [hIX_dom]
    refine Set.disjoint_left.mpr fun u hu huX ↦ ?_
    have hu' : u ∈ ccert.preCert.interp.dom ∨ u ∈ I'.dom := by
      simp only [CellInterp.dom, CellInterp.override, Set.mem_ofPred_eq] at hu ⊢
      cases h1 : ccert.preCert.interp.toFun u with
      | some _ => exact Or.inl (by simp)
      | none =>
        simp only [h1, Option.none_or] at hu
        exact Or.inr hu
    rcases hu' with hdom | hS
    · exact Set.disjoint_left.mp (ccert.propCells_disjoint_dom z) huX hdom
    · rw [hI'_dom] at hS
      exact hS.2 huX
  have hcompatI' : I'.Compatible ℐ := by
    classical
    intro u v hv
    simp only [I', CellInterp.ofSubsetFun] at hv
    split_ifs at hv with huS
    simp only [Option.some.injEq] at hv
    rw [Interp.evalCell_ofCellFun, hv]
  have hcompatIX : IX.Compatible ℐ := by
    intro u v hv
    have huX : u ∈ ccert.propCells z := by
      rw [← hIX_dom]
      exact CellInterp.mem_dom_iff.mpr ⟨v, hv⟩
    have huNotDom : ccert.preCert.interp.toFun u = none := by
      cases hIu : ccert.preCert.interp.toFun u with
      | none => rfl
      | some w =>
        exfalso
        exact Set.disjoint_left.mp (ccert.propCells_disjoint_dom z) huX
          (CellInterp.mem_dom_iff.mpr ⟨w, hIu⟩)
    have hinst : ccert.toSatCert.inst u = some z := ccert.toSatCert.inst_eq_some_iff.mpr huX
    have heq : IX.toFun u = some (ccert.val d₀ d₀' u) :=
      ccert.val_eq_propFn d₀ d₀' huNotDom hinst
    rw [heq, Option.some.injEq] at hv
    rw [Interp.evalCell_ofCellFun, hv]
  have hcompatAll : ((ccert.preCert.interp.override I').override IX).Compatible ℐ := by
    rw [CellInterp.override_compatible_of_disjoint hdisj2,
      CellInterp.override_compatible_of_disjoint hdisj1]
    exact ⟨⟨hcompatI, hcompatI'⟩, hcompatIX⟩
  have hsat := ccert.propFn_satisfies z I' hI'_dom ℐ hcompatAll
  exact (QFFormula.eval_subst ℐ z φ.body).mp hsat

/-- Every satisfiability certificate can be upgraded to a constructive one via classical choice. -/
noncomputable def SatCert.toConstructive (cert : SatCert φ) : ConstructiveSatCert φ where
  toSatCert := cert
  propFn z I' hI' := (cert.propagator z I' hI').choose
  propFn_dom z I' hI' := (cert.propagator z I' hI').choose_spec.1
  propFn_satisfies z I' hI' := (cert.propagator z I' hI').choose_spec.2

/-- **Theorem 1 (`thm:certThenSat`, `main.tex:494-496`)**: every formula `φ` of the form
`F ∧ ∀ x̄. Q` that has a satisfiability certificate is satisfiable. -/
theorem satCert_implies_satisfiable [Nonempty D] [Nonempty D'] (cert : SatCert φ) :
    φ.IsSatisfiable := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  obtain ⟨d₀'⟩ := ‹Nonempty D'›
  exact ⟨Interp.ofCellFun (cert.toConstructive.val d₀ d₀'),
    (cert.toConstructive.val_satisfies d₀ d₀').2⟩

end CertProperties

end Papers.arxiv_2602_16335
