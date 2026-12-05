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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_16335.Certificate
public import Papers.arxiv_2602_16335.Uflia

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Embedding of the UFLIA Fragment into Section 5 Certificates

This module embeds the UFLIA fragment (`Uflia.lean`) into the general two-sorted first-order
satisfiability certificate framework of Section 5 (`Certificate.lean`), enabling Theorem 2
(`thm:interval-certificate-param`, `main.tex:656-665`) to produce an actual Section 5
`SatCert` and invoke Theorem 1 (`thm:certThenSat`).

## Main definitions

- `UfliaDomFunc`, `UfliaCodFunc`, `UfliaRel`, `ufliaBg`: canonical UFLIA background signature on
  `(ℤ, ℤ)`.
- `UnaryUF`: arity-1 uninterpreted function symbol family.
- `toSection5Interp`, `ofSection5Fun`: correspondence between UFLIA interpretations `(ρ, fVal)`
  and Section 5 `Interp ℤ ℤ C (UnaryUF F)`.
- `LinTerm.toDomTerm`, `UfliaTerm.toCodTerm`, `UfliaQF.toQFFormula`: syntax translation.
- `UfliaProblem.toUniversalFormula`, `UfliaProblem.toIntervalFormula`: translations of
  `F ∧ ∀ x. Q` and `F ∧ (⋀_{x ∈ B} Q[x]) ∧ ∀ x. (x ∉ B → Q)` (`main.tex:664`).

## Main results

- `LinTerm.eval_toDomTerm`, `UfliaTerm.eval_toCodTerm`, `UfliaQF.eval_toQFFormula`: exact
  semantic preservation.
- `LinTerm.consts_toDomTerm`, `UfliaQF.consts_toQFFormula`, `UfliaQF.ufApps_toQFFormula`: exact
  symbol and argument-term correspondence.
- `UfliaProblem.toUniversalFormula_isSatisfiable_iff` and
  `UfliaProblem.toIntervalFormula_isSatisfiable_iff`: exact equisatisfiability.
-/

public section

namespace Papers.arxiv_2602_16335

universe uC uF

/-- Domain function symbols for UFLIA background arithmetic on `ℤ`: unary integer scalar
multiplication (`k * _`) and binary addition (`_ + _`). -/
inductive UfliaDomFunc : ℕ → Type where
  /-- Scalar multiplication by `k : ℤ`. -/
  | smul (k : ℤ) : UfliaDomFunc 1
  /-- Integer addition. -/
  | add : UfliaDomFunc 2

/-- Codomain function symbols for UFLIA background arithmetic on `ℤ`: domain-to-codomain
embedding (`id`), unary scalar multiplication (`k * _`), and binary addition (`_ + _`). -/
inductive UfliaCodFunc : ℕ → ℕ → Type where
  /-- Embed a domain-sorted linear term into a codomain-sorted term. -/
  | ofDom : UfliaCodFunc 1 0
  /-- Scalar multiplication by `k : ℤ`. -/
  | smul (k : ℤ) : UfliaCodFunc 0 1
  /-- Integer addition. -/
  | add : UfliaCodFunc 0 2

/-- Relation symbols for UFLIA background arithmetic on `ℤ`: `<`, `≤`, `k ∣ _`, and domain `<`. -/
inductive UfliaRel : ℕ → ℕ → Type where
  /-- Strict integer inequality `<` on codomain terms. -/
  | lt : UfliaRel 0 2
  /-- Non-strict integer inequality `≤` on codomain terms. -/
  | le : UfliaRel 0 2
  /-- Integer divisibility `k ∣ _` on a codomain term. -/
  | dvd (k : ℤ) : UfliaRel 0 1
  /-- Strict integer inequality `<` on domain terms (used for interval guards `x ∉ B`). -/
  | ltDom : UfliaRel 2 0

/-- Canonical UFLIA background signature on `(ℤ, ℤ)` instantiating Section 5's `BgSig`. -/
@[expose] def ufliaBg : BgSig.{0, 0} ℤ ℤ where
  domFunc := UfliaDomFunc
  evalDomFunc := fun {_} g args ↦
    match g with
    | .smul k => k * args 0
    | .add => args 0 + args 1
  codFunc := UfliaCodFunc
  evalCodFunc := fun {_ _} g ds cs ↦
    match g with
    | .ofDom => ds 0
    | .smul k => k * cs 0
    | .add => cs 0 + cs 1
  rel := UfliaRel
  evalRel := fun {_ _} r ds cs ↦
    match r with
    | .lt => cs 0 < cs 1
    | .le => cs 0 ≤ cs 1
    | .dvd k => k ∣ cs 0
    | .ltDom => ds 0 < ds 1

/-- Domain addition symbol in `ufliaBg`. -/
def ufliaDomAdd : ufliaBg.domFunc 2 := UfliaDomFunc.add

/-- Domain scalar multiplication symbol in `ufliaBg`. -/
def ufliaDomSmul (k : ℤ) : ufliaBg.domFunc 1 := UfliaDomFunc.smul k

/-- Codomain embedding of a domain term in `ufliaBg`. -/
def ufliaCodOfDom : ufliaBg.codFunc 1 0 := UfliaCodFunc.ofDom

/-- Codomain addition symbol in `ufliaBg`. -/
def ufliaCodAdd : ufliaBg.codFunc 0 2 := UfliaCodFunc.add

/-- Codomain scalar multiplication symbol in `ufliaBg`. -/
def ufliaCodSmul (k : ℤ) : ufliaBg.codFunc 0 1 := UfliaCodFunc.smul k

/-- Codomain `<` relation symbol in `ufliaBg`. -/
def ufliaRelLt : ufliaBg.rel 0 2 := UfliaRel.lt

/-- Codomain `≤` relation symbol in `ufliaBg`. -/
def ufliaRelLe : ufliaBg.rel 0 2 := UfliaRel.le

/-- Codomain divisibility relation symbol `k ∣ _` in `ufliaBg`. -/
def ufliaRelDvd (k : ℤ) : ufliaBg.rel 0 1 := UfliaRel.dvd k

/-- Domain `<` relation symbol in `ufliaBg`. -/
def ufliaRelLtDom : ufliaBg.rel 2 0 := UfliaRel.ltDom

@[simp] theorem ufliaBg_evalDomAdd (args : Fin 2 → ℤ) :
    ufliaBg.evalDomFunc ufliaDomAdd args = args 0 + args 1 := by
  simp only [ufliaBg, ufliaDomAdd]

@[simp] theorem ufliaBg_evalDomSmul (k : ℤ) (args : Fin 1 → ℤ) :
    ufliaBg.evalDomFunc (ufliaDomSmul k) args = k * args 0 := by
  simp only [ufliaBg, ufliaDomSmul]

@[simp] theorem ufliaBg_evalCodOfDom (ds : Fin 1 → ℤ) (cs : Fin 0 → ℤ) :
    ufliaBg.evalCodFunc ufliaCodOfDom ds cs = ds 0 := by
  simp only [ufliaBg, ufliaCodOfDom]

@[simp] theorem ufliaBg_evalCodAdd (ds : Fin 0 → ℤ) (cs : Fin 2 → ℤ) :
    ufliaBg.evalCodFunc ufliaCodAdd ds cs = cs 0 + cs 1 := by
  simp only [ufliaBg, ufliaCodAdd]

@[simp] theorem ufliaBg_evalCodSmul (k : ℤ) (ds : Fin 0 → ℤ) (cs : Fin 1 → ℤ) :
    ufliaBg.evalCodFunc (ufliaCodSmul k) ds cs = k * cs 0 := by
  simp only [ufliaBg, ufliaCodSmul]

@[simp] theorem ufliaBg_evalRelLt (ds : Fin 0 → ℤ) (cs : Fin 2 → ℤ) :
    ufliaBg.evalRel ufliaRelLt ds cs ↔ cs 0 < cs 1 := by
  simp only [ufliaBg, ufliaRelLt]

@[simp] theorem ufliaBg_evalRelLe (ds : Fin 0 → ℤ) (cs : Fin 2 → ℤ) :
    ufliaBg.evalRel ufliaRelLe ds cs ↔ cs 0 ≤ cs 1 := by
  simp only [ufliaBg, ufliaRelLe]

@[simp] theorem ufliaBg_evalRelDvd (k : ℤ) (ds : Fin 0 → ℤ) (cs : Fin 1 → ℤ) :
    ufliaBg.evalRel (ufliaRelDvd k) ds cs ↔ k ∣ cs 0 := by
  simp only [ufliaBg, ufliaRelDvd]

@[simp] theorem ufliaBg_evalRelLtDom (ds : Fin 2 → ℤ) (cs : Fin 0 → ℤ) :
    ufliaBg.evalRel ufliaRelLtDom ds cs ↔ ds 0 < ds 1 := by
  simp only [ufliaBg, ufliaRelLtDom]

/-- Arity-indexed family of unary uninterpreted function symbols `F` (`arity 1` only). -/
inductive UnaryUF (F : Type uF) : ℕ → Type uF where
  /-- Unary uninterpreted function symbol `f : F`. -/
  | sym (f : F) : UnaryUF F 1

/-- Convert a pair `(ρ, fVal)` into a Section 5 `Interp ℤ ℤ C (UnaryUF F)`. -/
def toSection5Interp {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ) :
    Interp ℤ ℤ C (UnaryUF F) where
  evalConst := ρ
  evalFun := fun {_} f args ↦
    match f with
    | .sym f => fVal f (args 0)

/-- Extract the unary function interpretation `F → ℤ → ℤ` from a Section 5 `Interp`. -/
def ofSection5Fun {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F)) (f : F) (n : ℤ) :
    ℤ :=
  ℐ.evalFun (.sym f) (fun _ ↦ n)

@[simp]
theorem toSection5Interp_evalConst {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (c : C) : (toSection5Interp ρ fVal).evalConst c = ρ c := by
  simp only [toSection5Interp]

theorem toSection5Interp_evalConst_eq {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ) :
    (toSection5Interp ρ fVal).evalConst = ρ :=
  funext (toSection5Interp_evalConst ρ fVal)

theorem ofSection5Fun_eq_evalCell {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F))
    (f : F) (n : ℤ) :
    ofSection5Fun ℐ f n = ℐ.evalCell (.app (.sym f) (fun _ ↦ n)) := by
  simp only [ofSection5Fun, Interp.evalCell_app]

@[simp]
theorem ofSection5Fun_toSection5Interp {C : Type uC} {F : Type uF} (ρ : C → ℤ) (fVal : F → ℤ → ℤ)
    (f : F) (n : ℤ) : ofSection5Fun (toSection5Interp ρ fVal) f n = fVal f n := by
  simp only [ofSection5Fun, toSection5Interp]

/-- Translate a `LinTerm C` to a 1-variable Section 5 `DomTerm`. -/
def LinTerm.toDomTerm {C : Type uC} : LinTerm C → DomTerm ufliaBg C 1
  | .var => .var 0
  | .lit k => .lit k
  | .const c => .const c
  | .add t₁ t₂ => .bgFunc ufliaDomAdd ![t₁.toDomTerm, t₂.toDomTerm]
  | .neg t => .bgFunc (ufliaDomSmul (-1)) ![t.toDomTerm]
  | .smul k t => .bgFunc (ufliaDomSmul k) ![t.toDomTerm]

/-- Translate a `UfliaTerm C F` to a 1-variable Section 5 `CodTerm`. -/
def UfliaTerm.toCodTerm {C : Type uC} {F : Type uF} :
    UfliaTerm C F → CodTerm ufliaBg C (UnaryUF F) 1
  | .lin t => .bgFunc ufliaCodOfDom ![t.toDomTerm] Fin.elim0
  | .app f t => .ufApp (.sym f) ![t.toDomTerm]
  | .add e₁ e₂ => .bgFunc ufliaCodAdd Fin.elim0 ![e₁.toCodTerm, e₂.toCodTerm]
  | .neg e => .bgFunc (ufliaCodSmul (-1)) Fin.elim0 ![e.toCodTerm]
  | .smul k e => .bgFunc (ufliaCodSmul k) Fin.elim0 ![e.toCodTerm]

/-- Translate a `UfliaQF C F` to a 1-variable Section 5 `QFFormula`. -/
def UfliaQF.toQFFormula {C : Type uC} {F : Type uF} :
    UfliaQF C F → QFFormula ufliaBg C (UnaryUF F) 1
  | .falsum => .falsum
  | .verum => .verum
  | .eq e₁ e₂ => .eqCod e₁.toCodTerm e₂.toCodTerm
  | .lt e₁ e₂ => .rel ufliaRelLt Fin.elim0 ![e₁.toCodTerm, e₂.toCodTerm]
  | .le e₁ e₂ => .rel ufliaRelLe Fin.elim0 ![e₁.toCodTerm, e₂.toCodTerm]
  | .dvd k e => .rel (ufliaRelDvd k) Fin.elim0 ![e.toCodTerm]
  | .not φ => .not φ.toQFFormula
  | .and φ ψ => .and φ.toQFFormula ψ.toQFFormula
  | .or φ ψ => .or φ.toQFFormula ψ.toQFFormula
  | .imp φ ψ => .imp φ.toQFFormula ψ.toQFFormula

/-- Evaluate `t.toDomTerm` in Section 5 semantics. -/
@[simp]
theorem LinTerm.eval_toDomTerm {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F))
    (z : Fin 1 → ℤ) (t : LinTerm C) :
    t.toDomTerm.eval ℐ z = t.eval ℐ.evalConst (z 0) := by
  induction t with
  | var => simp [LinTerm.toDomTerm]
  | lit k => simp [LinTerm.toDomTerm]
  | const c => simp [LinTerm.toDomTerm]
  | add t₁ t₂ ih₁ ih₂ => simp [LinTerm.toDomTerm, ih₁, ih₂]
  | neg t ih => simp [LinTerm.toDomTerm, ih]
  | smul k t ih => simp [LinTerm.toDomTerm, ih]

/-- Evaluate `e.toCodTerm` in Section 5 semantics. -/
@[simp]
theorem UfliaTerm.eval_toCodTerm {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F))
    (z : Fin 1 → ℤ) (e : UfliaTerm C F) :
    e.toCodTerm.eval ℐ z = e.eval ℐ.evalConst (ofSection5Fun ℐ) (z 0) := by
  induction e with
  | lin t => simp [UfliaTerm.toCodTerm]
  | app f t =>
    simp only [UfliaTerm.toCodTerm, CodTerm.eval_ufApp, UfliaTerm.eval_app, ofSection5Fun]
    congr 1
    funext i
    fin_cases i
    simp
  | add e₁ e₂ ih₁ ih₂ => simp [UfliaTerm.toCodTerm, ih₁, ih₂]
  | neg e ih => simp [UfliaTerm.toCodTerm, ih]
  | smul k e ih => simp [UfliaTerm.toCodTerm, ih]

/-- Evaluate `φ.toQFFormula` in Section 5 semantics. -/
@[simp]
theorem UfliaQF.eval_toQFFormula {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F))
    (z : Fin 1 → ℤ) (φ : UfliaQF C F) :
    φ.toQFFormula.eval ℐ z ↔ φ.eval ℐ.evalConst (ofSection5Fun ℐ) (z 0) := by
  induction φ with
  | falsum => simp [UfliaQF.toQFFormula]
  | verum => simp [UfliaQF.toQFFormula]
  | eq e₁ e₂ => simp [UfliaQF.toQFFormula]
  | lt e₁ e₂ => simp [UfliaQF.toQFFormula]
  | le e₁ e₂ => simp [UfliaQF.toQFFormula]
  | dvd k e => simp [UfliaQF.toQFFormula]
  | not φ ih => simp [UfliaQF.toQFFormula, ih]
  | and φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]

/-- Finite conjunction of a list of closed Section 5 quantifier-free formulas. -/
def qfAndList {C : Type uC} {F : Type uF} :
    List (QFFormula ufliaBg C (UnaryUF F) 0) → QFFormula ufliaBg C (UnaryUF F) 0
  | [] => .verum
  | φ :: rest => .and φ (qfAndList rest)

theorem qfAndList_eval {C : Type uC} {F : Type uF} (ℐ : Interp ℤ ℤ C (UnaryUF F))
    (l : List (QFFormula ufliaBg C (UnaryUF F) 0)) :
    (qfAndList l).eval ℐ Fin.elim0 ↔ ∀ φ ∈ l, φ.eval ℐ Fin.elim0 := by
  induction l with
  | nil => simp [qfAndList]
  | cons φ rest ih => simp [qfAndList, ih]

/-- Guard formula `x < bMin ∨ bMax < x` expressing `x ∉ B` in Section 5 syntax. -/
def notMemIntervalQF {C : Type uC} {F : Type uF} (B : IntInterval) :
    QFFormula ufliaBg C (UnaryUF F) 1 :=
  .or (.rel ufliaRelLtDom ![.var 0, .lit B.bMin] Fin.elim0)
      (.rel ufliaRelLtDom ![.lit B.bMax, .var 0] Fin.elim0)

@[simp]
theorem notMemIntervalQF_eval {C : Type uC} {F : Type uF} (B : IntInterval)
    (ℐ : Interp ℤ ℤ C (UnaryUF F)) (z : Fin 1 → ℤ) :
    (notMemIntervalQF (C := C) (F := F) B).eval ℐ z ↔ ¬ B.mem (z 0) := by
  simp only [notMemIntervalQF, QFFormula.eval_or, QFFormula.eval_rel, ufliaBg_evalRelLtDom,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, DomTerm.eval_var,
    DomTerm.eval_lit, IntInterval.mem_iff]
  omega

@[simp]
theorem notMemIntervalQF_ufApps {C : Type uC} {F : Type uF} (B : IntInterval) :
    (notMemIntervalQF (C := C) (F := F) B).ufApps = ∅ := by
  ext p
  simp only [notMemIntervalQF, QFFormula.ufApps_or, QFFormula.ufApps_rel, Set.mem_union,
    Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro (⟨j, _⟩ | ⟨j, _⟩) <;> exact Fin.elim0 j

@[simp]
theorem notMemIntervalQF_consts {C : Type uC} {F : Type uF} (B : IntInterval) :
    (notMemIntervalQF (C := C) (F := F) B).consts = ∅ := by
  ext c
  simp only [notMemIntervalQF, QFFormula.consts_or, QFFormula.consts_rel, Set.mem_union,
    Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro ((⟨i, hi⟩ | ⟨j, _⟩) | (⟨i, hi⟩ | ⟨j, _⟩))
  · fin_cases i <;> simp at hi
  · exact Fin.elim0 j
  · fin_cases i <;> simp at hi
  · exact Fin.elim0 j

/-- Translate a `UfliaProblem` `φ = F ∧ ∀ x. Q` directly into a Section 5 `UniversalFormula`. -/
def UfliaProblem.toUniversalFormula {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaProblem C F) : UniversalFormula ufliaBg C (UnaryUF F) 1 where
  ground := φ.ground.toQFFormula.subst (fun _ ↦ 0)
  body := φ.body.toQFFormula

/-- Translate `φ` and interval `B` into the Section 5 formula
`F ∧ (⋀_{x ∈ B} Q[x]) ∧ ∀ x. (x ∉ B → Q)` appearing in Theorem 2 (`main.tex:664`). -/
noncomputable def UfliaProblem.toIntervalFormula {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (B : IntInterval) :
    UniversalFormula ufliaBg C (UnaryUF F) 1 where
  ground := .and (φ.ground.toQFFormula.subst (fun _ ↦ 0))
    (qfAndList (B.toFinset.toList.map fun z ↦ φ.body.toQFFormula.subst (fun _ ↦ z)))
  body := .imp (notMemIntervalQF B) φ.body.toQFFormula

@[simp]
theorem UfliaProblem.toIntervalFormula_ground {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (B : IntInterval) :
    (φ.toIntervalFormula B).ground =
      .and (φ.ground.toQFFormula.subst (fun _ ↦ 0))
        (qfAndList (B.toFinset.toList.map fun z ↦ φ.body.toQFFormula.subst (fun _ ↦ z))) := by
  simp only [UfliaProblem.toIntervalFormula]

@[simp]
theorem UfliaProblem.toIntervalFormula_body {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (B : IntInterval) :
    (φ.toIntervalFormula B).body = .imp (notMemIntervalQF B) φ.body.toQFFormula := by
  simp only [UfliaProblem.toIntervalFormula]

/-- Exact characterization of constants occurring in `t.toDomTerm`. -/
theorem LinTerm.consts_toDomTerm {C : Type uC} [DecidableEq C] (t : LinTerm C) (c : C) :
    c ∈ t.toDomTerm.consts ↔ c ∈ t.consts := by
  induction t with
  | var => simp [LinTerm.toDomTerm]
  | lit _ => simp [LinTerm.toDomTerm]
  | const c' => simp [LinTerm.toDomTerm]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [LinTerm.toDomTerm, DomTerm.consts_bgFunc, Set.mem_iUnion, LinTerm.consts_add,
      Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (ih₁.mp hi)
      · exact Or.inr (ih₂.mp hi)
    · rintro (h | h)
      · exact ⟨0, ih₁.mpr h⟩
      · exact ⟨1, ih₂.mpr h⟩
  | neg t ih =>
    simp only [LinTerm.toDomTerm, DomTerm.consts_bgFunc, Set.mem_iUnion, LinTerm.consts_neg]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact ih.mp hi, fun h ↦ ⟨0, ih.mpr h⟩⟩
  | smul _ t ih =>
    simp only [LinTerm.toDomTerm, DomTerm.consts_bgFunc, Set.mem_iUnion, LinTerm.consts_smul]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact ih.mp hi, fun h ↦ ⟨0, ih.mpr h⟩⟩

/-- Exact characterization of constants occurring in `e.toCodTerm`. -/
theorem UfliaTerm.consts_toCodTerm {C : Type uC} {F : Type uF} [DecidableEq C]
    (e : UfliaTerm C F) (c : C) : c ∈ e.toCodTerm.consts ↔ c ∈ e.consts := by
  induction e with
  | lin t =>
    simp only [UfliaTerm.toCodTerm, CodTerm.consts_bgFunc, Set.mem_union, Set.mem_iUnion,
      UfliaTerm.consts_lin]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, _⟩)
      · fin_cases i
        exact (LinTerm.consts_toDomTerm t c).mp hi
      · exact Fin.elim0 j
    · intro hc
      exact Or.inl ⟨0, (LinTerm.consts_toDomTerm t c).mpr hc⟩
  | app f t =>
    simp only [UfliaTerm.toCodTerm, CodTerm.consts_ufApp, Set.mem_iUnion, UfliaTerm.consts_app]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact (LinTerm.consts_toDomTerm t c).mp hi,
      fun h ↦ ⟨0, (LinTerm.consts_toDomTerm t c).mpr h⟩⟩
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [UfliaTerm.toCodTerm, CodTerm.consts_bgFunc, Set.mem_union, Set.mem_iUnion,
      UfliaTerm.consts_add, Finset.mem_union]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        · exact Or.inl (ih₁.mp hj)
        · exact Or.inr (ih₂.mp hj)
    · rintro (h | h)
      · exact Or.inr ⟨0, ih₁.mpr h⟩
      · exact Or.inr ⟨1, ih₂.mpr h⟩
  | neg e ih =>
    simp only [UfliaTerm.toCodTerm, CodTerm.consts_bgFunc, Set.mem_union, Set.mem_iUnion,
      UfliaTerm.consts_neg]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        exact ih.mp hj
    · intro h
      exact Or.inr ⟨0, ih.mpr h⟩
  | smul _ e ih =>
    simp only [UfliaTerm.toCodTerm, CodTerm.consts_bgFunc, Set.mem_union, Set.mem_iUnion,
      UfliaTerm.consts_smul]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        exact ih.mp hj
    · intro h
      exact Or.inr ⟨0, ih.mpr h⟩

/-- Exact characterization of constants occurring in `φ.toQFFormula`. -/
theorem UfliaQF.consts_toQFFormula {C : Type uC} {F : Type uF} [DecidableEq C]
    (φ : UfliaQF C F) (c : C) : c ∈ φ.toQFFormula.consts ↔ c ∈ φ.consts := by
  induction φ with
  | falsum => simp [UfliaQF.toQFFormula]
  | verum => simp [UfliaQF.toQFFormula]
  | eq e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.consts_eqCod, Set.mem_union, UfliaQF.consts_eq,
      Finset.mem_union, UfliaTerm.consts_toCodTerm]
  | lt e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.consts_rel, Set.mem_union, Set.mem_iUnion,
      UfliaQF.consts_lt, Finset.mem_union]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        · exact Or.inl ((UfliaTerm.consts_toCodTerm e₁ c).mp hj)
        · exact Or.inr ((UfliaTerm.consts_toCodTerm e₂ c).mp hj)
    · rintro (h | h)
      · exact Or.inr ⟨0, (UfliaTerm.consts_toCodTerm e₁ c).mpr h⟩
      · exact Or.inr ⟨1, (UfliaTerm.consts_toCodTerm e₂ c).mpr h⟩
  | le e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.consts_rel, Set.mem_union, Set.mem_iUnion,
      UfliaQF.consts_le, Finset.mem_union]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        · exact Or.inl ((UfliaTerm.consts_toCodTerm e₁ c).mp hj)
        · exact Or.inr ((UfliaTerm.consts_toCodTerm e₂ c).mp hj)
    · rintro (h | h)
      · exact Or.inr ⟨0, (UfliaTerm.consts_toCodTerm e₁ c).mpr h⟩
      · exact Or.inr ⟨1, (UfliaTerm.consts_toCodTerm e₂ c).mpr h⟩
  | dvd _ e =>
    simp only [UfliaQF.toQFFormula, QFFormula.consts_rel, Set.mem_union, Set.mem_iUnion,
      UfliaQF.consts_dvd]
    constructor
    · rintro (⟨i, _⟩ | ⟨j, hj⟩)
      · exact Fin.elim0 i
      · fin_cases j
        exact (UfliaTerm.consts_toCodTerm e c).mp hj
    · intro h
      exact Or.inr ⟨0, (UfliaTerm.consts_toCodTerm e c).mpr h⟩
  | not φ ih => simp [UfliaQF.toQFFormula, ih]
  | and φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [UfliaQF.toQFFormula, ih₁, ih₂]

/-- Exact characterization of uninterpreted function applications in `e.toCodTerm`. -/
theorem UfliaTerm.ufApps_toCodTerm {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (e : UfliaTerm C F) (p : Σ k : ℕ, UnaryUF F k × (Fin k → DomTerm ufliaBg C 1)) :
    p ∈ e.toCodTerm.ufApps ↔
      ∃ f t, (f, t) ∈ e.ufApps ∧ p = ⟨1, UnaryUF.sym f, ![t.toDomTerm]⟩ := by
  induction e with
  | lin _ =>
    simp only [UfliaTerm.toCodTerm, CodTerm.ufApps_bgFunc, Set.mem_iUnion, UfliaTerm.ufApps_lin,
      Finset.notMem_empty, false_and, exists_false, iff_false]
    rintro ⟨j, _⟩
    exact Fin.elim0 j
  | app f t =>
    simp [UfliaTerm.toCodTerm]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [UfliaTerm.toCodTerm, CodTerm.ufApps_bgFunc, Set.mem_iUnion, UfliaTerm.ufApps_add,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · obtain ⟨f, t, ht, hp⟩ := ih₁.mp hj
        exact ⟨f, t, Or.inl ht, hp⟩
      · obtain ⟨f, t, ht, hp⟩ := ih₂.mp hj
        exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact ⟨0, ih₁.mpr ⟨f, t, ht, hp⟩⟩
      · exact ⟨1, ih₂.mpr ⟨f, t, ht, hp⟩⟩
  | neg e ih =>
    simp only [UfliaTerm.toCodTerm, CodTerm.ufApps_bgFunc, Set.mem_iUnion, UfliaTerm.ufApps_neg]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact ih.mp hj, fun h ↦ ⟨0, ih.mpr h⟩⟩
  | smul _ e ih =>
    simp only [UfliaTerm.toCodTerm, CodTerm.ufApps_bgFunc, Set.mem_iUnion, UfliaTerm.ufApps_smul]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact ih.mp hj, fun h ↦ ⟨0, ih.mpr h⟩⟩

/-- Exact characterization of uninterpreted function applications in `φ.toQFFormula`. -/
theorem UfliaQF.ufApps_toQFFormula {C : Type uC} {F : Type uF} [DecidableEq C] [DecidableEq F]
    (φ : UfliaQF C F) (p : Σ k : ℕ, UnaryUF F k × (Fin k → DomTerm ufliaBg C 1)) :
    p ∈ φ.toQFFormula.ufApps ↔
      ∃ f t, (f, t) ∈ φ.ufApps ∧ p = ⟨1, UnaryUF.sym f, ![t.toDomTerm]⟩ := by
  induction φ with
  | falsum => simp [UfliaQF.toQFFormula]
  | verum => simp [UfliaQF.toQFFormula]
  | eq e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_eqCod, Set.mem_union,
      UfliaTerm.ufApps_toCodTerm, UfliaQF.ufApps_eq, Finset.mem_union]
    constructor
    · rintro (⟨f, t, ht, hp⟩ | ⟨f, t, ht, hp⟩)
      · exact ⟨f, t, Or.inl ht, hp⟩
      · exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact Or.inl ⟨f, t, ht, hp⟩
      · exact Or.inr ⟨f, t, ht, hp⟩
  | lt e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_rel, Set.mem_iUnion, UfliaQF.ufApps_lt,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · obtain ⟨f, t, ht, hp⟩ := (UfliaTerm.ufApps_toCodTerm e₁ p).mp hj
        exact ⟨f, t, Or.inl ht, hp⟩
      · obtain ⟨f, t, ht, hp⟩ := (UfliaTerm.ufApps_toCodTerm e₂ p).mp hj
        exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact ⟨0, (UfliaTerm.ufApps_toCodTerm e₁ p).mpr ⟨f, t, ht, hp⟩⟩
      · exact ⟨1, (UfliaTerm.ufApps_toCodTerm e₂ p).mpr ⟨f, t, ht, hp⟩⟩
  | le e₁ e₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_rel, Set.mem_iUnion, UfliaQF.ufApps_le,
      Finset.mem_union]
    constructor
    · rintro ⟨j, hj⟩
      fin_cases j
      · obtain ⟨f, t, ht, hp⟩ := (UfliaTerm.ufApps_toCodTerm e₁ p).mp hj
        exact ⟨f, t, Or.inl ht, hp⟩
      · obtain ⟨f, t, ht, hp⟩ := (UfliaTerm.ufApps_toCodTerm e₂ p).mp hj
        exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact ⟨0, (UfliaTerm.ufApps_toCodTerm e₁ p).mpr ⟨f, t, ht, hp⟩⟩
      · exact ⟨1, (UfliaTerm.ufApps_toCodTerm e₂ p).mpr ⟨f, t, ht, hp⟩⟩
  | dvd _ e =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_rel, Set.mem_iUnion, UfliaQF.ufApps_dvd]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; exact (UfliaTerm.ufApps_toCodTerm e p).mp hj,
      fun h ↦ ⟨0, (UfliaTerm.ufApps_toCodTerm e p).mpr h⟩⟩
  | not φ ih => simp [UfliaQF.toQFFormula, ih]
  | and φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_and, Set.mem_union, ih₁, ih₂,
      UfliaQF.ufApps_and, Finset.mem_union]
    constructor
    · rintro (⟨f, t, ht, hp⟩ | ⟨f, t, ht, hp⟩)
      · exact ⟨f, t, Or.inl ht, hp⟩
      · exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact Or.inl ⟨f, t, ht, hp⟩
      · exact Or.inr ⟨f, t, ht, hp⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_or, Set.mem_union, ih₁, ih₂,
      UfliaQF.ufApps_or, Finset.mem_union]
    constructor
    · rintro (⟨f, t, ht, hp⟩ | ⟨f, t, ht, hp⟩)
      · exact ⟨f, t, Or.inl ht, hp⟩
      · exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact Or.inl ⟨f, t, ht, hp⟩
      · exact Or.inr ⟨f, t, ht, hp⟩
  | imp φ ψ ih₁ ih₂ =>
    simp only [UfliaQF.toQFFormula, QFFormula.ufApps_imp, Set.mem_union, ih₁, ih₂,
      UfliaQF.ufApps_imp, Finset.mem_union]
    constructor
    · rintro (⟨f, t, ht, hp⟩ | ⟨f, t, ht, hp⟩)
      · exact ⟨f, t, Or.inl ht, hp⟩
      · exact ⟨f, t, Or.inr ht, hp⟩
    · rintro ⟨f, t, ht | ht, hp⟩
      · exact Or.inl ⟨f, t, ht, hp⟩
      · exact Or.inr ⟨f, t, ht, hp⟩

/-- Satisfaction of `φ.toUniversalFormula` matches `φ.SatisfiedBy`. -/
theorem UfliaProblem.toUniversalFormula_satisfiedBy_iff {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (ℐ : Interp ℤ ℤ C (UnaryUF F)) :
    φ.toUniversalFormula.SatisfiedBy ℐ ↔ φ.SatisfiedBy ℐ.evalConst (ofSection5Fun ℐ) := by
  simp only [UniversalFormula.satisfiedBy_iff, UfliaProblem.toUniversalFormula,
    QFFormula.eval_subst, UfliaQF.eval_toQFFormula, UfliaProblem.satisfiedBy_iff]
  constructor
  · rintro ⟨hg, hb⟩
    exact ⟨hg, fun x ↦ hb (fun _ ↦ x)⟩
  · rintro ⟨hg, hb⟩
    exact ⟨hg, fun z ↦ hb (z 0)⟩

/-- Satisfiability of `φ.toUniversalFormula` matches `φ.IsSatisfiable`. -/
theorem UfliaProblem.toUniversalFormula_isSatisfiable_iff {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) :
    φ.toUniversalFormula.IsSatisfiable ↔ φ.IsSatisfiable := by
  rw [UniversalFormula.isSatisfiable_iff, UfliaProblem.isSatisfiable_iff]
  constructor
  · rintro ⟨ℐ, hℐ⟩
    exact ⟨ℐ.evalConst, ofSection5Fun ℐ, (φ.toUniversalFormula_satisfiedBy_iff ℐ).mp hℐ⟩
  · rintro ⟨ρ, fVal, h⟩
    refine ⟨toSection5Interp ρ fVal, (φ.toUniversalFormula_satisfiedBy_iff _).mpr ?_⟩
    have h1 : (toSection5Interp ρ fVal).evalConst = ρ :=
      funext (toSection5Interp_evalConst ρ fVal)
    have h2 : ofSection5Fun (toSection5Interp ρ fVal) = fVal :=
      funext fun f ↦ funext fun n ↦ ofSection5Fun_toSection5Interp ρ fVal f n
    rw [h1, h2]
    exact h

/-- Satisfaction of the interval-split formula `F ∧ (⋀_{x ∈ B} Q[x]) ∧ ∀ x. (x ∉ B → Q)` is
logically equivalent to satisfaction of `φ = F ∧ ∀ x. Q` (`main.tex:664`). -/
theorem UfliaProblem.toIntervalFormula_satisfiedBy_iff {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (B : IntInterval)
    (ℐ : Interp ℤ ℤ C (UnaryUF F)) :
    (φ.toIntervalFormula B).SatisfiedBy ℐ ↔ φ.SatisfiedBy ℐ.evalConst (ofSection5Fun ℐ) := by
  simp only [UniversalFormula.satisfiedBy_iff, UfliaProblem.toIntervalFormula, QFFormula.eval_and,
    QFFormula.eval_subst, UfliaQF.eval_toQFFormula, qfAndList_eval, List.mem_map,
    Finset.mem_toList, IntInterval.mem_toFinset_iff, QFFormula.eval_imp, notMemIntervalQF_eval,
    UfliaProblem.satisfiedBy_iff]
  constructor
  · rintro ⟨⟨hg, hB⟩, hout⟩
    refine ⟨hg, fun x ↦ ?_⟩
    by_cases hx : B.mem x
    · have hmem := hB (φ.body.toQFFormula.subst fun _ ↦ x) ⟨x, hx, rfl⟩
      simpa only [QFFormula.eval_subst, UfliaQF.eval_toQFFormula] using hmem
    · exact hout (fun _ ↦ x) hx
  · rintro ⟨hg, hall⟩
    refine ⟨⟨hg, ?_⟩, fun z _ ↦ hall (z 0)⟩
    rintro _ ⟨x, _, rfl⟩
    simpa only [QFFormula.eval_subst, UfliaQF.eval_toQFFormula] using hall x

/-- Satisfiability of `φ.toIntervalFormula B` is equivalent to satisfiability of `φ`. -/
theorem UfliaProblem.toIntervalFormula_isSatisfiable_iff {C : Type uC} {F : Type uF}
    [DecidableEq C] [DecidableEq F] (φ : UfliaProblem C F) (B : IntInterval) :
    (φ.toIntervalFormula B).IsSatisfiable ↔ φ.IsSatisfiable := by
  rw [UniversalFormula.isSatisfiable_iff, UfliaProblem.isSatisfiable_iff]
  constructor
  · rintro ⟨ℐ, hℐ⟩
    exact ⟨ℐ.evalConst, ofSection5Fun ℐ, (φ.toIntervalFormula_satisfiedBy_iff B ℐ).mp hℐ⟩
  · rintro ⟨ρ, fVal, h⟩
    refine ⟨toSection5Interp ρ fVal, (φ.toIntervalFormula_satisfiedBy_iff B _).mpr ?_⟩
    have h1 : (toSection5Interp ρ fVal).evalConst = ρ :=
      funext (toSection5Interp_evalConst ρ fVal)
    have h2 : ofSection5Fun (toSection5Interp ρ fVal) = fVal :=
      funext fun f ↦ funext fun n ↦ ofSection5Fun_toSection5Interp ρ fVal f n
    rw [h1, h2]
    exact h

end Papers.arxiv_2602_16335
