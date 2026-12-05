module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Basic.Rel
import Papers.arxiv_2603_09569.PropCalc

/-!
# System IU: Ignorance as Unknown Truth

This module formalizes the standard Kripke logic of *ignorance as unknown truth* (`IU`) together
with its syntax, semantics, Hilbert calculus, soundness, replacement of equivalents, and
completeness, as presented in Section 2 of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance
with(out) Grasping* (`arXiv:2603.09569v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_09569.IUFormula`: syntax of `IU` over atom type `K`, with derived
  connectives `or`, `imp`, `iff`, uniform substitution `subst`, Boolean evaluation `evalBool`, and
  propositional tautology predicate `IsPropTautology`.
- `Papers.arxiv_2603_09569.IUFormula.Satisfies`,
  `Papers.arxiv_2603_09569.IUFormula.ValidInModel`,
  `Papers.arxiv_2603_09569.IUFormula.ValidOnFrame`,
  `Papers.arxiv_2603_09569.IUFormula.IsKripkeValid`: standard Kripke semantics and validity for
  `IUFormula`.
- `Papers.arxiv_2603_09569.IUProves`: Hilbert-style axiomatization `IU` with `CPL`, `MP`, `US`,
  `A1_IU`, `A2_IU`, `A3_IU`, and `R_IU`.
- `Papers.arxiv_2603_09569.IUProves.validOnFrame`,
  `Papers.arxiv_2603_09569.IUProves.isKripkeValid`: soundness of `IU` on arbitrary frames and
  nonempty Kripke models.
- `Papers.arxiv_2603_09569.IUProves.re`: derived replacement of equivalents rule for $\neg I^u$.
- `Papers.arxiv_2603_09569.iuProves_of_isKripkeValid`,
  `Papers.arxiv_2603_09569.iuProves_iff_isKripkeValid`: canonical-model completeness and
  soundness-and-completeness characterization of `IU` for nontrivial atom types.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 2, lines 140–177):
  Kripke clause for $I^u$ and Hilbert system `IU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09569

section SystemIU

universe u w

/-- Formulas of the logic of ignorance as unknown truth `IU` over atom type `K`. -/
inductive IUFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$. -/
  | var (k : K) : IUFormula K
  /-- Verum $\top$. -/
  | top : IUFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : IUFormula K) : IUFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : IUFormula K) : IUFormula K
  /-- Ignorance as unknown truth $I^u \varphi$. -/
  | iu (φ : IUFormula K) : IUFormula K

namespace IUFormula

/-- Default formula $\top$ in `IUFormula K`. -/
instance instInhabited {K : Type u} : Inhabited (IUFormula K) := ⟨.top⟩

/-- `IUFormula K` is nontrivial ($\top \ne \neg \top$). -/
instance instNontrivial {K : Type u} : Nontrivial (IUFormula K) :=
  ⟨⟨.top, .neg .top, by rintro ⟨⟩⟩⟩

variable {K : Type u} {W : Type w}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
def or (φ ψ : IUFormula K) : IUFormula K := (φ.neg.and ψ.neg).neg

lemma or_def (φ ψ : IUFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
def imp (φ ψ : IUFormula K) : IUFormula K := (φ.and ψ.neg).neg

lemma imp_def (φ ψ : IUFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := by rfl

/-- Derived material biconditional $\varphi \leftrightarrow \psi$. -/
def iff (φ ψ : IUFormula K) : IUFormula K := (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : IUFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Simultaneous uniform substitution $\varphi[p_k \mapsto \sigma(k)]$. -/
def subst (σ : K → IUFormula K) : IUFormula K → IUFormula K
  | .var k => σ k
  | .top => .top
  | .neg φ => (φ.subst σ).neg
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .iu φ => (φ.subst σ).iu

lemma subst_def (σ : K → IUFormula K) (φ : IUFormula K) :
    φ.subst σ = match φ with
      | .var k => σ k
      | .top => .top
      | .neg ψ => (ψ.subst σ).neg
      | .and ψ χ => (ψ.subst σ).and (χ.subst σ)
      | .iu ψ => (ψ.subst σ).iu := by
  cases φ <;> rfl

@[simp, grind =] theorem subst_var (σ : K → IUFormula K) (k : K) :
    (var k).subst σ = σ k := by rfl

@[simp, grind =] theorem subst_top (σ : K → IUFormula K) :
    (top : IUFormula K).subst σ = .top := by rfl

@[simp, grind =] theorem subst_neg (σ : K → IUFormula K) (φ : IUFormula K) :
    φ.neg.subst σ = (φ.subst σ).neg := by rfl

@[simp, grind =] theorem subst_and (σ : K → IUFormula K) (φ ψ : IUFormula K) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_or (σ : K → IUFormula K) (φ ψ : IUFormula K) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by
  rw [or_def, or_def, subst_neg, subst_and, subst_neg, subst_neg]

@[simp, grind =] theorem subst_imp (σ : K → IUFormula K) (φ ψ : IUFormula K) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by
  rw [imp_def, imp_def, subst_neg, subst_and, subst_neg]

@[simp, grind =] theorem subst_iff (σ : K → IUFormula K) (φ ψ : IUFormula K) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := by
  rw [iff_def, iff_def, subst_and, subst_imp, subst_imp]

@[simp, grind =] theorem subst_iu (σ : K → IUFormula K) (φ : IUFormula K) :
    φ.iu.subst σ = (φ.subst σ).iu := by rfl

/-- Classical Boolean truth evaluation of an `IUFormula K` relative to `ν` on atomic and
$I^u$-subformulas. -/
def evalBool (ν : IUFormula K → Bool) : IUFormula K → Bool
  | .var k => ν (.var k)
  | .top => true
  | .neg φ => !(φ.evalBool ν)
  | .and φ ψ => (φ.evalBool ν) && (ψ.evalBool ν)
  | .iu φ => ν (.iu φ)

lemma evalBool_def (ν : IUFormula K → Bool) (φ : IUFormula K) :
    φ.evalBool ν = match φ with
      | .var k => ν (.var k)
      | .top => true
      | .neg ψ => !(ψ.evalBool ν)
      | .and ψ χ => (ψ.evalBool ν) && (χ.evalBool ν)
      | .iu ψ => ν (.iu ψ) := by
  cases φ <;> rfl

@[simp, grind =] theorem evalBool_var (ν : IUFormula K → Bool) (k : K) :
    (var k).evalBool ν = ν (.var k) := by rfl

@[simp, grind =] theorem evalBool_top (ν : IUFormula K → Bool) :
    (top : IUFormula K).evalBool ν = true := by rfl

@[simp, grind =] theorem evalBool_neg (ν : IUFormula K → Bool) (φ : IUFormula K) :
    φ.neg.evalBool ν = !(φ.evalBool ν) := by rfl

@[simp, grind =] theorem evalBool_and (ν : IUFormula K → Bool) (φ ψ : IUFormula K) :
    (φ.and ψ).evalBool ν = (φ.evalBool ν && ψ.evalBool ν) := by rfl

@[simp, grind =] theorem evalBool_or (ν : IUFormula K → Bool) (φ ψ : IUFormula K) :
    (φ.or ψ).evalBool ν = (φ.evalBool ν || ψ.evalBool ν) := by
  rw [or_def, evalBool_neg, evalBool_and, evalBool_neg, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_imp (ν : IUFormula K → Bool) (φ ψ : IUFormula K) :
    (φ.imp ψ).evalBool ν = (!(φ.evalBool ν) || ψ.evalBool ν) := by
  rw [imp_def, evalBool_neg, evalBool_and, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_iff (ν : IUFormula K → Bool) (φ ψ : IUFormula K) :
    (φ.iff ψ).evalBool ν = (φ.evalBool ν == ψ.evalBool ν) := by
  rw [iff_def, evalBool_and, evalBool_imp, evalBool_imp]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_iu (ν : IUFormula K → Bool) (φ : IUFormula K) :
    φ.iu.evalBool ν = ν (.iu φ) := by rfl

/-- Classical propositional tautology predicate for `IUFormula K`. -/
def IsPropTautology (φ : IUFormula K) : Prop :=
  ∀ ν : IUFormula K → Bool, φ.evalBool ν = true

lemma isPropTautology_def (φ : IUFormula K) :
    φ.IsPropTautology = (∀ ν : IUFormula K → Bool, φ.evalBool ν = true) := by rfl

@[simp, grind =] theorem isPropTautology_iff {φ : IUFormula K} :
    φ.IsPropTautology ↔ ∀ ν : IUFormula K → Bool, φ.evalBool ν = true := by rfl

/-- Kripke satisfaction relation $(W, R, v), w \models \varphi$ for `IUFormula K`. -/
def Satisfies (R : SetRel W W) (v : K → Set W) (w : W) : IUFormula K → Prop
  | .var k => w ∈ v k
  | .top => True
  | .neg φ => ¬ φ.Satisfies R v w
  | .and φ ψ => φ.Satisfies R v w ∧ ψ.Satisfies R v w
  | .iu φ => φ.Satisfies R v w ∧ ∃ w' : W, (w, w') ∈ R ∧ ¬ φ.Satisfies R v w'

lemma satisfies_def (R : SetRel W W) (v : K → Set W) (w : W) (φ : IUFormula K) :
    φ.Satisfies R v w = match φ with
      | .var k => w ∈ v k
      | .top => True
      | .neg ψ => ¬ ψ.Satisfies R v w
      | .and ψ χ => ψ.Satisfies R v w ∧ χ.Satisfies R v w
      | .iu ψ => ψ.Satisfies R v w ∧ ∃ w' : W, (w, w') ∈ R ∧ ¬ ψ.Satisfies R v w' := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfies_var {R : SetRel W W} {v : K → Set W} {w : W} {k : K} :
    (var k).Satisfies R v w ↔ w ∈ v k := by rfl

@[simp, grind =] theorem satisfies_top {R : SetRel W W} {v : K → Set W} {w : W} :
    (top : IUFormula K).Satisfies R v w ↔ True := by rfl

@[simp, grind =] theorem satisfies_neg {R : SetRel W W} {v : K → Set W} {w : W}
    {φ : IUFormula K} : φ.neg.Satisfies R v w ↔ ¬ φ.Satisfies R v w := by rfl

@[simp, grind =] theorem satisfies_and {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : IUFormula K} :
    (φ.and ψ).Satisfies R v w ↔ φ.Satisfies R v w ∧ ψ.Satisfies R v w := by rfl

@[simp, grind =] theorem satisfies_or {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : IUFormula K} :
    (φ.or ψ).Satisfies R v w ↔ φ.Satisfies R v w ∨ ψ.Satisfies R v w := by
  rw [or_def, satisfies_neg, satisfies_and, satisfies_neg, satisfies_neg]
  tauto

@[simp, grind =] theorem satisfies_imp {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : IUFormula K} :
    (φ.imp ψ).Satisfies R v w ↔ (φ.Satisfies R v w → ψ.Satisfies R v w) := by
  rw [imp_def, satisfies_neg, satisfies_and, satisfies_neg]
  tauto

@[simp, grind =] theorem satisfies_iff {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : IUFormula K} :
    (φ.iff ψ).Satisfies R v w ↔ (φ.Satisfies R v w ↔ ψ.Satisfies R v w) := by
  rw [iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  tauto

@[simp, grind =] theorem satisfies_iu {R : SetRel W W} {v : K → Set W} {w : W}
    {φ : IUFormula K} :
    φ.iu.Satisfies R v w ↔
      φ.Satisfies R v w ∧ ∃ w' : W, (w, w') ∈ R ∧ ¬ φ.Satisfies R v w' := by rfl

private theorem evalBool_decide_iff_satisfies (R : SetRel W W) (v : K → Set W)
    (w : W) (φ : IUFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies R v w)) = true ↔
      φ.Satisfies R v w := by
  classical
  induction φ with
  | var k => simp
  | top => simp
  | neg ψ ih => simp [Bool.eq_false_iff, ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | iu ψ => simp

/-- Semantic substitution lemma for `IUFormula.subst`. -/
theorem satisfies_subst {R : SetRel W W} {v : K → Set W} (σ : K → IUFormula K)
    (w : W) (φ : IUFormula K) :
    (φ.subst σ).Satisfies R v w ↔
      φ.Satisfies R (fun k ↦ {u | (σ k).Satisfies R v u}) w := by
  induction φ generalizing w with
  | var k => simp [satisfies_var]
  | top => simp [satisfies_top]
  | neg ψ ih => simp [ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | iu ψ ih => simp [ih]

/-- Model validity $(R, v) \models \varphi$ for `IUFormula K`. -/
def ValidInModel (R : SetRel W W) (v : K → Set W) (φ : IUFormula K) : Prop :=
  ∀ w : W, φ.Satisfies R v w

lemma validInModel_def (R : SetRel W W) (v : K → Set W) (φ : IUFormula K) :
    φ.ValidInModel R v = ∀ w : W, φ.Satisfies R v w := by rfl

@[simp, grind =] theorem validInModel_iff {R : SetRel W W} {v : K → Set W} {φ : IUFormula K} :
    φ.ValidInModel R v ↔ ∀ w : W, φ.Satisfies R v w := by rfl

/-- Frame validity $R \models \varphi$ for `IUFormula K`. -/
def ValidOnFrame (R : SetRel W W) (φ : IUFormula K) : Prop :=
  ∀ v : K → Set W, φ.ValidInModel R v

lemma validOnFrame_def (R : SetRel W W) (φ : IUFormula K) :
    φ.ValidOnFrame R = ∀ v : K → Set W, φ.ValidInModel R v := by rfl

@[simp, grind =] theorem validOnFrame_iff {R : SetRel W W} {φ : IUFormula K} :
    φ.ValidOnFrame R ↔ ∀ (v : K → Set W) (w : W), φ.Satisfies R v w := by rfl

/-- Standard Kripke validity for `IUFormula K` across all nonempty Kripke models in `Type u`. -/
def IsKripkeValid (φ : IUFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v

lemma isKripkeValid_def (φ : IUFormula K) :
    φ.IsKripkeValid =
      (∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v) := by
  rfl

@[simp, grind =] theorem isKripkeValid_iff {φ : IUFormula K} :
    φ.IsKripkeValid ↔
      ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v := by
  rfl

/-- Modus ponens for `IUFormula.ValidOnFrame`. -/
theorem ValidOnFrame.mp {R : SetRel W W} {φ ψ : IUFormula K}
    (himp : (φ.imp ψ).ValidOnFrame R) (hφ : φ.ValidOnFrame R) : ψ.ValidOnFrame R :=
  fun v w ↦ satisfies_imp.mp (himp v w) (hφ v w)

end IUFormula

variable {K : Type u}

/-- Hilbert-style axiomatization `IU` for ignorance as unknown truth. -/
inductive IUProves {K : Type u} : IUFormula K → Prop
  /-- Classical propositional tautologies. -/
  | cpl {φ : IUFormula K} : φ.IsPropTautology → IUProves φ
  /-- Modus ponens. -/
  | mp {φ ψ : IUFormula K} : IUProves (φ.imp ψ) → IUProves φ → IUProves ψ
  /-- Uniform substitution `US`. -/
  | us {φ : IUFormula K} (σ : K → IUFormula K) : IUProves φ → IUProves (φ.subst σ)
  /-- Axiom `A1_IU`: $\neg I^u \top$. -/
  | a1 : IUProves IUFormula.top.iu.neg
  /-- Axiom `A2_IU`: $\neg p \to \neg I^u p$. -/
  | a2 (p : K) : IUProves ((IUFormula.var p).neg.imp (IUFormula.var p).iu.neg)
  /-- Axiom `A3_IU`: $(\neg I^u p \land \neg I^u q) \to \neg I^u (p \land q)$. -/
  | a3 (p q : K) :
      IUProves ((((IUFormula.var p).iu.neg).and ((IUFormula.var q).iu.neg)).imp
        ((IUFormula.var p).and (IUFormula.var q)).iu.neg)
  /-- Rule `R_IU`: from $\vdash \varphi \to \psi$ infer $\vdash (\neg I^u \varphi \land \varphi)
  \to \neg I^u \psi$. -/
  | r_iu {φ ψ : IUFormula K} :
      IUProves (φ.imp ψ) → IUProves (((φ.iu.neg).and φ).imp ψ.iu.neg)

/-- Soundness of system `IU` on every frame $(W, R)$ across arbitrary world universes. -/
theorem IUProves.validOnFrame {W : Type w} (R : SetRel W W) {φ : IUFormula K} (h : IUProves φ) :
    φ.ValidOnFrame R := by
  induction h with
  | cpl ht =>
    intro v w
    rw [← IUFormula.evalBool_decide_iff_satisfies R v w]
    exact ht _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | us σ _ ih =>
    intro v w
    rw [IUFormula.satisfies_subst]
    exact ih (fun k ↦ {u | (σ k).Satisfies R v u}) w
  | a1 => intro v w; simp
  | a2 p =>
    intro v w
    simp only [IUFormula.satisfies_imp, IUFormula.satisfies_neg, IUFormula.satisfies_iu,
      IUFormula.satisfies_var]
    exact fun hnp ⟨hp, _⟩ ↦ hnp hp
  | a3 p q =>
    intro v w
    simp only [IUFormula.satisfies_imp, IUFormula.satisfies_and, IUFormula.satisfies_neg,
      IUFormula.satisfies_iu, IUFormula.satisfies_var]
    rintro ⟨hnp, hnq⟩ ⟨⟨hp, hq⟩, ⟨w', hww', hn⟩⟩
    exact hn ⟨Classical.byContradiction fun h ↦ hnp ⟨hp, ⟨w', hww', h⟩⟩,
      Classical.byContradiction fun h ↦ hnq ⟨hq, ⟨w', hww', h⟩⟩⟩
  | @r_iu φ ψ _ ih =>
    intro v w
    simp only [IUFormula.satisfies_imp, IUFormula.satisfies_and, IUFormula.satisfies_neg,
      IUFormula.satisfies_iu]
    rintro ⟨hnφ, hφ⟩ ⟨-, ⟨w', hww', hnψ⟩⟩
    exact hnψ ((IUFormula.satisfies_imp.mp (ih v w'))
      (Classical.byContradiction fun hnφ' ↦ hnφ ⟨hφ, ⟨w', hww', hnφ'⟩⟩))

/-- Soundness of system `IU` with respect to standard Kripke validity. -/
theorem IUProves.isKripkeValid {φ : IUFormula K} (h : IUProves φ) : φ.IsKripkeValid :=
  fun _ _ R v ↦ h.validOnFrame R v

private def iuOps (K : Type u) : PropOps (IUFormula K) where
  neg := IUFormula.neg
  and := IUFormula.and
  or := IUFormula.or
  imp := IUFormula.imp
  iff := IUFormula.iff
  evalBool := IUFormula.evalBool

private lemma iuCalc (K : Type u) : IsClassicalCalc (iuOps K) IUProves :=
  (isClassicalCalc_def (iuOps K) IUProves).mpr
    ⟨IUFormula.or_def, IUFormula.imp_def, IUFormula.iff_def,
      IUFormula.evalBool_neg, IUFormula.evalBool_and, IUProves.cpl, IUProves.mp⟩

private lemma iu_a2_schema [Nonempty K] (φ : IUFormula K) : IUProves (φ.neg.imp φ.iu.neg) := by
  obtain ⟨p⟩ := ‹Nonempty K›
  simpa using IUProves.us (fun _ ↦ φ) (IUProves.a2 p)

private lemma iu_a3_schema [Nontrivial K] (φ ψ : IUFormula K) :
    IUProves ((φ.iu.neg.and ψ.iu.neg).imp (φ.and ψ).iu.neg) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  simpa [hpq.symm] using IUProves.us (fun k ↦ if k = p then φ else ψ) (IUProves.a3 p q)

private lemma iu_nec {φ : IUFormula K} (h : IUProves φ) : IUProves φ.iu.neg := by
  have hC := iuCalc K
  have htop : IUProves (IUFormula.top.imp φ) := hC.proves_of_imp₁ h fun ν ha ↦ by
    simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_top, Bool.not_true,
      Bool.false_or] at ha ⊢
    exact ha
  exact hC.proves_of_imp₂ (IUProves.r_iu htop) IUProves.a1 fun ν hr ha1 ↦ by
    simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_and, IUFormula.evalBool_neg,
      IUFormula.evalBool_top, IUFormula.evalBool_iu] at hr ha1 ⊢
    cases htop_iu : ν (.iu .top) <;> cases hφ_iu : ν (.iu φ) <;> simp_all

private lemma iu_re_imp [Nonempty K] {φ ψ : IUFormula K}
    (h1 : IUProves (φ.imp ψ)) (h2 : IUProves (ψ.imp φ)) :
    IUProves (φ.iu.neg.imp ψ.iu.neg) := by
  have hC := iuCalc K
  exact hC.proves_of_imp₃ h2 (IUProves.r_iu h1) (iu_a2_schema ψ) fun ν h21 hr ha2 ↦ by
    simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_and,
      IUFormula.evalBool_neg, IUFormula.evalBool_iu] at h21 hr ha2 ⊢
    cases hφ : φ.evalBool ν <;> cases hψ : ψ.evalBool ν <;>
      cases hiuφ : ν (.iu φ) <;> cases hiuψ : ν (.iu ψ) <;> simp_all

/-- Replacement of equivalents in `IU`: from $\vdash \varphi \leftrightarrow \psi$ infer
$\vdash \neg I^u \varphi \leftrightarrow \neg I^u \psi$. -/
theorem IUProves.re [Nonempty K] {φ ψ : IUFormula K} (h : IUProves (φ.iff ψ)) :
    IUProves (φ.iu.neg.iff ψ.iu.neg) := by
  have hC := iuCalc K
  have h12 : IUProves (φ.imp ψ) := hC.proves_of_imp₁ h fun ν he ↦ by
    simp only [iuOps, IUFormula.evalBool_iff, IUFormula.evalBool_imp] at he ⊢
    cases hφ : φ.evalBool ν <;> cases hψ : ψ.evalBool ν <;> simp_all
  have h21 : IUProves (ψ.imp φ) := hC.proves_of_imp₁ h fun ν he ↦ by
    simp only [iuOps, IUFormula.evalBool_iff, IUFormula.evalBool_imp] at he ⊢
    cases hφ : φ.evalBool ν <;> cases hψ : ψ.evalBool ν <;> simp_all
  exact hC.proves_of_imp₂ (iu_re_imp h12 h21) (iu_re_imp h21 h12) fun ν a b ↦ by
    simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_iff,
      IUFormula.evalBool_neg, IUFormula.evalBool_iu] at a b ⊢
    cases hiuφ : ν (.iu φ) <;> cases hiuψ : ν (.iu ψ) <;> simp_all

private lemma iu_re_taut [Nonempty K] {φ ψ : IUFormula K} (ht : (φ.iff ψ).IsPropTautology) :
    IUProves (φ.iu.neg.iff ψ.iu.neg) :=
  IUProves.re (IUProves.cpl ht)

private lemma iu_neg_iu_conjNonempty [Nontrivial K] {Γ : Set (IUFormula K)}
    (hΓ : IsMaxConsistent (iuOps K) IUProves Γ)
    (x : IUFormula K) (xs : List (IUFormula K))
    (hx : x.iu.neg ∈ Γ) (hxs : ∀ y ∈ xs, y.iu.neg ∈ Γ) :
    (conjNonempty IUFormula.and x xs).iu.neg ∈ Γ := by
  induction xs generalizing x with
  | nil =>
    rw [conjNonempty_nil]
    exact hx
  | cons y ys ih =>
    rw [conjNonempty_cons]
    have hrest := ih y (hxs y (by simp)) (fun z hz ↦ hxs z (by simp [hz]))
    exact (iuCalc K).mem_of_imp_mem hΓ
      (iu_a3_schema x (conjNonempty IUFormula.and y ys))
      (((iuCalc K).mem_and_iff hΓ _ _).mpr ⟨hx, hrest⟩)

private lemma iu_neg_iu_or_conjNonempty [Nontrivial K] {Γ : Set (IUFormula K)}
    (hΓ : IsMaxConsistent (iuOps K) IUProves Γ) (α x : IUFormula K) (xs : List (IUFormula K))
    (hx : (x.or α).iu.neg ∈ Γ) (hxs : ∀ y ∈ xs, (y.or α).iu.neg ∈ Γ) :
    ((conjNonempty IUFormula.and x xs).or α).iu.neg ∈ Γ := by
  have hc := iu_neg_iu_conjNonempty hΓ (x.or α) (xs.map (·.or α)) hx fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    exact hxs y hy
  have hre : IUProves ((conjNonempty IUFormula.and (x.or α) (xs.map (·.or α))).iu.neg.iff
      ((conjNonempty IUFormula.and x xs).or α).iu.neg) := by
    refine iu_re_taut fun ν ↦ ?_
    simp only [IUFormula.evalBool_iff, IUFormula.evalBool_or, beq_iff_eq]
    have h1 := (iuCalc K).evalBool_conjNonempty ν (x.or α) (xs.map (·.or α))
    have h2 := (iuCalc K).evalBool_conjNonempty ν x xs
    simp only [iuOps, IUFormula.evalBool_or, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Bool.or_eq_true] at h1 h2
    refine (by decide : ∀ a b : Bool, (a = true ↔ b = true) → a = b) _ _ ?_
    by_cases hA : IUFormula.evalBool ν α = true <;> simp [h1, h2, hA]
  exact ((iuCalc K).mem_iff_iff hΓ _ _).mp ((iuCalc K).mem_of_proves hΓ hre) |>.mp hc

private lemma iu_consistent_succ [Nontrivial K] {Γ : Set (IUFormula K)}
    (hΓ : IsMaxConsistent (iuOps K) IUProves Γ) {α : IUFormula K} (hα : α.iu ∈ Γ) :
    α ∈ Γ ∧
      Consistent (iuOps K) IUProves (insert α.neg {χ | ∀ ψ ∈ Γ, (χ.or ψ).iu.neg ∈ Γ}) := by
  have hC := iuCalc K
  have hαmem : α ∈ Γ := hC.mem_of_imp_mem hΓ (hC.proves_of_imp₁ (iu_a2_schema α) fun ν h ↦ by
    simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_neg,
      IUFormula.evalBool_iu] at h ⊢
    cases hαv : α.evalBool ν <;> cases hiu : ν (.iu α) <;> simp_all) hα
  refine ⟨hαmem, ?_⟩
  by_contra hc
  have hn : α.iu.neg ∉ Γ := fun hmem ↦
    ((hC.mem_neg_iff hΓ α.iu).mp hmem) hα
  obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hc
  cases l with
  | nil =>
    exact hn (hC.mem_of_proves hΓ (iu_nec (hC.proves_of_imp₁ hp fun ν h ↦ by
      simp only [chainImp_nil, iuOps, IUFormula.evalBool_neg] at h ⊢
      cases hαv : α.evalBool ν <;> simp_all)))
  | cons χ₀ l' =>
    let Φ := conjNonempty IUFormula.and χ₀ l'
    have himp : IUProves (Φ.imp α) :=
      hC.proves_of_imp₁ (hC.proves_conjNonempty_imp hp) fun ν h ↦ by
        simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_neg] at h ⊢
        dsimp only [Φ]
        cases hΦv : (conjNonempty IUFormula.and χ₀ l').evalBool ν <;>
          cases hαv : α.evalBool ν <;> simp_all
    have h1 : (Φ.or α).iu.neg ∈ Γ :=
      iu_neg_iu_or_conjNonempty hΓ α χ₀ l' (hl χ₀ (by simp) α hαmem)
        fun y hy ↦ hl y (by simp [hy]) α hαmem
    have h2 : (Φ.imp α).iu.neg ∈ Γ := hC.mem_of_proves hΓ (iu_nec himp)
    have h3 : ((Φ.or α).and (Φ.imp α)).iu.neg ∈ Γ :=
      hC.mem_of_imp_mem hΓ (iu_a3_schema (Φ.or α) (Φ.imp α))
        ((hC.mem_and_iff hΓ _ _).mpr ⟨h1, h2⟩)
    have hre : IUProves (((Φ.or α).and (Φ.imp α)).iu.neg.iff α.iu.neg) :=
      iu_re_taut fun ν ↦ by simp; cases Φ.evalBool ν <;> cases α.evalBool ν <;> simp
    exact hn (((hC.mem_iff_iff hΓ _ _).mp (hC.mem_of_proves hΓ hre)).mp h3)

/-- Completeness of system `IU` for nontrivial propositional-variable index types. -/
theorem iuProves_of_isKripkeValid [Nontrivial K] {φ : IUFormula K} (h : φ.IsKripkeValid) :
    IUProves φ := by
  by_contra hnot
  have hC := iuCalc K
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    IsClassicalCalc.lindenbaum (hC.consistent_singleton_neg_of_not_proves hnot)
  let W_c := {Γ : Set (IUFormula K) // IsMaxConsistent (iuOps K) IUProves Γ}
  have hne : Nonempty W_c := ⟨⟨Γ₀, hΓ₀⟩⟩
  let R_c : SetRel W_c W_c :=
    {p | ∀ χ : IUFormula K, (∀ ψ ∈ p.1.1, (χ.or ψ).iu.neg ∈ p.1.1) → χ ∈ p.2.1}
  let v_c : K → Set W_c := fun k ↦ {Γ | IUFormula.var k ∈ Γ.1}
  have htruth : ∀ (α : IUFormula K) (Γ : W_c), α.Satisfies R_c v_c Γ ↔ α ∈ Γ.1 := by
    intro α
    induction α with
    | var k => intro Γ; simp [IUFormula.satisfies_var, v_c]
    | top =>
      intro Γ
      simp only [IUFormula.satisfies_top, true_iff]
      exact hC.mem_of_proves Γ.2 (IUProves.cpl fun _ ↦ rfl)
    | neg α ih =>
      intro Γ
      simpa only [IUFormula.satisfies_neg, ih, iuOps] using (hC.mem_neg_iff Γ.2 α).symm
    | and α β ih₁ ih₂ =>
      intro Γ
      simpa only [IUFormula.satisfies_and, ih₁, ih₂, iuOps] using
        (hC.mem_and_iff Γ.2 α β).symm
    | iu α ih =>
      intro Γ
      simp only [IUFormula.satisfies_iu]
      constructor
      · rintro ⟨hα, ⟨Δ, hR, hnα⟩⟩
        rw [ih] at hα hnα
        have hnot_all : ¬ ∀ ψ ∈ Γ.1, (α.or ψ).iu.neg ∈ Γ.1 := fun hall ↦ hnα (hR α hall)
        push Not at hnot_all
        obtain ⟨ψ, hψ, hnin⟩ := hnot_all
        have hiu_or : (α.or ψ).iu ∈ Γ.1 := by
          by_contra hnout
          exact hnin ((hC.mem_neg_iff Γ.2 (α.or ψ).iu).mpr hnout)
        have hmon : IUProves ((α.and (α.or ψ).iu).imp α.iu) := by
          have hr : IUProves (((α.iu.neg).and α).imp (α.or ψ).iu.neg) :=
            IUProves.r_iu (IUProves.cpl (K := K) fun ν ↦ by
              simp; cases α.evalBool ν <;> cases ψ.evalBool ν <;> simp)
          exact hC.proves_of_imp₁ hr fun ν h' ↦ by
            simp only [iuOps, IUFormula.evalBool_imp, IUFormula.evalBool_and,
              IUFormula.evalBool_neg, IUFormula.evalBool_iu] at h' ⊢
            cases hαv : α.evalBool ν <;> cases hiu1 : ν (.iu α) <;>
              cases hiu2 : ν (.iu (α.or ψ)) <;> simp_all
        exact hC.mem_of_imp_mem Γ.2 hmon ((hC.mem_and_iff Γ.2 _ _).mpr ⟨hα, hiu_or⟩)
      · intro hα
        obtain ⟨hαmem, hc⟩ := iu_consistent_succ Γ.2 hα
        obtain ⟨Δ, hsub, hΔ⟩ := IsClassicalCalc.lindenbaum hc
        refine ⟨(ih Γ).mpr hαmem,
          ⟨⟨Δ, hΔ⟩, fun χ hχ ↦ hsub (Set.mem_insert_of_mem _ hχ), ?_⟩⟩
        rw [ih]
        exact (hC.mem_neg_iff hΔ α).mp (hsub (Set.mem_insert _ _))
  have hvalid := IUFormula.isKripkeValid_iff.mp h R_c v_c ⟨Γ₀, hΓ₀⟩
  rw [htruth φ ⟨Γ₀, hΓ₀⟩] at hvalid
  exact ((hC.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _))) hvalid

/-- Soundness and completeness of system `IU` for nontrivial atom types:
`IUProves φ ↔ φ.IsKripkeValid`. -/
theorem iuProves_iff_isKripkeValid [Nontrivial K] {φ : IUFormula K} :
    IUProves φ ↔ φ.IsKripkeValid :=
  ⟨IUProves.isKripkeValid, iuProves_of_isKripkeValid⟩

end SystemIU

end Papers.arxiv_2603_09569
