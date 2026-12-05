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
# Standard Kripke Logic of Disbelieving Ignorance (DI)

This module formalizes the standard Kripke logic of *disbelieving ignorance* (`DI`) from Section 2
of Ekaterina Kubyshkina and Mattia Petrolo, *Ignorance with(out) Grasping* (`arXiv:2603.09569v1`),
under standard Lean axioms:

- **Syntax and semantics**: defines `DIFormula` with primitive disbelieving ignorance modality
  $I^d$, derived classical connectives (`or`, `imp`, `iff`), uniform substitution (`subst`),
  Boolean evaluation (`evalBool`, `IsPropTautology`), and Kripke satisfaction (`Satisfies`,
  `ValidInModel`, `ValidOnFrame`, `IsKripkeValid`).
- **Hilbert calculus**: defines `DIProves` (`CPL`, `MP`, `US`, `A1_DI`, `A2_DI`, `IR_DI`) and
  derives replacement of equivalents (`DIProves.re`).
- **Soundness and completeness**: proves frame and Kripke soundness (`DIProves.validOnFrame`,
  `DIProves.isKripkeValid`) for arbitrary atom types and Kripke completeness
  (`diProves_of_isKripkeValid`, `diProves_iff_isKripkeValid`) via a two-copy canonical model for
  nontrivial atom types.

## Main declarations

- `Papers.arxiv_2603_09569.DIFormula`, `Papers.arxiv_2603_09569.DIFormula.subst`,
  `Papers.arxiv_2603_09569.DIFormula.evalBool`,
  `Papers.arxiv_2603_09569.DIFormula.IsPropTautology`: `DI` formula language, substitution, and
  Boolean tautologies.
- `Papers.arxiv_2603_09569.DIFormula.Satisfies`,
  `Papers.arxiv_2603_09569.DIFormula.ValidInModel`,
  `Papers.arxiv_2603_09569.DIFormula.ValidOnFrame`,
  `Papers.arxiv_2603_09569.DIFormula.IsKripkeValid`,
  `Papers.arxiv_2603_09569.DIFormula.ValidOnFrame.mp`: Kripke satisfaction and validity.
- `Papers.arxiv_2603_09569.DIProves`, `Papers.arxiv_2603_09569.DIProves.validOnFrame`,
  `Papers.arxiv_2603_09569.DIProves.isKripkeValid`, `Papers.arxiv_2603_09569.DIProves.re`,
  `Papers.arxiv_2603_09569.diProves_of_isKripkeValid`,
  `Papers.arxiv_2603_09569.diProves_iff_isKripkeValid`: Hilbert system `DI`, replacement of
  equivalents, soundness, and completeness.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 2, lines 183–225,
  Definition of Operator $I^d$ and Definition of System `DI`): `DIFormula`, `DIFormula.Satisfies`,
  `DIProves`, `DIProves.re`, `DIProves.validOnFrame`, `DIProves.isKripkeValid`,
  `diProves_of_isKripkeValid`, `diProves_iff_isKripkeValid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09569

section SystemDI

universe u w

/-- Formulas of the logic of disbelieving ignorance `DI` over atom type `K`. -/
inductive DIFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$. -/
  | var (k : K) : DIFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : DIFormula K) : DIFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : DIFormula K) : DIFormula K
  /-- Disbelieving ignorance $I^d \varphi$. -/
  | ignd (φ : DIFormula K) : DIFormula K

namespace DIFormula

/-- Default formula $p_{\mathrm{default}}$ when `K` is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (DIFormula K) := ⟨.var default⟩

/-- When `K` is nonempty, `DIFormula K` is nontrivial ($p_k \ne \neg p_k$). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (DIFormula K) :=
  let ⟨k⟩ := ‹Nonempty K›
  ⟨⟨.var k, .neg (.var k), by rintro ⟨⟩⟩⟩

variable {K : Type u} {W : Type w}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
def or (φ ψ : DIFormula K) : DIFormula K := (φ.neg.and ψ.neg).neg

lemma or_def (φ ψ : DIFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := by rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
def imp (φ ψ : DIFormula K) : DIFormula K := (φ.and ψ.neg).neg

lemma imp_def (φ ψ : DIFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := by rfl

/-- Derived material biconditional $\varphi \leftrightarrow \psi$. -/
def iff (φ ψ : DIFormula K) : DIFormula K := (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : DIFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Simultaneous uniform substitution $\varphi[p_k \mapsto \sigma(k)]$. -/
def subst (σ : K → DIFormula K) : DIFormula K → DIFormula K
  | .var k => σ k
  | .neg φ => (φ.subst σ).neg
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .ignd φ => (φ.subst σ).ignd

lemma subst_def (σ : K → DIFormula K) (φ : DIFormula K) :
    φ.subst σ = match φ with
      | .var k => σ k
      | .neg ψ => (ψ.subst σ).neg
      | .and ψ χ => (ψ.subst σ).and (χ.subst σ)
      | .ignd ψ => (ψ.subst σ).ignd := by
  cases φ <;> rfl

@[simp, grind =] theorem subst_var (σ : K → DIFormula K) (k : K) :
    (var k).subst σ = σ k := by rfl

@[simp, grind =] theorem subst_neg (σ : K → DIFormula K) (φ : DIFormula K) :
    φ.neg.subst σ = (φ.subst σ).neg := by rfl

@[simp, grind =] theorem subst_and (σ : K → DIFormula K) (φ ψ : DIFormula K) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_or (σ : K → DIFormula K) (φ ψ : DIFormula K) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_imp (σ : K → DIFormula K) (φ ψ : DIFormula K) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_iff (σ : K → DIFormula K) (φ ψ : DIFormula K) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_ignd (σ : K → DIFormula K) (φ : DIFormula K) :
    φ.ignd.subst σ = (φ.subst σ).ignd := by rfl

/-- Classical Boolean truth evaluation of a `DIFormula K` relative to `ν` on atomic and
$I^d$-subformulas. -/
def evalBool (ν : DIFormula K → Bool) : DIFormula K → Bool
  | .var k => ν (.var k)
  | .neg φ => !(φ.evalBool ν)
  | .and φ ψ => (φ.evalBool ν) && (ψ.evalBool ν)
  | .ignd φ => ν (.ignd φ)

lemma evalBool_def (ν : DIFormula K → Bool) (φ : DIFormula K) :
    φ.evalBool ν = match φ with
      | .var k => ν (.var k)
      | .neg ψ => !(ψ.evalBool ν)
      | .and ψ χ => (ψ.evalBool ν) && (χ.evalBool ν)
      | .ignd ψ => ν (.ignd ψ) := by
  cases φ <;> rfl

@[simp, grind =] theorem evalBool_var (ν : DIFormula K → Bool) (k : K) :
    (var k).evalBool ν = ν (.var k) := by rfl

@[simp, grind =] theorem evalBool_neg (ν : DIFormula K → Bool) (φ : DIFormula K) :
    φ.neg.evalBool ν = !(φ.evalBool ν) := by rfl

@[simp, grind =] theorem evalBool_and (ν : DIFormula K → Bool) (φ ψ : DIFormula K) :
    (φ.and ψ).evalBool ν = (φ.evalBool ν && ψ.evalBool ν) := by rfl

@[simp, grind =] theorem evalBool_or (ν : DIFormula K → Bool) (φ ψ : DIFormula K) :
    (φ.or ψ).evalBool ν = (φ.evalBool ν || ψ.evalBool ν) := by
  rw [or_def, evalBool_neg, evalBool_and, evalBool_neg, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_imp (ν : DIFormula K → Bool) (φ ψ : DIFormula K) :
    (φ.imp ψ).evalBool ν = (!(φ.evalBool ν) || ψ.evalBool ν) := by
  rw [imp_def, evalBool_neg, evalBool_and, evalBool_neg]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_iff (ν : DIFormula K → Bool) (φ ψ : DIFormula K) :
    (φ.iff ψ).evalBool ν = (φ.evalBool ν == ψ.evalBool ν) := by
  rw [iff_def, evalBool_and, evalBool_imp, evalBool_imp]
  cases φ.evalBool ν <;> cases ψ.evalBool ν <;> rfl

@[simp, grind =] theorem evalBool_ignd (ν : DIFormula K → Bool) (φ : DIFormula K) :
    φ.ignd.evalBool ν = ν (.ignd φ) := by rfl

/-- Classical propositional tautology predicate for `DIFormula K`. -/
def IsPropTautology (φ : DIFormula K) : Prop :=
  ∀ ν : DIFormula K → Bool, φ.evalBool ν = true

lemma isPropTautology_def (φ : DIFormula K) :
    φ.IsPropTautology = (∀ ν : DIFormula K → Bool, φ.evalBool ν = true) := by rfl

@[simp, grind =] theorem isPropTautology_iff {φ : DIFormula K} :
    φ.IsPropTautology ↔ ∀ ν : DIFormula K → Bool, φ.evalBool ν = true := by rfl

/-- Kripke satisfaction relation $(W, R, v), w \models \varphi$ for `DIFormula K`. -/
def Satisfies (R : SetRel W W) (v : K → Set W) (w : W) : DIFormula K → Prop
  | .var k => w ∈ v k
  | .neg φ => ¬ φ.Satisfies R v w
  | .and φ ψ => φ.Satisfies R v w ∧ ψ.Satisfies R v w
  | .ignd φ => φ.Satisfies R v w ∧ ∀ w' : W, w' ≠ w → (w, w') ∈ R → ¬ φ.Satisfies R v w'

lemma satisfies_def (R : SetRel W W) (v : K → Set W) (w : W) (φ : DIFormula K) :
    φ.Satisfies R v w = match φ with
      | .var k => w ∈ v k
      | .neg ψ => ¬ ψ.Satisfies R v w
      | .and ψ χ => ψ.Satisfies R v w ∧ χ.Satisfies R v w
      | .ignd ψ =>
        ψ.Satisfies R v w ∧ ∀ w' : W, w' ≠ w → (w, w') ∈ R → ¬ ψ.Satisfies R v w' := by
  cases φ <;> rfl

@[simp, grind =] theorem satisfies_var {R : SetRel W W} {v : K → Set W} {w : W} {k : K} :
    (var k).Satisfies R v w ↔ w ∈ v k := by rfl

@[simp, grind =] theorem satisfies_neg {R : SetRel W W} {v : K → Set W} {w : W}
    {φ : DIFormula K} : φ.neg.Satisfies R v w ↔ ¬ φ.Satisfies R v w := by rfl

@[simp, grind =] theorem satisfies_and {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : DIFormula K} :
    (φ.and ψ).Satisfies R v w ↔ φ.Satisfies R v w ∧ ψ.Satisfies R v w := by rfl

@[simp, grind =] theorem satisfies_or {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : DIFormula K} :
    (φ.or ψ).Satisfies R v w ↔ φ.Satisfies R v w ∨ ψ.Satisfies R v w := by
  rw [or_def]; simp only [satisfies_neg, satisfies_and]; tauto

@[simp, grind =] theorem satisfies_imp {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : DIFormula K} :
    (φ.imp ψ).Satisfies R v w ↔ (φ.Satisfies R v w → ψ.Satisfies R v w) := by
  rw [imp_def]; simp only [satisfies_neg, satisfies_and]; tauto

@[simp, grind =] theorem satisfies_iff {R : SetRel W W} {v : K → Set W} {w : W}
    {φ ψ : DIFormula K} :
    (φ.iff ψ).Satisfies R v w ↔ (φ.Satisfies R v w ↔ ψ.Satisfies R v w) := by
  rw [iff_def]; simp only [satisfies_and, satisfies_imp]; tauto

@[simp, grind =] theorem satisfies_ignd {R : SetRel W W} {v : K → Set W} {w : W}
    {φ : DIFormula K} :
    φ.ignd.Satisfies R v w ↔
      φ.Satisfies R v w ∧ ∀ w' : W, w' ≠ w → (w, w') ∈ R → ¬ φ.Satisfies R v w' := by rfl

private theorem evalBool_decide_iff_satisfies (R : SetRel W W) (v : K → Set W)
    (w : W) (φ : DIFormula K) :
    φ.evalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies R v w)) = true ↔
      φ.Satisfies R v w := by
  classical
  induction φ with
  | var k => simp
  | neg ψ ih => simp [Bool.eq_false_iff, ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | ignd ψ => simp

/-- Semantic substitution lemma for `DIFormula.subst`. -/
theorem satisfies_subst {R : SetRel W W} {v : K → Set W} (σ : K → DIFormula K)
    (w : W) (φ : DIFormula K) :
    (φ.subst σ).Satisfies R v w ↔
      φ.Satisfies R (fun k ↦ {u | (σ k).Satisfies R v u}) w := by
  induction φ generalizing w with
  | var k => rfl
  | neg ψ ih => simp [ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]
  | ignd ψ ih => simp [ih]

/-- Model validity $(R, v) \models \varphi$ for `DIFormula K`. -/
def ValidInModel (R : SetRel W W) (v : K → Set W) (φ : DIFormula K) : Prop :=
  ∀ w : W, φ.Satisfies R v w

lemma validInModel_def (R : SetRel W W) (v : K → Set W) (φ : DIFormula K) :
    φ.ValidInModel R v = ∀ w : W, φ.Satisfies R v w := by rfl

@[simp, grind =] theorem validInModel_iff {R : SetRel W W} {v : K → Set W} {φ : DIFormula K} :
    φ.ValidInModel R v ↔ ∀ w : W, φ.Satisfies R v w := by rfl

/-- Frame validity $R \models \varphi$ for `DIFormula K`. -/
def ValidOnFrame (R : SetRel W W) (φ : DIFormula K) : Prop :=
  ∀ v : K → Set W, φ.ValidInModel R v

lemma validOnFrame_def (R : SetRel W W) (φ : DIFormula K) :
    φ.ValidOnFrame R = ∀ v : K → Set W, φ.ValidInModel R v := by rfl

@[simp, grind =] theorem validOnFrame_iff {R : SetRel W W} {φ : DIFormula K} :
    φ.ValidOnFrame R ↔ ∀ (v : K → Set W) (w : W), φ.Satisfies R v w := by rfl

/-- Standard Kripke validity for `DIFormula K` across all nonempty Kripke models in `Type u`. -/
def IsKripkeValid (φ : DIFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v

lemma isKripkeValid_def (φ : DIFormula K) :
    φ.IsKripkeValid =
      (∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W),
        φ.ValidInModel R v) := by rfl

@[simp, grind =] theorem isKripkeValid_iff {φ : DIFormula K} :
    φ.IsKripkeValid ↔
      ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v := by
  rfl

/-- Modus ponens for `DIFormula.ValidOnFrame`. -/
theorem ValidOnFrame.mp {R : SetRel W W} {φ ψ : DIFormula K}
    (himp : (φ.imp ψ).ValidOnFrame R) (hφ : φ.ValidOnFrame R) : ψ.ValidOnFrame R :=
  validOnFrame_iff.mpr fun v w ↦
    satisfies_imp.mp (validOnFrame_iff.mp himp v w) (validOnFrame_iff.mp hφ v w)

end DIFormula

variable {K : Type u}

/-- Hilbert-style axiomatization `DI` for disbelieving ignorance. -/
inductive DIProves {K : Type u} : DIFormula K → Prop
  /-- Classical propositional tautologies. -/
  | cpl {φ : DIFormula K} : φ.IsPropTautology → DIProves φ
  /-- Modus ponens. -/
  | mp {φ ψ : DIFormula K} : DIProves (φ.imp ψ) → DIProves φ → DIProves ψ
  /-- Uniform substitution `US`. -/
  | us {φ : DIFormula K} (σ : K → DIFormula K) : DIProves φ → DIProves (φ.subst σ)
  /-- Axiom `A1_DI`: $I^d p \to p$. -/
  | a1 (p : K) : DIProves ((DIFormula.var p).ignd.imp (DIFormula.var p))
  /-- Axiom `A2_DI`: $(I^d p \land I^d q) \to I^d (p \lor q)$. -/
  | a2 (p q : K) :
      DIProves ((((DIFormula.var p).ignd).and ((DIFormula.var q).ignd)).imp
        ((DIFormula.var p).or (DIFormula.var q)).ignd)
  /-- Rule `IR_DI`: from $\vdash \varphi \to \psi$ infer $\vdash \varphi \to (I^d \psi \to
  I^d \phi)$. -/
  | ir {φ ψ : DIFormula K} :
      DIProves (φ.imp ψ) → DIProves (φ.imp (ψ.ignd.imp φ.ignd))

/-- Soundness of system `DI` on every frame $(W, R)$ across arbitrary world universes. -/
theorem DIProves.validOnFrame {W : Type w} (R : SetRel W W) {φ : DIFormula K} (h : DIProves φ) :
    φ.ValidOnFrame R := by
  induction h with
  | cpl ht => intro v w; rw [← DIFormula.evalBool_decide_iff_satisfies R v w]; exact ht _
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | us σ _ ih =>
    intro v w
    rw [DIFormula.satisfies_subst]
    exact ih (fun k ↦ {u | (σ k).Satisfies R v u}) w
  | a1 p =>
    intro v w
    simp only [DIFormula.satisfies_imp, DIFormula.satisfies_ignd, DIFormula.satisfies_var]
    exact fun ⟨hp, _⟩ ↦ hp
  | a2 p q =>
    intro v w
    simp only [DIFormula.satisfies_imp, DIFormula.satisfies_and, DIFormula.satisfies_ignd,
      DIFormula.satisfies_or, DIFormula.satisfies_var]
    rintro ⟨⟨hp, hnp⟩, ⟨hq, hnq⟩⟩
    exact ⟨Or.inl hp, fun w' hne hww' hdisj ↦ hdisj.elim (hnp w' hne hww') (hnq w' hne hww')⟩
  | ir _ ih =>
    intro v w
    simp only [DIFormula.satisfies_imp, DIFormula.satisfies_ignd]
    rintro hφ ⟨-, hψ⟩
    exact ⟨hφ, fun w' hne hww' hφ' ↦
      hψ w' hne hww' (DIFormula.satisfies_imp.mp (ih v w') hφ')⟩

/-- Soundness of system `DI` with respect to standard Kripke validity. -/
theorem DIProves.isKripkeValid {φ : DIFormula K} (h : DIProves φ) : φ.IsKripkeValid :=
  DIFormula.isKripkeValid_iff.mpr fun _ _ R v ↦ h.validOnFrame R v

private def diOps (K : Type u) : PropOps (DIFormula K) where
  neg := DIFormula.neg
  and := DIFormula.and
  or := DIFormula.or
  imp := DIFormula.imp
  iff := DIFormula.iff
  evalBool := DIFormula.evalBool

private lemma diCalc (K : Type u) : IsClassicalCalc (diOps K) DIProves := by
  rw [isClassicalCalc_def]
  exact ⟨DIFormula.or_def, DIFormula.imp_def, DIFormula.iff_def, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    DIProves.cpl, DIProves.mp⟩

private lemma di_a1_schema [Nonempty K] (φ : DIFormula K) : DIProves (φ.ignd.imp φ) := by
  obtain ⟨p⟩ := ‹Nonempty K›; simpa using DIProves.us (fun _ ↦ φ) (DIProves.a1 p)

private lemma di_a2_schema [Nontrivial K] (φ ψ : DIFormula K) :
    DIProves ((φ.ignd.and ψ.ignd).imp (φ.or ψ).ignd) := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne K
  simpa [hpq.symm] using DIProves.us (fun k ↦ if k = p then φ else ψ) (DIProves.a2 p q)

private lemma di_re_imp [Nonempty K] {φ ψ : DIFormula K} (h : DIProves (φ.iff ψ)) :
    DIProves (φ.ignd.imp ψ.ignd) := by
  have hC := diCalc K
  have h1 : DIProves (ψ.imp (φ.ignd.imp ψ.ignd)) :=
    DIProves.ir (hC.proves_of_imp₁ h fun ν he ↦ by
      simp only [diOps, DIFormula.evalBool_iff, DIFormula.evalBool_imp, beq_iff_eq,
        Bool.or_eq_true, Bool.not_eq_true'] at he ⊢
      cases hφ : φ.evalBool ν <;> simp_all)
  have h2 : DIProves (φ.ignd.imp ψ) :=
    hC.proves_of_imp₂ (di_a1_schema φ) h fun ν ha he ↦ by
      simp only [diOps, DIFormula.evalBool_iff, DIFormula.evalBool_imp, beq_iff_eq] at ha he ⊢
      exact he ▸ ha
  exact hC.proves_of_imp₂ h1 h2 fun ν a b ↦ by
    simp only [diOps, DIFormula.evalBool_imp, Bool.or_eq_true, Bool.not_eq_true'] at a b ⊢
    rcases b with hφi | hψ
    · exact Or.inl hφi
    · exact a.resolve_left (by simp [hψ])

/-- Replacement of equivalents in `DI`: from $\vdash \varphi \leftrightarrow \psi$ infer
$\vdash I^d \varphi \leftrightarrow I^d \psi$. -/
theorem DIProves.re [Nonempty K] {φ ψ : DIFormula K} (h : DIProves (φ.iff ψ)) :
    DIProves (φ.ignd.iff ψ.ignd) := by
  have hC := diCalc K
  have h1 := di_re_imp h
  have h2 := di_re_imp (hC.proves_of_imp₁ h fun ν he ↦ by
    simp only [diOps, DIFormula.evalBool_iff, beq_iff_eq] at he ⊢
    exact he.symm)
  exact hC.proves_of_imp₂ h1 h2 fun ν a b ↦ by
    simp only [diOps, DIFormula.evalBool_imp, DIFormula.evalBool_iff, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at a b ⊢
    cases hφi : ν φ.ignd <;> cases hψi : ν ψ.ignd <;> simp_all

private lemma di_ignd_disjNonempty [Nontrivial K] {Γ : Set (DIFormula K)}
    (hΓ : IsMaxConsistent (diOps K) DIProves Γ)
    (x : DIFormula K) (xs : List (DIFormula K))
    (hx : x.ignd ∈ Γ) (hxs : ∀ y ∈ xs, y.ignd ∈ Γ) :
    (disjNonempty DIFormula.or x xs).ignd ∈ Γ := by
  induction xs generalizing x with
  | nil => rw [disjNonempty_nil]; exact hx
  | cons y ys ih =>
    rw [disjNonempty_cons]
    have hrest := ih y (hxs y (by simp)) (fun z hz ↦ hxs z (by simp [hz]))
    exact (diCalc K).mem_of_imp_mem hΓ (di_a2_schema x (disjNonempty DIFormula.or y ys))
      (((diCalc K).mem_and_iff hΓ _ _).mpr ⟨hx, hrest⟩)

private lemma di_consistent_succ [Nontrivial K] {Γ : Set (DIFormula K)}
    (hΓ : IsMaxConsistent (diOps K) DIProves Γ) {ψ : DIFormula K}
    (hψ : ψ ∈ Γ) (hnig : ψ.ignd ∉ Γ) :
    Consistent (diOps K) DIProves
      (insert ψ {ξ | ∃ χ : DIFormula K, χ.ignd ∈ Γ ∧ ξ = χ.neg}) := by
  have hC := diCalc K
  by_contra hc'
  obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hc'
  obtain ⟨l₀, hl₀, rfl⟩ := exists_list_map_of_forall_mem l fun y hy ↦ by
    simpa [diOps] using hl y hy
  cases l₀ with
  | nil =>
    rw [List.map_nil, chainImp_nil] at hp
    exact ((hC.mem_neg_iff hΓ ψ).mp (hC.mem_of_proves hΓ hp)) hψ
  | cons χ₀ l' =>
    let Ψ := disjNonempty DIFormula.or χ₀ l'
    have hir := hC.mem_of_imp_mem hΓ (DIProves.ir (hC.proves_imp_disjNonempty hp)) hψ
    have hΨig : Ψ.ignd ∈ Γ :=
      di_ignd_disjNonempty hΓ χ₀ l' (hl₀ χ₀ (by simp)) fun y hy ↦ hl₀ y (by simp [hy])
    exact hnig ((hC.mem_imp_iff hΓ _ _).mp hir hΨig)

/-- Completeness of system `DI` for nontrivial propositional-variable index types. -/
theorem diProves_of_isKripkeValid [Nontrivial K] {φ : DIFormula K} (h : φ.IsKripkeValid) :
    DIProves φ := by
  by_contra hnot
  have hC := diCalc K
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    IsClassicalCalc.lindenbaum (hC.consistent_singleton_neg_of_not_proves hnot)
  let MCS := {Γ : Set (DIFormula K) // IsMaxConsistent (diOps K) DIProves Γ}
  let W_c := MCS × Bool
  have hne : Nonempty W_c := ⟨(⟨Γ₀, hΓ₀⟩, false)⟩
  let R_c : SetRel W_c W_c :=
    {p | ∀ χ : DIFormula K, χ.ignd ∈ p.1.1.1 → χ.neg ∈ p.2.1.1}
  let v_c : K → Set W_c := fun k ↦ {w | DIFormula.var k ∈ w.1.1}
  have htruth : ∀ (ψ : DIFormula K) (w : W_c), ψ.Satisfies R_c v_c w ↔ ψ ∈ w.1.1 := by
    intro ψ
    induction ψ with
    | var k => intro w; rfl
    | neg ψ ih =>
      intro w
      simpa only [DIFormula.satisfies_neg, ih, diOps] using (hC.mem_neg_iff w.1.2 ψ).symm
    | and ψ χ ih₁ ih₂ =>
      intro w
      simpa only [DIFormula.satisfies_and, ih₁, ih₂, diOps] using
        (hC.mem_and_iff w.1.2 ψ χ).symm
    | ignd ψ ih =>
      rintro ⟨Γ, b⟩
      simp only [DIFormula.satisfies_ignd]
      constructor
      · rintro ⟨hψ, hsucc⟩
        rw [ih] at hψ
        by_contra hnig
        obtain ⟨Δ, hsub, hΔ⟩ := IsClassicalCalc.lindenbaum (di_consistent_succ Γ.2 hψ hnig)
        have hne_w : (⟨Δ, hΔ⟩, !b) ≠ (Γ, b) := fun heq ↦ by
          have hb := congrArg Prod.snd heq; cases b <;> cases hb
        have hrel : ((Γ, b), (⟨Δ, hΔ⟩, !b)) ∈ R_c := fun χ hχ ↦
          hsub (Set.mem_insert_of_mem _ ⟨χ, hχ, rfl⟩)
        exact hsucc (⟨Δ, hΔ⟩, !b) hne_w hrel
          ((ih (⟨Δ, hΔ⟩, !b)).mpr (hsub (Set.mem_insert _ _)))
      · intro hig
        refine ⟨(ih (Γ, b)).mpr (hC.mem_of_imp_mem Γ.2 (di_a1_schema ψ) hig), ?_⟩
        rintro ⟨Δ, b'⟩ _ hrel hsat
        rw [ih] at hsat
        exact ((hC.mem_neg_iff Δ.2 ψ).mp (hrel ψ hig)) hsat
  have hvalid := DIFormula.isKripkeValid_iff.mp h R_c v_c (⟨Γ₀, hΓ₀⟩, false)
  rw [htruth φ (⟨Γ₀, hΓ₀⟩, false)] at hvalid
  exact ((hC.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _))) hvalid

/-- Soundness and completeness of system `DI` for nontrivial atom types:
`DIProves φ ↔ φ.IsKripkeValid`. -/
theorem diProves_iff_isKripkeValid [Nontrivial K] {φ : DIFormula K} :
    DIProves φ ↔ φ.IsKripkeValid :=
  ⟨DIProves.isKripkeValid, diProves_of_isKripkeValid⟩

end SystemDI

end Papers.arxiv_2603_09569
