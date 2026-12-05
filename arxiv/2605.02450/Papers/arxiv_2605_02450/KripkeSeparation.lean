module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Carlos Pereira, Victor
   Barroso-Nascimento, Elaine Pimentel, "Glivenko's theorems from an ecumenical perspective",
   arXiv:2605.02450 (v1), https://arxiv.org/abs/2605.02450v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02450.SystemECI
public import Papers.arxiv_2605_02450.SystemNEK

/-!
# Persistent Intuitionistic Kripke Semantics and Separation Theorems

Formalization of persistent intuitionistic Kripke models with constant nonempty domains for both
Krauss's ecumenical system $\mathsf{NE}_{\mathsf{K}}$ and Barroso-Nascimento's generalist
ecumenical system $\mathsf{ECI}$, establishing persistence, substitution invariance, soundness,
consistency, and concrete Kripke countermodels for all unprovability and separation results of
`arXiv:2605.02450v1`.

## Main declarations

- `Papers.arxiv_2605_02450.KripkeModel`: persistent intuitionistic Kripke frames with constant
  nonempty domains and world-monotone relation interpretations.
- `Papers.arxiv_2605_02450.KripkeModel.ForcesNEK`,
  `Papers.arxiv_2605_02450.KripkeModel.ForcesECI`: semantic forcing for `NEKFormula` and
  `ECIFormula`.
- `Papers.arxiv_2605_02450.nekDerives_sound`, `Papers.arxiv_2605_02450.eciDerives_sound`:
  soundness of $\mathsf{NE}_{\mathsf{K}}$ and $\mathsf{ECI}$ with respect to persistent Kripke
  semantics.
- `Papers.arxiv_2605_02450.nek_consistent`, `Papers.arxiv_2605_02450.eci_consistent`:
  consistency of $\mathsf{NE}_{\mathsf{K}}$ and $\mathsf{ECI}$.
- `Papers.arxiv_2605_02450.nek_all_class_not_imp_double_neg_all_int`,
  `Papers.arxiv_2605_02450.nek_not_glivenko_first_for_all_class`: failure of Glivenko's first
  theorem for $\forall_c$ (`arXiv:2605.02450v1` Section 6).
- `Papers.arxiv_2605_02450.eci_neg_ex_neg_not_imp_classical_all`: non-equivalence of
  $\forall_c x A(x)$ and $(\forall x A(x))^c$ (`arXiv:2605.02450v1` Section 6).
- `Papers.arxiv_2605_02450.nek_and_class_self_not_imp`: non-idempotence of $\land_c$
  (`arXiv:2605.02450v1` Section 4, Footnote 10).
- `Papers.arxiv_2605_02450.nek_imp_class_not_modus_ponens`,
  `Papers.arxiv_2605_02450.ne_imp_class_not_modus_ponens`: failure of modus ponens for $\to_c$
  (`arXiv:2605.02450v1` Section 6).
- `Papers.arxiv_2605_02450.nek_or_class_not_imp_or_int`: non-collapse of $\vee_c$ into $\vee_i$
  (`arXiv:2605.02450v1` Sections 2 and 7).

## Source correspondence

- `arXiv:2605.02450v1` Section 2 & Section 7: non-collapse of classical vs. intuitionistic
  disjunction (`nek_or_class_not_imp_or_int`).
- `arXiv:2605.02450v1` Section 4, Footnote 10 (line 513): non-idempotence $A \land_c A \nvdash A$
  (`nek_and_class_self_not_imp`).
- `arXiv:2605.02450v1` Section 6 (line 878): failure of modus ponens $A, A \to_c B \nvdash B$
  (`nek_imp_class_not_modus_ponens`, `ne_imp_class_not_modus_ponens`).
- `arXiv:2605.02450v1` Section 6 (line 942): failure of Glivenko's first theorem for $\forall_c$
  (`nek_all_class_not_imp_double_neg_all_int`, `nek_not_glivenko_first_for_all_class`).
- `arXiv:2605.02450v1` Section 6 (lines 1013–1015): non-equivalence of $\neg\exists x \neg A(x)$
  and $(\forall x A(x))^c$ in $\mathsf{ECI}$ (`eci_neg_ex_neg_not_imp_classical_all`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02450

open FirstOrder Language

universe u v w w'

/-! ### Persistent Intuitionistic Kripke Models -/

/-- Extends a bound-variable valuation `ρ : Fin n → D` by binding `Fin.last n` to `d`. -/
@[expose] def snocLast {D : Type*} {n : ℕ} (ρ : Fin n → D) (d : D) : Fin (n + 1) → D :=
  Fin.snoc ρ d

/-- Definitional unfolding lemma for `snocLast`. -/
theorem snocLast_def {D : Type*} {n : ℕ} (ρ : Fin n → D) (d : D) :
    snocLast ρ d = Fin.snoc ρ d := rfl

/-- Applying `snocLast ρ d` to `i.castSucc` recovers `ρ i`. -/
@[simp] theorem snocLast_castSucc {D : Type*} {n : ℕ} (ρ : Fin n → D) (d : D) (i : Fin n) :
    snocLast ρ d i.castSucc = ρ i :=
  Fin.snoc_castSucc ..

/-- Applying `snocLast ρ d` to `Fin.last n` yields `d`. -/
@[simp] theorem snocLast_last {D : Type*} {n : ℕ} (ρ : Fin n → D) (d : D) :
    snocLast ρ d (Fin.last n) = d :=
  Fin.snoc_last ..

/-- Persistent intuitionistic Kripke model over a first-order language `L` with constant
nonempty domain `Domain` and world-monotone relation interpretation `rel`. -/
structure KripkeModel (L : Language.{u, v}) where
  /-- Set of possible worlds. -/
  World : Type w
  /-- Preorder accessibility relation on worlds. -/
  le : World → World → Prop
  /-- Reflexivity of world accessibility. -/
  le_refl : ∀ w, le w w
  /-- Transitivity of world accessibility. -/
  le_trans : ∀ {w₁ w₂ w₃}, le w₁ w₂ → le w₂ w₃ → le w₁ w₃
  /-- Constant domain of individuals across all worlds. -/
  Domain : Type w'
  /-- Nonemptiness of the domain. -/
  domain_nonempty : Nonempty Domain
  /-- First-order structure interpreting function symbols of `L` on `Domain`. -/
  interp : L.Structure Domain
  /-- World-indexed interpretation of relation symbols of `L`. -/
  rel : World → ∀ {l : ℕ}, L.Relations l → (Fin l → Domain) → Prop
  /-- Persistence (monotonicity) of atomic truth along world accessibility. -/
  rel_mono : ∀ {w w'}, le w w' → ∀ {l} (R : L.Relations l) (v : Fin l → Domain),
    rel w R v → rel w' R v

namespace KripkeModel

/-- Evaluates a first-order term `t : L.Term (α ⊕ Fin n)` in `M.interp` under free-variable
assignment `env : α → M.Domain` and bound-variable valuation `ρ : Fin n → M.Domain`. -/
@[expose] def evalTerm {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n : ℕ} (env : α → M.Domain) (ρ : Fin n → M.Domain) :
    L.Term (α ⊕ Fin n) → M.Domain
  | .var (.inl a) => env a
  | .var (.inr i) => ρ i
  | .func f ts => @Structure.funMap L M.Domain M.interp _ f fun j ↦ M.evalTerm env ρ (ts j)

@[simp] theorem evalTerm_var_inl {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n : ℕ} (env : α → M.Domain) (ρ : Fin n → M.Domain) (a : α) :
    M.evalTerm env ρ (.var (.inl a)) = env a := rfl

@[simp] theorem evalTerm_var_inr {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n : ℕ} (env : α → M.Domain) (ρ : Fin n → M.Domain) (i : Fin n) :
    M.evalTerm env ρ (.var (.inr i)) = ρ i := rfl

@[simp] theorem evalTerm_func {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n l : ℕ} (env : α → M.Domain) (ρ : Fin n → M.Domain)
    (f : L.Functions l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.evalTerm env ρ (.func f ts) =
      @Structure.funMap L M.Domain M.interp _ f fun j ↦ M.evalTerm env ρ (ts j) := rfl

private theorem evalTerm_subst {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n m : ℕ} (env : α → M.Domain) (ρ : Fin m → M.Domain)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    M.evalTerm env ρ (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) =
      M.evalTerm env (fun i ↦ M.evalTerm env ρ (σ i)) t := by
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih => simp only [Term.subst, evalTerm_func, ih]

private theorem evalTerm_relabel_castSucc {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n : ℕ} (env : α → M.Domain) (ρ : Fin n → M.Domain) (d : M.Domain)
    (t : L.Term (α ⊕ Fin n)) :
    M.evalTerm env (snocLast ρ d) (t.relabel (Sum.map id Fin.castSucc)) =
      M.evalTerm env ρ t := by
  induction t with
  | var x =>
    cases x with
    | inl => rfl
    | inr => simp only [Term.relabel, Sum.map_inr, evalTerm, snocLast_castSucc]
  | func f ts ih => simp only [Term.relabel, evalTerm_func, ih]

private theorem evalTerm_liftSubst {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} {n m : ℕ} (env : α → M.Domain) (ρ : Fin m → M.Domain) (d : M.Domain)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (j : Fin (n + 1)) :
    M.evalTerm env (snocLast ρ d) (liftSubst σ j) =
      snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d j := by
  cases j using Fin.lastCases with
  | cast i => simp only [liftSubst_castSucc, evalTerm_relabel_castSucc, snocLast_castSucc]
  | last => simp only [liftSubst_last, Function.comp_apply, evalTerm_var_inr, snocLast_last]

/-! ### Semantic Forcing for `NEKFormula` and `ECIFormula` -/

/-- Semantic forcing relation `M, w ⊩_NEK φ[env, ρ]` for `NEKFormula` in a persistent Kripke
model `M`, interpreting classical operators via double negation. -/
@[expose] def ForcesNEK {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} (env : α → M.Domain) :
    ∀ {n : ℕ}, M.World → (Fin n → M.Domain) → NEKFormula L α n → Prop
  | _, w, ρ, .atom .int R ts => M.rel w R (fun i ↦ M.evalTerm env ρ (ts i))
  | _, w, ρ, .atom .class R ts =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧ M.rel w'' R (fun i ↦ M.evalTerm env ρ (ts i))
  | _, _, _, .bot => False
  | _, w, ρ, .and .int φ ψ => M.ForcesNEK env w ρ φ ∧ M.ForcesNEK env w ρ ψ
  | _, w, ρ, .and .class φ ψ =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        M.ForcesNEK env w'' ρ φ ∧ M.ForcesNEK env w'' ρ ψ
  | _, w, ρ, .or .int φ ψ => M.ForcesNEK env w ρ φ ∨ M.ForcesNEK env w ρ ψ
  | _, w, ρ, .or .class φ ψ =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        (M.ForcesNEK env w'' ρ φ ∨ M.ForcesNEK env w'' ρ ψ)
  | _, w, ρ, .imp .int φ ψ =>
      ∀ w', M.le w w' → M.ForcesNEK env w' ρ φ → M.ForcesNEK env w' ρ ψ
  | _, w, ρ, .imp .class φ ψ =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        (M.ForcesNEK env w'' ρ φ → M.ForcesNEK env w'' ρ ψ)
  | _, w, ρ, .all .int φ => ∀ d : M.Domain, M.ForcesNEK env w (snocLast ρ d) φ
  | _, w, ρ, .all .class φ =>
      ∀ w', M.le w w' → ∀ d : M.Domain, ∃ w'', M.le w' w'' ∧
        M.ForcesNEK env w'' (snocLast ρ d) φ
  | _, w, ρ, .ex .int φ => ∃ d : M.Domain, M.ForcesNEK env w (snocLast ρ d) φ
  | _, w, ρ, .ex .class φ =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        ∃ d : M.Domain, M.ForcesNEK env w'' (snocLast ρ d) φ

/-- Semantic forcing relation `M, w ⊩_ECI φ[env, ρ]` for `ECIFormula` in a persistent Kripke
model `M`, interpreting `φ.classical` via double negation. -/
@[expose] def ForcesECI {L : Language.{u, v}} (M : KripkeModel.{u, v, w, w'} L)
    {α : Type*} (env : α → M.Domain) :
    ∀ {n : ℕ}, M.World → (Fin n → M.Domain) → ECIFormula L α n → Prop
  | _, w, ρ, .atom R ts => M.rel w R (fun i ↦ M.evalTerm env ρ (ts i))
  | _, _, _, .bot => False
  | _, w, ρ, .and φ ψ => M.ForcesECI env w ρ φ ∧ M.ForcesECI env w ρ ψ
  | _, w, ρ, .or φ ψ => M.ForcesECI env w ρ φ ∨ M.ForcesECI env w ρ ψ
  | _, w, ρ, .imp φ ψ => ∀ w', M.le w w' → M.ForcesECI env w' ρ φ → M.ForcesECI env w' ρ ψ
  | _, w, ρ, .all φ => ∀ d : M.Domain, M.ForcesECI env w (snocLast ρ d) φ
  | _, w, ρ, .ex φ => ∃ d : M.Domain, M.ForcesECI env w (snocLast ρ d) φ
  | _, w, ρ, .classical φ =>
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧ M.ForcesECI env w'' ρ φ

namespace ForcesNEK

section Basic

variable {L : Language.{u, v}} {M : KripkeModel.{u, v, w, w'} L}
variable {α : Type*} {env : α → M.Domain}

@[simp] theorem atom_int_iff {n l : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.ForcesNEK env w ρ (.atom .int R ts) ↔ M.rel w R (fun i ↦ M.evalTerm env ρ (ts i)) :=
  Iff.rfl

@[simp] theorem atom_class_iff {n l : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.ForcesNEK env w ρ (.atom .class R ts) ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧ M.rel w'' R (fun i ↦ M.evalTerm env ρ (ts i)) :=
  Iff.rfl

@[simp] theorem bot_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) :
    M.ForcesNEK env w ρ (.bot : NEKFormula L α n) ↔ False := Iff.rfl

@[simp] theorem and_int_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.and .int ψ) ↔ M.ForcesNEK env w ρ φ ∧ M.ForcesNEK env w ρ ψ :=
  Iff.rfl

@[simp] theorem and_class_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.and .class ψ) ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        M.ForcesNEK env w'' ρ φ ∧ M.ForcesNEK env w'' ρ ψ :=
  Iff.rfl

@[simp] theorem or_int_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.or .int ψ) ↔ M.ForcesNEK env w ρ φ ∨ M.ForcesNEK env w ρ ψ :=
  Iff.rfl

@[simp] theorem or_class_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.or .class ψ) ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        (M.ForcesNEK env w'' ρ φ ∨ M.ForcesNEK env w'' ρ ψ) :=
  Iff.rfl

@[simp] theorem imp_int_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.imp .int ψ) ↔
      ∀ w', M.le w w' → M.ForcesNEK env w' ρ φ → M.ForcesNEK env w' ρ ψ :=
  Iff.rfl

@[simp] theorem imp_class_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.imp .class ψ) ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        (M.ForcesNEK env w'' ρ φ → M.ForcesNEK env w'' ρ ψ) :=
  Iff.rfl

@[simp] theorem all_int_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : NEKFormula L α (n + 1)) :
    M.ForcesNEK env w ρ (.all .int φ) ↔ ∀ d : M.Domain, M.ForcesNEK env w (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem all_class_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : NEKFormula L α (n + 1)) :
    M.ForcesNEK env w ρ (.all .class φ) ↔
      ∀ w', M.le w w' → ∀ d : M.Domain, ∃ w'', M.le w' w'' ∧
        M.ForcesNEK env w'' (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem ex_int_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : NEKFormula L α (n + 1)) :
    M.ForcesNEK env w ρ (.ex .int φ) ↔ ∃ d : M.Domain, M.ForcesNEK env w (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem ex_class_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : NEKFormula L α (n + 1)) :
    M.ForcesNEK env w ρ (.ex .class φ) ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧
        ∃ d : M.Domain, M.ForcesNEK env w'' (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem neg_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) (φ : NEKFormula L α n) :
    M.ForcesNEK env w ρ φ.neg ↔ ∀ w', M.le w w' → ¬M.ForcesNEK env w' ρ φ := by
  simp [NEKFormula.neg_def]

/-- Persistence (monotonicity) of `ForcesNEK` along world accessibility `M.le`. -/
theorem mono {n : ℕ} {w w' : M.World} (hw : M.le w w') {ρ : Fin n → M.Domain}
    {φ : NEKFormula L α n} (h : M.ForcesNEK env w ρ φ) : M.ForcesNEK env w' ρ φ := by
  induction φ generalizing w w' with
  | atom md R ts =>
    cases md with
    | int => exact M.rel_mono hw R _ h
    | «class» => intro u hu; exact h u (M.le_trans hw hu)
  | bot => exact h
  | and md φ ψ ih₁ ih₂ =>
    cases md with
    | int => exact ⟨ih₁ hw h.1, ih₂ hw h.2⟩
    | «class» => intro u hu; exact h u (M.le_trans hw hu)
  | or md φ ψ ih₁ ih₂ =>
    cases md with
    | int => exact h.elim (fun h₁ ↦ Or.inl (ih₁ hw h₁)) (fun h₂ ↦ Or.inr (ih₂ hw h₂))
    | «class» => intro u hu; exact h u (M.le_trans hw hu)
  | imp md φ ψ _ _ =>
    cases md with
    | int => intro u hu hφ; exact h u (M.le_trans hw hu) hφ
    | «class» => intro u hu; exact h u (M.le_trans hw hu)
  | all md φ ih =>
    cases md with
    | int => intro d; exact ih hw (h d)
    | «class» => intro u hu d; exact h u (M.le_trans hw hu) d
  | ex md φ ih =>
    cases md with
    | int => obtain ⟨d, hd⟩ := h; exact ⟨d, ih hw hd⟩
    | «class» => intro u hu; exact h u (M.le_trans hw hu)

/-- Simultaneous bound-variable substitution lemma for `ForcesNEK`. -/
theorem substBound {n m : ℕ} (w : M.World) (ρ : Fin m → M.Domain)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : NEKFormula L α n) :
    M.ForcesNEK env w ρ (φ.substBound σ) ↔
      M.ForcesNEK env w (fun i ↦ M.evalTerm env ρ (σ i)) φ := by
  induction φ generalizing m w with
  | atom md R ts =>
    cases md with
    | int => simp only [NEKFormula.substBound_atom, atom_int_iff, evalTerm_subst]
    | «class» => simp only [NEKFormula.substBound_atom, atom_class_iff, evalTerm_subst]
  | bot => rfl
  | and md φ ψ ih₁ ih₂ =>
    cases md with
    | int => simp [ih₁, ih₂]
    | «class» =>
      simp only [NEKFormula.substBound_and, and_class_iff]
      exact forall₂_congr fun _ _ ↦ exists_congr fun w'' ↦
        and_congr_right fun _ ↦ and_congr (ih₁ w'' ρ σ) (ih₂ w'' ρ σ)
  | or md φ ψ ih₁ ih₂ =>
    cases md with
    | int => simp [ih₁, ih₂]
    | «class» =>
      simp only [NEKFormula.substBound_or, or_class_iff]
      exact forall₂_congr fun _ _ ↦ exists_congr fun w'' ↦
        and_congr_right fun _ ↦ or_congr (ih₁ w'' ρ σ) (ih₂ w'' ρ σ)
  | imp md φ ψ ih₁ ih₂ =>
    cases md with
    | int =>
      simp only [NEKFormula.substBound_imp, imp_int_iff]
      exact forall₂_congr fun w' _ ↦ imp_congr (ih₁ w' ρ σ) (ih₂ w' ρ σ)
    | «class» =>
      simp only [NEKFormula.substBound_imp, imp_class_iff]
      exact forall₂_congr fun _ _ ↦ exists_congr fun w'' ↦
        and_congr_right fun _ ↦ imp_congr (ih₁ w'' ρ σ) (ih₂ w'' ρ σ)
  | all md φ ih =>
    cases md with
    | int =>
      simp only [NEKFormula.substBound_all, all_int_iff]
      refine forall_congr' fun d ↦ (ih w (snocLast ρ d) (liftSubst σ)).trans ?_
      have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
          snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
        funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
      rw [hfn]
    | «class» =>
      simp only [NEKFormula.substBound_all, all_class_iff]
      refine forall₂_congr fun _ _ ↦ forall_congr' fun d ↦ exists_congr fun w'' ↦
        and_congr_right fun _ ↦ (ih w'' (snocLast ρ d) (liftSubst σ)).trans ?_
      have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
          snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
        funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
      rw [hfn]
  | ex md φ ih =>
    cases md with
    | int =>
      simp only [NEKFormula.substBound_ex, ex_int_iff]
      refine exists_congr fun d ↦ (ih w (snocLast ρ d) (liftSubst σ)).trans ?_
      have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
          snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
        funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
      rw [hfn]
    | «class» =>
      simp only [NEKFormula.substBound_ex, ex_class_iff]
      refine forall₂_congr fun _ _ ↦ exists_congr fun w'' ↦
        and_congr_right fun _ ↦ exists_congr fun d ↦
          (ih w'' (snocLast ρ d) (liftSubst σ)).trans ?_
      have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
          snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
        funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
      rw [hfn]

/-- Semantic weakening lemma for `NEKFormula.weakenLast`. -/
theorem weakenLast {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) (d : M.Domain)
    (φ : NEKFormula L α n) :
    M.ForcesNEK env w (snocLast ρ d) φ.weakenLast ↔ M.ForcesNEK env w ρ φ := by
  rw [NEKFormula.weakenLast_def, substBound]
  have hfn : (fun i : Fin n ↦ M.evalTerm env (snocLast ρ d) (&(Fin.castSucc i))) = ρ := by
    funext i; simp only [Function.comp_apply, evalTerm_var_inr, snocLast_castSucc]
  rw [hfn]

/-- Semantic instantiation lemma for `NEKFormula.substLast`. -/
theorem substLast {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : NEKFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    M.ForcesNEK env w ρ (φ.substLast t) ↔
      M.ForcesNEK env w (snocLast ρ (M.evalTerm env ρ t)) φ := by
  rw [NEKFormula.substLast_def, substBound]
  have hfn : (fun j : Fin (n + 1) ↦
      M.evalTerm env ρ ((Fin.snoc (fun i ↦ &i) t : Fin (n + 1) → L.Term (α ⊕ Fin n)) j)) =
      snocLast ρ (M.evalTerm env ρ t) := by
    funext j
    cases j using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc, Function.comp_apply, evalTerm_var_inr, snocLast_castSucc]
    | last => simp only [Fin.snoc_last, snocLast_last]
  rw [hfn]

end Basic

end ForcesNEK

namespace ForcesECI

section Basic

variable {L : Language.{u, v}} {M : KripkeModel.{u, v, w, w'} L}
variable {α : Type*} {env : α → M.Domain}

@[simp] theorem atom_iff {n l : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.ForcesECI env w ρ (.atom R ts) ↔ M.rel w R (fun i ↦ M.evalTerm env ρ (ts i)) :=
  Iff.rfl

@[simp] theorem bot_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) :
    M.ForcesECI env w ρ (.bot : ECIFormula L α n) ↔ False := Iff.rfl

@[simp] theorem and_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : ECIFormula L α n) :
    M.ForcesECI env w ρ (φ.and ψ) ↔ M.ForcesECI env w ρ φ ∧ M.ForcesECI env w ρ ψ :=
  Iff.rfl

@[simp] theorem or_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : ECIFormula L α n) :
    M.ForcesECI env w ρ (φ.or ψ) ↔ M.ForcesECI env w ρ φ ∨ M.ForcesECI env w ρ ψ :=
  Iff.rfl

@[simp] theorem imp_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ ψ : ECIFormula L α n) :
    M.ForcesECI env w ρ (φ.imp ψ) ↔
      ∀ w', M.le w w' → M.ForcesECI env w' ρ φ → M.ForcesECI env w' ρ ψ :=
  Iff.rfl

@[simp] theorem all_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : ECIFormula L α (n + 1)) :
    M.ForcesECI env w ρ (.all φ) ↔ ∀ d : M.Domain, M.ForcesECI env w (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem ex_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : ECIFormula L α (n + 1)) :
    M.ForcesECI env w ρ (.ex φ) ↔ ∃ d : M.Domain, M.ForcesECI env w (snocLast ρ d) φ :=
  Iff.rfl

@[simp] theorem classical_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : ECIFormula L α n) :
    M.ForcesECI env w ρ φ.classical ↔
      ∀ w', M.le w w' → ∃ w'', M.le w' w'' ∧ M.ForcesECI env w'' ρ φ :=
  Iff.rfl

@[simp] theorem neg_iff {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) (φ : ECIFormula L α n) :
    M.ForcesECI env w ρ φ.neg ↔ ∀ w', M.le w w' → ¬M.ForcesECI env w' ρ φ := by
  simp [ECIFormula.neg_def]

/-- Persistence (monotonicity) of `ForcesECI` along world accessibility `M.le`. -/
theorem mono {n : ℕ} {w w' : M.World} (hw : M.le w w') {ρ : Fin n → M.Domain}
    {φ : ECIFormula L α n} (h : M.ForcesECI env w ρ φ) : M.ForcesECI env w' ρ φ := by
  induction φ generalizing w w' with
  | atom R ts => exact M.rel_mono hw R _ h
  | bot => exact h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hw h.1, ih₂ hw h.2⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ hw h₁)) (fun h₂ ↦ Or.inr (ih₂ hw h₂))
  | imp _ _ _ _ => intro u hu hφ; exact h u (M.le_trans hw hu) hφ
  | all _ ih => intro d; exact ih hw (h d)
  | ex _ ih => obtain ⟨d, hd⟩ := h; exact ⟨d, ih hw hd⟩
  | classical _ _ => intro u hu; exact h u (M.le_trans hw hu)

/-- Simultaneous bound-variable substitution lemma for `ForcesECI`. -/
theorem substBound {n m : ℕ} (w : M.World) (ρ : Fin m → M.Domain)
    (σ : Fin n → L.Term (α ⊕ Fin m)) (φ : ECIFormula L α n) :
    M.ForcesECI env w ρ (φ.substBound σ) ↔
      M.ForcesECI env w (fun i ↦ M.evalTerm env ρ (σ i)) φ := by
  induction φ generalizing m w with
  | atom R ts => simp only [ECIFormula.substBound_atom, atom_iff, evalTerm_subst]
  | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [ECIFormula.substBound_imp, imp_iff]
    exact forall₂_congr fun w' _ ↦ imp_congr (ih₁ w' ρ σ) (ih₂ w' ρ σ)
  | all _ ih =>
    simp only [ECIFormula.substBound_all, all_iff]
    refine forall_congr' fun d ↦ (ih w (snocLast ρ d) (liftSubst σ)).trans ?_
    have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
        snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
      funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
    rw [hfn]
  | ex _ ih =>
    simp only [ECIFormula.substBound_ex, ex_iff]
    refine exists_congr fun d ↦ (ih w (snocLast ρ d) (liftSubst σ)).trans ?_
    have hfn : (fun j ↦ M.evalTerm env (snocLast ρ d) (liftSubst σ j)) =
        snocLast (fun i ↦ M.evalTerm env ρ (σ i)) d :=
      funext fun j ↦ evalTerm_liftSubst M env ρ d σ j
    rw [hfn]
  | classical _ ih =>
    simp only [ECIFormula.substBound_classical, classical_iff]
    exact forall₂_congr fun _ _ ↦ exists_congr fun w'' ↦
      and_congr_right fun _ ↦ ih w'' ρ σ

/-- Semantic weakening lemma for `ECIFormula.weakenLast`. -/
theorem weakenLast {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain) (d : M.Domain)
    (φ : ECIFormula L α n) :
    M.ForcesECI env w (snocLast ρ d) φ.weakenLast ↔ M.ForcesECI env w ρ φ := by
  rw [ECIFormula.weakenLast_def, substBound]
  have hfn : (fun i : Fin n ↦ M.evalTerm env (snocLast ρ d) (&(Fin.castSucc i))) = ρ := by
    funext i; simp only [Function.comp_apply, evalTerm_var_inr, snocLast_castSucc]
  rw [hfn]

/-- Semantic instantiation lemma for `ECIFormula.substLast`. -/
theorem substLast {n : ℕ} (w : M.World) (ρ : Fin n → M.Domain)
    (φ : ECIFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    M.ForcesECI env w ρ (φ.substLast t) ↔
      M.ForcesECI env w (snocLast ρ (M.evalTerm env ρ t)) φ := by
  rw [ECIFormula.substLast_def, substBound]
  have hfn : (fun j : Fin (n + 1) ↦
      M.evalTerm env ρ ((Fin.snoc (fun i ↦ &i) t : Fin (n + 1) → L.Term (α ⊕ Fin n)) j)) =
      snocLast ρ (M.evalTerm env ρ t) := by
    funext j
    cases j using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc, Function.comp_apply, evalTerm_var_inr, snocLast_castSucc]
    | last => simp only [Fin.snoc_last, snocLast_last]
  rw [hfn]

end Basic

end ForcesECI

end KripkeModel

/-! ### Soundness and Consistency of `NEK` and `ECI` -/

section SoundnessAndConsistency

open KripkeModel

private theorem nek_sound_imp_int_class {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih : ∀ w' ρ', (∀ θ ∈ insert φ (insert ψ.neg Γ), M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (φ.imp .class ψ) := by
  classical
  intro w' hw'
  by_cases hex : ∃ u, M.le w' u ∧ M.ForcesNEK env u ρ φ
  · obtain ⟨u, hw'u, huφ⟩ := hex
    have hnot : ¬M.ForcesNEK env u ρ ψ.neg := by
      intro huneg
      refine ih u ρ fun θ hθ ↦ ?_
      rcases Set.mem_insert_iff.mp hθ with rfl | hθ'
      · exact huφ
      · rcases Set.mem_insert_iff.mp hθ' with rfl | hmem
        · exact huneg
        · exact ForcesNEK.mono (M.le_trans hw' hw'u) (hΓ θ hmem)
    rw [ForcesNEK.neg_iff, not_forall] at hnot
    obtain ⟨w'', hw''⟩ := hnot
    rw [not_imp, not_not] at hw''
    exact ⟨w'', M.le_trans hw'u hw''.1, fun _ ↦ hw''.2⟩
  · exact ⟨w', M.le_refl w', fun hφ ↦ False.elim (hex ⟨w', M.le_refl w', hφ⟩)⟩

private theorem nek_sound_or_int_class {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih : ∀ w' ρ', (∀ θ ∈ insert φ.neg (insert ψ.neg Γ), M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (φ.or .class ψ) := by
  classical
  intro w' hw'
  by_contra hcontra
  have hboth : ∀ u, M.le w' u → ¬M.ForcesNEK env u ρ φ ∧ ¬M.ForcesNEK env u ρ ψ := by
    intro u hu
    exact ⟨fun hφ ↦ hcontra ⟨u, hu, Or.inl hφ⟩, fun hψ ↦ hcontra ⟨u, hu, Or.inr hψ⟩⟩
  refine ih w' ρ fun θ hθ ↦ ?_
  rcases Set.mem_insert_iff.mp hθ with rfl | hθ'
  · intro u hu; exact (hboth u hu).1
  · rcases Set.mem_insert_iff.mp hθ' with rfl | hmem
    · intro u hu; exact (hboth u hu).2
    · exact ForcesNEK.mono hw' (hΓ θ hmem)

private theorem nek_sound_and_int_class {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} {φ ψ : NEKFormula L α n} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih₁ : ∀ w' ρ', (∀ θ ∈ insert φ.neg Γ, M.ForcesNEK env w' ρ' θ) → False)
    (ih₂ : ∀ w' ρ', (∀ θ ∈ insert ψ.neg Γ, M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (φ.and .class ψ) := by
  classical
  intro w' hw'
  have hnot₁ : ¬M.ForcesNEK env w' ρ φ.neg := by
    intro hneg
    refine ih₁ w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    exacts [hneg, ForcesNEK.mono hw' (hΓ θ hmem)]
  rw [ForcesNEK.neg_iff, not_forall] at hnot₁
  obtain ⟨w₁, hw₁⟩ := hnot₁
  rw [not_imp, not_not] at hw₁
  have hnot₂ : ¬M.ForcesNEK env w₁ ρ ψ.neg := by
    intro hneg
    refine ih₂ w₁ ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    exacts [hneg, ForcesNEK.mono (M.le_trans hw' hw₁.1) (hΓ θ hmem)]
  rw [ForcesNEK.neg_iff, not_forall] at hnot₂
  obtain ⟨w₂, hw₂⟩ := hnot₂
  rw [not_imp, not_not] at hw₂
  exact ⟨w₂, M.le_trans hw₁.1 hw₂.1, ForcesNEK.mono hw₂.1 hw₁.2, hw₂.2⟩

private theorem nek_sound_all_int_class {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih : ∀ w' ρ', (∀ θ ∈ insert (NEKFormula.ex .int φ.neg) Γ, M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (.all .class φ) := by
  classical
  intro w' hw' d
  have hnot : ¬M.ForcesNEK env w' (snocLast ρ d) φ.neg := by
    intro hneg
    refine ih w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    · exact ⟨d, hneg⟩
    · exact ForcesNEK.mono hw' (hΓ θ hmem)
  rw [ForcesNEK.neg_iff, not_forall] at hnot
  obtain ⟨w'', hw''⟩ := hnot
  rw [not_imp, not_not] at hw''
  exact ⟨w'', hw''.1, hw''.2⟩

private theorem nek_sound_ex_int_class {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α (n + 1)} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih : ∀ w' ρ', (∀ θ ∈ insert (.all .int φ.neg) Γ, M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (.ex .class φ) := by
  classical
  intro w' hw'
  have hnot : ¬∀ d : M.Domain, M.ForcesNEK env w' (snocLast ρ d) φ.neg := by
    intro hall
    refine ih w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    · exact hall
    · exact ForcesNEK.mono hw' (hΓ θ hmem)
  rw [not_forall] at hnot
  obtain ⟨d, hd⟩ := hnot
  rw [ForcesNEK.neg_iff, not_forall] at hd
  obtain ⟨w'', hw''⟩ := hd
  rw [not_imp, not_not] at hw''
  exact ⟨w'', hw''.1, d, hw''.2⟩

private theorem nek_sound_atom_int_class {L : Language.{u, v}} {α : Type*} {n l : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (NEKFormula L α n)} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesNEK env w ρ θ)
    (ih : ∀ w' ρ',
      (∀ θ ∈ insert (NEKFormula.atom .int R ts).neg Γ, M.ForcesNEK env w' ρ' θ) → False) :
    M.ForcesNEK env w ρ (.atom .class R ts) := by
  classical
  intro w' hw'
  have hnot : ¬M.ForcesNEK env w' ρ (NEKFormula.atom .int R ts).neg := by
    intro hneg
    refine ih w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    · exact hneg
    · exact ForcesNEK.mono hw' (hΓ θ hmem)
  rw [ForcesNEK.neg_iff, not_forall] at hnot
  obtain ⟨w'', hw''⟩ := hnot
  rw [not_imp, not_not] at hw''
  exact ⟨w'', hw''.1, hw''.2⟩

/-- Soundness of Krauss's ecumenical natural deduction system `NEKDerives` with respect to
persistent intuitionistic Kripke models. -/
theorem nekDerives_sound {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {Γ : Set (NEKFormula L α n)} {φ : NEKFormula L α n}
    (h : NEKDerives Γ φ) (M : KripkeModel.{u, v, w, w'} L)
    (env : α → M.Domain) (w : M.World) (ρ : Fin n → M.Domain)
    (hΓ : ∀ ψ ∈ Γ, M.ForcesNEK env w ρ ψ) :
    M.ForcesNEK env w ρ φ := by
  induction h generalizing w with
  | hyp hmem => exact hΓ _ hmem
  | imp_int_int _ ih =>
    intro w' hw' hφ
    refine ih w' ρ fun ψ hψ ↦ ?_
    rcases Set.mem_insert_iff.mp hψ with rfl | hmem
    exacts [hφ, ForcesNEK.mono hw' (hΓ ψ hmem)]
  | imp_elim_int _ _ ih₁ ih₂ =>
    exact ih₁ w ρ hΓ w (M.le_refl w) (ih₂ w ρ hΓ)
  | or_int_left_int _ _ _ ih => exact Or.inl (ih w ρ hΓ)
  | or_int_right_int _ _ _ ih => exact Or.inr (ih w ρ hΓ)
  | or_elim_int _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ w ρ hΓ with hφ | hψ
    · refine ih₂ w ρ fun θ hθ ↦ ?_
      rcases Set.mem_insert_iff.mp hθ with rfl | hmem
      exacts [hφ, hΓ θ hmem]
    · refine ih₃ w ρ fun θ hθ ↦ ?_
      rcases Set.mem_insert_iff.mp hθ with rfl | hmem
      exacts [hψ, hΓ θ hmem]
  | ex_int_int φ t _ ih =>
    exact ⟨M.evalTerm env ρ t, (ForcesNEK.substLast w ρ φ t).mp (ih w ρ hΓ)⟩
  | ex_elim_int _ _ ih₁ ih₂ =>
    obtain ⟨d, hd⟩ := ih₁ w ρ hΓ
    refine (ForcesNEK.weakenLast w ρ d _).mp (ih₂ w (snocLast ρ d) fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | ⟨ψ, hψ, rfl⟩
    exacts [hd, (ForcesNEK.weakenLast w ρ d ψ).mpr (hΓ ψ hψ)]
  | imp_int_class _ ih => exact nek_sound_imp_int_class hΓ ih
  | imp_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨w'', hw'', hφψ⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesNEK.neg_iff w ρ _).mp (ih₃ w ρ hΓ) w'' hw''
      (hφψ (ForcesNEK.mono hw'' (ih₂ w ρ hΓ)))
  | or_int_class _ ih => exact nek_sound_or_int_class hΓ ih
  | or_elim_class _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨w'', hw'', hdisj⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    rcases hdisj with hφ | hψ
    · exact (ForcesNEK.neg_iff w ρ _).mp (ih₂ w ρ hΓ) w'' hw'' hφ
    · exact (ForcesNEK.neg_iff w ρ _).mp (ih₃ w ρ hΓ) w'' hw'' hψ
  | ex_int_class _ ih => exact nek_sound_ex_int_class hΓ ih
  | ex_elim_class _ _ ih₁ ih₂ =>
    obtain ⟨w'', hw'', d, hd⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesNEK.neg_iff w'' (snocLast ρ d) _).mp
      (ForcesNEK.mono hw'' (ih₂ w ρ hΓ d)) w'' (M.le_refl w'') hd
  | atom_int_class R ts _ ih => exact nek_sound_atom_int_class R ts hΓ ih
  | atom_elim_class R ts _ _ ih₁ ih₂ =>
    obtain ⟨w'', hw'', hrel⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesNEK.neg_iff w ρ (NEKFormula.atom .int R ts)).mp (ih₂ w ρ hΓ) w'' hw'' hrel
  | and_int_int _ _ ih₁ ih₂ => exact ⟨ih₁ w ρ hΓ, ih₂ w ρ hΓ⟩
  | and_elim_left_int _ ih => exact (ih w ρ hΓ).1
  | and_elim_right_int _ ih => exact (ih w ρ hΓ).2
  | bot_elim _ _ ih => exact False.elim (ih w ρ hΓ)
  | all_int_int _ ih =>
    intro d
    refine ih w (snocLast ρ d) fun θ ⟨ψ, hψ, hEq⟩ ↦ ?_
    rw [← hEq]
    exact (ForcesNEK.weakenLast w ρ d ψ).mpr (hΓ ψ hψ)
  | all_elim_int φ t _ ih =>
    exact (ForcesNEK.substLast w ρ φ t).mpr (ih w ρ hΓ (M.evalTerm env ρ t))
  | and_elim_class_left _ _ ih₁ ih₂ =>
    obtain ⟨w'', hw'', hφ, _⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesNEK.neg_iff w ρ _).mp (ih₂ w ρ hΓ) w'' hw'' hφ
  | and_elim_class_right _ _ ih₁ ih₂ =>
    obtain ⟨w'', hw'', _, hψ⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesNEK.neg_iff w ρ _).mp (ih₂ w ρ hΓ) w'' hw'' hψ
  | and_int_class _ _ ih₁ ih₂ => exact nek_sound_and_int_class hΓ ih₁ ih₂
  | all_elim_class φ t _ ih =>
    rw [ForcesNEK.neg_iff]
    intro w' hw' hneg
    obtain ⟨w'', hw'', hφ⟩ := ih w ρ hΓ w' hw' (M.evalTerm env ρ t)
    exact (ForcesNEK.neg_iff w' ρ _).mp hneg w'' hw'' ((ForcesNEK.substLast w'' ρ φ t).mpr hφ)
  | all_int_class _ ih => exact nek_sound_all_int_class hΓ ih

private theorem eci_sound_class_int {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {M : KripkeModel.{u, v, w, w'} L} {env : α → M.Domain}
    {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n} {w : M.World} {ρ : Fin n → M.Domain}
    (hΓ : ∀ θ ∈ Γ, M.ForcesECI env w ρ θ)
    (ih : ∀ w' ρ', (∀ θ ∈ insert φ.neg Γ, M.ForcesECI env w' ρ' θ) → False) :
    M.ForcesECI env w ρ φ.classical := by
  classical
  intro w' hw'
  have hnot : ¬M.ForcesECI env w' ρ φ.neg := by
    intro hneg
    refine ih w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    exacts [hneg, ForcesECI.mono hw' (hΓ θ hmem)]
  rw [ForcesECI.neg_iff, not_forall] at hnot
  obtain ⟨w'', hw''⟩ := hnot
  rw [not_imp, not_not] at hw''
  exact ⟨w'', hw''.1, hw''.2⟩

/-- Soundness of Barroso-Nascimento's generalist ecumenical system `ECIDerives` with respect to
persistent intuitionistic Kripke models. -/
theorem eciDerives_sound {L : Language.{u, v}} {α : Type*} {n : ℕ}
    {Γ : Set (ECIFormula L α n)} {φ : ECIFormula L α n}
    (h : ECIDerives Γ φ) (M : KripkeModel.{u, v, w, w'} L)
    (env : α → M.Domain) (w : M.World) (ρ : Fin n → M.Domain)
    (hΓ : ∀ ψ ∈ Γ, M.ForcesECI env w ρ ψ) :
    M.ForcesECI env w ρ φ := by
  induction h generalizing w with
  | hyp hmem => exact hΓ _ hmem
  | bot_elim _ ih => exact False.elim (ih w ρ hΓ)
  | and_int _ _ ih₁ ih₂ => exact ⟨ih₁ w ρ hΓ, ih₂ w ρ hΓ⟩
  | and_elim_left _ ih => exact (ih w ρ hΓ).1
  | and_elim_right _ ih => exact (ih w ρ hΓ).2
  | or_int_left _ ih => exact Or.inl (ih w ρ hΓ)
  | or_int_right _ ih => exact Or.inr (ih w ρ hΓ)
  | or_elim _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ w ρ hΓ with hφ | hψ
    · refine ih₂ w ρ fun θ hθ ↦ ?_
      rcases Set.mem_insert_iff.mp hθ with rfl | hmem
      exacts [hφ, hΓ θ hmem]
    · refine ih₃ w ρ fun θ hθ ↦ ?_
      rcases Set.mem_insert_iff.mp hθ with rfl | hmem
      exacts [hψ, hΓ θ hmem]
  | imp_int _ ih =>
    intro w' hw' hφ
    refine ih w' ρ fun θ hθ ↦ ?_
    rcases Set.mem_insert_iff.mp hθ with rfl | hmem
    exacts [hφ, ForcesECI.mono hw' (hΓ θ hmem)]
  | imp_elim _ _ ih₁ ih₂ =>
    exact ih₁ w ρ hΓ w (M.le_refl w) (ih₂ w ρ hΓ)
  | all_int _ ih =>
    intro d
    refine ih w (snocLast ρ d) fun θ ⟨ψ, hψ, hEq⟩ ↦ ?_
    rw [← hEq]
    exact (ForcesECI.weakenLast w ρ d ψ).mpr (hΓ ψ hψ)
  | all_elim t _ ih =>
    exact (ForcesECI.substLast w ρ _ t).mpr (ih w ρ hΓ (M.evalTerm env ρ t))
  | ex_int t _ ih =>
    exact ⟨M.evalTerm env ρ t, (ForcesECI.substLast w ρ _ t).mp (ih w ρ hΓ)⟩
  | ex_elim _ _ ih₁ ih₂ =>
    obtain ⟨d, hd⟩ := ih₁ w ρ hΓ
    refine (ForcesECI.weakenLast w ρ d _).mp (ih₂ w (snocLast ρ d) fun θ hθ ↦ ?_)
    rcases Set.mem_insert_iff.mp hθ with rfl | ⟨ψ, hψ, rfl⟩
    exacts [hd, (ForcesECI.weakenLast w ρ d ψ).mpr (hΓ ψ hψ)]
  | class_int _ ih => exact eci_sound_class_int hΓ ih
  | class_elim _ _ ih₁ ih₂ =>
    obtain ⟨w'', hw'', hφ⟩ := ih₁ w ρ hΓ w (M.le_refl w)
    exact (ForcesECI.neg_iff w ρ _).mp (ih₂ w ρ hΓ) w'' hw'' hφ

private def trivialModel (L : Language.{u, v}) : KripkeModel.{u, v, 0, 0} L where
  World := PUnit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  Domain := PUnit
  domain_nonempty := ⟨PUnit.unit⟩
  interp := { funMap := fun _ _ ↦ PUnit.unit, RelMap := fun _ _ ↦ False }
  rel := fun _ {_} _ _ ↦ False
  rel_mono {_ _} _ {_} _ _ h := h

/-- Consistency of Krauss's ecumenical system `NEK`: `∅ ⊬_NEK ⊥`. -/
theorem nek_consistent {L : Language.{u, v}} {α : Type*} {n : ℕ} :
    ¬NEKDerives (∅ : Set (NEKFormula L α n)) .bot := by
  intro h
  exact nekDerives_sound h (trivialModel L) (fun _ ↦ PUnit.unit) PUnit.unit (fun _ ↦ PUnit.unit)
    (by simp)

/-- Consistency of Barroso-Nascimento's generalist ecumenical system `ECI`: `∅ ⊬_ECI ⊥`. -/
theorem eci_consistent {L : Language.{u, v}} {α : Type*} {n : ℕ} :
    ¬ECIDerives (∅ : Set (ECIFormula L α n)) .bot := by
  intro h
  exact eciDerives_sound h (trivialModel L) (fun _ ↦ PUnit.unit) PUnit.unit (fun _ ↦ PUnit.unit)
    (by simp)

end SoundnessAndConsistency

/-! ### Concrete Kripke Countermodels and Separation Results -/

section Countermodels

open KripkeModel

/-- First-order language with a single unary predicate symbol and no function symbols. -/
@[expose] def unaryPredLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 1 => Unit
    | _ => Empty

/-- Persistent Kripke model over `unaryPredLang` with worlds `(ℕ, ≤)`, domain `ℕ`, and
`P(d)` forced at world `w` iff `d ≤ w` (`arXiv:2605.02450v1` Section 6). -/
@[expose] def natLeModel : KripkeModel.{0, 0, 0, 0} unaryPredLang where
  World := ℕ
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  Domain := ℕ
  domain_nonempty := ⟨0⟩
  interp := { funMap := fun f _ ↦ Empty.elim f, RelMap := fun _ _ ↦ False }
  rel w {l} _ v :=
    match l with
    | 1 => v 0 ≤ w
    | _ => False
  rel_mono {_ _} hw {l} _ _ hrel :=
    match l with
    | 1 => Nat.le_trans hrel hw
    | 0 => False.elim hrel
    | _ + 2 => False.elim hrel

private theorem natLeModel_forcesNEK_atom (w d : ℕ) :
    natLeModel.ForcesNEK Empty.elim w (snocLast Fin.elim0 d)
      (.atom (l := 1) .int () (fun _ ↦ &(0 : Fin 1))) ↔ d ≤ w :=
  Iff.rfl

private theorem natLeModel_forcesECI_atom (w d : ℕ) :
    natLeModel.ForcesECI Empty.elim w (snocLast Fin.elim0 d)
      (.atom (l := 1) () (fun _ ↦ &(0 : Fin 1))) ↔ d ≤ w :=
  Iff.rfl

/-- **Failure of Glivenko's First Theorem for `∀_c`** (`arXiv:2605.02450v1` Section 6, line 942):
`∀_c x P(x) ⊬_NEK ¬¬∀_i x P(x)`. -/
theorem nek_all_class_not_imp_double_neg_all_int :
    let P : NEKFormula unaryPredLang Empty 1 :=
      .atom (l := 1) .int () (fun _ ↦ &(0 : Fin 1))
    ¬NEKDerives ({.all .class P} : Set (NEKFormula unaryPredLang Empty 0))
      (NEKFormula.all .int P).neg.neg := by
  intro P hder
  have hprem : natLeModel.ForcesNEK Empty.elim (0 : ℕ) Fin.elim0 (.all .class P) := by
    intro w' _ d
    refine ⟨Nat.max (w' : ℕ) d, Nat.le_max_left _ d, ?_⟩
    exact (natLeModel_forcesNEK_atom (Nat.max (w' : ℕ) d) d).mpr (Nat.le_max_right _ d)
  have hconcl :
      natLeModel.ForcesNEK Empty.elim (0 : ℕ) Fin.elim0 (NEKFormula.all .int P).neg.neg :=
    nekDerives_sound hder natLeModel Empty.elim (0 : ℕ) Fin.elim0 (by simpa using hprem)
  apply hconcl (0 : ℕ) (Nat.le_refl 0)
  intro w'' _ hall
  let w : ℕ := w''
  have hle : w + 1 ≤ w :=
    (natLeModel_forcesNEK_atom w (w + 1)).mp (hall (w + 1))
  omega

/-- General form of the failure of Glivenko's first theorem for `∀_c` in `NEK`
(`arXiv:2605.02450v1` Section 6, line 942). -/
theorem nek_not_glivenko_first_for_all_class :
    ¬(∀ {n : ℕ} (Γ : Set (NEKFormula unaryPredLang Empty n))
      (φ : NEKFormula unaryPredLang Empty (n + 1)),
      NEKDerives Γ (.all .class φ) → NEKDerives Γ (NEKFormula.all .int φ).neg.neg) := by
  intro h
  let P : NEKFormula unaryPredLang Empty 1 :=
    .atom (l := 1) .int () (fun _ ↦ &(0 : Fin 1))
  exact nek_all_class_not_imp_double_neg_all_int
    (h ({.all .class P} : Set (NEKFormula unaryPredLang Empty 0)) P (.hyp (Set.mem_singleton _)))

/-- **Non-equivalence of `∀_c x A(x)` and `(∀ x A(x))^c`** (`arXiv:2605.02450v1` Section 6,
lines 1013–1015): `¬∃ x ¬P(x) ⊬_ECI (∀ x P(x))^c`. -/
theorem eci_neg_ex_neg_not_imp_classical_all :
    let P : ECIFormula unaryPredLang Empty 1 :=
      .atom (l := 1) () (fun _ ↦ &(0 : Fin 1))
    ¬ECIDerives ({(ECIFormula.ex P.neg).neg} : Set (ECIFormula unaryPredLang Empty 0))
      (ECIFormula.all P).classical := by
  intro P hder
  have hprem : natLeModel.ForcesECI Empty.elim (0 : ℕ) Fin.elim0 (ECIFormula.ex P.neg).neg := by
    intro w' _ ⟨d, hd⟩
    exact hd (Nat.max (w' : ℕ) d) (Nat.le_max_left _ d)
      ((natLeModel_forcesECI_atom (Nat.max (w' : ℕ) d) d).mpr (Nat.le_max_right _ d))
  have hconcl :
      natLeModel.ForcesECI Empty.elim (0 : ℕ) Fin.elim0 (ECIFormula.all P).classical :=
    eciDerives_sound hder natLeModel Empty.elim (0 : ℕ) Fin.elim0 (by simpa using hprem)
  obtain ⟨w'', _, hall⟩ := hconcl (0 : ℕ) (Nat.le_refl 0)
  let w : ℕ := w''
  have hle : w + 1 ≤ w :=
    (natLeModel_forcesECI_atom w (w + 1)).mp (hall (w + 1))
  omega

/-- Propositional language with two propositional atoms (`true` and `false` in `Relations 0`). -/
@[expose] def propLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 0 => Bool
    | _ => Empty

/-- Two-world Kripke model `(Bool, ≤)` over `propLang` where both atoms fail at `false` and
hold at `true` (`arXiv:2605.02450v1` Section 2, Section 4 Footnote 10, Section 7). -/
@[expose] def twoWorldModel : KripkeModel.{0, 0, 0, 0} propLang where
  World := Bool
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := le_trans
  Domain := PUnit
  domain_nonempty := ⟨PUnit.unit⟩
  interp := { funMap := fun f _ ↦ Empty.elim f, RelMap := fun _ _ ↦ False }
  rel w {l} _ _ :=
    match l with
    | 0 => w = true
    | _ => False
  rel_mono {_ _} hw {l} _ _ hrel :=
    match l with
    | 0 => Bool.eq_true_of_true_le (hrel ▸ hw)
    | _ + 1 => False.elim hrel

/-- Two-world Kripke model `(Bool, ≤)` over `propLang` where `true` (atom `P`) holds everywhere
while `false` (atom `Q`) holds only at `true` (`arXiv:2605.02450v1` Section 6, line 878). -/
@[expose] def twoWorldImpModel : KripkeModel.{0, 0, 0, 0} propLang where
  World := Bool
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := le_trans
  Domain := PUnit
  domain_nonempty := ⟨PUnit.unit⟩
  interp := { funMap := fun f _ ↦ Empty.elim f, RelMap := fun _ _ ↦ False }
  rel w {l} R _ :=
    match l with
    | 0 => Bool.rec (w = true) True R
    | _ => False
  rel_mono {_ _} hw {l} :=
    match l with
    | 0 => fun R _ hrel ↦
      match R with
      | true => trivial
      | false => Bool.eq_true_of_true_le (hrel ▸ hw)
    | _ + 1 => fun _ _ hrel ↦ False.elim hrel

/-- **Non-idempotence of `∧_c`** (`arXiv:2605.02450v1` Section 4, Footnote 10):
`P ∧_c P ⊬_NEK P`. -/
theorem nek_and_class_self_not_imp :
    let P : NEKFormula propLang Empty 0 := .atom (l := 0) .int true Fin.elim0
    ¬NEKDerives ({P.and .class P} : Set (NEKFormula propLang Empty 0)) P := by
  intro P hder
  have hprem : twoWorldModel.ForcesNEK Empty.elim false Fin.elim0 (P.and .class P) := by
    intro w' _
    exact ⟨true, Bool.le_true w', rfl, rfl⟩
  have hconcl : twoWorldModel.ForcesNEK Empty.elim false Fin.elim0 P :=
    nekDerives_sound hder twoWorldModel Empty.elim false Fin.elim0 (by simpa using hprem)
  cases hconcl

/-- **Failure of modus ponens for `→_c` in `NEK`** (`arXiv:2605.02450v1` Section 6, line 878):
`P, P →_c Q ⊬_NEK Q`. -/
theorem nek_imp_class_not_modus_ponens :
    let P : NEKFormula propLang Empty 0 := .atom (l := 0) .int true Fin.elim0
    let Q : NEKFormula propLang Empty 0 := .atom (l := 0) .int false Fin.elim0
    ¬NEKDerives ({P, P.imp .class Q} : Set (NEKFormula propLang Empty 0)) Q := by
  intro P Q hder
  have hprem : ∀ ψ ∈ ({P, P.imp .class Q} : Set (NEKFormula propLang Empty 0)),
      twoWorldImpModel.ForcesNEK Empty.elim false Fin.elim0 ψ := by
    intro ψ hψ
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · trivial
    · rw [Set.mem_singleton_iff.mp hψ']
      intro w' _
      exact ⟨true, Bool.le_true w', fun _ ↦ rfl⟩
  have hconcl : twoWorldImpModel.ForcesNEK Empty.elim false Fin.elim0 Q :=
    nekDerives_sound hder twoWorldImpModel Empty.elim false Fin.elim0 hprem
  cases hconcl

/-- **Failure of modus ponens for `→_c` in `NE`** (`arXiv:2605.02450v1` Section 6, line 878):
`P, P →_c Q ⊬_NE Q`. -/
theorem ne_imp_class_not_modus_ponens :
    let P : NEFormula propLang Empty 0 := .atom (l := 0) .int true Fin.elim0
    let Q : NEFormula propLang Empty 0 := .atom (l := 0) .int false Fin.elim0
    ¬NEDerives ({P, P.imp .class Q} : Set (NEFormula propLang Empty 0)) Q := by
  intro P Q hder
  have hnek := neDerives_imp_nekDerives hder
  let Pk : NEKFormula propLang Empty 0 := .atom (l := 0) .int true Fin.elim0
  let Qk : NEKFormula propLang Empty 0 := .atom (l := 0) .int false Fin.elim0
  have hP : P.toNEK = Pk :=
    NEFormula.toNEK_atom (L := propLang) (α := Empty) (n := 0) .int (l := 0) true Fin.elim0
  have hQ : Q.toNEK = Qk :=
    NEFormula.toNEK_atom (L := propLang) (α := Empty) (n := 0) .int (l := 0) false Fin.elim0
  have himg : (NEFormula.toNEK '' ({P, P.imp .class Q} : Set (NEFormula propLang Empty 0))) =
      ({Pk, Pk.imp .class Qk} : Set (NEKFormula propLang Empty 0)) := by
    rw [Set.image_insert_eq, Set.image_singleton, NEFormula.toNEK_imp, hP, hQ]
  rw [himg, hQ] at hnek
  exact nek_imp_class_not_modus_ponens hnek

/-- **Non-collapse of classical vs. intuitionistic disjunction** (`arXiv:2605.02450v1` Sections 2
and 7): `P ∨_c Q ⊬_NEK P ∨_i Q`. -/
theorem nek_or_class_not_imp_or_int :
    let P : NEKFormula propLang Empty 0 := .atom (l := 0) .int true Fin.elim0
    let Q : NEKFormula propLang Empty 0 := .atom (l := 0) .int false Fin.elim0
    ¬NEKDerives ({P.or .class Q} : Set (NEKFormula propLang Empty 0)) (P.or .int Q) := by
  intro P Q hder
  have hprem : twoWorldModel.ForcesNEK Empty.elim false Fin.elim0 (P.or .class Q) := by
    intro w' _
    exact ⟨true, Bool.le_true w', Or.inl rfl⟩
  have hconcl : twoWorldModel.ForcesNEK Empty.elim false Fin.elim0 (P.or .int Q) :=
    nekDerives_sound hder twoWorldModel Empty.elim false Fin.elim0 (by simpa using hprem)
  rcases hconcl with hP | hQ
  · cases hP
  · cases hQ

end Countermodels

end Papers.arxiv_2605_02450
