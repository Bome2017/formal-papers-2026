module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.Semantics

/-!
# Hilbert System `H Q°.K(C)` and Soundness

Formalization of the Hilbert axiom system `H Q°.K` (`fig:axioms-baselog`) and its conditional
extensions `H Q°.K(C)` (`fig:axioms-related-conditions`) from Section 2.1 (`body-prelims2.tex`) of
`arXiv:2604.18403v1`, together with universe-polymorphic soundness on `FrameClass.{w, u} C` and
a nontrivial connected model witness satisfying all frame conditions simultaneously.

## Main definitions

- `Papers.arxiv_2604_18403.Formula.reindexBVar`, `Papers.arxiv_2604_18403.Formula.subst0With1`:
  capture-avoiding bound-variable reindexing and substitution of binder `0` by enclosing binder `1`.
- `Papers.arxiv_2604_18403.HProof`: inductive provability predicate for `H Q°.K(C)`.

## Main results

- `Papers.arxiv_2604_18403.HProof.sound`: soundness of `H Q°.K(C)` over `FrameClass.{w, u} C`.
- `Papers.arxiv_2604_18403.HProof.axUI0_named`, `Papers.arxiv_2604_18403.HProof.axUI0_neq_self`:
  named-variable `UI°` schema and concrete `∀ y (∀ x (x ≠ y) ⊃ y ≠ y)` derivability witness.
- `Papers.arxiv_2604_18403.exists_nontrivial_model_all_conds`: nontrivial connected model
  satisfying all standard frame conditions simultaneously.

## Source correspondence

- `body-prelims2.tex:134-164`, `body-prelims2.tex:63-73`, `body-prelims2.tex:192-219`: `HProof`,
  `HProof.sound`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ w u

section BoundReindexing

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Reindex bound variables along `f : Fin m → Fin n` inside a `ScopedTerm`. -/
def ScopedTerm.reindexBVar {m n : ℕ} (f : Fin m → Fin n) :
    ScopedTerm Var Con m → ScopedTerm Var Con n
  | .inl j => .inl (f j)
  | .inr t => .inr t

@[simp] theorem ScopedTerm.reindexBVar_inl {m n : ℕ} (f : Fin m → Fin n) (j : Fin m) :
    ScopedTerm.reindexBVar f (.inl j : ScopedTerm Var Con m) = .inl (f j) := by
  conv_lhs => unfold ScopedTerm.reindexBVar

@[simp] theorem ScopedTerm.reindexBVar_inr {m n : ℕ} (f : Fin m → Fin n) (t : Term Var Con) :
    ScopedTerm.reindexBVar f (.inr t : ScopedTerm Var Con m) = .inr t := by
  conv_lhs => unfold ScopedTerm.reindexBVar

/-- Reindex bound variables along `f : Fin m → Fin n` inside a formula, lifting `f` across inner
quantifiers without variable capture. -/
def Formula.reindexBVar : {m n : ℕ} → (Fin m → Fin n) →
    Formula Var Con Rel m → Formula Var Con Rel n
  | _, _, f, .pred P ts => .pred P (fun i ↦ ScopedTerm.reindexBVar f (ts i))
  | _, _, f, .npred P ts => .npred P (fun i ↦ ScopedTerm.reindexBVar f (ts i))
  | _, _, f, .eq t₁ t₂ => .eq (ScopedTerm.reindexBVar f t₁) (ScopedTerm.reindexBVar f t₂)
  | _, _, f, .neq t₁ t₂ => .neq (ScopedTerm.reindexBVar f t₁) (ScopedTerm.reindexBVar f t₂)
  | _, _, f, .or φ ψ => .or (reindexBVar f φ) (reindexBVar f ψ)
  | _, _, f, .and φ ψ => .and (reindexBVar f φ) (reindexBVar f ψ)
  | _, _, f, .ex φ => .ex (reindexBVar (Fin.cases 0 (fun j ↦ (f j).succ)) φ)
  | _, _, f, .all φ => .all (reindexBVar (Fin.cases 0 (fun j ↦ (f j).succ)) φ)
  | _, _, f, .dia φ => .dia (reindexBVar f φ)
  | _, _, f, .box φ => .box (reindexBVar f φ)

@[simp] theorem Formula.reindexBVar_pred {m n k : ℕ} (f : Fin m → Fin n) (P : Rel k)
    (ts : Fin k → ScopedTerm Var Con m) :
    (Formula.pred P ts).reindexBVar f = .pred P (fun i ↦ ScopedTerm.reindexBVar f (ts i)) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_npred {m n k : ℕ} (f : Fin m → Fin n) (P : Rel k)
    (ts : Fin k → ScopedTerm Var Con m) :
    (Formula.npred P ts).reindexBVar f = .npred P (fun i ↦ ScopedTerm.reindexBVar f (ts i)) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_eq {m n : ℕ} (f : Fin m → Fin n)
    (t₁ t₂ : ScopedTerm Var Con m) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel m).reindexBVar f =
      .eq (ScopedTerm.reindexBVar f t₁) (ScopedTerm.reindexBVar f t₂) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_neq {m n : ℕ} (f : Fin m → Fin n)
    (t₁ t₂ : ScopedTerm Var Con m) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel m).reindexBVar f =
      .neq (ScopedTerm.reindexBVar f t₁) (ScopedTerm.reindexBVar f t₂) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_or {m n : ℕ} (f : Fin m → Fin n)
    (φ ψ : Formula Var Con Rel m) :
    (φ.or ψ).reindexBVar f = (φ.reindexBVar f).or (ψ.reindexBVar f) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_and {m n : ℕ} (f : Fin m → Fin n)
    (φ ψ : Formula Var Con Rel m) :
    (φ.and ψ).reindexBVar f = (φ.reindexBVar f).and (ψ.reindexBVar f) := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_ex {m n : ℕ} (f : Fin m → Fin n)
    (φ : Formula Var Con Rel (m + 1)) :
    φ.ex.reindexBVar f = (φ.reindexBVar (Fin.cases 0 (fun j ↦ (f j).succ))).ex := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_all {m n : ℕ} (f : Fin m → Fin n)
    (φ : Formula Var Con Rel (m + 1)) :
    φ.all.reindexBVar f = (φ.reindexBVar (Fin.cases 0 (fun j ↦ (f j).succ))).all := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_dia {m n : ℕ} (f : Fin m → Fin n)
    (φ : Formula Var Con Rel m) :
    φ.dia.reindexBVar f = (φ.reindexBVar f).dia := by
  conv_lhs => unfold Formula.reindexBVar

@[simp] theorem Formula.reindexBVar_box {m n : ℕ} (f : Fin m → Fin n)
    (φ : Formula Var Con Rel m) :
    φ.box.reindexBVar f = (φ.reindexBVar f).box := by
  conv_lhs => unfold Formula.reindexBVar

/-- Substitute the innermost bound variable `0` (`x`) with the next enclosing bound variable `1`
(`y`), dropping binder `0` and shifting all further outer binders down by one. Under `∀ y`, this
maps `φ(x, y)` to `φ(y/x)`. -/
def Formula.subst0With1 {n : ℕ} (φ : Formula Var Con Rel (n + 2)) :
    Formula Var Con Rel (n + 1) :=
  φ.reindexBVar (Fin.cases 0 id)

/-- Definitional expansion of `Formula.subst0With1`. -/
theorem Formula.subst0With1_def {n : ℕ} (φ : Formula Var Con Rel (n + 2)) :
    φ.subst0With1 = φ.reindexBVar (Fin.cases 0 id) := by
  conv_lhs => unfold Formula.subst0With1

/-- Semantics of bound-variable reindexing along `f : Fin m → Fin n`. -/
theorem Model.satisfiesAux_reindexBVar (M : Model.{w, u} Con Rel) :
    {m n : ℕ} → (f : Fin m → Fin n) → (w : M.W) → (env : Fin n → M.U) → (σ : Var → M.U) →
    (φ : Formula Var Con Rel m) →
    (M.SatisfiesAux w env σ (φ.reindexBVar f) ↔ M.SatisfiesAux w (env ∘ f) σ φ)
  | _, _, f, w, env, σ, .pred P ts => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f (ts i)) =
        M.evalScopedTerm w (env ∘ f) σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, _, f, w, env, σ, .npred P ts => by
    have hts : ∀ i, M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f (ts i)) =
        M.evalScopedTerm w (env ∘ f) σ (ts i) := by
      intro i; cases h : ts i <;> simp
    simp [hts]
  | _, _, f, w, env, σ, .eq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f t₁) =
        M.evalScopedTerm w (env ∘ f) σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f t₂) =
        M.evalScopedTerm w (env ∘ f) σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, _, f, w, env, σ, .neq t₁ t₂ => by
    have h₁ : M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f t₁) =
        M.evalScopedTerm w (env ∘ f) σ t₁ := by cases t₁ <;> simp
    have h₂ : M.evalScopedTerm w env σ (ScopedTerm.reindexBVar f t₂) =
        M.evalScopedTerm w (env ∘ f) σ t₂ := by cases t₂ <;> simp
    simp [h₁, h₂]
  | _, _, f, w, env, σ, .or φ ψ => by
    simp [M.satisfiesAux_reindexBVar f w env σ φ, M.satisfiesAux_reindexBVar f w env σ ψ]
  | _, _, f, w, env, σ, .and φ ψ => by
    simp [M.satisfiesAux_reindexBVar f w env σ φ, M.satisfiesAux_reindexBVar f w env σ ψ]
  | _, _, f, w, env, σ, .ex φ => by
    simp only [Formula.reindexBVar_ex, Model.satisfiesAux_ex]
    refine exists_congr fun o ↦ and_congr_right fun _ ↦ ?_
    rw [M.satisfiesAux_reindexBVar _ w (Fin.cons o env) σ φ]
    have hcomp : Fin.cons (α := fun _ ↦ M.U) o env ∘ Fin.cases 0 (fun j ↦ (f j).succ) =
        Fin.cons o (env ∘ f) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]
  | _, _, f, w, env, σ, .all φ => by
    simp only [Formula.reindexBVar_all, Model.satisfiesAux_all]
    refine forall₂_congr fun o _ ↦ ?_
    rw [M.satisfiesAux_reindexBVar _ w (Fin.cons o env) σ φ]
    have hcomp : Fin.cons (α := fun _ ↦ M.U) o env ∘ Fin.cases 0 (fun j ↦ (f j).succ) =
        Fin.cons o (env ∘ f) := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp]
  | _, _, f, w, env, σ, .dia φ => by
    simp only [Formula.reindexBVar_dia, Model.satisfiesAux_dia]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ M.satisfiesAux_reindexBVar f u env σ φ
  | _, _, f, w, env, σ, .box φ => by
    simp only [Formula.reindexBVar_box, Model.satisfiesAux_box]
    exact forall₂_congr fun u _ ↦ M.satisfiesAux_reindexBVar f u env σ φ

/-- Semantics of `Formula.subst0With1`: duplicates the outermost environment entry `env 0` into
both binder slots `0` and `1`. -/
theorem Model.satisfiesAux_subst0With1 (M : Model.{w, u} Con Rel) {n : ℕ} (w : M.W)
    (env : Fin (n + 1) → M.U) (σ : Var → M.U) (φ : Formula Var Con Rel (n + 2)) :
    M.SatisfiesAux w env σ φ.subst0With1 ↔
      M.SatisfiesAux w (Fin.cons (env 0) env) σ φ := by
  rw [Formula.subst0With1_def, M.satisfiesAux_reindexBVar]
  have hcomp : env ∘ Fin.cases (0 : Fin (n + 1)) id = Fin.cons (env 0) env := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [hcomp]

end

end BoundReindexing

section AxiomSystem

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

@[expose] public section

/-- Schema axioms and inference rules for the Hilbert system `H Q°.K(C)` (`fig:axioms-baselog` and
`fig:axioms-related-conditions`). -/
inductive HProof (Var : Type u₁) (Con : Type u₂) (Rel : ℕ → Type u₃)
    (C : Set FrameCond) : Formula Var Con Rel 0 → Prop
  /-- `TAUT`: every classical propositional tautology. -/
  | taut {φ : Formula Var Con Rel 0} :
      φ.IsPropTaut → HProof Var Con Rel C φ
  /-- `K`: `□(φ ⊃ ψ) ⊃ (□ φ ⊃ □ ψ)`. -/
  | axK (φ ψ : Formula Var Con Rel 0) :
      HProof Var Con Rel C (((φ.imp ψ).box).imp (φ.box.imp ψ.box))
  /-- `UI°`: `∀ y (∀ x φ ⊃ φ(y/x))`, where `x` is bound at index `0` and `y` at index `1` in `φ`. -/
  | axUI0 (φ : Formula Var Con Rel 2) :
      HProof Var Con Rel C (Formula.all (φ.all.imp φ.subst0With1))
  /-- `∀-COMM`: `∀ x ∀ y φ ⊃ ∀ y ∀ x φ`. -/
  | axAllComm (φ : Formula Var Con Rel 2) :
      HProof Var Con Rel C (φ.all.all.imp φ.swap01.all.all)
  /-- `∀-DIST`: `∀ x (φ ⊃ ψ) ⊃ (∀ x φ ⊃ ∀ x ψ)`. -/
  | axAllDist (φ ψ : Formula Var Con Rel 1) :
      HProof Var Con Rel C ((φ.imp ψ).all.imp (φ.all.imp ψ.all))
  /-- `∀-VAQ`: `φ ⊃ ∀ x φ` where `x` does not occur free in `φ`. -/
  | axAllVac (φ : Formula Var Con Rel 0) :
      HProof Var Con Rel C (φ.imp (φ.weakenAt 0).all)
  /-- `REF`: `t = t`. -/
  | axRef (t : Term Var Con) :
      HProof Var Con Rel C (.eq (.free t) (.free t))
  /-- `REPL`: `(t = s ∧ φ(t // z)) ⊃ φ(s // z)` (allowing arbitrary selected occurrences of `z`). -/
  | axRepl (t s : Term Var Con) (φ : Formula Var Con Rel 1) :
      HProof Var Con Rel C (((Formula.eq (.free t) (.free s)).and (φ.open0 t)).imp (φ.open0 s))
  /-- `ND`: `t ≠ s ⊃ □(t ≠ s)`. -/
  | axND (t s : Term Var Con) :
      HProof Var Con Rel C ((Formula.neq (.free t) (.free s)).imp
        (Formula.neq (.free t) (.free s)).box)
  /-- `MP`: modus ponens. -/
  | mp {φ ψ : Formula Var Con Rel 0} :
      HProof Var Con Rel C φ → HProof Var Con Rel C (φ.imp ψ) → HProof Var Con Rel C ψ
  /-- `N`: necessitation. -/
  | nec {φ : Formula Var Con Rel 0} :
      HProof Var Con Rel C φ → HProof Var Con Rel C φ.box
  /-- `UG`: universal generalization. -/
  | ug {φ : Formula Var Con Rel 0} (x : Var) :
      HProof Var Con Rel C φ → HProof Var Con Rel C (φ.abs0 x).all
  /-- `EBR`: Extended Barcan Rule `BR(n + 1)` (`rmk:constant-outer`). -/
  | ebr (xs : List (Formula Var Con Rel 0)) (ψ : Formula Var Con Rel 0) (x : Var) :
      (∀ φ ∈ xs, x ∉ φ.freeVars) →
      HProof Var Con Rel C (boxedChain xs ψ) →
      HProof Var Con Rel C (boxedChain xs (ψ.abs0 x).all)
  /-- Seriality axiom `□ φ ⊃ ◇ φ` when `.serial ∈ C`. -/
  | axSerial (h : FrameCond.serial ∈ C) (φ : Formula Var Con Rel 0) :
      HProof Var Con Rel C (φ.box.imp φ.dia)
  /-- Generalized path axiom `◇^k φ ⊃ □^n ◇ φ` when `.gpc n k ∈ C`. -/
  | axGpc {n k : ℕ} (h : FrameCond.gpc n k ∈ C) (φ : Formula Var Con Rel 0) :
      HProof Var Con Rel C ((φ.diaIter k).imp ((φ.dia).boxIter n))
  /-- Converse Barcan Formula `□ ∀ x φ ⊃ ∀ x □ φ` when `.id ∈ C`. -/
  | axCBF (h : FrameCond.id ∈ C) (φ : Formula Var Con Rel 1) :
      HProof Var Con Rel C (φ.all.box.imp φ.box.all)
  /-- Barcan Formula `∀ x □ φ ⊃ □ ∀ x φ` when `.dd ∈ C`. -/
  | axBF (h : FrameCond.dd ∈ C) (φ : Formula Var Con Rel 1) :
      HProof Var Con Rel C (φ.box.all.imp φ.all.box)
  /-- Universal instantiation `∀ x φ ⊃ φ(t/x)` when `.cd ∈ C`. -/
  | axUI (h : FrameCond.cd ∈ C) (φ : Formula Var Con Rel 1) (t : Term Var Con) :
      HProof Var Con Rel C (φ.all.imp (φ.open0 t))
  /-- Non-empty domain axiom `∀ x φ ⊃ ∃ x φ` when `.ne ∈ C`. -/
  | axNE (h : FrameCond.ne ∈ C) (φ : Formula Var Con Rel 1) :
      HProof Var Con Rel C (φ.all.imp φ.ex)

end

public section

private theorem satisfies_boxedChain_abs0 (M : Model.{w, u} Con Rel)
    (xs : List (Formula Var Con Rel 0)) (ψ : Formula Var Con Rel 0) (x : Var)
    (hfree : ∀ φ ∈ xs, x ∉ φ.freeVars) :
    ∀ (w : M.W) (σ : Var → M.U),
      (∀ o : M.U, M.Satisfies w (by classical exact Function.update σ x o) (boxedChain xs ψ)) →
      M.Satisfies w σ (boxedChain xs (ψ.abs0 x).all) := by
  classical
  match xs with
  | [] =>
    intro w σ h
    simp only [boxedChain_nil, Model.satisfies_def, Model.satisfiesAux_box,
      Model.satisfiesAux_all]
    intro u hwu o _
    rw [M.satisfies_abs0]
    have hm := h o
    simp only [boxedChain_nil, Model.satisfies_def, Model.satisfiesAux_box] at hm
    simpa [Model.satisfies_def] using hm u hwu
  | [φ] =>
    intro w σ h
    simp only [boxedChain_singleton, Model.satisfies_def, Model.satisfiesAux_imp,
      Model.satisfiesAux_box, Model.satisfiesAux_all]
    intro hφ u hwu o _
    rw [M.satisfies_abs0]
    have hσ := h o
    simp only [boxedChain_singleton, Model.satisfies_def, Model.satisfiesAux_imp,
      Model.satisfiesAux_box] at hσ
    have hφ' : M.Satisfies w (Function.update σ x o) φ := by
      refine (M.satisfies_congr_of_notMem w φ fun y hy ↦ ?_).mpr
        (by simpa [Model.satisfies_def] using hφ)
      have hne : y ≠ x := fun hxy ↦ hfree φ List.mem_cons_self (hxy ▸ hy)
      exact Function.update_of_ne hne o σ
    simpa [Model.satisfies_def] using hσ (by simpa [Model.satisfies_def] using hφ') u hwu
  | φ₁ :: φ₂ :: rest =>
    intro w σ h
    simp only [boxedChain_cons_cons, Model.satisfies_def, Model.satisfiesAux_imp,
      Model.satisfiesAux_box]
    intro hφ u hwu
    simpa [Model.satisfies_def] using
      satisfies_boxedChain_abs0 M (φ₂ :: rest) ψ x
        (fun ξ hξ ↦ hfree ξ (List.mem_cons_of_mem φ₁ hξ)) u σ fun o ↦ by
        have hσ := h o
        simp only [boxedChain_cons_cons, Model.satisfies_def, Model.satisfiesAux_imp,
          Model.satisfiesAux_box] at hσ
        have hφ' : M.Satisfies w (Function.update σ x o) φ₁ := by
          refine (M.satisfies_congr_of_notMem w φ₁ fun y hy ↦ ?_).mpr
            (by simpa [Model.satisfies_def] using hφ)
          have hne : y ≠ x := fun hxy ↦ hfree φ₁ List.mem_cons_self (hxy ▸ hy)
          exact Function.update_of_ne hne o σ
        simpa [Model.satisfies_def] using hσ (by simpa [Model.satisfies_def] using hφ') u hwu

/-- Soundness of the Hilbert system `H Q°.K(C)` on `FrameClass.{w, u} C`. -/
theorem HProof.sound {C : Set FrameCond} {φ : Formula Var Con Rel 0}
    (h : HProof Var Con Rel C φ) :
    ValidOnFrameClass (FrameClass.{w, u} C) φ := by
  rw [validOnFrameClass_iff]
  intro M hM
  simp only [Model.trueInModel_iff, Model.trueAtWorld_iff]
  intro w σ
  have hM' : ∀ c ∈ C, M.toFrame.SatisfiesCond c := (mem_frameClass_iff.mp hM)
  clear hM
  induction h generalizing w σ with
  | taut htaut => exact M.satisfies_of_isPropTaut w σ htaut
  | axK φ ψ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_box]
    exact fun h₁ h₂ u hwu ↦ h₁ u hwu (h₂ u hwu)
  | axUI0 φ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_all, Model.satisfiesAux_imp]
    intro o ho hAll
    rw [M.satisfiesAux_subst0With1]
    simpa using hAll o ho
  | axAllComm φ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all]
    intro ha a haD b hbD
    exact (M.satisfiesAux_swap01 w b a Fin.elim0 σ φ).mpr (ha b hbD a haD)
  | axAllDist φ ψ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all]
    intro h₁ h₂ o ho
    exact h₁ o ho (h₂ o ho)
  | axAllVac φ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all]
    intro hφ o _
    simpa using (M.satisfiesAux_weakenAt 0 o w Fin.elim0 σ φ).mpr hφ
  | axRef t =>
    simp [Model.satisfies_def]
  | axRepl t s φ =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_and,
      Model.satisfiesAux_eq, Model.evalScopedTerm_inr]
    rintro ⟨hts, hφ⟩
    have hφ' : M.Satisfies w σ (φ.open0 t) := by simpa [Model.satisfies_def] using hφ
    rw [M.satisfies_open0] at hφ'
    rw [← Model.satisfies_def, M.satisfies_open0, ← hts]
    exact hφ'
  | axND t s =>
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_box,
      Model.satisfiesAux_neq, Model.evalScopedTerm_inr]
    intro hne u hwu hEq
    rw [← M.evalTerm_eq_of_rel hwu σ t, ← M.evalTerm_eq_of_rel hwu σ s] at hEq
    exact hne hEq
  | mp _ _ ih₁ ih₂ =>
    exact (M.satisfies_imp w σ _ _).mp (ih₂ w σ) (ih₁ w σ)
  | nec _ ih =>
    simp only [Model.satisfies_def, Model.satisfiesAux_box]
    exact fun u _ ↦ by simpa [Model.satisfies_def] using ih u σ
  | ug x _ ih =>
    simp only [Model.satisfies_def, Model.satisfiesAux_all]
    intro o _
    rw [M.satisfies_abs0]
    exact ih w _
  | ebr xs ψ x hfree _ ih =>
    exact satisfies_boxedChain_abs0 M xs ψ x hfree w σ fun o ↦ ih w _
  | axSerial hs φ =>
    have hser : M.R.IsSerial := (Frame.satisfiesCond_serial M.toFrame).mp (hM' .serial hs)
    obtain ⟨u, hwu⟩ := hser w
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_box,
      Model.satisfiesAux_dia]
    intro hbox
    exact ⟨u, hwu, hbox u hwu⟩
  | axGpc hg φ =>
    have hgpc := (gpcSatisfied_gpcWord_iff M.R _ _).mp
      ((Frame.satisfiesCond_gpc M.toFrame _ _).mp (hM' (.gpc _ _) hg))
    rw [Model.satisfies_imp, Model.satisfies_diaIter, Model.satisfies_boxIter]
    rintro ⟨v, hwv, hv⟩ u hwu
    rw [Model.satisfies_def, Model.satisfiesAux_dia]
    exact ⟨v, hgpc w u v hwu hwv, by simpa [Model.satisfies_def] using hv⟩
  | axCBF hid φ =>
    have hinc : ∀ {w v : M.W}, (w, v) ∈ M.R → M.D w ⊆ M.D v :=
      (Frame.isIncreasing_iff M.toFrame).mp
        ((Frame.satisfiesCond_id M.toFrame).mp (hM' .id hid))
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_box,
      Model.satisfiesAux_all]
    intro ha u hu v hvu
    exact ha v hvu u (hinc hvu hu)
  | axBF hdd φ =>
    have hdec : ∀ {w v : M.W}, (w, v) ∈ M.R → M.D v ⊆ M.D w :=
      (Frame.isDecreasing_iff M.toFrame).mp
        ((Frame.satisfiesCond_dd M.toFrame).mp (hM' .dd hdd))
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all,
      Model.satisfiesAux_box]
    intro ha v hwv u hu
    exact ha u (hdec hwv hu) v hwv
  | axUI hcd φ t =>
    have hcl := (Frame.isClassical_iff M.toFrame).mp
      ((Frame.satisfiesCond_cd M.toFrame).mp (hM' .cd hcd))
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all]
    intro ha
    have ha' := ha (M.evalTerm w σ t) (by rw [hcl w]; exact Set.mem_univ _)
    simpa [← Model.satisfies_def, M.satisfies_open0] using ha'
  | axNE hne φ =>
    have hnon := (Frame.isNonEmpty_iff M.toFrame).mp
      ((Frame.satisfiesCond_ne M.toFrame).mp (hM' .ne hne))
    obtain ⟨o, ho⟩ := hnon w
    simp only [Model.satisfies_def, Model.satisfiesAux_imp, Model.satisfiesAux_all,
      Model.satisfiesAux_ex]
    intro ha
    exact ⟨o, ho, ha o ho⟩

private theorem scopedTerm_reindexBVar_absAt_absAt {n : ℕ} (k : Fin (n + 1))
    (f : Fin (n + 2) → Fin (n + 1)) (h0 : f k.castSucc = k) (h1 : f k.succ = k)
    (h2 : ∀ j : Fin n, f (k.succ.succAbove (k.succAbove j)) = k.succAbove j)
    (x y : Var) (u : ScopedTerm Var Con n) :
    ScopedTerm.reindexBVar f (ScopedTerm.absAt k.succ y (ScopedTerm.absAt k x u)) =
      ScopedTerm.absAt k y (ScopedTerm.subst x (.fvar y) u) := by
  cases u with
  | inl j => simp [h2 j]
  | inr t =>
    cases t with
    | con a => simp
    | fvar z =>
      by_cases hzx : z = x
      · subst hzx
        have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
        have hka : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove, hlt]
        simp [hka, h0]
      · by_cases hzy : z = y
        · subst hzy
          simp [hzx, h1]
        · simp [hzx, hzy]

private theorem formula_reindexBVar_absAt_absAt :
    {n : ℕ} → (k : Fin (n + 1)) → (f : Fin (n + 2) → Fin (n + 1)) →
    f k.castSucc = k → f k.succ = k →
    (∀ j : Fin n, f (k.succ.succAbove (k.succAbove j)) = k.succAbove j) →
    (x y : Var) → (ψ : Formula Var Con Rel n) →
    ((ψ.absAt k x).absAt k.succ y).reindexBVar f = (ψ.subst x (.fvar y)).absAt k y
  | _, k, f, h0, h1, h2, x, y, .pred _ _ => by
    simp [scopedTerm_reindexBVar_absAt_absAt k f h0 h1 h2]
  | _, k, f, h0, h1, h2, x, y, .npred _ _ => by
    simp [scopedTerm_reindexBVar_absAt_absAt k f h0 h1 h2]
  | _, k, f, h0, h1, h2, x, y, .eq _ _ => by
    simp [scopedTerm_reindexBVar_absAt_absAt k f h0 h1 h2]
  | _, k, f, h0, h1, h2, x, y, .neq _ _ => by
    simp [scopedTerm_reindexBVar_absAt_absAt k f h0 h1 h2]
  | _, k, f, h0, h1, h2, x, y, .or φ₁ φ₂ => by
    simp [formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ₁,
      formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ₂]
  | _, k, f, h0, h1, h2, x, y, .and φ₁ φ₂ => by
    simp [formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ₁,
      formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ₂]
  | _, k, f, h0, h1, h2, x, y, .ex φ => by
    simp only [Formula.absAt_ex, Formula.reindexBVar_ex, Formula.subst_ex]
    congr 1
    refine formula_reindexBVar_absAt_absAt k.succ (Fin.cases 0 (fun j ↦ (f j).succ))
      (by simp [h0]) (by simp [h1]) (fun j ↦ ?_) x y φ
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp [h2 i]
  | _, k, f, h0, h1, h2, x, y, .all φ => by
    simp only [Formula.absAt_all, Formula.reindexBVar_all, Formula.subst_all]
    congr 1
    refine formula_reindexBVar_absAt_absAt k.succ (Fin.cases 0 (fun j ↦ (f j).succ))
      (by simp [h0]) (by simp [h1]) (fun j ↦ ?_) x y φ
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp [h2 i]
  | _, k, f, h0, h1, h2, x, y, .dia φ => by
    simp [formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ]
  | _, k, f, h0, h1, h2, x, y, .box φ => by
    simp [formula_reindexBVar_absAt_absAt k f h0 h1 h2 x y φ]

/-- Named-variable form of `UI°`: for every `ψ : Formula Var Con Rel 0` and variables `x, y : Var`
(whether `x = y` or `x ≠ y`), `∀ y (∀ x ψ ⊃ ψ(y/x))` is directly an instance of `HProof.axUI0`. -/
theorem HProof.axUI0_named {C : Set FrameCond} (ψ : Formula Var Con Rel 0) (x y : Var) :
    HProof Var Con Rel C ((((ψ.abs0 x).all.imp (ψ.subst x (.fvar y))).abs0 y).all) := by
  have hsub : ((ψ.abs0 x).absAt 1 y).subst0With1 = (ψ.subst x (.fvar y)).abs0 y := by
    rw [Formula.subst0With1_def]
    exact formula_reindexBVar_absAt_absAt (0 : Fin 1) (Fin.cases (0 : Fin 1) id)
      rfl rfl (fun j ↦ Fin.elim0 j) x y ψ
  have heq : Formula.all (((ψ.abs0 x).absAt 1 y).all.imp ((ψ.abs0 x).absAt 1 y).subst0With1) =
      (((ψ.abs0 x).all.imp (ψ.subst x (.fvar y))).abs0 y).all := by
    rw [hsub]
    simp [Formula.imp_def]
  rw [← heq]
  exact HProof.axUI0 ((ψ.abs0 x).absAt 1 y)

/-- Concrete `UI°` witness with `y ∈ FV(∀ x φ)`: `∀ y (∀ x (x ≠ y) ⊃ y ≠ y)` is derivable in
`HProof Var Con Rel C` for every frame-condition set `C` (including `C = ∅`). -/
theorem HProof.axUI0_neq_self (C : Set FrameCond) :
    HProof Var Con Rel C
      (Formula.all ((Formula.neq (.bvar 0) (.bvar 1)).all.imp
        (Formula.neq (.bvar 0) (.bvar 0)))) := by
  have h1 : Fin.cases (motive := fun _ ↦ Fin 1) 0 id (1 : Fin 2) = 0 := rfl
  simpa [Formula.subst0With1_def, h1] using
    (HProof.axUI0 (Var := Var) (Con := Con) (Rel := Rel) (C := C)
      (.neq (.bvar 0) (.bvar 1)))

/-- Non-vacuity witness: there exists a nontrivial connected model satisfying all frame
conditions `{.serial, .id, .dd, .cd, .ne, .gpc 0 0, .gpc 0 2, .gpc 1 0, .gpc 1 1}`. -/
theorem exists_nontrivial_model_all_conds :
    ∃ M : Model.{0, 0} ℕ (fun _ ↦ ℕ),
      Nontrivial M.W ∧ Nontrivial M.U ∧ M.IsConnected ∧
      M.toFrame ∈ FrameClass {.serial, .id, .dd, .cd, .ne, .gpc 0 0, .gpc 0 2, .gpc 1 0,
        .gpc 1 1} := by
  let M : Model.{0, 0} ℕ (fun _ ↦ ℕ) :=
    { W := Fin 2
      w_nonempty := ⟨0⟩
      R := Set.univ
      U := Fin 2
      u_nonempty := ⟨0⟩
      D := fun _ ↦ Set.univ
      predInterp := fun _ _ _ ↦ Set.univ
      constInterp := fun _ _ ↦ 0
      constInterp_rigid := fun _ _ ↦ rfl }
  refine ⟨M, inferInstance, inferInstance,
    M.isConnected_iff.mpr fun w u ↦ Relation.EqvGen.rel w u (Set.mem_univ _), ?_⟩
  rw [mem_frameClass_iff]
  intro c hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Frame.satisfiesCond_serial]; exact fun w ↦ ⟨w, Set.mem_univ _⟩
  · rw [Frame.satisfiesCond_id, Frame.isIncreasing_iff]; intro _ _ _ x _; exact Set.mem_univ x
  · rw [Frame.satisfiesCond_dd, Frame.isDecreasing_iff]; intro _ _ _ x _; exact Set.mem_univ x
  · rw [Frame.satisfiesCond_cd, Frame.isClassical_iff]; intro _; rfl
  · rw [Frame.satisfiesCond_ne, Frame.isNonEmpty_iff]; intro _; exact ⟨0, Set.mem_univ _⟩
  · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]; intro _ _ _ _ _; exact Set.mem_univ _
  · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]; intro _ _ _ _ _; exact Set.mem_univ _
  · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]; intro _ _ _ _ _; exact Set.mem_univ _
  · rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]; intro _ _ _ _ _; exact Set.mem_univ _

end

end AxiomSystem

end Papers.arxiv_2604_18403
