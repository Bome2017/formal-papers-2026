module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Peng, "DEKL 2.0: Trace-Indexed
   Knowledge Evolution in Dependent Type Theory", arXiv:2604.22530,
   https://arxiv.org/abs/2604.22530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22530.Presheaf

/-!
# DEKL 2.0 Layered Syntax, De Bruijn Renaming, and Substitution

Formalizes the three-layer dependent syntax of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`),
Sections 3, 4, and Appendix A.

## Main definitions

- `UniverseSort`, `SortAxiom`, `PiRule`: the stratified universe hierarchy
  `Uc_0 : Uc_1 : ...`, `TypeL_0 : TypeL_1 : ...`, and `Prop : TypeL_0`.
- `Term`: de Bruijn indexed terms and types of DEKL 2.0 over a transition system `ts` and
  knowledge presheaf `Kf`.
- `ren`, `subst`, `subst0`, `liftN`: parallel renaming and simultaneous substitution.
- `quoteNat`, `quoteTrace`: canonical syntactic terms representing natural numbers and
  finite traces.
- `traceMotiveTy`, `traceStepCaseTy`: dependent type schemas for `trace-elim`
  (Appendix A.3).

## Main results

- Standard de Bruijn substitution algebra (`ren_id`, `ren_ren`, `subst_id`, `ren_subst`,
  `subst_ren`, `subst_subst`, `subst0_ren`, `subst0_subst`).
- Injectivity and closedness of `quoteNat` and `quoteTrace`.
- Renaming and substitution invariance of `traceMotiveTy` and `traceStepCaseTy`.
-/

public section

namespace Papers.arxiv_2604_22530

open Opposite

universe u

/-- Stratified universe sorts of DEKL 2.0 (`main.tex` Section 3, lines 214–218):
computational universes `Uc_i`, knowledge universes `TypeL_i`, and propositions `Prop`. -/
inductive UniverseSort : Type
  | uc (level : ℕ)
  | typeL (level : ℕ)
  | prop
  deriving DecidableEq

namespace UniverseSort

/-- Strict bijective stratification rank (`UniverseSort ≃ ℕ`) used in the semantic universe
hierarchy (`Eval.lean`, `Semantics.lean`). -/
@[expose] def rank : UniverseSort → ℕ
  | .uc i => 2 * i
  | .prop => 1
  | .typeL i => 2 * i + 3

theorem rank_uc (i : ℕ) : (uc i).rank = 2 * i := rfl

theorem rank_prop : prop.rank = 1 := rfl

theorem rank_typeL (i : ℕ) : (typeL i).rank = 2 * i + 3 := rfl

/-- Inverse of `UniverseSort.rank`. -/
@[expose] def ofRank : ℕ → UniverseSort
  | 0 => .uc 0
  | 1 => .prop
  | n + 2 => if n % 2 = 0 then .uc (n / 2 + 1) else .typeL (n / 2)

@[simp]
theorem ofRank_rank (s : UniverseSort) : ofRank s.rank = s := by
  cases s with
  | uc i =>
      cases i with
      | zero => rfl
      | succ k =>
          change ofRank (2 * k + 2) = .uc (k + 1)
          simp only [ofRank, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
  | prop => rfl
  | typeL i =>
      change ofRank (2 * i + 1 + 2) = .typeL i
      have hmod : (2 * i + 1) % 2 = 1 := by omega
      have hdiv : (2 * i + 1) / 2 = i := by omega
      simp only [ofRank, hmod, Nat.one_ne_zero, ↓reduceIte, hdiv]

theorem rank_ofRank (r : ℕ) : (ofRank r).rank = r := by
  cases r with
  | zero => rfl
  | succ r' =>
      cases r' with
      | zero => rfl
      | succ r'' =>
          simp only [ofRank]
          split <;> simp only [rank] <;> omega

/-- Next universe sort containing a given sort (`Uc_i : Uc_{i+1}`, `TypeL_i : TypeL_{i+1}`,
`Prop : TypeL_0`). -/
@[expose] def next : UniverseSort → UniverseSort
  | .uc i => .uc (i + 1)
  | .typeL i => .typeL (i + 1)
  | .prop => .typeL 0

theorem next_uc (i : ℕ) : (uc i).next = uc (i + 1) := rfl

theorem next_typeL (i : ℕ) : (typeL i).next = typeL (i + 1) := rfl

theorem next_prop : prop.next = typeL 0 := rfl

end UniverseSort

/-- Universe typing axioms (`main.tex` lines 215–217 and Appendix A.2, lines 960–965):
`Uc_i : Uc_{i+1}`, `TypeL_i : TypeL_{i+1}`, and `Prop : TypeL_0`. -/
inductive SortAxiom : UniverseSort → UniverseSort → Prop
  | uc (i : ℕ) : SortAxiom (.uc i) (.uc (i + 1))
  | typeL (i : ℕ) : SortAxiom (.typeL i) (.typeL (i + 1))
  | prop : SortAxiom .prop (.typeL 0)

theorem SortAxiom.next_holds (s : UniverseSort) : SortAxiom s s.next := by
  cases s with
  | uc i => exact .uc i
  | typeL i => exact .typeL i
  | prop => exact .prop

theorem SortAxiom.rank_lt {s₁ s₂ : UniverseSort} (h : SortAxiom s₁ s₂) :
    s₁.rank < s₂.rank := by
  cases h <;> simp only [UniverseSort.rank] <;> omega

/-- Pure-type-system dependent product formation rules across the three DEKL layers:
closed within each layer (`Pi-Form`, `main.tex` lines 300 and 968) and permitting trace-
and proposition-indexed knowledge families (`Uc → TypeL`, `Uc_0 → Prop`, `Prop → TypeL`). -/
inductive PiRule : UniverseSort → UniverseSort → UniverseSort → Prop
  | uc_uc (i j : ℕ) : PiRule (.uc i) (.uc j) (.uc (max i j))
  | typeL_typeL (i j : ℕ) : PiRule (.typeL i) (.typeL j) (.typeL (max i j))
  | prop_prop : PiRule .prop .prop .prop
  | uc_typeL (i j : ℕ) : PiRule (.uc i) (.typeL j) (.typeL (max i j))
  | uc0_prop : PiRule (.uc 0) .prop .prop
  | prop_typeL (j : ℕ) : PiRule .prop (.typeL j) (.typeL j)

theorem PiRule.same (s : UniverseSort) : PiRule s s s := by
  cases s with
  | uc i => simpa only [max_self] using PiRule.uc_uc i i
  | typeL i => simpa only [max_self] using PiRule.typeL_typeL i i
  | prop => exact .prop_prop

theorem PiRule.uc0_left (s : UniverseSort) : PiRule (.uc 0) s s := by
  cases s with
  | uc i => simpa only [Nat.zero_max] using PiRule.uc_uc 0 i
  | typeL i => simpa only [Nat.zero_max] using PiRule.uc_typeL 0 i
  | prop => exact .uc0_prop

/-- Terms and types of DEKL 2.0 in de Bruijn representation, parameterized by a fixed
transition system `ts` and knowledge presheaf `Kf`. -/
inductive Term (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts) : Type u
  | var (n : ℕ)
  | sort (s : UniverseSort)
  | stateTy
  | eventTy
  | natTy
  | bot
  | stepTy (σ₁ e σ₂ : Term ts Kf)
  | finTraceTy (σ₀ σ₁ : Term ts Kf)
  | extTy (τ₁ τ₂ : Term ts Kf)
  | knowTy (τ : Term ts Kf)
  | pi (A B : Term ts Kf)
  | lam (A body : Term ts Kf)
  | app (f a : Term ts Kf)
  | stateConst (σ : ts.State)
  | eventConst (e : ts.Event)
  | stepConst {σ₁ σ₂ : ts.State} {e : ts.Event} (π : ts.Step σ₁ e σ₂)
  | zero
  | succ (n : Term ts Kf)
  | nil (σ : Term ts Kf)
  | step (σ₁ τ e π : Term ts Kf)
  | traceElim (σ₀ P base stepCase σ₁ τ : Term ts Kf)
  | idExt (τ : Term ts Kf)
  | stepExt (σ₁ τ e π : Term ts Kf)
  | compExt (ε₁ ε₂ : Term ts Kf)
  | knowConst {τ : FiniteTraceCat ts} (k : Kf.obj (op τ))
  | restrict (ε k : Term ts Kf)

namespace Term

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-- Computational universe `Uc_i`. -/
abbrev uc (i : ℕ) : Term ts Kf := .sort (.uc i)

/-- Knowledge universe `TypeL_i`. -/
abbrev typeL (i : ℕ) : Term ts Kf := .sort (.typeL i)

/-- Proposition universe `Prop`. -/
abbrev prop : Term ts Kf := .sort .prop

/-- Six-argument curried application used in the step case of `trace-elim`. -/
@[expose] def app6 (f a₁ a₂ a₃ a₄ a₅ a₆ : Term ts Kf) : Term ts Kf :=
  (((((f.app a₁).app a₂).app a₃).app a₄).app a₅).app a₆

/-! ### Renaming and Substitution -/

/-- Lift a variable renaming under one binder. -/
@[expose] def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => ρ n + 1

@[simp]
theorem liftRen_zero (ρ : ℕ → ℕ) : liftRen ρ 0 = 0 := rfl

@[simp]
theorem liftRen_succ (ρ : ℕ → ℕ) (n : ℕ) : liftRen ρ (n + 1) = ρ n + 1 := rfl

theorem liftRen_id : liftRen (id : ℕ → ℕ) = id := by
  funext n
  cases n <;> rfl

theorem liftRen_comp (ρ₁ ρ₂ : ℕ → ℕ) :
    liftRen (ρ₂ ∘ ρ₁) = liftRen ρ₂ ∘ liftRen ρ₁ := by
  funext n
  cases n <;> rfl

/-- Parallel de Bruijn variable renaming on DEKL terms. -/
@[expose] def ren (ρ : ℕ → ℕ) : Term ts Kf → Term ts Kf
  | .var n => .var (ρ n)
  | .sort s => .sort s
  | .stateTy => .stateTy
  | .eventTy => .eventTy
  | .natTy => .natTy
  | .bot => .bot
  | .stepTy σ₁ e σ₂ => .stepTy (ren ρ σ₁) (ren ρ e) (ren ρ σ₂)
  | .finTraceTy σ₀ σ₁ => .finTraceTy (ren ρ σ₀) (ren ρ σ₁)
  | .extTy τ₁ τ₂ => .extTy (ren ρ τ₁) (ren ρ τ₂)
  | .knowTy τ => .knowTy (ren ρ τ)
  | .pi A B => .pi (ren ρ A) (ren (liftRen ρ) B)
  | .lam A b => .lam (ren ρ A) (ren (liftRen ρ) b)
  | .app f a => .app (ren ρ f) (ren ρ a)
  | .stateConst σ => .stateConst σ
  | .eventConst e => .eventConst e
  | .stepConst π => .stepConst π
  | .zero => .zero
  | .succ n => .succ (ren ρ n)
  | .nil σ => .nil (ren ρ σ)
  | .step σ₁ τ e π => .step (ren ρ σ₁) (ren ρ τ) (ren ρ e) (ren ρ π)
  | .traceElim σ₀ P base sc σ₁ τ =>
      .traceElim (ren ρ σ₀) (ren ρ P) (ren ρ base) (ren ρ sc) (ren ρ σ₁) (ren ρ τ)
  | .idExt τ => .idExt (ren ρ τ)
  | .stepExt σ₁ τ e π => .stepExt (ren ρ σ₁) (ren ρ τ) (ren ρ e) (ren ρ π)
  | .compExt ε₁ ε₂ => .compExt (ren ρ ε₁) (ren ρ ε₂)
  | .knowConst k => .knowConst k
  | .restrict ε k => .restrict (ren ρ ε) (ren ρ k)

/-- Shift all free de Bruijn variables up by `k`. -/
@[expose] def liftN (k : ℕ) (t : Term ts Kf) : Term ts Kf :=
  ren (· + k) t

/-- Shift all free de Bruijn variables up by `1` (single weakening). -/
abbrev wk (t : Term ts Kf) : Term ts Kf :=
  ren Nat.succ t

@[simp]
theorem ren_app6 (ρ : ℕ → ℕ) (f a₁ a₂ a₃ a₄ a₅ a₆ : Term ts Kf) :
    ren ρ (app6 f a₁ a₂ a₃ a₄ a₅ a₆) =
      app6 (ren ρ f) (ren ρ a₁) (ren ρ a₂) (ren ρ a₃) (ren ρ a₄) (ren ρ a₅) (ren ρ a₆) := rfl

theorem ren_ext {ρ₁ ρ₂ : ℕ → ℕ} (h : ∀ n, ρ₁ n = ρ₂ n) (t : Term ts Kf) :
    ren ρ₁ t = ren ρ₂ t := by
  have heq : ρ₁ = ρ₂ := funext h
  subst heq
  rfl

@[simp]
theorem ren_id (t : Term ts Kf) : ren id t = t := by
  induction t with
  | pi A B ihA ihB => simp only [ren, liftRen_id, ihA, ihB]
  | lam A b ihA ihb => simp only [ren, liftRen_id, ihA, ihb]
  | _ => simp only [ren, id_eq, *]

theorem ren_ren (ρ₁ ρ₂ : ℕ → ℕ) (t : Term ts Kf) :
    ren ρ₂ (ren ρ₁ t) = ren (ρ₂ ∘ ρ₁) t := by
  induction t generalizing ρ₁ ρ₂ with
  | pi A B ihA ihB =>
      simp only [ren, ihA, ihB, liftRen_comp]
  | lam A b ihA ihb =>
      simp only [ren, ihA, ihb, liftRen_comp]
  | _ => simp only [ren, Function.comp_apply, *]

/-- Identity simultaneous substitution `n ↦ var n`. -/
@[expose] def idSubst : ℕ → Term ts Kf := .var

/-- Cons a term onto a simultaneous substitution (`0 ↦ s`, `n+1 ↦ σ n`). -/
@[expose] def consSubst (s : Term ts Kf) (σ : ℕ → Term ts Kf) : ℕ → Term ts Kf
  | 0 => s
  | n + 1 => σ n

/-- Lift a simultaneous substitution under one binder. -/
@[expose] def liftSubst (σ : ℕ → Term ts Kf) : ℕ → Term ts Kf
  | 0 => .var 0
  | n + 1 => wk (σ n)

@[simp]
theorem consSubst_zero (s : Term ts Kf) (σ : ℕ → Term ts Kf) :
    consSubst s σ 0 = s := rfl

@[simp]
theorem consSubst_succ (s : Term ts Kf) (σ : ℕ → Term ts Kf) (n : ℕ) :
    consSubst s σ (n + 1) = σ n := rfl

@[simp]
theorem liftSubst_zero (σ : ℕ → Term ts Kf) : liftSubst σ 0 = .var 0 := rfl

@[simp]
theorem liftSubst_succ (σ : ℕ → Term ts Kf) (n : ℕ) :
    liftSubst σ (n + 1) = wk (σ n) := rfl

theorem liftSubst_id : liftSubst (idSubst (ts := ts) (Kf := Kf)) = idSubst := by
  funext n
  cases n <;> rfl

/-- Parallel simultaneous de Bruijn substitution on DEKL terms. -/
@[expose] def subst (σ : ℕ → Term ts Kf) : Term ts Kf → Term ts Kf
  | .var n => σ n
  | .sort s => .sort s
  | .stateTy => .stateTy
  | .eventTy => .eventTy
  | .natTy => .natTy
  | .bot => .bot
  | .stepTy σ₁ e σ₂ => .stepTy (subst σ σ₁) (subst σ e) (subst σ σ₂)
  | .finTraceTy σ₀ σ₁ => .finTraceTy (subst σ σ₀) (subst σ σ₁)
  | .extTy τ₁ τ₂ => .extTy (subst σ τ₁) (subst σ τ₂)
  | .knowTy τ => .knowTy (subst σ τ)
  | .pi A B => .pi (subst σ A) (subst (liftSubst σ) B)
  | .lam A b => .lam (subst σ A) (subst (liftSubst σ) b)
  | .app f a => .app (subst σ f) (subst σ a)
  | .stateConst s => .stateConst s
  | .eventConst e => .eventConst e
  | .stepConst π => .stepConst π
  | .zero => .zero
  | .succ n => .succ (subst σ n)
  | .nil s => .nil (subst σ s)
  | .step σ₁ τ e π => .step (subst σ σ₁) (subst σ τ) (subst σ e) (subst σ π)
  | .traceElim σ₀ P base sc σ₁ τ =>
      .traceElim (subst σ σ₀) (subst σ P) (subst σ base)
        (subst σ sc) (subst σ σ₁) (subst σ τ)
  | .idExt τ => .idExt (subst σ τ)
  | .stepExt σ₁ τ e π => .stepExt (subst σ σ₁) (subst σ τ) (subst σ e) (subst σ π)
  | .compExt ε₁ ε₂ => .compExt (subst σ ε₁) (subst σ ε₂)
  | .knowConst k => .knowConst k
  | .restrict ε k => .restrict (subst σ ε) (subst σ k)

/-- Single-variable substitution `t[s / 0]` replacing variable `0` by `s` and shifting
higher indices down by `1`. -/
@[expose] def subst0 (t s : Term ts Kf) : Term ts Kf :=
  subst (consSubst s idSubst) t

@[simp]
theorem subst_app6 (σ : ℕ → Term ts Kf) (f a₁ a₂ a₃ a₄ a₅ a₆ : Term ts Kf) :
    subst σ (app6 f a₁ a₂ a₃ a₄ a₅ a₆) =
      app6 (subst σ f) (subst σ a₁) (subst σ a₂) (subst σ a₃)
        (subst σ a₄) (subst σ a₅) (subst σ a₆) := rfl

theorem subst_ext {σ₁ σ₂ : ℕ → Term ts Kf} (h : ∀ n, σ₁ n = σ₂ n) (t : Term ts Kf) :
    subst σ₁ t = subst σ₂ t := by
  have heq : σ₁ = σ₂ := funext h
  subst heq
  rfl

@[simp]
theorem subst_id (t : Term ts Kf) : subst idSubst t = t := by
  induction t with
  | var _ => rfl
  | pi A B ihA ihB => simp only [subst, liftSubst_id, ihA, ihB]
  | lam A b ihA ihb => simp only [subst, liftSubst_id, ihA, ihb]
  | _ => simp only [subst, *]

theorem subst_ren_eq_subst (ρ : ℕ → ℕ) (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    subst σ (ren ρ t) = subst (σ ∘ ρ) t := by
  induction t generalizing ρ σ with
  | pi A B ihA ihB =>
      simp only [ren, subst, ihA]
      congr 1
      rw [ihB]
      refine subst_ext (fun n ↦ ?_) B
      cases n <;> rfl
  | lam A b ihA ihb =>
      simp only [ren, subst, ihA]
      congr 1
      rw [ihb]
      refine subst_ext (fun n ↦ ?_) b
      cases n <;> rfl
  | _ => simp only [ren, subst, Function.comp_apply, *]

theorem ren_subst_eq_subst (ρ : ℕ → ℕ) (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    ren ρ (subst σ t) = subst (fun n ↦ ren ρ (σ n)) t := by
  induction t generalizing ρ σ with
  | pi A B ihA ihB =>
      simp only [subst, ren, ihA]
      congr 1
      rw [ihB]
      refine subst_ext (fun n ↦ ?_) B
      cases n with
      | zero => rfl
      | succ k =>
          simp only [liftSubst_succ, ren_ren]
          rfl
  | lam A b ihA ihb =>
      simp only [subst, ren, ihA]
      congr 1
      rw [ihb]
      refine subst_ext (fun n ↦ ?_) b
      cases n with
      | zero => rfl
      | succ k =>
          simp only [liftSubst_succ, ren_ren]
          rfl
  | _ => simp only [subst, ren, *]

theorem subst_subst (σ₁ σ₂ : ℕ → Term ts Kf) (t : Term ts Kf) :
    subst σ₂ (subst σ₁ t) = subst (fun n ↦ subst σ₂ (σ₁ n)) t := by
  induction t generalizing σ₁ σ₂ with
  | pi A B ihA ihB =>
      simp only [subst, ihA]
      congr 1
      rw [ihB]
      refine subst_ext (fun n ↦ ?_) B
      cases n with
      | zero => rfl
      | succ k =>
          simp only [liftSubst_succ, subst_ren_eq_subst, ren_subst_eq_subst]
          rfl
  | lam A b ihA ihb =>
      simp only [subst, ihA]
      congr 1
      rw [ihb]
      refine subst_ext (fun n ↦ ?_) b
      cases n with
      | zero => rfl
      | succ k =>
          simp only [liftSubst_succ, subst_ren_eq_subst, ren_subst_eq_subst]
          rfl
  | _ => simp only [subst, *]

theorem ren_eq_subst (ρ : ℕ → ℕ) (t : Term ts Kf) :
    ren ρ t = subst (fun n ↦ .var (ρ n)) t := by
  have h := subst_ren_eq_subst ρ (idSubst (ts := ts) (Kf := Kf)) t
  rw [subst_id] at h
  exact h

@[simp]
theorem subst0_wk (t s : Term ts Kf) : subst0 (wk t) s = t := by
  simp only [subst0, subst_ren_eq_subst]
  have h : (consSubst s (idSubst (ts := ts) (Kf := Kf))) ∘ Nat.succ = idSubst := by
    funext n; rfl
  rw [h, subst_id]

theorem ren_subst0 (ρ : ℕ → ℕ) (t s : Term ts Kf) :
    ren ρ (subst0 t s) = subst0 (ren (liftRen ρ) t) (ren ρ s) := by
  simp only [subst0, ren_subst_eq_subst, subst_ren_eq_subst]
  refine subst_ext (fun n ↦ ?_) t
  cases n <;> rfl

theorem subst_subst0 (σ : ℕ → Term ts Kf) (t s : Term ts Kf) :
    subst σ (subst0 t s) = subst0 (subst (liftSubst σ) t) (subst σ s) := by
  simp only [subst0, subst_subst]
  refine subst_ext (fun n ↦ ?_) t
  cases n with
  | zero => rfl
  | succ k =>
      simp only [consSubst_succ, liftSubst_succ, idSubst, subst]
      exact (subst0_wk (σ k) (subst σ s)).symm

/-- Semantic-environment substitution identity (used in Lemma B.1 `interp_subst`):
evaluating `t[s/0]` under environment `σ` equals evaluating `t` under `consSubst (subst σ s) σ`. -/
theorem subst_subst0_env (σ : ℕ → Term ts Kf) (t s : Term ts Kf) :
    subst σ (subst0 t s) = subst (consSubst (subst σ s) σ) t := by
  simp only [subst0, subst_subst]
  refine subst_ext (fun n ↦ ?_) t
  cases n <;> rfl

theorem subst_cons_wk (s : Term ts Kf) (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    subst (consSubst s σ) (wk t) = subst σ t := by
  rw [subst_ren_eq_subst]
  rfl

theorem subst_liftN_eq_ren (k : ℕ) (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    subst σ (liftN k t) = subst (fun n ↦ σ (n + k)) t :=
  subst_ren_eq_subst (· + k) σ t

theorem ren_liftN (ρ : ℕ → ℕ) (k : ℕ) (t : Term ts Kf) :
    ren (Nat.iterate liftRen k ρ) (liftN k t) = liftN k (ren ρ t) := by
  simp only [liftN, ren_ren]
  refine ren_ext (fun n ↦ ?_) t
  induction k generalizing n with
  | zero => rfl
  | succ m ih =>
      simp only [Function.comp_apply, Function.iterate_succ_apply', Nat.add_succ, liftRen_succ]
      exact congrArg Nat.succ (ih n)

theorem subst_liftN (σ : ℕ → Term ts Kf) (k : ℕ) (t : Term ts Kf) :
    subst (Nat.iterate liftSubst k σ) (liftN k t) = liftN k (subst σ t) := by
  induction k generalizing t with
  | zero =>
      simp only [Function.iterate_zero_apply, liftN]
      have h0 : (fun n : ℕ ↦ n + 0) = id := funext Nat.add_zero
      rw [h0, ren_id, ren_id]
  | succ m ih =>
      have hstep : liftN (m + 1) t = wk (liftN m t) := by
        simp only [liftN, ren_ren]
        rfl
      have hstep2 : liftN (m + 1) (subst σ t) = wk (liftN m (subst σ t)) := by
        simp only [liftN, ren_ren]
        rfl
      rw [hstep, hstep2, Function.iterate_succ_apply', subst_ren_eq_subst]
      have hcomp : liftSubst (Nat.iterate liftSubst m σ) ∘ Nat.succ =
          fun n ↦ wk (Nat.iterate liftSubst m σ n) := by
        funext n; rfl
      rw [hcomp, ← ren_subst_eq_subst, ih]

/-! ### Canonical Quoting of Naturals and Finite Traces -/

/-- Canonical syntactic numeral for `n : ℕ`. -/
@[expose] def quoteNat : ℕ → Term ts Kf
  | 0 => .zero
  | n + 1 => .succ (quoteNat n)

@[simp]
theorem ren_quoteNat (ρ : ℕ → ℕ) : ∀ n : ℕ, ren ρ (quoteNat (ts := ts) (Kf := Kf) n) = quoteNat n
  | 0 => rfl
  | n + 1 => by simp only [quoteNat, ren, ren_quoteNat ρ n]

@[simp]
theorem subst_quoteNat (σ : ℕ → Term ts Kf) :
    ∀ n : ℕ, subst σ (quoteNat (ts := ts) (Kf := Kf) n) = quoteNat n
  | 0 => rfl
  | n + 1 => by simp only [quoteNat, subst, subst_quoteNat σ n]

theorem quoteNat_injective : Function.Injective (quoteNat (ts := ts) (Kf := Kf)) := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | succ m ih =>
      cases n with
      | zero => cases h
      | succ n =>
          injection h with h'
          exact congrArg Nat.succ (ih h')

/-- Canonical syntactic term representing a finite trace `τ : FinTrace ts σ₀ σ₁`. -/
@[expose] def quoteTrace {σ₀ : ts.State} :
    ∀ {σ₁ : ts.State}, FinTrace ts σ₀ σ₁ → Term ts Kf
  | _, .nil => .nil (.stateConst σ₀)
  | _, .step (σ₁ := σ₁) τ e π =>
      .step (.stateConst σ₁) (quoteTrace τ) (.eventConst e) (.stepConst π)

@[simp]
theorem ren_quoteTrace (ρ : ℕ → ℕ) {σ₀ : ts.State} :
    ∀ {σ₁ : ts.State} (τ : FinTrace ts σ₀ σ₁),
      ren ρ (quoteTrace (Kf := Kf) τ) = quoteTrace τ
  | _, .nil => rfl
  | _, .step τ _ _ => by simp only [quoteTrace, ren, ren_quoteTrace ρ τ]

@[simp]
theorem subst_quoteTrace (σ : ℕ → Term ts Kf) {σ₀ : ts.State} :
    ∀ {σ₁ : ts.State} (τ : FinTrace ts σ₀ σ₁),
      subst σ (quoteTrace (Kf := Kf) τ) = quoteTrace τ
  | _, .nil => rfl
  | _, .step τ _ _ => by simp only [quoteTrace, subst, subst_quoteTrace σ τ]

theorem quoteTrace_injective_sigma {σ₀ σ₁ σ₀' σ₁' : ts.State}
    (τ₁ : FinTrace ts σ₀ σ₁) (τ₂ : FinTrace ts σ₀' σ₁')
    (h : quoteTrace (Kf := Kf) τ₁ = quoteTrace (Kf := Kf) τ₂) :
    (⟨σ₀, σ₁, τ₁⟩ : FiniteTraceCat ts) = ⟨σ₀', σ₁', τ₂⟩ := by
  induction τ₁ generalizing σ₀' σ₁' with
  | nil =>
      cases τ₂ with
      | nil =>
          simp only [quoteTrace] at h
          injection h with hs
          injection hs with hσ
          subst hσ
          rfl
      | step _ _ _ => cases h
  | step τ₁' e₁ π₁ ih =>
      cases τ₂ with
      | nil => cases h
      | step τ₂' e₂ π₂ =>
          simp only [quoteTrace] at h
          injection h with hmid hτ he hπ
          injection hmid with hm
          injection he with hee
          have hsub := ih τ₂' hτ
          cases hsub
          subst hee
          cases hπ
          rfl

theorem quoteTrace_injective {σ₀ σ₁ : ts.State} :
    Function.Injective (quoteTrace (ts := ts) (Kf := Kf) (σ₀ := σ₀) (σ₁ := σ₁)) := by
  intro τ₁ τ₂ h
  have hobj := quoteTrace_injective_sigma τ₁ τ₂ h
  cases hobj
  rfl

/-! ### Dependent Type Schemas for `trace-elim` (`main.tex` Appendix A.3) -/

/-- Motive type `Π(σ : State). Π(τ : FinTrace(σ₀, σ)). U` for `trace-elim`. -/
@[expose] def traceMotiveTy (σ₀ : Term ts Kf) (s : UniverseSort) : Term ts Kf :=
  .pi .stateTy (.pi (.finTraceTy (liftN 1 σ₀) (.var 0)) (.sort s))

/-- Step-case type
`Π(σ₁ σ₂ : State). Π(τ : FinTrace(σ₀, σ₁)). Π(e : Event). Π(π : Step(σ₁, e, σ₂)).`
`P σ₁ τ → P σ₂ (step σ₁ τ e π)` for `trace-elim`. -/
@[expose] def traceStepCaseTy (σ₀ P : Term ts Kf) : Term ts Kf :=
  .pi .stateTy
    (.pi .stateTy
      (.pi (.finTraceTy (liftN 2 σ₀) (.var 1))
        (.pi .eventTy
          (.pi (.stepTy (.var 3) (.var 0) (.var 2))
            (.pi (.app (.app (liftN 5 P) (.var 4)) (.var 2))
              (.app (.app (liftN 6 P) (.var 4))
                (.step (.var 5) (.var 3) (.var 2) (.var 1))))))))

theorem ren_traceMotiveTy (ρ : ℕ → ℕ) (σ₀ : Term ts Kf) (s : UniverseSort) :
    ren ρ (traceMotiveTy σ₀ s) = traceMotiveTy (ren ρ σ₀) s := by
  simp only [traceMotiveTy, ren, liftRen_zero]
  congr 1
  congr 1
  congr 1
  exact ren_liftN ρ 1 σ₀

theorem subst_traceMotiveTy (σ : ℕ → Term ts Kf) (σ₀ : Term ts Kf) (s : UniverseSort) :
    subst σ (traceMotiveTy σ₀ s) = traceMotiveTy (subst σ σ₀) s := by
  simp only [traceMotiveTy, subst, liftSubst_zero]
  congr 1
  congr 1
  congr 1
  exact subst_liftN σ 1 σ₀

theorem ren_traceStepCaseTy (ρ : ℕ → ℕ) (σ₀ P : Term ts Kf) :
    ren ρ (traceStepCaseTy σ₀ P) = traceStepCaseTy (ren ρ σ₀) (ren ρ P) := by
  simp only [traceStepCaseTy, ren, liftRen_zero, liftRen_succ]
  have h2 := ren_liftN ρ 2 σ₀
  have h5 := ren_liftN ρ 5 P
  have h6 := ren_liftN ρ 6 P
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h2 h5 h6
  rw [h2, h5, h6]

theorem subst_traceStepCaseTy (σ : ℕ → Term ts Kf) (σ₀ P : Term ts Kf) :
    subst σ (traceStepCaseTy σ₀ P) = traceStepCaseTy (subst σ σ₀) (subst σ P) := by
  simp only [traceStepCaseTy, subst, liftSubst_zero, liftSubst_succ, ren]
  have h2 := subst_liftN σ 2 σ₀
  have h5 := subst_liftN σ 5 P
  have h6 := subst_liftN σ 6 P
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h2 h5 h6
  rw [h2, h5, h6]

/-! ### Structural Renaming, Weakening, and Single-Step Substitution Lemmas -/

theorem ren_knowConst (ρ : ℕ → ℕ) {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) :
    ren ρ (.knowConst k) = .knowConst k := rfl

theorem ren_knowTy (ρ : ℕ → ℕ) (τ : Term ts Kf) :
    ren ρ (.knowTy τ) = .knowTy (ren ρ τ) := rfl

theorem ren_step (ρ : ℕ → ℕ) (σ₁ τ e π : Term ts Kf) :
    ren ρ (.step σ₁ τ e π) = .step (ren ρ σ₁) (ren ρ τ) (ren ρ e) (ren ρ π) := rfl

theorem ren_traceElim (ρ : ℕ → ℕ) (σ₀ P base sc σ₁ τ : Term ts Kf) :
    ren ρ (.traceElim σ₀ P base sc σ₁ τ) =
      .traceElim (ren ρ σ₀) (ren ρ P) (ren ρ base) (ren ρ sc) (ren ρ σ₁) (ren ρ τ) := rfl

theorem subst_knowConst (σ : ℕ → Term ts Kf) {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) :
    subst σ (.knowConst k) = .knowConst k := rfl

theorem subst_knowTy (σ : ℕ → Term ts Kf) (τ : Term ts Kf) :
    subst σ (.knowTy τ) = .knowTy (subst σ τ) := rfl

theorem subst_step (σ : ℕ → Term ts Kf) (σ₁ τ e π : Term ts Kf) :
    subst σ (.step σ₁ τ e π) = .step (subst σ σ₁) (subst σ τ) (subst σ e) (subst σ π) := rfl

theorem subst_traceElim (σ : ℕ → Term ts Kf) (σ₀ P base sc σ₁ τ : Term ts Kf) :
    subst σ (.traceElim σ₀ P base sc σ₁ τ) =
      .traceElim (subst σ σ₀) (subst σ P) (subst σ base)
        (subst σ sc) (subst σ σ₁) (subst σ τ) := rfl

theorem wk_var (n : ℕ) : wk (.var n : Term ts Kf) = .var (n + 1) := rfl

theorem wk_finTraceTy (σ₀ σ₁ : Term ts Kf) :
    wk (.finTraceTy σ₀ σ₁) = .finTraceTy (wk σ₀) (wk σ₁) := rfl

theorem wk_extTy (τ₁ τ₂ : Term ts Kf) :
    wk (.extTy τ₁ τ₂) = .extTy (wk τ₁) (wk τ₂) := rfl

theorem wk_knowTy (τ : Term ts Kf) :
    wk (.knowTy τ) = .knowTy (wk τ) := rfl

theorem wk_quoteTrace {σ₀ σ₁ : ts.State} (τ : FinTrace ts σ₀ σ₁) :
    wk (quoteTrace (Kf := Kf) τ) = quoteTrace τ :=
  ren_quoteTrace Nat.succ τ

theorem wk_ren_comm (ρ : ℕ → ℕ) (t : Term ts Kf) :
    wk (ren ρ t) = ren (liftRen ρ) (wk t) := by
  simp only [wk, ren_ren]
  rfl

theorem wk_subst_comm (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    wk (subst σ t) = subst (liftSubst σ) (wk t) := by
  simp only [wk, ren_subst_eq_subst, subst_ren_eq_subst]
  rfl

theorem subst_wk_eq (σ : ℕ → Term ts Kf) (t : Term ts Kf) :
    subst σ (wk t) = subst (fun n ↦ σ (n + 1)) t :=
  subst_ren_eq_subst Nat.succ σ t

theorem liftN_zero (t : Term ts Kf) : liftN 0 t = t := by
  have h : (fun n : ℕ ↦ n + 0) = id := funext Nat.add_zero
  simp only [liftN, h, ren_id]

theorem wk_liftN (k : ℕ) (t : Term ts Kf) : wk (liftN k t) = liftN (k + 1) t := by
  simp only [wk, liftN, ren_ren]
  rfl

theorem liftN_traceMotiveTy (k : ℕ) (σ₀ : Term ts Kf) (s : UniverseSort) :
    liftN k (traceMotiveTy σ₀ s) = traceMotiveTy (liftN k σ₀) s :=
  ren_traceMotiveTy (· + k) σ₀ s

theorem subst0_sort (s : UniverseSort) (a : Term ts Kf) :
    subst0 (.sort s) a = .sort s := rfl

theorem subst0_liftSubst (γ : ℕ → Term ts Kf) (B a : Term ts Kf) :
    subst0 (subst (liftSubst γ) B) a = subst (consSubst a γ) B := by
  simp only [subst0, subst_subst]
  refine subst_ext (fun n ↦ ?_) B
  cases n with
  | zero => rfl
  | succ k => simp only [liftSubst_succ, subst_cons_wk, subst_id, consSubst_succ]

theorem subst0_liftN_one (t s : Term ts Kf) : subst0 (liftN 1 t) s = t := by
  rw [subst0, subst_liftN_eq_ren]
  have h : (fun n ↦ consSubst s idSubst (n + 1)) = idSubst := by
    funext n; rfl
  rw [h, subst_id]

theorem subst0_traceMotiveTy_body (σ₀ σ₁ : Term ts Kf) (s : UniverseSort) :
    subst0 (.pi (.finTraceTy (liftN 1 σ₀) (.var 0)) (.sort s)) σ₁ =
      .pi (.finTraceTy σ₀ σ₁) (.sort s) := by
  simp only [subst0, subst, consSubst_zero]
  congr 1
  congr 1
  exact subst0_liftN_one σ₀ σ₁

theorem subst_liftN_drop (k : ℕ) (t a : Term ts Kf) :
    subst (Nat.iterate liftSubst k (consSubst a idSubst)) (liftN (k + 1) t) = liftN k t := by
  rw [subst_liftN_eq_ren, liftN, ren_eq_subst]
  refine subst_ext (fun n ↦ ?_) t
  induction k generalizing n with
  | zero => rfl
  | succ m ih =>
      simp only [Function.iterate_succ_apply', Nat.add_succ, liftSubst_succ, wk]
      have hidx : (n + m + 0).succ = n + (m + 1) := by omega
      rw [hidx, ih n]
      rfl

theorem liftSubst_var_eq (k : ℕ) (a : Term ts Kf) :
    Nat.iterate liftSubst k (consSubst a idSubst) k = liftN k a := by
  induction k with
  | zero => exact (liftN_zero a).symm
  | succ m ih =>
      simp only [Function.iterate_succ_apply', liftSubst_succ]
      rw [ih]
      exact wk_liftN m a

theorem subst0_traceStepCaseTy_body (σ₀ P a₁ : Term ts Kf) :
    subst0
      (.pi .stateTy
        (.pi (.finTraceTy (liftN 2 σ₀) (.var 1))
          (.pi .eventTy
            (.pi (.stepTy (.var 3) (.var 0) (.var 2))
              (.pi (.app (.app (liftN 5 P) (.var 4)) (.var 2))
                (.app (.app (liftN 6 P) (.var 4))
                  (.step (.var 5) (.var 3) (.var 2) (.var 1)))))))) a₁ =
      .pi .stateTy
        (.pi (.finTraceTy (liftN 1 σ₀) (liftN 1 a₁))
          (.pi .eventTy
            (.pi (.stepTy (liftN 3 a₁) (.var 0) (.var 2))
              (.pi (.app (.app (liftN 4 P) (liftN 4 a₁)) (.var 2))
                (.app (.app (liftN 5 P) (.var 4))
                  (.step (liftN 5 a₁) (.var 3) (.var 2) (.var 1))))))) := by
  unfold subst0
  simp only [subst]
  have d1 := subst_liftN_drop 1 σ₀ a₁
  have d4 := subst_liftN_drop 4 P a₁
  have d5 := subst_liftN_drop 5 P a₁
  have v1 := liftSubst_var_eq 1 a₁
  have v3 := liftSubst_var_eq 3 a₁
  have v4 := liftSubst_var_eq 4 a₁
  have v5 := liftSubst_var_eq 5 a₁
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    at d1 d4 d5 v1 v3 v4 v5
  rw [d1, d4, d5, v1, v3, v4, v5]
  rfl

theorem subst0_stepCase1_body (σ₀ P a₁ a₂ : Term ts Kf) :
    subst0
      (.pi (.finTraceTy (liftN 1 σ₀) (liftN 1 a₁))
        (.pi .eventTy
          (.pi (.stepTy (liftN 3 a₁) (.var 0) (.var 2))
            (.pi (.app (.app (liftN 4 P) (liftN 4 a₁)) (.var 2))
              (.app (.app (liftN 5 P) (.var 4))
                (.step (liftN 5 a₁) (.var 3) (.var 2) (.var 1))))))) a₂ =
      .pi (.finTraceTy σ₀ a₁)
        (.pi .eventTy
          (.pi (.stepTy (liftN 2 a₁) (.var 0) (liftN 2 a₂))
            (.pi (.app (.app (liftN 3 P) (liftN 3 a₁)) (.var 2))
              (.app (.app (liftN 4 P) (liftN 4 a₂))
                (.step (liftN 4 a₁) (.var 3) (.var 2) (.var 1)))))) := by
  unfold subst0
  simp only [subst]
  have d0s := subst_liftN_drop 0 σ₀ a₂; have d0a := subst_liftN_drop 0 a₁ a₂
  have d2a := subst_liftN_drop 2 a₁ a₂; have d3p := subst_liftN_drop 3 P a₂
  have d3a := subst_liftN_drop 3 a₁ a₂; have d4p := subst_liftN_drop 4 P a₂
  have d4a := subst_liftN_drop 4 a₁ a₂
  have v2 := liftSubst_var_eq 2 a₂; have v4 := liftSubst_var_eq 4 a₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, liftN_zero]
    at d0s d0a d2a d3p d3a d4p d4a v2 v4
  rw [d0s, d0a, d2a, d3p, d3a, d4p, d4a, v2, v4]
  rfl

theorem subst0_stepCase2_body (P a₁ a₂ t : Term ts Kf) :
    subst0
      (.pi .eventTy
        (.pi (.stepTy (liftN 2 a₁) (.var 0) (liftN 2 a₂))
          (.pi (.app (.app (liftN 3 P) (liftN 3 a₁)) (.var 2))
            (.app (.app (liftN 4 P) (liftN 4 a₂))
              (.step (liftN 4 a₁) (.var 3) (.var 2) (.var 1)))))) t =
      .pi .eventTy
        (.pi (.stepTy (liftN 1 a₁) (.var 0) (liftN 1 a₂))
          (.pi (.app (.app (liftN 2 P) (liftN 2 a₁)) (liftN 2 t))
            (.app (.app (liftN 3 P) (liftN 3 a₂))
              (.step (liftN 3 a₁) (liftN 3 t) (.var 2) (.var 1))))) := by
  unfold subst0
  simp only [subst]
  have d1a := subst_liftN_drop 1 a₁ t; have d1b := subst_liftN_drop 1 a₂ t
  have d2p := subst_liftN_drop 2 P t; have d2a := subst_liftN_drop 2 a₁ t
  have d3p := subst_liftN_drop 3 P t; have d3b := subst_liftN_drop 3 a₂ t
  have d3a := subst_liftN_drop 3 a₁ t
  have v2 := liftSubst_var_eq 2 t; have v3 := liftSubst_var_eq 3 t
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    at d1a d1b d2p d2a d3p d3b d3a v2 v3
  rw [d1a, d1b, d2p, d2a, d3p, d3b, d3a, v2, v3]
  rfl

theorem subst0_stepCase3_body (P a₁ a₂ t e : Term ts Kf) :
    subst0
      (.pi (.stepTy (liftN 1 a₁) (.var 0) (liftN 1 a₂))
        (.pi (.app (.app (liftN 2 P) (liftN 2 a₁)) (liftN 2 t))
          (.app (.app (liftN 3 P) (liftN 3 a₂))
            (.step (liftN 3 a₁) (liftN 3 t) (.var 2) (.var 1))))) e =
      .pi (.stepTy a₁ e a₂)
        (.pi (.app (.app (liftN 1 P) (liftN 1 a₁)) (liftN 1 t))
          (.app (.app (liftN 2 P) (liftN 2 a₂))
            (.step (liftN 2 a₁) (liftN 2 t) (liftN 2 e) (.var 1)))) := by
  unfold subst0
  simp only [subst]
  have d0a := subst_liftN_drop 0 a₁ e; have d0b := subst_liftN_drop 0 a₂ e
  have d1p := subst_liftN_drop 1 P e; have d1a := subst_liftN_drop 1 a₁ e
  have d1t := subst_liftN_drop 1 t e; have d2p := subst_liftN_drop 2 P e
  have d2b := subst_liftN_drop 2 a₂ e; have d2a := subst_liftN_drop 2 a₁ e
  have d2t := subst_liftN_drop 2 t e
  have v2 := liftSubst_var_eq 2 e
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, liftN_zero]
    at d0a d0b d1p d1a d1t d2p d2b d2a d2t v2
  rw [d0a, d0b, d1p, d1a, d1t, d2p, d2b, d2a, d2t, v2]
  rfl

theorem subst0_stepCase4_body (P a₁ a₂ t e p : Term ts Kf) :
    subst0
      (.pi (.app (.app (liftN 1 P) (liftN 1 a₁)) (liftN 1 t))
        (.app (.app (liftN 2 P) (liftN 2 a₂))
          (.step (liftN 2 a₁) (liftN 2 t) (liftN 2 e) (.var 1)))) p =
      .pi (.app (.app P a₁) t)
        (.app (.app (liftN 1 P) (liftN 1 a₂))
          (.step (liftN 1 a₁) (liftN 1 t) (liftN 1 e) (liftN 1 p))) := by
  unfold subst0
  simp only [subst]
  have d0p := subst_liftN_drop 0 P p; have d0a := subst_liftN_drop 0 a₁ p
  have d0t := subst_liftN_drop 0 t p; have d1p := subst_liftN_drop 1 P p
  have d1b := subst_liftN_drop 1 a₂ p; have d1a := subst_liftN_drop 1 a₁ p
  have d1t := subst_liftN_drop 1 t p; have d1e := subst_liftN_drop 1 e p
  have v1 := liftSubst_var_eq 1 p
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, liftN_zero]
    at d0p d0a d0t d1p d1b d1a d1t d1e v1
  rw [d0p, d0a, d0t, d1p, d1b, d1a, d1t, d1e, v1]

theorem subst0_stepCase5_body (P a₁ a₂ t e p ih : Term ts Kf) :
    subst0
      (.app (.app (liftN 1 P) (liftN 1 a₂))
        (.step (liftN 1 a₁) (liftN 1 t) (liftN 1 e) (liftN 1 p))) ih =
      .app (.app P a₂) (.step a₁ t e p) := by
  unfold subst0
  simp only [subst]
  have d0p := subst_liftN_drop 0 P ih; have d0b := subst_liftN_drop 0 a₂ ih
  have d0a := subst_liftN_drop 0 a₁ ih; have d0t := subst_liftN_drop 0 t ih
  have d0e := subst_liftN_drop 0 e ih; have d0q := subst_liftN_drop 0 p ih
  simp only [Function.iterate_zero_apply, liftN_zero] at d0p d0b d0a d0t d0e d0q
  rw [d0p, d0b, d0a, d0t, d0e, d0q]

end Term

end Papers.arxiv_2604_22530
