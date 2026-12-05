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

public import Papers.arxiv_2604_18403.Syntax
public import Mathlib.Logic.Equiv.Defs

/-!
# Formula Operations, Weakening, Modality Iteration, and Propositional Tautologies

Substitution/opening/abstraction commutation laws, free-variable invariance, derived connectives
(`imp`, `equiv`, `bot`, `top`, `existsPred`, `disjList`), literal predicates (`IsLiteral`,
`IsNegLiteral`, `IsEqLiteral`), binder weakening (`weakenAt`) and bound-variable mapping
(`mapBVar`, `swap01`), iterated modalities (`boxIter`, `diaIter`, `boxedChain`), and propositional
tautology validity (`Formula.IsPropTaut`) for `arXiv:2604.18403v1` (`body-prelims2.tex`).

## Main declarations

- `Papers.arxiv_2604_18403.Formula.subst_openAt`, `Formula.openAt_absAt`,
  `Formula.openAt_succ_openAt_zero`: locally nameless commutation identities.
- `Papers.arxiv_2604_18403.Formula.imp`, `Formula.bot`, `Formula.top`, `Formula.existsPred`,
  `Formula.disjList`: derived connectives and finite disjunctions.
- `Papers.arxiv_2604_18403.Formula.IsLiteral`, `Formula.IsNegLiteral`, `Formula.IsEqLiteral`:
  literal classifications used in sequent rules.
- `Papers.arxiv_2604_18403.Formula.weakenAt`, `Formula.mapBVar`, `Formula.swap01`,
  `Formula.boxIter`, `Formula.diaIter`, `boxedChain`: binder lifting and iterated modalities.
- `Papers.arxiv_2604_18403.Formula.evalPropVal`, `Formula.IsPropTaut`: classical propositional
  tautology semantics over NNF formulas.

## Source correspondence

- `body-prelims2.tex:6-12`: derived connectives, literal predicates, substitution lemmas.
- `body-prelims2.tex:66-70`, `fig:axioms-baselog`, `fig:axioms-related-conditions`: `boxedChain`,
  `boxIter`, `diaIter`, `weakenAt`, `swap01`, `IsPropTaut`.

## Formalization Notes

None in syntax operations.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃

section CommutationAndFV

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Substitution distributes over binder opening `openAt`. -/
theorem Formula.subst_openAt : {n : ℕ} → (k : Fin (n + 1)) → (x : Var) →
    (s r : Term Var Con) → (φ : Formula Var Con Rel (n + 1)) →
    (φ.openAt k s).subst x r = (φ.subst x r).openAt k (s.subst x r)
  | _, _, _, _, _, .pred _ _ | _, _, _, _, _, .npred _ _ => by
    simp [ScopedTerm.subst_openAt]
  | _, _, _, _, _, .eq _ _ | _, _, _, _, _, .neq _ _ => by
    simp [ScopedTerm.subst_openAt]
  | _, k, x, s, r, .or φ ψ | _, k, x, s, r, .and φ ψ => by
    simp [Formula.subst_openAt k x s r φ, Formula.subst_openAt k x s r ψ]
  | _, k, x, s, r, .ex φ | _, k, x, s, r, .all φ => by
    simp [Formula.subst_openAt k.succ x s r φ]
  | _, k, x, s, r, .dia φ | _, k, x, s, r, .box φ => by
    simp [Formula.subst_openAt k x s r φ]

/-- Opening an abstracted formula at the same binder equals free-variable substitution. -/
@[simp] theorem Formula.openAt_absAt : {n : ℕ} → (k : Fin (n + 1)) → (x : Var) →
    (s : Term Var Con) → (φ : Formula Var Con Rel n) →
    (φ.absAt k x).openAt k s = φ.subst x s
  | _, k, x, s, .pred _ _ | _, k, x, s, .npred _ _ => by
    simp [ScopedTerm.openAt_absAt]
  | _, k, x, s, .eq _ _ | _, k, x, s, .neq _ _ => by
    simp [ScopedTerm.openAt_absAt]
  | _, k, x, s, .or φ ψ | _, k, x, s, .and φ ψ => by
    simp [Formula.openAt_absAt k x s φ, Formula.openAt_absAt k x s ψ]
  | _, k, x, s, .ex φ | _, k, x, s, .all φ => by
    simp [Formula.openAt_absAt k.succ x s φ]
  | _, k, x, s, .dia φ | _, k, x, s, .box φ => by
    simp [Formula.openAt_absAt k x s φ]

private theorem scopedTerm_openAt_castSucc_openAt_succ {n : ℕ} {j k : Fin (n + 1)} (hjk : j ≤ k)
    (s t : Term Var Con) (u : ScopedTerm Var Con (n + 2)) :
    ScopedTerm.openAt j s (ScopedTerm.openAt k.succ t u) =
      ScopedTerm.openAt k t (ScopedTerm.openAt j.castSucc s u) := by
  have hjlt : j.castSucc < k.succ := Fin.lt_def.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hjk))
  have hj_eq : k.succ.succAbove j = j.castSucc := by
    simp [Fin.succAbove, hjlt]
  have hk_eq : j.castSucc.succAbove k = k.succ := by
    have hnot : ¬ (k.castSucc < j.castSucc) :=
      not_lt.mpr (Fin.le_def.mpr (Fin.le_def.mp hjk))
    simp [Fin.succAbove, hnot]
  cases u with
  | inr r => simp
  | inl i =>
    by_cases hik : i = k.succ
    · subst hik
      rw [ScopedTerm.openAt_inl_self, ScopedTerm.openAt_inr, ← hk_eq,
        ScopedTerm.openAt_inl_succAbove, ScopedTerm.openAt_inl_self]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hik
      rw [ScopedTerm.openAt_inl_succAbove]
      by_cases hmj : m = j
      · subst hmj
        rw [ScopedTerm.openAt_inl_self, hj_eq, ScopedTerm.openAt_inl_self, ScopedTerm.openAt_inr]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hmj
        have hl : k.succ.succAbove (j.succAbove l) = j.castSucc.succAbove (k.succAbove l) := by
          have hjk' : j.val ≤ k.val := Fin.le_def.mp hjk
          simp only [Fin.succAbove]
          split_ifs with h₁ h₂ h₃ h₄ <;>
            simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        rw [ScopedTerm.openAt_inl_succAbove, hl, ScopedTerm.openAt_inl_succAbove,
          ScopedTerm.openAt_inl_succAbove]

/-- Opening binder `j` commutes with opening a higher binder `k.succ` when `j ≤ k`. -/
theorem Formula.openAt_castSucc_openAt_succ : {n : ℕ} → {j k : Fin (n + 1)} → j ≤ k →
    (s t : Term Var Con) → (φ : Formula Var Con Rel (n + 2)) →
    (φ.openAt k.succ t).openAt j s = (φ.openAt j.castSucc s).openAt k t
  | _, _, _, hjk, s, t, .pred _ _ | _, _, _, hjk, s, t, .npred _ _ => by
    simp [scopedTerm_openAt_castSucc_openAt_succ hjk]
  | _, _, _, hjk, s, t, .eq _ _ | _, _, _, hjk, s, t, .neq _ _ => by
    simp [scopedTerm_openAt_castSucc_openAt_succ hjk]
  | _, j, k, hjk, s, t, .or φ ψ | _, j, k, hjk, s, t, .and φ ψ => by
    simp [Formula.openAt_castSucc_openAt_succ hjk s t φ,
      Formula.openAt_castSucc_openAt_succ hjk s t ψ]
  | _, j, k, hjk, s, t, .ex φ | _, j, k, hjk, s, t, .all φ => by
    simp only [Formula.openAt_ex, Formula.openAt_all]
    have hsucc := Fin.succ_le_succ_iff.mpr hjk
    simpa using Formula.openAt_castSucc_openAt_succ hsucc s t φ
  | _, j, k, hjk, s, t, .dia φ | _, j, k, hjk, s, t, .box φ => by
    simp [Formula.openAt_castSucc_openAt_succ hjk s t φ]

/-- Opening binder `0` commutes with opening a shifted binder `k.succ` on formulas. -/
theorem Formula.openAt_succ_openAt_zero {n : ℕ} (k : Fin (n + 1)) (s t : Term Var Con)
    (φ : Formula Var Con Rel (n + 2)) :
    (φ.openAt k.succ t).openAt 0 s = (φ.openAt 0 s).openAt k t :=
  Formula.openAt_castSucc_openAt_succ (Fin.zero_le k) s t φ

@[simp] theorem Formula.neg_absAt : {n : ℕ} → (k : Fin (n + 1)) → (x : Var) →
    (φ : Formula Var Con Rel n) → (φ.absAt k x).neg = φ.neg.absAt k x
  | _, _, _, .pred _ _ | _, _, _, .npred _ _ | _, _, _, .eq _ _ | _, _, _, .neq _ _ => by simp
  | _, k, x, .or φ ψ | _, k, x, .and φ ψ => by
    simp [Formula.neg_absAt k x φ, Formula.neg_absAt k x ψ]
  | _, k, x, .ex φ | _, k, x, .all φ => by simp [Formula.neg_absAt k.succ x φ]
  | _, k, x, .dia φ | _, k, x, .box φ => by simp [Formula.neg_absAt k x φ]

@[simp] theorem Formula.length_absAt : {n : ℕ} → (k : Fin (n + 1)) → (x : Var) →
    (φ : Formula Var Con Rel n) → (φ.absAt k x).length = φ.length
  | _, _, _, .pred _ _ | _, _, _, .npred _ _ | _, _, _, .eq _ _ | _, _, _, .neq _ _ => by simp
  | _, k, x, .or φ ψ | _, k, x, .and φ ψ => by
    simp [Formula.length_absAt k x φ, Formula.length_absAt k x ψ]
  | _, k, x, .ex φ | _, k, x, .all φ => by simp [Formula.length_absAt k.succ x φ]
  | _, k, x, .dia φ | _, k, x, .box φ => by simp [Formula.length_absAt k x φ]

@[simp] theorem Formula.freeVars_neg : {n : ℕ} → (φ : Formula Var Con Rel n) →
    φ.neg.freeVars = φ.freeVars
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp
  | _, .or φ ψ | _, .and φ ψ => by simp [Formula.freeVars_neg φ, Formula.freeVars_neg ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by simp [Formula.freeVars_neg φ]

/-- Every formula has finitely many free variables. -/
theorem Formula.finite_freeVars : {n : ℕ} → (φ : Formula Var Con Rel n) → φ.freeVars.Finite
  | _, .pred _ ts | _, .npred _ ts => by
    simpa using Set.finite_iUnion (fun i ↦ (ScopedTerm.finite_freeVars (ts i)))
  | _, .eq t₁ t₂ | _, .neq t₁ t₂ => by
    simpa using (ScopedTerm.finite_freeVars t₁).union (ScopedTerm.finite_freeVars t₂)
  | _, .or φ ψ | _, .and φ ψ => by
    simpa using (Formula.finite_freeVars φ).union (Formula.finite_freeVars ψ)
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by
    simpa using Formula.finite_freeVars φ

/-- Substituting a variable not occurring free in `φ` leaves `φ` unchanged. -/
theorem Formula.subst_eq_self_of_notMem {x : Var} (s : Term Var Con) :
    {n : ℕ} → (φ : Formula Var Con Rel n) → x ∉ φ.freeVars → φ.subst x s = φ
  | _, .pred P ts, hx => by
    simp only [freeVars_pred, Set.mem_iUnion, not_exists] at hx
    simp [ScopedTerm.subst_eq_self_of_notMem s (ts _) (hx _)]
  | _, .npred P ts, hx => by
    simp only [freeVars_npred, Set.mem_iUnion, not_exists] at hx
    simp [ScopedTerm.subst_eq_self_of_notMem s (ts _) (hx _)]
  | _, .eq t₁ t₂, hx => by
    simp only [freeVars_eq, Set.mem_union, not_or] at hx
    simp [ScopedTerm.subst_eq_self_of_notMem s t₁ hx.1,
      ScopedTerm.subst_eq_self_of_notMem s t₂ hx.2]
  | _, .neq t₁ t₂, hx => by
    simp only [freeVars_neq, Set.mem_union, not_or] at hx
    simp [ScopedTerm.subst_eq_self_of_notMem s t₁ hx.1,
      ScopedTerm.subst_eq_self_of_notMem s t₂ hx.2]
  | _, .or φ ψ, hx => by
    simp only [freeVars_or, Set.mem_union, not_or] at hx
    simp [Formula.subst_eq_self_of_notMem s φ hx.1, Formula.subst_eq_self_of_notMem s ψ hx.2]
  | _, .and φ ψ, hx => by
    simp only [freeVars_and, Set.mem_union, not_or] at hx
    simp [Formula.subst_eq_self_of_notMem s φ hx.1, Formula.subst_eq_self_of_notMem s ψ hx.2]
  | _, .ex φ, hx => by simp [Formula.subst_eq_self_of_notMem s φ (by simpa using hx)]
  | _, .all φ, hx => by simp [Formula.subst_eq_self_of_notMem s φ (by simpa using hx)]
  | _, .dia φ, hx => by simp [Formula.subst_eq_self_of_notMem s φ (by simpa using hx)]
  | _, .box φ, hx => by simp [Formula.subst_eq_self_of_notMem s φ (by simpa using hx)]

/-- Free variables of `φ.openAt k s` are contained in `φ.freeVars ∪ s.freeVars`. -/
theorem Formula.freeVars_openAt_subset : {n : ℕ} → (k : Fin (n + 1)) → (s : Term Var Con) →
    (φ : Formula Var Con Rel (n + 1)) → (φ.openAt k s).freeVars ⊆ φ.freeVars ∪ s.freeVars
  | _, k, s, .pred P ts => by
    intro y hy
    simp only [openAt_pred, freeVars_pred, Set.mem_iUnion] at hy
    obtain ⟨i, hi⟩ := hy
    rcases ScopedTerm.freeVars_openAt_subset k s (ts i) hi with h₁ | h₂
    · exact Or.inl (by simp only [freeVars_pred, Set.mem_iUnion]; exact ⟨i, h₁⟩)
    · exact Or.inr h₂
  | _, k, s, .npred P ts => by
    intro y hy
    simp only [openAt_npred, freeVars_npred, Set.mem_iUnion] at hy
    obtain ⟨i, hi⟩ := hy
    rcases ScopedTerm.freeVars_openAt_subset k s (ts i) hi with h₁ | h₂
    · exact Or.inl (by simp only [freeVars_npred, Set.mem_iUnion]; exact ⟨i, h₁⟩)
    · exact Or.inr h₂
  | _, k, s, .eq t₁ t₂ => by
    intro y hy
    simp only [openAt_eq, freeVars_eq, Set.mem_union] at hy ⊢
    rcases hy with h₁ | h₂
    · rcases ScopedTerm.freeVars_openAt_subset k s t₁ h₁ with a | b <;> tauto
    · rcases ScopedTerm.freeVars_openAt_subset k s t₂ h₂ with a | b <;> tauto
  | _, k, s, .neq t₁ t₂ => by
    intro y hy
    simp only [openAt_neq, freeVars_neq, Set.mem_union] at hy ⊢
    rcases hy with h₁ | h₂
    · rcases ScopedTerm.freeVars_openAt_subset k s t₁ h₁ with a | b <;> tauto
    · rcases ScopedTerm.freeVars_openAt_subset k s t₂ h₂ with a | b <;> tauto
  | _, k, s, .or φ ψ => by
    intro y hy
    simp only [openAt_or, freeVars_or, Set.mem_union] at hy ⊢
    rcases hy with h₁ | h₂
    · rcases Formula.freeVars_openAt_subset k s φ h₁ with a | b <;> tauto
    · rcases Formula.freeVars_openAt_subset k s ψ h₂ with a | b <;> tauto
  | _, k, s, .and φ ψ => by
    intro y hy
    simp only [openAt_and, freeVars_and, Set.mem_union] at hy ⊢
    rcases hy with h₁ | h₂
    · rcases Formula.freeVars_openAt_subset k s φ h₁ with a | b <;> tauto
    · rcases Formula.freeVars_openAt_subset k s ψ h₂ with a | b <;> tauto
  | _, k, s, .ex φ => by simpa using Formula.freeVars_openAt_subset k.succ s φ
  | _, k, s, .all φ => by simpa using Formula.freeVars_openAt_subset k.succ s φ
  | _, k, s, .dia φ => by simpa using Formula.freeVars_openAt_subset k s φ
  | _, k, s, .box φ => by simpa using Formula.freeVars_openAt_subset k s φ

/-- Abstracting `x` removes `x` from `freeVars`. -/
@[simp] theorem Formula.freeVars_absAt : {n : ℕ} → (k : Fin (n + 1)) → (x : Var) →
    (φ : Formula Var Con Rel n) → (φ.absAt k x).freeVars = φ.freeVars \ {x}
  | _, k, x, .pred _ _ => by
    simp only [absAt_pred, freeVars_pred]
    ext y; simp [ScopedTerm.freeVars_absAt]
  | _, k, x, .npred _ _ => by
    simp only [absAt_npred, freeVars_npred]
    ext y; simp [ScopedTerm.freeVars_absAt]
  | _, k, x, .eq t₁ t₂ => by
    simp only [absAt_eq, freeVars_eq]
    ext y; simp [ScopedTerm.freeVars_absAt]; tauto
  | _, k, x, .neq t₁ t₂ => by
    simp only [absAt_neq, freeVars_neq]
    ext y; simp [ScopedTerm.freeVars_absAt]; tauto
  | _, k, x, .or φ ψ => by
    simp only [absAt_or, freeVars_or, Formula.freeVars_absAt k x φ, Formula.freeVars_absAt k x ψ]
    ext y; simp; tauto
  | _, k, x, .and φ ψ => by
    simp only [absAt_and, freeVars_and, Formula.freeVars_absAt k x φ, Formula.freeVars_absAt k x ψ]
    ext y; simp; tauto
  | _, k, x, .ex φ => by simpa using Formula.freeVars_absAt k.succ x φ
  | _, k, x, .all φ => by simpa using Formula.freeVars_absAt k.succ x φ
  | _, k, x, .dia φ => by simpa using Formula.freeVars_absAt k x φ
  | _, k, x, .box φ => by simpa using Formula.freeVars_absAt k x φ

/-- Free variables of `φ.subst x s` are contained in `(φ.freeVars \ {x}) ∪ s.freeVars`. -/
theorem Formula.freeVars_subst_subset (x : Var) (s : Term Var Con) {n : ℕ}
    (φ : Formula Var Con Rel n) :
    (φ.subst x s).freeVars ⊆ (φ.freeVars \ {x}) ∪ s.freeVars := by
  rw [← Formula.openAt_absAt 0 x s φ]
  refine (Formula.freeVars_openAt_subset 0 s (φ.absAt 0 x)).trans ?_
  rw [Formula.freeVars_absAt 0 x φ]

end

end CommutationAndFV

section DerivedAndLiterals

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Implication `φ ⊃ ψ := ¬̇φ ∨ ψ`. -/
def Formula.imp {n : ℕ} (φ ψ : Formula Var Con Rel n) : Formula Var Con Rel n := φ.neg.or ψ

/-- Definitional expansion of `Formula.imp`. -/
theorem Formula.imp_def {n : ℕ} (φ ψ : Formula Var Con Rel n) : φ.imp ψ = φ.neg.or ψ := by
  conv_lhs => unfold Formula.imp

/-- Biconditional `φ ≡ ψ := (φ ⊃ ψ) ∧ (ψ ⊃ φ)`. -/
def Formula.equiv {n : ℕ} (φ ψ : Formula Var Con Rel n) : Formula Var Con Rel n :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `Formula.equiv`. -/
theorem Formula.equiv_def {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    φ.equiv ψ = (φ.imp ψ).and (ψ.imp φ) := by
  conv_lhs => unfold Formula.equiv

/-- Falsum `⊥ := ∃ x (x ≠ x)` (closed formula valid in no world). -/
def Formula.bot {n : ℕ} : Formula Var Con Rel n := .ex (.neq (.bvar 0) (.bvar 0))

/-- Verum `⊤ := ¬̇⊥ = ∀ x (x = x)` (closed formula valid in every world). -/
def Formula.top {n : ℕ} : Formula Var Con Rel n := Formula.bot.neg

/-- Definitional expansion of `Formula.bot`. -/
theorem Formula.bot_def {n : ℕ} :
    (Formula.bot : Formula Var Con Rel n) = .ex (.neq (.bvar 0) (.bvar 0)) := by
  conv_lhs => unfold Formula.bot

/-- Definitional expansion of `Formula.top`. -/
theorem Formula.top_def {n : ℕ} :
    (Formula.top : Formula Var Con Rel n) = .all (.eq (.bvar 0) (.bvar 0)) := by
  conv_lhs => unfold Formula.top Formula.bot; simp

@[simp] theorem Formula.neg_bot {n : ℕ} :
    (Formula.bot : Formula Var Con Rel n).neg = .top := by
  conv_rhs => unfold Formula.top

@[simp] theorem Formula.neg_top {n : ℕ} :
    (Formula.top : Formula Var Con Rel n).neg = .bot := by
  rw [← Formula.neg_bot, Formula.neg_neg]

@[simp] theorem Formula.freeVars_bot {n : ℕ} :
    (Formula.bot : Formula Var Con Rel n).freeVars = ∅ := by
  simp [Formula.bot_def]

@[simp] theorem Formula.freeVars_top {n : ℕ} :
    (Formula.top : Formula Var Con Rel n).freeVars = ∅ := by
  simp [Formula.top_def]

/-- Existence predicate `E t := ∃ x (x = t)`. -/
def Formula.existsPred (t : Term Var Con) : Formula Var Con Rel 0 :=
  .ex (.eq (.bvar 0) (.free t))

/-- Definitional expansion of `Formula.existsPred`. -/
theorem Formula.existsPred_def (t : Term Var Con) :
    (Formula.existsPred t : Formula Var Con Rel 0) = .ex (.eq (.bvar 0) (.free t)) := by
  conv_lhs => unfold Formula.existsPred

/-- Predicate identifying literals (`P(t⃗)`, `¬P(t⃗)`, `t = s`, `t ≠ s`). -/
def Formula.IsLiteral : {n : ℕ} → Formula Var Con Rel n → Prop
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => True
  | _, _ => False

/-- Predicate identifying negative literals (`¬P(t⃗)` or `t ≠ s`). -/
def Formula.IsNegLiteral : {n : ℕ} → Formula Var Con Rel n → Prop
  | _, .npred _ _ | _, .neq _ _ => True
  | _, _ => False

/-- Predicate identifying equality literals (`t = s` or `t ≠ s`). -/
def Formula.IsEqLiteral : {n : ℕ} → Formula Var Con Rel n → Prop
  | _, .eq _ _ | _, .neq _ _ => True
  | _, _ => False

@[simp] theorem Formula.isLiteral_pred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : (Formula.pred P ts).IsLiteral := by
  unfold Formula.IsLiteral; trivial
@[simp] theorem Formula.isLiteral_npred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : (Formula.npred P ts).IsLiteral := by
  unfold Formula.IsLiteral; trivial
@[simp] theorem Formula.isLiteral_eq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.eq t s : Formula Var Con Rel n).IsLiteral := by
  unfold Formula.IsLiteral; trivial
@[simp] theorem Formula.isLiteral_neq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).IsLiteral := by
  unfold Formula.IsLiteral; trivial
@[simp] theorem Formula.isNegLiteral_npred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : (Formula.npred P ts).IsNegLiteral := by
  unfold Formula.IsNegLiteral; trivial
@[simp] theorem Formula.isNegLiteral_neq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).IsNegLiteral := by
  unfold Formula.IsNegLiteral; trivial
@[simp] theorem Formula.isEqLiteral_eq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.eq t s : Formula Var Con Rel n).IsEqLiteral := by
  unfold Formula.IsEqLiteral; trivial
@[simp] theorem Formula.isEqLiteral_neq {n : ℕ} (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).IsEqLiteral := by
  unfold Formula.IsEqLiteral; trivial
@[simp] theorem Formula.not_isLiteral_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.or ψ).IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isLiteral_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.and ψ).IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isLiteral_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.ex.IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isLiteral_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.all.IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isLiteral_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.dia.IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isLiteral_box {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.box.IsLiteral := by unfold Formula.IsLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_pred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : ¬ (Formula.pred P ts).IsNegLiteral := by
  unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_eq {n : ℕ} (t s : ScopedTerm Var Con n) :
    ¬ (Formula.eq t s : Formula Var Con Rel n).IsNegLiteral := by
  unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.or ψ).IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.and ψ).IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.ex.IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.all.IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.dia.IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isNegLiteral_box {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.box.IsNegLiteral := by unfold Formula.IsNegLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_pred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : ¬ (Formula.pred P ts).IsEqLiteral := by
  unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_npred {n m : ℕ} (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) : ¬ (Formula.npred P ts).IsEqLiteral := by
  unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_or {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.or ψ).IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_and {n : ℕ} (φ ψ : Formula Var Con Rel n) :
    ¬ (φ.and ψ).IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_ex {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.ex.IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_all {n : ℕ} (φ : Formula Var Con Rel (n + 1)) :
    ¬ φ.all.IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_dia {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.dia.IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false
@[simp] theorem Formula.not_isEqLiteral_box {n : ℕ} (φ : Formula Var Con Rel n) :
    ¬ φ.box.IsEqLiteral := by unfold Formula.IsEqLiteral; exact not_false

@[simp] theorem Formula.isLiteral_neg_iff : {n : ℕ} → {φ : Formula Var Con Rel n} →
    φ.neg.IsLiteral ↔ φ.IsLiteral
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp [Formula.IsLiteral]
  | _, .or _ _ | _, .and _ _ | _, .ex _ | _, .all _ | _, .dia _ | _, .box _ => by
    simp [Formula.IsLiteral]

@[simp] theorem Formula.isEqLiteral_neg_iff : {n : ℕ} → {φ : Formula Var Con Rel n} →
    φ.neg.IsEqLiteral ↔ φ.IsEqLiteral
  | _, .pred _ _ | _, .npred _ _ | _, .eq _ _ | _, .neq _ _ => by simp [Formula.IsEqLiteral]
  | _, .or _ _ | _, .and _ _ | _, .ex _ | _, .all _ | _, .dia _ | _, .box _ => by
    simp [Formula.IsEqLiteral]

/-- Every negative literal is a literal. -/
theorem Formula.IsNegLiteral.isLiteral : {n : ℕ} → {φ : Formula Var Con Rel n} →
    φ.IsNegLiteral → φ.IsLiteral
  | _, .npred _ _, _ | _, .neq _ _, _ => by simp

/-- Substituting a free variable preserves `Formula.IsLiteral`. -/
theorem Formula.IsLiteral.subst (x : Var) (s : Term Var Con) : {n : ℕ} →
    {φ : Formula Var Con Rel n} → φ.IsLiteral → (φ.subst x s).IsLiteral
  | _, .pred _ _, _ | _, .npred _ _, _ | _, .eq _ _, _ | _, .neq _ _, _ => by simp

/-- Substituting a free variable preserves `Formula.IsNegLiteral`. -/
theorem Formula.IsNegLiteral.subst (x : Var) (s : Term Var Con) : {n : ℕ} →
    {φ : Formula Var Con Rel n} → φ.IsNegLiteral → (φ.subst x s).IsNegLiteral
  | _, .npred _ _, _ | _, .neq _ _, _ => by simp

/-- Opening a bound variable preserves `Formula.IsNegLiteral`. -/
theorem Formula.IsNegLiteral.openAt {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con) :
    {φ : Formula Var Con Rel (n + 1)} → φ.IsNegLiteral → (φ.openAt k s).IsNegLiteral
  | .npred _ _, _ | .neq _ _, _ => by simp

/-- Opening a bound variable preserves `Formula.IsLiteral`. -/
theorem Formula.IsLiteral.openAt {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con) :
    {φ : Formula Var Con Rel (n + 1)} → φ.IsLiteral → (φ.openAt k s).IsLiteral
  | .pred _ _, _ | .npred _ _, _ | .eq _ _, _ | .neq _ _, _ => by simp

/-- Finite disjunction `⋁ φ⃗` of a list of formulas (empty list evaluates to `⊥`). -/
def Formula.disjList {n : ℕ} : List (Formula Var Con Rel n) → Formula Var Con Rel n
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => φ.or (disjList (ψ :: rest))

@[simp] theorem Formula.disjList_nil {n : ℕ} :
    (Formula.disjList ([] : List (Formula Var Con Rel n))) = .bot := by
  conv_lhs => unfold Formula.disjList

@[simp] theorem Formula.disjList_singleton {n : ℕ} (φ : Formula Var Con Rel n) :
    Formula.disjList [φ] = φ := by
  conv_lhs => unfold Formula.disjList

@[simp] theorem Formula.disjList_cons_cons {n : ℕ} (φ ψ : Formula Var Con Rel n)
    (rest : List (Formula Var Con Rel n)) :
    Formula.disjList (φ :: ψ :: rest) = φ.or (Formula.disjList (ψ :: rest)) := by
  conv_lhs => unfold Formula.disjList

end

end DerivedAndLiterals

section LiftingAndModalities

variable {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Lift bound variables at or above `k` by one level (`Fin.succAbove k`), inserting an unused
binder at index `k`. -/
def ScopedTerm.weakenAt {n : ℕ} (k : Fin (n + 1)) :
    ScopedTerm Var Con n → ScopedTerm Var Con (n + 1)
  | .inl i => .inl (k.succAbove i)
  | .inr t => .inr t

@[simp] theorem ScopedTerm.weakenAt_inl {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    ScopedTerm.weakenAt k (.inl i : ScopedTerm Var Con n) = .inl (k.succAbove i) := by
  conv_lhs => unfold ScopedTerm.weakenAt

@[simp] theorem ScopedTerm.weakenAt_inr {n : ℕ} (k : Fin (n + 1)) (t : Term Var Con) :
    ScopedTerm.weakenAt k (.inr t : ScopedTerm Var Con n) = .inr t := by
  conv_lhs => unfold ScopedTerm.weakenAt

/-- Lift a formula across one additional unused binder at index `k`. -/
def Formula.weakenAt : {n : ℕ} → Fin (n + 1) →
    Formula Var Con Rel n → Formula Var Con Rel (n + 1)
  | _, k, .pred P ts => .pred P (fun i ↦ ScopedTerm.weakenAt k (ts i))
  | _, k, .npred P ts => .npred P (fun i ↦ ScopedTerm.weakenAt k (ts i))
  | _, k, .eq t₁ t₂ => .eq (ScopedTerm.weakenAt k t₁) (ScopedTerm.weakenAt k t₂)
  | _, k, .neq t₁ t₂ => .neq (ScopedTerm.weakenAt k t₁) (ScopedTerm.weakenAt k t₂)
  | _, k, .or φ ψ => .or (φ.weakenAt k) (ψ.weakenAt k)
  | _, k, .and φ ψ => .and (φ.weakenAt k) (ψ.weakenAt k)
  | _, k, .ex φ => .ex (φ.weakenAt k.succ)
  | _, k, .all φ => .all (φ.weakenAt k.succ)
  | _, k, .dia φ => .dia (φ.weakenAt k)
  | _, k, .box φ => .box (φ.weakenAt k)

@[simp] theorem Formula.weakenAt_pred {n m : ℕ} (k : Fin (n + 1)) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).weakenAt k = .pred P (fun i ↦ ScopedTerm.weakenAt k (ts i)) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_npred {n m : ℕ} (k : Fin (n + 1)) (P : Rel m)
    (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).weakenAt k = .npred P (fun i ↦ ScopedTerm.weakenAt k (ts i)) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_eq {n : ℕ} (k : Fin (n + 1))
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel n).weakenAt k =
      .eq (ScopedTerm.weakenAt k t₁) (ScopedTerm.weakenAt k t₂) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_neq {n : ℕ} (k : Fin (n + 1))
    (t₁ t₂ : ScopedTerm Var Con n) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel n).weakenAt k =
      .neq (ScopedTerm.weakenAt k t₁) (ScopedTerm.weakenAt k t₂) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_or {n : ℕ} (k : Fin (n + 1)) (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).weakenAt k = (φ.weakenAt k).or (ψ.weakenAt k) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_and {n : ℕ} (k : Fin (n + 1)) (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).weakenAt k = (φ.weakenAt k).and (ψ.weakenAt k) := by
  conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_ex {n : ℕ} (k : Fin (n + 1))
    (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.weakenAt k = (φ.weakenAt k.succ).ex := by conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_all {n : ℕ} (k : Fin (n + 1))
    (φ : Formula Var Con Rel (n + 1)) :
    φ.all.weakenAt k = (φ.weakenAt k.succ).all := by conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_dia {n : ℕ} (k : Fin (n + 1)) (φ : Formula Var Con Rel n) :
    φ.dia.weakenAt k = (φ.weakenAt k).dia := by conv_lhs => unfold Formula.weakenAt
@[simp] theorem Formula.weakenAt_box {n : ℕ} (k : Fin (n + 1)) (φ : Formula Var Con Rel n) :
    φ.box.weakenAt k = (φ.weakenAt k).box := by conv_lhs => unfold Formula.weakenAt

/-- Map bound indices along an arbitrary function `f : Fin m → Fin m`. -/
def ScopedTerm.mapBVar {m : ℕ} (f : Fin m → Fin m) :
    ScopedTerm Var Con m → ScopedTerm Var Con m
  | .inl j => .inl (f j)
  | .inr t => .inr t

@[simp] theorem ScopedTerm.mapBVar_inl {m : ℕ} (f : Fin m → Fin m) (j : Fin m) :
    ScopedTerm.mapBVar f (.inl j : ScopedTerm Var Con m) = .inl (f j) := by
  conv_lhs => unfold ScopedTerm.mapBVar

@[simp] theorem ScopedTerm.mapBVar_inr {m : ℕ} (f : Fin m → Fin m) (t : Term Var Con) :
    ScopedTerm.mapBVar f (.inr t : ScopedTerm Var Con m) = .inr t := by
  conv_lhs => unfold ScopedTerm.mapBVar

/-- Map bound indices along a function `f : Fin m → Fin m` inside a formula. -/
def Formula.mapBVar : {m : ℕ} → (Fin m → Fin m) →
    Formula Var Con Rel m → Formula Var Con Rel m
  | _, f, .pred P ts => .pred P (fun i ↦ ScopedTerm.mapBVar f (ts i))
  | _, f, .npred P ts => .npred P (fun i ↦ ScopedTerm.mapBVar f (ts i))
  | _, f, .eq t₁ t₂ => .eq (ScopedTerm.mapBVar f t₁) (ScopedTerm.mapBVar f t₂)
  | _, f, .neq t₁ t₂ => .neq (ScopedTerm.mapBVar f t₁) (ScopedTerm.mapBVar f t₂)
  | _, f, .or φ ψ => .or (mapBVar f φ) (mapBVar f ψ)
  | _, f, .and φ ψ => .and (mapBVar f φ) (mapBVar f ψ)
  | _, f, .ex φ => .ex (mapBVar (Fin.cases 0 (fun j ↦ (f j).succ)) φ)
  | _, f, .all φ => .all (mapBVar (Fin.cases 0 (fun j ↦ (f j).succ)) φ)
  | _, f, .dia φ => .dia (mapBVar f φ)
  | _, f, .box φ => .box (mapBVar f φ)

@[simp] theorem Formula.mapBVar_pred {m k : ℕ} (f : Fin m → Fin m) (P : Rel k)
    (ts : Fin k → ScopedTerm Var Con m) :
    (Formula.pred P ts).mapBVar f = .pred P (fun i ↦ ScopedTerm.mapBVar f (ts i)) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_npred {m k : ℕ} (f : Fin m → Fin m) (P : Rel k)
    (ts : Fin k → ScopedTerm Var Con m) :
    (Formula.npred P ts).mapBVar f = .npred P (fun i ↦ ScopedTerm.mapBVar f (ts i)) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_eq {m : ℕ} (f : Fin m → Fin m) (t₁ t₂ : ScopedTerm Var Con m) :
    (Formula.eq t₁ t₂ : Formula Var Con Rel m).mapBVar f =
      .eq (ScopedTerm.mapBVar f t₁) (ScopedTerm.mapBVar f t₂) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_neq {m : ℕ} (f : Fin m → Fin m) (t₁ t₂ : ScopedTerm Var Con m) :
    (Formula.neq t₁ t₂ : Formula Var Con Rel m).mapBVar f =
      .neq (ScopedTerm.mapBVar f t₁) (ScopedTerm.mapBVar f t₂) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_or {m : ℕ} (f : Fin m → Fin m) (φ ψ : Formula Var Con Rel m) :
    (φ.or ψ).mapBVar f = (φ.mapBVar f).or (ψ.mapBVar f) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_and {m : ℕ} (f : Fin m → Fin m) (φ ψ : Formula Var Con Rel m) :
    (φ.and ψ).mapBVar f = (φ.mapBVar f).and (ψ.mapBVar f) := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_ex {m : ℕ} (f : Fin m → Fin m)
    (φ : Formula Var Con Rel (m + 1)) :
    φ.ex.mapBVar f = (φ.mapBVar (Fin.cases 0 (fun j ↦ (f j).succ))).ex := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_all {m : ℕ} (f : Fin m → Fin m)
    (φ : Formula Var Con Rel (m + 1)) :
    φ.all.mapBVar f = (φ.mapBVar (Fin.cases 0 (fun j ↦ (f j).succ))).all := by
  conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_dia {m : ℕ} (f : Fin m → Fin m) (φ : Formula Var Con Rel m) :
    φ.dia.mapBVar f = (φ.mapBVar f).dia := by conv_lhs => unfold Formula.mapBVar
@[simp] theorem Formula.mapBVar_box {m : ℕ} (f : Fin m → Fin m) (φ : Formula Var Con Rel m) :
    φ.box.mapBVar f = (φ.mapBVar f).box := by conv_lhs => unfold Formula.mapBVar

/-- Swap the two outermost bound variables (`0 ↔ 1`) in a formula under `n + 2` binders. -/
def Formula.swap01 {n : ℕ} (φ : Formula Var Con Rel (n + 2)) : Formula Var Con Rel (n + 2) :=
  φ.mapBVar (Equiv.swap (0 : Fin (n + 2)) 1)

/-- Definitional expansion of `Formula.swap01` as `mapBVar (Equiv.swap 0 1)`. -/
theorem Formula.swap01_def {n : ℕ} (φ : Formula Var Con Rel (n + 2)) :
    φ.swap01 = φ.mapBVar (Equiv.swap (0 : Fin (n + 2)) 1) := by
  conv_lhs => unfold Formula.swap01

/-- Iterated modal box `□^n φ`. -/
def Formula.boxIter {n : ℕ} : ℕ → Formula Var Con Rel n → Formula Var Con Rel n
  | 0, φ => φ
  | k + 1, φ => (boxIter k φ).box

@[simp] theorem Formula.boxIter_zero {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.boxIter 0 = φ := by conv_lhs => unfold Formula.boxIter

@[simp] theorem Formula.boxIter_succ {n : ℕ} (k : ℕ) (φ : Formula Var Con Rel n) :
    φ.boxIter (k + 1) = (φ.boxIter k).box := by conv_lhs => unfold Formula.boxIter

/-- Iterated modal diamond `◇^k φ`. -/
def Formula.diaIter {n : ℕ} : ℕ → Formula Var Con Rel n → Formula Var Con Rel n
  | 0, φ => φ
  | k + 1, φ => (diaIter k φ).dia

@[simp] theorem Formula.diaIter_zero {n : ℕ} (φ : Formula Var Con Rel n) :
    φ.diaIter 0 = φ := by conv_lhs => unfold Formula.diaIter

@[simp] theorem Formula.diaIter_succ {n : ℕ} (k : ℕ) (φ : Formula Var Con Rel n) :
    φ.diaIter (k + 1) = (φ.diaIter k).dia := by conv_lhs => unfold Formula.diaIter

/-- Extended Barcan Rule wrapper `φ₀ ⊃ □(φ₁ ⊃ ⋯ ⊃ □(φₙ ⊃ □ ψ)⋯)` (`rmk:constant-outer`),
with `boxedChain [] ψ = □ ψ`, `boxedChain [φ] ψ = φ ⊃ □ ψ`, and
`boxedChain (φ₁ :: φ₂ :: rest) ψ = φ₁ ⊃ □(boxedChain (φ₂ :: rest) ψ)`. -/
def boxedChain : List (Formula Var Con Rel 0) → Formula Var Con Rel 0 → Formula Var Con Rel 0
  | [], ψ => ψ.box
  | [φ], ψ => φ.imp ψ.box
  | φ₁ :: φ₂ :: rest, ψ => φ₁.imp (boxedChain (φ₂ :: rest) ψ).box

@[simp] theorem boxedChain_nil (ψ : Formula Var Con Rel 0) :
    boxedChain [] ψ = ψ.box := by conv_lhs => unfold boxedChain

@[simp] theorem boxedChain_singleton (φ ψ : Formula Var Con Rel 0) :
    boxedChain [φ] ψ = φ.imp ψ.box := by conv_lhs => unfold boxedChain

@[simp] theorem boxedChain_cons_cons (φ₁ φ₂ : Formula Var Con Rel 0)
    (rest : List (Formula Var Con Rel 0)) (ψ : Formula Var Con Rel 0) :
    boxedChain (φ₁ :: φ₂ :: rest) ψ = φ₁.imp (boxedChain (φ₂ :: rest) ψ).box := by
  conv_lhs => unfold boxedChain

/-- Classical propositional truth-value evaluation treating atomic, negated-atomic, quantified,
and modal formulas as propositional atoms/negations (`TAUT` in `fig:axioms-baselog`). -/
def Formula.evalPropVal {n : ℕ} (v : Formula Var Con Rel n → Prop) :
    Formula Var Con Rel n → Prop
  | .or φ ψ => evalPropVal v φ ∨ evalPropVal v ψ
  | .and φ ψ => evalPropVal v φ ∧ evalPropVal v ψ
  | .npred P ts => ¬ v (.pred P ts)
  | .neq t s => ¬ v (.eq t s)
  | .all φ => ¬ v (.ex φ.neg)
  | .box φ => ¬ v (.dia φ.neg)
  | φ => v φ

@[simp] theorem Formula.evalPropVal_pred {n m : ℕ} (v : Formula Var Con Rel n → Prop)
    (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.pred P ts).evalPropVal v = v (.pred P ts) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_npred {n m : ℕ} (v : Formula Var Con Rel n → Prop)
    (P : Rel m) (ts : Fin m → ScopedTerm Var Con n) :
    (Formula.npred P ts).evalPropVal v = ¬ v (.pred P ts) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_eq {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (t s : ScopedTerm Var Con n) :
    (Formula.eq t s : Formula Var Con Rel n).evalPropVal v = v (.eq t s) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_neq {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (t s : ScopedTerm Var Con n) :
    (Formula.neq t s : Formula Var Con Rel n).evalPropVal v = ¬ v (.eq t s) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_or {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ ψ : Formula Var Con Rel n) :
    (φ.or ψ).evalPropVal v = (φ.evalPropVal v ∨ ψ.evalPropVal v) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_and {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ ψ : Formula Var Con Rel n) :
    (φ.and ψ).evalPropVal v = (φ.evalPropVal v ∧ ψ.evalPropVal v) := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_ex {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.ex.evalPropVal v = v φ.ex := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_all {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ : Formula Var Con Rel (n + 1)) :
    φ.all.evalPropVal v = ¬ v φ.neg.ex := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_dia {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ : Formula Var Con Rel n) :
    φ.dia.evalPropVal v = v φ.dia := by
  conv_lhs => unfold Formula.evalPropVal
@[simp] theorem Formula.evalPropVal_box {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ : Formula Var Con Rel n) :
    φ.box.evalPropVal v = ¬ v φ.neg.dia := by
  conv_lhs => unfold Formula.evalPropVal

@[simp] theorem Formula.evalPropVal_neg {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ : Formula Var Con Rel n) :
    φ.neg.evalPropVal v ↔ ¬ φ.evalPropVal v := by
  induction φ with
  | pred _ _ => simp
  | npred _ _ => simp [not_not]
  | eq _ _ => simp
  | neq _ _ => simp [not_not]
  | or φ ψ ih₁ ih₂ => simp [ih₁, ih₂, not_or]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]; tauto
  | ex φ => simp
  | all φ => simp [not_not]
  | dia φ => simp
  | box φ => simp [not_not]

@[simp] theorem Formula.evalPropVal_imp {n : ℕ} (v : Formula Var Con Rel n → Prop)
    (φ ψ : Formula Var Con Rel n) :
    (φ.imp ψ).evalPropVal v ↔ (φ.evalPropVal v → ψ.evalPropVal v) := by
  rw [Formula.imp_def, evalPropVal_or, evalPropVal_neg, imp_iff_not_or]

/-- Classical propositional tautology: valid under every boolean-valued propositional valuation. -/
def Formula.IsPropTaut (φ : Formula Var Con Rel 0) : Prop :=
  ∀ v : Formula Var Con Rel 0 → Prop, φ.evalPropVal v

/-- Definitional characterization of `Formula.IsPropTaut`. -/
theorem Formula.isPropTaut_iff (φ : Formula Var Con Rel 0) :
    φ.IsPropTaut ↔ ∀ v : Formula Var Con Rel 0 → Prop, φ.evalPropVal v := by
  conv_lhs => unfold Formula.IsPropTaut

end

end LiftingAndModalities

end Papers.arxiv_2604_18403

