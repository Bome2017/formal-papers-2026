module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe de Groote, Vincent Tourneur, "A
   Typing System for the Linear Lambda-Calculus in de Bruijn Notation", arXiv:2607.20181,
   https://arxiv.org/abs/2607.20181, DOI: https://doi.org/10.4204/EPTCS.449.5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20181.FragmentaryEnv
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Image

/-!
# Linear Typing System and Equivalence with Linear Simply Typed Terms

This module formalizes under standard Lean axioms the resource-threading typing system
`⊢_ll Γ ↣ t : α | Δ` for the linear $\lambda$-calculus in de Bruijn notation, its occurrence and
environment-monotonicity invariants, its equivalence with quasi-linear and linear simply typed
$\lambda$-terms, and its compatibility with fragmentary-environment addition and subtraction.

## Main declarations

* `Papers.arxiv_2607_20181.LLTyping` and `Papers.arxiv_2607_20181.llTyping_var_iff`: typing
  derivations `⊢_ll Γ ↣ t : α | Δ` threading unconsumed fragmentary-environment resources from `Γ`
  to `Δ`, together with weakening helpers and variable/constructor inversion characterizations.
* `Papers.arxiv_2607_20181.LLTyping.fenvLE` and `Papers.arxiv_2607_20181.LLTyping.occ_cases`:
  monotonicity `Δ ⊑ Γ` of unconsumed resources and exact per-index free-occurrence accounting.
* `Papers.arxiv_2607_20181.LLTyping.isQuasiLinear` and
  `Papers.arxiv_2607_20181.LLTyping.exists_stTyping`: soundness of `LLTyping` with respect to
  quasi-linearity and simple typing `STTyping`.
* `Papers.arxiv_2607_20181.IsCompatible` and
  `Papers.arxiv_2607_20181.exists_llTyping_of_stTyping`: compatibility of a fragmentary
  environment with a term and completeness of `LLTyping` for quasi-linear simply typed terms.
* `Papers.arxiv_2607_20181.IsMinimalEnvLiteral`, `Papers.arxiv_2607_20181.IsMinimalEnv`,
  `Papers.arxiv_2607_20181.llTyping_nil_id_not_isMinimalEnvLiteral`, and
  `Papers.arxiv_2607_20181.llTyping_minEnv_iff`: literal and empty-environment-guarded notions of
  environment minimality, the empty-environment closed-identity boundary witness, and the exact
  characterization of linear simply typed $\lambda$-terms via minimal output environments.
* `Papers.arxiv_2607_20181.fenvAdd_isSome_of_fenvLE`,
  `Papers.arxiv_2607_20181.fenvSub_isSome_of_fenvLE`,
  `Papers.arxiv_2607_20181.LLTyping.fenvAdd`, and
  `Papers.arxiv_2607_20181.LLTyping.fenvSub`: preservation of fragmentary-environment addition
  and subtraction under `⊑` and across `LLTyping` derivations.

## Source correspondence

Formalizes Section 4 of `LSFA9.tex`:
* Figure 4: `LLTyping`, `LLTyping.weak`, `LLTyping.weak_append`,
  `llTyping_var_iff`, `llTyping_const_iff`, `llTyping_app_iff`, `llTyping_abs_iff`, and
  `llTyping_abs_arr_iff`.
* Lemma 4: `LLTyping.fenvLE` and `LLTyping.length_eq`.
* Lemma 5: `LLTyping.occ_cases`,
  `LLTyping.occ_eq_one_of_envGet_ty_bot`, `LLTyping.envGet_eq_and_occ_eq_zero_of_not`,
  `LLTyping.occ_eq_zero_of_ge_length`, and `LLTyping.lt_length_of_mem_fv`.
* Proposition 3: `LLTyping.isQuasiLinear`.
* Proposition 4: `LLTyping.stTyping_of_fenvLE` and `LLTyping.exists_stTyping`.
* Environment compatibility and Proposition 5: `IsCompatible`,
  `exists_llTyping_of_stTyping_of_isCompatible`, and `exists_llTyping_of_stTyping`.
* Environment minimality and Proposition 6 (lines 817–836): `IsMinimalEnvLiteral`, `IsMinimalEnv`,
  `llTyping_nil_id_not_isMinimalEnvLiteral`, `llTyping_minEnv_iff`, `exists_llTyping_isMinEnv_iff`,
  `llTyping_minEnv_iff_isMinimalEnvLiteral_of_ne_nil`, and `llTyping_abs_app_var_one_zero`.
* Lemma 6: `fenvAdd_isSome_of_fenvLE` and `fenvSub_isSome_of_fenvLE`.
* Lemma 7: `LLTyping.fenvAdd`, `LLTyping.fenvAdd_isSome_and_llTyping`,
  `LLTyping.fenvSub`, and `LLTyping.fenvSub_isSome_and_llTyping`.

## Formalization Notes

In Section 4 of `LSFA9.tex` (`arXiv:2607.20181`, lines 817–823), an environment
$\Gamma \in \mathrm{env}$ is called minimal with respect to $t$ when
$(|\Gamma| - 1) \in \mathrm{fv}(t)$ and every $i \in \mathrm{fv}(t)$ satisfies $i < |\Gamma|$, and
Proposition 6 states that $\vdash_{\mathrm{ll}} \Gamma \Rightarrow t : \alpha \mid \bot\!\!\bot$
holds if and only if $t$ is linear, $\Gamma$ is minimal with respect to $t$, and
$\vdash_{\mathrm{st}} \Gamma \Rightarrow t : \alpha$. Because
$\mathrm{env} = \bigcup_{n \in \mathbb{N}} \mathrm{ty}^n$ (lines 269–271) includes the empty
environment $\Gamma = ()$ of length $0$, the unguarded condition
$(|\Gamma| - 1) \in \mathrm{fv}(t)$ evaluates at $\Gamma = ()$ to $-1 \in \mathrm{fv}(t)$, which
cannot hold since $\mathrm{fv}(t) \subseteq \mathbb{N}$: for the closed linear identity
$t = (\lambda\, 0)$ and $\alpha = a \to a$, one has
$\vdash_{\mathrm{ll}} () \Rightarrow (\lambda\, 0) : a \to a \mid ()$, $()$ is minimal,
$(\lambda\, 0)$ is linear, and $\vdash_{\mathrm{st}} () \Rightarrow (\lambda\, 0) : a \to a$,
whereas $-1 \notin \mathrm{fv}(\lambda\, 0) = \emptyset$
(`llTyping_nil_id_not_isMinimalEnvLiteral`). Guarding the top-index condition by $0 < |\Gamma|$
(`IsMinimalEnv`) yields the unconditional characterization for all environments
(`llTyping_minEnv_iff`), while `llTyping_minEnv_iff_isMinimalEnvLiteral_of_ne_nil` recovers the
literal unguarded statement whenever $\Gamma \neq ()$.
-/

@[expose] public section

namespace Papers.arxiv_2607_20181

/-! ### Resource-threading linear typing system (`⊢_ll`) -/

/-- Typing derivations `LLTyping τ Γ t α Δ` (`⊢_ll Γ ↣ t : α | Δ`) for the linear
$\lambda$-calculus in de Bruijn notation with constant typing assignment `τ : C → Ty A`,
consuming resources from `Γ` and keeping unconsumed declarations in `Δ`. -/
inductive LLTyping {C A : Type*} (τ : C → Ty A) : FEnv A → Term C → Ty A → FEnv A → Prop
  /-- Axiom `(CONST)` assigning `τ c` to constant `c` without consuming resources from `Γ`. -/
  | const (Γ : FEnv A) (c : C) :
      LLTyping τ Γ (.const c) (τ c) Γ
  /-- Axiom `(VAR)` assigning `α` to index `0` in `Γ ++ [.ty α]`, leaving `Γ ++ [.bot]`. -/
  | var (Γ : FEnv A) (α : Ty A) :
      LLTyping τ (Γ ++ [.ty α]) (.var 0) α (Γ ++ [.bot])
  /-- Rule `(WEAK₁)` incrementing variable index `i` when extending `Γ` and `Δ` by `.ty β`. -/
  | weak1 {Γ Δ : FEnv A} {i : ℕ} {α : Ty A} (β : Ty A) :
      LLTyping τ Γ (.var i) α Δ →
      LLTyping τ (Γ ++ [.ty β]) (.var (i + 1)) α (Δ ++ [.ty β])
  /-- Rule `(WEAK₂)` incrementing variable index `i` when extending `Γ` and `Δ` by `.bot`. -/
  | weak2 {Γ Δ : FEnv A} {i : ℕ} {α : Ty A} :
      LLTyping τ Γ (.var i) α Δ →
      LLTyping τ (Γ ++ [.bot]) (.var (i + 1)) α (Δ ++ [.bot])
  /-- Rule `(APP)` threading unconsumed resources `Δ` from `t` to `u`, leaving `Θ`. -/
  | app {Γ Δ Θ : FEnv A} {t u : Term C} {α β : Ty A} :
      LLTyping τ Γ t (.arr α β) Δ →
      LLTyping τ Δ u α Θ →
      LLTyping τ Γ (.app t u) β Θ
  /-- Rule `(ABS)` typing `(.abs t)` with `α → β` when `t` consumes `.ty α` to `.bot`. -/
  | abs {Γ Δ : FEnv A} {t : Term C} {α β : Ty A} :
      LLTyping τ (Γ ++ [.ty α]) t β (Δ ++ [.bot]) →
      LLTyping τ Γ (.abs t) (.arr α β) Δ

/-- Derived variable-weakening rule extending both environments on the right by an arbitrary
quasi-type `ω : QTy A`. -/
lemma LLTyping.weak {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {i : ℕ} {α : Ty A}
    (ω : QTy A) (h : LLTyping τ Γ (.var i) α Δ) :
    LLTyping τ (Γ ++ [ω]) (.var (i + 1)) α (Δ ++ [ω]) := by
  cases ω with
  | bot => exact .weak2 h
  | ty β => exact .weak1 β h

/-- Iterated variable weakening appending an arbitrary fragmentary suffix `Ξ : FEnv A` to both
environments and shifting the variable index by `Ξ.length`. -/
lemma LLTyping.weak_append {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {i : ℕ} {α : Ty A}
    (h : LLTyping τ Γ (.var i) α Δ) (Ξ : FEnv A) :
    LLTyping τ (Γ ++ Ξ) (.var (i + Ξ.length)) α (Δ ++ Ξ) := by
  induction Ξ generalizing Γ Δ i with
  | nil => simpa using h
  | cons ω Ξ' ih =>
    have hstep := ih (h.weak ω)
    have hidx : i + 1 + Ξ'.length = i + (ω :: Ξ').length := by
      simp only [List.length_cons]
      omega
    simpa only [List.append_assoc, List.singleton_append, hidx] using hstep

/-- Exact decomposition of variable derivations in `LLTyping`: `⊢_ll Γ ↣ j : α | Δ` holds if and
only if `Γ` and `Δ` share a prefix `Γ₁` and suffix `Ξ` of length `j` around `.ty α` and `.bot`. -/
theorem llTyping_var_iff {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {j : ℕ} {α : Ty A} :
    LLTyping τ Γ (.var j) α Δ ↔
      ∃ Γ₁ Ξ : FEnv A, Ξ.length = j ∧ Γ = Γ₁ ++ [.ty α] ++ Ξ ∧ Δ = Γ₁ ++ [.bot] ++ Ξ := by
  constructor
  · intro h
    generalize ht : (Term.var j : Term C) = t at h
    induction h generalizing j with
    | const => cases ht
    | var Γ' α' =>
      cases ht
      exact ⟨Γ', [], rfl, by simp, by simp⟩
    | weak1 β _ ih =>
      cases ht
      rcases ih rfl with ⟨Γ₁, Ξ, rfl, rfl, rfl⟩
      exact ⟨Γ₁, Ξ ++ [.ty β], by simp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    | weak2 _ ih =>
      cases ht
      rcases ih rfl with ⟨Γ₁, Ξ, rfl, rfl, rfl⟩
      exact ⟨Γ₁, Ξ ++ [.bot], by simp, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    | app => cases ht
    | abs => cases ht
  · rintro ⟨Γ₁, Ξ, rfl, rfl, rfl⟩
    simpa [List.append_assoc] using (LLTyping.var Γ₁ α).weak_append Ξ

@[simp]
lemma llTyping_const_iff {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {c : C} {α : Ty A} :
    LLTyping τ Γ (.const c) α Δ ↔ α = τ c ∧ Δ = Γ := by
  constructor
  · rintro ⟨⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .const _ c

lemma llTyping_app_iff {C A : Type*} {τ : C → Ty A} {Γ Θ : FEnv A} {t u : Term C} {β : Ty A} :
    LLTyping τ Γ (.app t u) β Θ ↔
      ∃ Δ α, LLTyping τ Γ t (.arr α β) Δ ∧ LLTyping τ Δ u α Θ := by
  constructor
  · intro h
    cases h with
    | app h₁ h₂ => exact ⟨_, _, h₁, h₂⟩
  · rintro ⟨Δ, α, h₁, h₂⟩
    exact .app h₁ h₂

lemma llTyping_abs_iff {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {t : Term C} {γ : Ty A} :
    LLTyping τ Γ (.abs t) γ Δ ↔
      ∃ α β, γ = .arr α β ∧ LLTyping τ (Γ ++ [.ty α]) t β (Δ ++ [.bot]) := by
  constructor
  · intro h
    cases h with
    | abs h₁ => exact ⟨_, _, rfl, h₁⟩
  · rintro ⟨α, β, rfl, h₁⟩
    exact .abs h₁

@[simp]
lemma llTyping_abs_arr_iff {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α β : Ty A} :
    LLTyping τ Γ (.abs t) (.arr α β) Δ ↔
      LLTyping τ (Γ ++ [.ty α]) t β (Δ ++ [.bot]) := by
  constructor
  · intro h
    cases h with
    | abs h₁ => exact h₁
  · exact .abs

/-! ### Monotonicity of output environments and free-occurrence accounting -/

/-- In every derivation `LLTyping τ Γ t α Δ`, the output environment satisfies `Δ ⊑ Γ`. -/
theorem LLTyping.fenvLE {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) : FEnvLE Δ Γ := by
  induction h with
  | const Γ' _ => exact fenvLE_refl Γ'
  | var Γ' α' => exact fenvLE_snoc_iff.mpr ⟨fenvLE_refl Γ', bot_qtyLE (.ty α')⟩
  | weak1 β _ ih => exact fenvLE_snoc_iff.mpr ⟨ih, qtyLE_refl (.ty β)⟩
  | weak2 _ ih => exact fenvLE_snoc_iff.mpr ⟨ih, qtyLE_refl .bot⟩
  | app _ _ ih₁ ih₂ => exact fenvLE_trans ih₂ ih₁
  | abs _ ih => exact (fenvLE_snoc_iff.mp ih).1

/-- Input and output fragmentary environments of an `LLTyping` derivation have equal length. -/
theorem LLTyping.length_eq {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) : Δ.length = Γ.length :=
  h.fenvLE.length_eq

/-- Per-index resource consumption and occurrence dichotomy for `LLTyping`: at every valid index
`i < Γ.length`, either `Γ(i)` is a simple type consumed to `Δ(i) = ⊥` with `occ i t = 1`, or
`Γ(i) = Δ(i)` and `occ i t = 0`. -/
theorem LLTyping.occ_cases {C A : Type*} {τ : C → Ty A} {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) {i : ℕ} (hi : i < Γ.length) :
    (∃ β : Ty A, envGet Γ i = some (.ty β) ∧ envGet Δ i = some .bot ∧ occ i t = 1) ∨
      ((¬ (∃ β : Ty A, envGet Γ i = some (.ty β) ∧ envGet Δ i = some .bot)) ∧
        envGet Γ i = envGet Δ i ∧ occ i t = 0) := by
  induction h generalizing i with
  | const Γ' c =>
    refine Or.inr ⟨?_, rfl, occ_const i c⟩
    rintro ⟨β, h₁, h₂⟩
    simp [h₁] at h₂
  | var Γ' α' =>
    cases i with
    | zero =>
      exact Or.inl ⟨α', envGet_snoc_zero Γ' (.ty α'), envGet_snoc_zero Γ' .bot, occ_var_self 0⟩
    | succ j =>
      have heq : envGet (Γ' ++ [.ty α']) (j + 1) = envGet (Γ' ++ [.bot]) (j + 1) := by simp
      refine Or.inr ⟨?_, heq, occ_var_of_ne (Nat.succ_ne_zero j)⟩
      rintro ⟨β, h₁, h₂⟩
      rw [heq, h₂] at h₁
      simp at h₁
  | @weak1 Γ' Δ' k α' β _ ih =>
    cases i with
    | zero =>
      refine Or.inr ⟨?_, by simp, occ_var_of_ne (Nat.zero_ne_add_one k)⟩
      rintro ⟨γ, _, h₂⟩
      simp at h₂
    | succ j =>
      have hj : j < Γ'.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      rcases ih hj with ⟨γ, hΓ', hΔ', hocc⟩ | ⟨hnot, heq, hocc⟩
      · refine Or.inl ⟨γ, by simpa using hΓ', by simpa using hΔ', ?_⟩
        by_cases hjk : j = k
        · subst hjk
          exact occ_var_self (j + 1)
        · exfalso
          rw [occ_var_of_ne hjk] at hocc
          omega
      · refine Or.inr ⟨by simpa using hnot, by simpa using heq, ?_⟩
        have hjk : j ≠ k := fun hEq ↦ by
          subst hEq
          rw [occ_var_self] at hocc
          omega
        exact occ_var_of_ne (fun hEq ↦ hjk (Nat.succ.inj hEq))
  | @weak2 Γ' Δ' k α' _ ih =>
    cases i with
    | zero =>
      refine Or.inr ⟨?_, by simp, occ_var_of_ne (Nat.zero_ne_add_one k)⟩
      rintro ⟨γ, h₁, _⟩
      simp at h₁
    | succ j =>
      have hj : j < Γ'.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      rcases ih hj with ⟨γ, hΓ', hΔ', hocc⟩ | ⟨hnot, heq, hocc⟩
      · refine Or.inl ⟨γ, by simpa using hΓ', by simpa using hΔ', ?_⟩
        by_cases hjk : j = k
        · subst hjk
          exact occ_var_self (j + 1)
        · exfalso
          rw [occ_var_of_ne hjk] at hocc
          omega
      · refine Or.inr ⟨by simpa using hnot, by simpa using heq, ?_⟩
        have hjk : j ≠ k := fun hEq ↦ by
          subst hEq
          rw [occ_var_self] at hocc
          omega
        exact occ_var_of_ne (fun hEq ↦ hjk (Nat.succ.inj hEq))
  | @app Γ' Θ' Δ' t₁ t₂ α' β' h₁ h₂ ih₁ ih₂ =>
    have hiΘ : i < Θ'.length := h₁.length_eq.symm ▸ hi
    rcases ih₁ hi with ⟨γ, hΓ', hΘ', hocc₁⟩ | ⟨_, heq₁, hocc₁⟩
    · have hiΔ : i < Δ'.length := h₂.length_eq.symm ▸ hiΘ
      rcases exists_envGet_eq_some_of_lt_length hiΔ with ⟨ψ, hΔ'⟩
      have hψ : ψ = .bot := qtyLE_bot_iff.mp (h₂.fenvLE.envGet_qtyLE hΔ' hΘ')
      subst hψ
      rcases ih₂ hiΘ with ⟨δ, hΘty, _, _⟩ | ⟨_, _, hocc₂⟩
      · simp [hΘ'] at hΘty
      · exact Or.inl ⟨γ, hΓ', hΔ', by simp [hocc₁, hocc₂]⟩
    · rcases ih₂ hiΘ with ⟨δ, hΘ', hΔ', hocc₂⟩ | ⟨_, heq₂, hocc₂⟩
      · exact Or.inl ⟨δ, heq₁.trans hΘ', hΔ', by simp [hocc₁, hocc₂]⟩
      · have heq : envGet Γ' i = envGet Δ' i := heq₁.trans heq₂
        refine Or.inr ⟨?_, heq, by simp [hocc₁, hocc₂]⟩
        rintro ⟨γ, h₁', h₂'⟩
        rw [heq, h₂'] at h₁'
        simp at h₁'
  | @abs Γ' Δ' t₁ α' β' _ ih =>
    have hi' : i + 1 < (Γ' ++ [QTy.ty α']).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rcases ih hi' with ⟨γ, hΓ', hΔ', hocc⟩ | ⟨hnot, heq, hocc⟩
    · exact Or.inl ⟨γ, by simpa using hΓ', by simpa using hΔ', by simpa using hocc⟩
    · exact Or.inr ⟨by simpa using hnot, by simpa using heq, by simpa using hocc⟩

/-- If `Γ(i) = ty β` and `Δ(i) = ⊥` in `LLTyping τ Γ t α Δ`, then index `i` occurs free once. -/
theorem LLTyping.occ_eq_one_of_envGet_ty_bot {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α β : Ty A}
    (h : LLTyping τ Γ t α Δ) {i : ℕ}
    (hΓ : envGet Γ i = some (.ty β)) (hΔ : envGet Δ i = some .bot) :
    occ i t = 1 := by
  rcases h.occ_cases (lt_length_of_envGet_eq_some hΓ) with ⟨_, _, _, hocc⟩ | ⟨hnot, _, _⟩
  · exact hocc
  · exact absurd ⟨β, hΓ, hΔ⟩ hnot

/-- At any valid index `i < Γ.length` not consumed from a simple type to `⊥`, the environment entry
is preserved (`Γ(i) = Δ(i)`) and `occ i t = 0`. -/
theorem LLTyping.envGet_eq_and_occ_eq_zero_of_not {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) {i : ℕ} (hi : i < Γ.length)
    (hnot : ¬ (∃ β : Ty A, envGet Γ i = some (.ty β) ∧ envGet Δ i = some .bot)) :
    envGet Γ i = envGet Δ i ∧ occ i t = 0 := by
  rcases h.occ_cases hi with ⟨β, hΓ, hΔ, _⟩ | ⟨_, heq, hocc⟩
  · exact absurd ⟨β, hΓ, hΔ⟩ hnot
  · exact ⟨heq, hocc⟩

/-- De Bruijn indices at or beyond `Γ.length` have zero free occurrences in `t`. -/
theorem LLTyping.occ_eq_zero_of_ge_length {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) {i : ℕ} (hi : Γ.length ≤ i) : occ i t = 0 := by
  induction h generalizing i with
  | const => exact occ_const i _
  | var Γ' _ =>
    exact occ_var_of_ne (by simp only [List.length_append, List.length_singleton] at hi; omega)
  | @weak1 Γ' _ j _ _ _ ih =>
    cases i with
    | zero => simp only [List.length_append, List.length_singleton] at hi; omega
    | succ k =>
      have h0 : occ k (.var j : Term C) = 0 :=
        ih (by simp only [List.length_append, List.length_singleton] at hi; omega)
      have hkj : k ≠ j := fun hEq ↦ by subst hEq; rw [occ_var_self] at h0; omega
      exact occ_var_of_ne (fun hEq ↦ hkj (Nat.succ.inj hEq))
  | @weak2 Γ' _ j _ _ ih =>
    cases i with
    | zero => simp only [List.length_append, List.length_singleton] at hi; omega
    | succ k =>
      have h0 : occ k (.var j : Term C) = 0 :=
        ih (by simp only [List.length_append, List.length_singleton] at hi; omega)
      have hkj : k ≠ j := fun hEq ↦ by subst hEq; rw [occ_var_self] at h0; omega
      exact occ_var_of_ne (fun hEq ↦ hkj (Nat.succ.inj hEq))
  | app h₁ _ ih₁ ih₂ =>
    simp [ih₁ hi, ih₂ (h₁.length_eq ▸ hi)]
  | abs _ ih =>
    rw [occ_abs]
    exact ih (by simp only [List.length_append, List.length_singleton]; omega)

/-- Every free de Bruijn index of an `LLTyping`-typed term `t` is strictly bounded by `Γ.length`. -/
theorem LLTyping.lt_length_of_mem_fv {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) {i : ℕ} (hi : i ∈ fv t) : i < Γ.length := by
  rw [mem_fv_iff] at hi
  by_contra hge
  exact hi (h.occ_eq_zero_of_ge_length (Nat.le_of_not_lt hge))

/-! ### Soundness: quasi-linearity and simple typing -/

/-- Every $\lambda$-term typable in `LLTyping` is quasi-linear. -/
theorem LLTyping.isQuasiLinear {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A} (h : LLTyping τ Γ t α Δ) :
    IsQuasiLinear t := by
  induction h with
  | const _ c => exact isQuasiLinear_const c
  | var _ _ => exact isQuasiLinear_var 0
  | @weak1 _ _ i _ _ _ _ => exact isQuasiLinear_var (i + 1)
  | @weak2 _ _ i _ _ _ => exact isQuasiLinear_var (i + 1)
  | @app Γ' Θ' Δ' t₁ t₂ _ _ h₁ h₂ ih₁ ih₂ =>
    rw [isQuasiLinear_app_iff]
    refine ⟨ih₁, ih₂, Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_⟩
    have hi : i < Γ'.length := h₁.lt_length_of_mem_fv hi₁
    rw [mem_fv_iff] at hi₁ hi₂
    rcases h₁.occ_cases hi with ⟨_, _, hΘbot, _⟩ | ⟨_, _, hocc₁⟩
    · have hiΘ : i < Θ'.length := h₁.length_eq.symm ▸ hi
      rcases h₂.occ_cases hiΘ with ⟨_, hΘty, _, _⟩ | ⟨_, _, hocc₂⟩
      · simp [hΘbot] at hΘty
      · exact hi₂ hocc₂
    · exact hi₁ hocc₁
  | @abs Γ' Δ' t₁ α' _ h₁ ih =>
    rw [isQuasiLinear_abs_iff]
    exact ⟨ih, h₁.occ_eq_one_of_envGet_ty_bot (envGet_snoc_zero Γ' (.ty α'))
      (envGet_snoc_zero Δ' .bot)⟩

/-- Any `LLTyping` derivation lifts to a simple typing derivation `STTyping τ Θ t α` over every
simple environment `Θ` satisfying `Γ ⊑ Θ`. -/
theorem LLTyping.stTyping_of_fenvLE {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) {Θ : Env A} (hΘ : FEnvLE Γ (envToFEnv Θ)) :
    STTyping τ Θ t α := by
  induction h generalizing Θ with
  | const _ c => exact .const Θ c
  | var _ α' =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ', β, rfl⟩
    · have hlen := hΘ.length_eq
      simp at hlen
    · rw [List.concat_eq_append] at hΘ ⊢
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff] at hΘ
      cases ty_qtyLE_iff.mp hΘ.2
      exact .var Θ' α'
  | weak1 _ _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ', γ, rfl⟩
    · have hlen := hΘ.length_eq
      simp at hlen
    · rw [List.concat_eq_append] at hΘ ⊢
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff] at hΘ
      exact .weak γ (ih hΘ.1)
  | weak2 _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ', γ, rfl⟩
    · have hlen := hΘ.length_eq
      simp at hlen
    · rw [List.concat_eq_append] at hΘ ⊢
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff] at hΘ
      exact .weak γ (ih hΘ.1)
  | app h₁ _ ih₁ ih₂ =>
    exact .app (ih₁ hΘ) (ih₂ (fenvLE_trans h₁.fenvLE hΘ))
  | abs _ ih =>
    refine .abs (ih ?_)
    rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff]
    exact ⟨hΘ, qtyLE_refl _⟩

private lemma exists_env_fenvLE {A : Type*} (defaultTy : Ty A) (Γ : FEnv A) :
    ∃ Θ : Env A, FEnvLE Γ (envToFEnv Θ) := by
  induction Γ with
  | nil => exact ⟨[], fenvLE_refl []⟩
  | cons ψ _ ih =>
    rcases ih with ⟨Θ, hΘ⟩
    cases ψ with
    | bot => exact ⟨defaultTy :: Θ, fenvLE_cons_iff.mpr ⟨bot_qtyLE _, hΘ⟩⟩
    | ty β => exact ⟨β :: Θ, fenvLE_cons_iff.mpr ⟨qtyLE_refl _, hΘ⟩⟩

/-- Every `LLTyping` derivation admits an extending simple environment `Θ` (`Γ ⊑ Θ`) in which `t`
has simple type `α`. -/
theorem LLTyping.exists_stTyping {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A} (h : LLTyping τ Γ t α Δ) :
    ∃ Θ : Env A, FEnvLE Γ (envToFEnv Θ) ∧ STTyping τ Θ t α := by
  rcases exists_env_fenvLE α Γ with ⟨Θ, hΘ⟩
  exact ⟨Θ, hΘ, h.stTyping_of_fenvLE hΘ⟩

/-! ### Compatibility and completeness for quasi-linear simply typed terms -/

/-- A fragmentary environment `Γ` is compatible with a $\lambda$-term `t` when every free de Bruijn
index `i ∈ fv t` lies within `Γ` (`i < Γ.length`) and has a non-`⊥` declaration (`Γ(i) ≠ ⊥`). -/
def IsCompatible {C A : Type*} (Γ : FEnv A) (t : Term C) : Prop :=
  ∀ i ∈ fv t, i < Γ.length ∧ envGet Γ i ≠ some .bot

/-- Unfolding characterization of `IsCompatible`. -/
lemma isCompatible_def {C A : Type*} (Γ : FEnv A) (t : Term C) :
    IsCompatible Γ t ↔ ∀ i ∈ fv t, i < Γ.length ∧ envGet Γ i ≠ some .bot :=
  Iff.rfl

/-- Strengthened completeness of `LLTyping`: if `⊢_st Γ ↣ t : α`, `t` is quasi-linear, and `Θ` is
compatible with `t` and satisfies `Θ ⊑ Γ`, then there exists `Δ` with `⊢_ll Θ ↣ t : α | Δ`. -/
theorem exists_llTyping_of_stTyping_of_isCompatible {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {Θ : FEnv A} {t : Term C} {α : Ty A}
    (hst : STTyping τ Γ t α) (hq : IsQuasiLinear t)
    (hcomp : IsCompatible Θ t) (hle : FEnvLE Θ (envToFEnv Γ)) :
    ∃ Δ : FEnv A, LLTyping τ Θ t α Δ := by
  induction hst generalizing Θ with
  | const _ c =>
    exact ⟨Θ, .const Θ c⟩
  | var Γ' α' =>
    have hle' : FEnvLE Θ (envToFEnv Γ' ++ [.ty α']) := by simpa [envToFEnv_append] using hle
    rcases hle'.split_append with ⟨Θ₁, Θ₂, rfl, _, hlen₂, _, hle₂⟩
    rcases List.length_eq_one_iff.mp hlen₂ with ⟨ω, rfl⟩
    rcases (qtyLE_def _ _).mp (fenvLE_cons_iff.mp hle₂).1 with rfl | rfl
    · exfalso
      exact (hcomp 0 (by simp)).2 (envGet_snoc_zero Θ₁ .bot)
    · exact ⟨Θ₁ ++ [.bot], .var Θ₁ α'⟩
  | @weak Γ' i α' β _ ih =>
    have hle' : FEnvLE Θ (envToFEnv Γ' ++ [.ty β]) := by simpa [envToFEnv_append] using hle
    rcases hle'.split_append with ⟨Θ₁, Θ₂, rfl, _, hlen₂, hle₁, _⟩
    rcases List.length_eq_one_iff.mp hlen₂ with ⟨ω, rfl⟩
    have hcomp₁ : IsCompatible Θ₁ (.var i : Term C) := by
      intro j hj
      rw [fv_var, Set.mem_singleton_iff] at hj
      subst hj
      rcases hcomp (j + 1) (by simp) with ⟨hlt, hne⟩
      simp only [List.length_append, List.length_singleton, envGet_snoc_succ] at hlt hne
      exact ⟨by omega, hne⟩
    rcases ih (isQuasiLinear_var i) hcomp₁ hle₁ with ⟨Δ₁, hll₁⟩
    exact ⟨Δ₁ ++ [ω], hll₁.weak ω⟩
  | @app Γ' t₁ t₂ β α' _ _ ih₁ ih₂ =>
    rcases isQuasiLinear_app_iff.mp hq with ⟨hq₁, hq₂, hdisj⟩
    have hcomp₁ : IsCompatible Θ t₁ := fun i hi ↦ hcomp i (by simp [hi])
    rcases ih₁ hq₁ hcomp₁ hle with ⟨Λ, hll₁⟩
    have hleΛ : FEnvLE Λ (envToFEnv Γ') := fenvLE_trans hll₁.fenvLE hle
    have hcomp₂ : IsCompatible Λ t₂ := by
      intro i hi₂
      rcases hcomp i (by simp [hi₂]) with ⟨hiΘ, hΘne⟩
      have hi₁ : i ∉ fv t₁ := Set.disjoint_right.mp hdisj hi₂
      have hocc₁ : occ i t₁ = 0 := occ_eq_zero_iff_notMem_fv.mpr hi₁
      rcases hll₁.occ_cases hiΘ with ⟨_, _, _, h1⟩ | ⟨_, heq, _⟩
      · omega
      · exact ⟨hll₁.length_eq ▸ hiΘ, heq ▸ hΘne⟩
    rcases ih₂ hq₂ hcomp₂ hleΛ with ⟨Δ, hll₂⟩
    exact ⟨Δ, .app hll₁ hll₂⟩
  | @abs Γ' t₁ α₁ α₂ _ ih =>
    rcases isQuasiLinear_abs_iff.mp hq with ⟨hq₁, hocc0⟩
    have hle' : FEnvLE (Θ ++ [.ty α₁]) (envToFEnv (Γ' ++ [α₁])) := by
      rw [envToFEnv_append, envToFEnv_cons, envToFEnv_nil, fenvLE_snoc_iff]
      exact ⟨hle, qtyLE_refl _⟩
    have hcomp' : IsCompatible (Θ ++ [.ty α₁]) t₁ := by
      intro i hi
      cases i with
      | zero => exact ⟨by simp, by simp⟩
      | succ j =>
        rcases hcomp j (mem_fv_abs_iff.mpr hi) with ⟨hj, hne⟩
        exact ⟨by simp only [List.length_append, List.length_singleton]; omega,
          by simpa using hne⟩
    rcases ih hq₁ hcomp' hle' with ⟨Ξ, hll₁⟩
    rcases hll₁.fenvLE.split_append with ⟨Δ, Ξ₂, rfl, _, hlen₂, _, _⟩
    rcases List.length_eq_one_iff.mp hlen₂ with ⟨ω, rfl⟩
    rcases hll₁.occ_cases (i := 0) (by simp) with ⟨_, _, hbot, _⟩ | ⟨_, _, h0⟩
    · simp only [envGet_snoc_zero, Option.some.injEq] at hbot
      subst hbot
      exact ⟨Δ, .abs hll₁⟩
    · omega

/-- Completeness of `LLTyping` for quasi-linear simply typed $\lambda$-terms: if
`⊢_st Γ ↣ t : α` and `t` is quasi-linear, then `⊢_ll Γ ↣ t : α | Δ` holds for some `Δ`. -/
theorem exists_llTyping_of_stTyping {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t : Term C} {α : Ty A}
    (hst : STTyping τ Γ t α) (hq : IsQuasiLinear t) :
    ∃ Δ : FEnv A, LLTyping τ (envToFEnv Γ) t α Δ := by
  refine exists_llTyping_of_stTyping_of_isCompatible hst hq ?_ (fenvLE_refl _)
  intro i hi
  have hiΓ : i < Γ.length := hst.lt_length_of_mem_fv hi
  rcases exists_envGet_eq_some_of_lt_length hiΓ with ⟨β, hβ⟩
  exact ⟨by simpa using hiΓ, by simp [hβ]⟩

/-! ### Environment minimality and characterization of linear simply typed terms -/

/-- Literal unguarded environment-minimality predicate from the source text, requiring
`(Γ.length : ℤ) - 1 ∈ (Nat.cast : ℕ → ℤ) '' fv t` and `∀ i ∈ fv t, i < Γ.length`. -/
def IsMinimalEnvLiteral {C A : Type*} (Γ : Env A) (t : Term C) : Prop :=
  ((Γ.length : ℤ) - 1 ∈ (Nat.cast : ℕ → ℤ) '' fv t) ∧ ∀ i ∈ fv t, i < Γ.length

/-- Environment minimality of `Γ` with respect to `t`, guarding the top-index occupancy condition
`Γ.length - 1 ∈ fv t` by `0 < Γ.length` so that the empty environment is minimal for closed
$\lambda$-terms. -/
def IsMinimalEnv {C A : Type*} (Γ : Env A) (t : Term C) : Prop :=
  (0 < Γ.length → Γ.length - 1 ∈ fv t) ∧ ∀ i ∈ fv t, i < Γ.length

/-- Unfolding characterization of `IsMinimalEnvLiteral`. -/
lemma isMinimalEnvLiteral_def {C A : Type*} (Γ : Env A) (t : Term C) :
    IsMinimalEnvLiteral Γ t ↔
      ((Γ.length : ℤ) - 1 ∈ (Nat.cast : ℕ → ℤ) '' fv t) ∧ ∀ i ∈ fv t, i < Γ.length :=
  Iff.rfl

/-- Unfolding characterization of `IsMinimalEnv`. -/
lemma isMinimalEnv_def {C A : Type*} (Γ : Env A) (t : Term C) :
    IsMinimalEnv Γ t ↔
      (0 < Γ.length → Γ.length - 1 ∈ fv t) ∧ ∀ i ∈ fv t, i < Γ.length :=
  Iff.rfl

/-- `IsMinimalEnvLiteral Γ t` holds if and only if `Γ` has positive length `m + 1` with `m ∈ fv t`
and all free indices of `t` are strictly bounded by `Γ.length`. -/
lemma isMinimalEnvLiteral_iff_exists_pred {C A : Type*} {Γ : Env A} {t : Term C} :
    IsMinimalEnvLiteral Γ t ↔
      (∃ m, Γ.length = m + 1 ∧ m ∈ fv t) ∧ ∀ i ∈ fv t, i < Γ.length := by
  rw [isMinimalEnvLiteral_def, Set.mem_image]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨m, hm, hEq⟩
    exact ⟨m, by omega, hm⟩
  · rintro ⟨m, hlen, hm⟩
    exact ⟨m, hm, by omega⟩

/-- On every nonempty environment `Γ ≠ []`, `IsMinimalEnv` and `IsMinimalEnvLiteral` coincide. -/
lemma isMinimalEnv_iff_isMinimalEnvLiteral_of_ne_nil {C A : Type*} {Γ : Env A} {t : Term C}
    (hΓ : Γ ≠ []) : IsMinimalEnv Γ t ↔ IsMinimalEnvLiteral Γ t := by
  have hpos : 0 < Γ.length := List.length_pos_iff.mpr hΓ
  rw [isMinimalEnv_def, isMinimalEnvLiteral_iff_exists_pred]
  refine and_congr_left' ⟨fun h ↦ ⟨Γ.length - 1, by omega, h hpos⟩, ?_⟩
  rintro ⟨m, hlen, hm⟩ _
  simpa [hlen] using hm

/-- Empty-environment boundary witness: for the closed linear identity `(λ 0)` and type `a → a` in
`Γ = []`, `⊢_ll [] ↣ (λ 0) : a → a | minEnv 0`, `minEnv 0` is minimal, `(λ 0)` is linear, and
`⊢_st [] ↣ (λ 0) : a → a`, whereas the unguarded predicate `IsMinimalEnvLiteral [] (λ 0)` fails. -/
theorem llTyping_nil_id_not_isMinimalEnvLiteral {C A : Type*} (τ : C → Ty A) (a : A) :
    LLTyping τ (envToFEnv ([] : Env A)) (.abs (.var 0)) (.arr (.atom a) (.atom a)) (minEnv 0) ∧
      IsMinEnv (minEnv 0 : FEnv A) ∧
      IsLinear (.abs (.var 0) : Term C) ∧
      STTyping τ ([] : Env A) (.abs (.var 0)) (.arr (.atom a) (.atom a)) ∧
      ¬ IsMinimalEnvLiteral ([] : Env A) (.abs (.var 0) : Term C) := by
  refine ⟨?_, isMinEnv_minEnv 0, ?_, .abs (.var [] (.atom a)), ?_⟩
  · simpa using LLTyping.abs (LLTyping.var [] (.atom a))
  · rw [isLinear_iff_isQuasiLinear_and]
    refine ⟨isQuasiLinear_abs_iff.mpr ⟨isQuasiLinear_var 0, occ_var_self 0⟩, ?_⟩
    intro i _ hi _
    rw [mem_fv_abs_iff, fv_var, Set.mem_singleton_iff] at hi
    omega
  · rw [isMinimalEnvLiteral_iff_exists_pred]
    rintro ⟨⟨m, hlen, _⟩, _⟩
    simp at hlen

/-- Characterization of linear simply typed $\lambda$-terms via `LLTyping` with minimal output
environment: `⊢_ll Γ ↣ t : α | minEnv Γ.length` holds if and only if `t` is linear, `Γ` is minimal
with respect to `t` (`IsMinimalEnv Γ t`), and `⊢_st Γ ↣ t : α`. -/
theorem llTyping_minEnv_iff {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t : Term C} {α : Ty A} :
    LLTyping τ (envToFEnv Γ) t α (minEnv Γ.length) ↔
      IsLinear t ∧ IsMinimalEnv Γ t ∧ STTyping τ Γ t α := by
  constructor
  · intro h
    have hfv : ∀ {i : ℕ}, i < Γ.length → i ∈ fv t := by
      intro i hi
      rcases exists_envGet_eq_some_of_lt_length hi with ⟨β, hβ⟩
      have hocc : occ i t = 1 :=
        h.occ_eq_one_of_envGet_ty_bot (β := β) (by simp [hβ]) (by simp [hi])
      rw [mem_fv_iff, hocc]
      decide
    have hlt : ∀ i ∈ fv t, i < Γ.length := fun i hi ↦ by
      simpa using h.lt_length_of_mem_fv hi
    refine ⟨?_, ?_, h.stTyping_of_fenvLE (fenvLE_refl _)⟩
    · rw [isLinear_iff_isQuasiLinear_and]
      exact ⟨h.isQuasiLinear, fun i j hi hji ↦ hfv (Nat.lt_trans hji (hlt i hi))⟩
    · exact ⟨fun hpos ↦ hfv (by omega), hlt⟩
  · rintro ⟨hlin, hmin, hst⟩
    rcases exists_llTyping_of_stTyping hst hlin.isQuasiLinear with ⟨Δ, hll⟩
    have hlenΔ : Δ.length = Γ.length := by simpa using hll.length_eq
    have hEq : Δ = minEnv Γ.length := by
      refine ext_envGet (by simp [hlenΔ]) fun i hi ↦ ?_
      have hiΓ : i < Γ.length := hlenΔ ▸ hi
      have htop : Γ.length - 1 ∈ fv t := hmin.1 (Nat.zero_lt_of_lt hiΓ)
      have hifv : i ∈ fv t := by
        by_cases htopEq : i = Γ.length - 1
        · rwa [htopEq]
        · exact ((isLinear_iff_isQuasiLinear_and t).mp hlin).2 (Γ.length - 1) i htop (by omega)
      rw [mem_fv_iff] at hifv
      rcases hll.occ_cases (i := i) (by simpa using hiΓ) with ⟨_, _, hΔi, _⟩ | ⟨_, _, h0⟩
      · simpa [hiΓ] using hΔi
      · exact absurd h0 hifv
    exact hEq ▸ hll

/-- Existential minimal-output-environment form of the characterization of linear simply typed
$\lambda$-terms. -/
theorem exists_llTyping_isMinEnv_iff {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t : Term C} {α : Ty A} :
    (∃ Δ : FEnv A, IsMinEnv Δ ∧ LLTyping τ (envToFEnv Γ) t α Δ) ↔
      IsLinear t ∧ IsMinimalEnv Γ t ∧ STTyping τ Γ t α := by
  rw [← llTyping_minEnv_iff]
  constructor
  · rintro ⟨Δ, hminΔ, hll⟩
    have hlen : Δ.length = Γ.length := by simpa using hll.length_eq
    rwa [isMinEnv_iff_eq_minEnv.mp hminΔ, hlen] at hll
  · exact fun hll ↦ ⟨minEnv Γ.length, isMinEnv_minEnv Γ.length, hll⟩

/-- Literal unguarded characterization of linear simply typed $\lambda$-terms for nonempty
environments `Γ ≠ []`. -/
theorem llTyping_minEnv_iff_isMinimalEnvLiteral_of_ne_nil {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t : Term C} {α : Ty A} (hΓ : Γ ≠ []) :
    LLTyping τ (envToFEnv Γ) t α (minEnv Γ.length) ↔
      IsLinear t ∧ IsMinimalEnvLiteral Γ t ∧ STTyping τ Γ t α := by
  rw [llTyping_minEnv_iff, isMinimalEnv_iff_isMinimalEnvLiteral_of_ne_nil hΓ]

/-! ### Preservation of environment arithmetic under `⊑` and `LLTyping` -/

/-- If `Δ ⊑ Γ` and `Γ + Θ` is defined, then `Δ + Θ` is defined. -/
theorem fenvAdd_isSome_of_fenvLE {A : Type*} {Γ Δ Θ : FEnv A}
    (h : FEnvLE Δ Γ) (hadd : (fenvAdd Γ Θ).isSome) : (fenvAdd Δ Θ).isSome := by
  rw [fenvLE_iff_forall₂] at h
  induction h generalizing Θ with
  | nil =>
    rcases Option.isSome_iff_exists.mp hadd with ⟨Ξ, hΞ⟩
    cases Θ with
    | nil => simp
    | cons _ _ => simp at hΞ
  | @cons ψ ω Δ' Γ' hψω _ ih =>
    rcases Option.isSome_iff_exists.mp hadd with ⟨Ξ, hΞ⟩
    cases Θ with
    | nil => simp at hΞ
    | cons χ Θ' =>
      rcases fenvAdd_cons_cons_eq_some_iff.mp hΞ with ⟨ρ, Ξ', hqadd, hadd', _⟩
      have hadd'' : (fenvAdd Γ' Θ').isSome := by simp [hadd']
      rcases Option.isSome_iff_exists.mp (ih hadd'') with ⟨Φ, hΦ⟩
      rcases (qtyLE_def _ _).mp hψω with rfl | rfl
      · simp [fenvAdd_cons_cons, hΦ]
      · simp [fenvAdd_cons_cons, hqadd, hΦ]

/-- If `Δ ⊑ Γ` and `Θ - Γ` is defined, then `Θ - Δ` is defined. -/
theorem fenvSub_isSome_of_fenvLE {A : Type*} {Γ Δ Θ : FEnv A}
    (h : FEnvLE Δ Γ) (hsub : (fenvSub Θ Γ).isSome) : (fenvSub Θ Δ).isSome :=
  (fenvSub_isSome_iff Θ Δ).mpr (fenvLE_trans h ((fenvSub_isSome_iff Θ Γ).mp hsub))

/-- Adding a disjoint fragmentary environment `Θ` to the input of `LLTyping τ Γ t α Δ` adds `Θ` to
the output `Δ` and preserves the typing derivation. -/
theorem LLTyping.fenvAdd {C A : Type*} {τ : C → Ty A} {Γ Δ Θ Γ' : FEnv A}
    {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) (hadd : Papers.arxiv_2607_20181.fenvAdd Γ Θ = some Γ') :
    ∃ Δ' : FEnv A,
      Papers.arxiv_2607_20181.fenvAdd Δ Θ = some Δ' ∧ LLTyping τ Γ' t α Δ' := by
  induction h generalizing Θ Γ' with
  | const _ c =>
    exact ⟨Γ', hadd, .const Γ' c⟩
  | var Γ₀ α' =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvAdd_eq_some hadd).1
      simp at hlen
    · rw [List.concat_eq_append, fenvAdd_snoc_snoc] at hadd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hadd
      rcases hadd with ⟨Γ₀', hΓ₀', χ, hqadd, rfl⟩
      rcases qtyAdd_eq_some_iff.mp hqadd with ⟨hbot, _⟩ | ⟨rfl, rfl⟩
      · simp at hbot
      · refine ⟨Γ₀' ++ [.bot], ?_, .var Γ₀' α'⟩
        rw [List.concat_eq_append, fenvAdd_snoc_snoc]
        simp [hΓ₀']
  | weak1 β _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvAdd_eq_some hadd).1
      simp at hlen
    · rw [List.concat_eq_append, fenvAdd_snoc_snoc] at hadd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hadd
      rcases hadd with ⟨Γ₀', hΓ₀', χ, hqadd, rfl⟩
      rcases ih hΓ₀' with ⟨Δ₀', hΔ₀', hll'⟩
      refine ⟨Δ₀' ++ [χ], ?_, hll'.weak χ⟩
      rw [List.concat_eq_append, fenvAdd_snoc_snoc]
      simp [hΔ₀', hqadd]
  | weak2 _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvAdd_eq_some hadd).1
      simp at hlen
    · rw [List.concat_eq_append, fenvAdd_snoc_snoc] at hadd
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hadd
      rcases hadd with ⟨Γ₀', hΓ₀', χ, hqadd, rfl⟩
      rcases ih hΓ₀' with ⟨Δ₀', hΔ₀', hll'⟩
      refine ⟨Δ₀' ++ [χ], ?_, hll'.weak χ⟩
      rw [List.concat_eq_append, fenvAdd_snoc_snoc]
      simp [hΔ₀', hqadd]
  | app _ _ ih₁ ih₂ =>
    rcases ih₁ hadd with ⟨Δ', hΔ', hll₁'⟩
    rcases ih₂ hΔ' with ⟨Θ', hΘ', hll₂'⟩
    exact ⟨Θ', hΘ', .app hll₁' hll₂'⟩
  | @abs Γ₀ Δ₀ t₁ α₁ α₂ _ ih =>
    have hadd' :
        Papers.arxiv_2607_20181.fenvAdd (Γ₀ ++ [.ty α₁]) (Θ ++ [.bot]) =
          some (Γ' ++ [.ty α₁]) := by
      rw [fenvAdd_snoc_snoc]
      simp [hadd]
    rcases ih hadd' with ⟨Ξ', hΞ', hll₁'⟩
    rw [fenvAdd_snoc_snoc] at hΞ'
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, qtyAdd_bot_left,
      Option.some.injEq] at hΞ'
    rcases hΞ' with ⟨Δ', hΔ', _, rfl, rfl⟩
    exact ⟨Δ', hΔ', .abs hll₁'⟩

/-- Definedness-predicate form of `LLTyping.fenvAdd`: if `Γ + Θ` is defined, then `Δ + Θ` is
defined and `⊢_ll (Γ + Θ) ↣ t : α | (Δ + Θ)`. -/
theorem LLTyping.fenvAdd_isSome_and_llTyping {C A : Type*} {τ : C → Ty A}
    {Γ Δ Θ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) (hadd : (Papers.arxiv_2607_20181.fenvAdd Γ Θ).isSome) :
    (Papers.arxiv_2607_20181.fenvAdd Δ Θ).isSome ∧
      ∃ Γ' Δ' : FEnv A,
        Papers.arxiv_2607_20181.fenvAdd Γ Θ = some Γ' ∧
          Papers.arxiv_2607_20181.fenvAdd Δ Θ = some Δ' ∧
          LLTyping τ Γ' t α Δ' := by
  rcases Option.isSome_iff_exists.mp hadd with ⟨Γ', hΓ'⟩
  rcases h.fenvAdd hΓ' with ⟨Δ', hΔ', hll'⟩
  exact ⟨by simp [hΔ'], Γ', Δ', hΓ', hΔ', hll'⟩

/-- Subtracting a fragmentary environment `Θ` from the output of `LLTyping τ Γ t α Δ` subtracts `Θ`
from the input `Γ` and preserves the typing derivation. -/
theorem LLTyping.fenvSub {C A : Type*} {τ : C → Ty A} {Γ Δ Θ Δ' : FEnv A}
    {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) (hsub : Papers.arxiv_2607_20181.fenvSub Δ Θ = some Δ') :
    ∃ Γ' : FEnv A,
      Papers.arxiv_2607_20181.fenvSub Γ Θ = some Γ' ∧ LLTyping τ Γ' t α Δ' := by
  induction h generalizing Θ Δ' with
  | const _ c =>
    exact ⟨Δ', hsub, .const Δ' c⟩
  | var Γ₀ α' =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvSub_eq_some hsub).1
      simp at hlen
    · rw [List.concat_eq_append, fenvSub_snoc_snoc] at hsub
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨Γ₀', hΓ₀', χ, hqsub, rfl⟩
      rcases qtySub_eq_some_iff.mp hqsub with ⟨rfl, rfl⟩ | ⟨hEq, rfl⟩
      · refine ⟨Γ₀' ++ [.ty α'], ?_, .var Γ₀' α'⟩
        rw [List.concat_eq_append, fenvSub_snoc_snoc]
        simp [hΓ₀']
      · subst hEq
        refine ⟨Γ₀' ++ [.ty α'], ?_, .var Γ₀' α'⟩
        rw [List.concat_eq_append, fenvSub_snoc_snoc]
        simp [hΓ₀']
  | weak1 β _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvSub_eq_some hsub).1
      simp at hlen
    · rw [List.concat_eq_append, fenvSub_snoc_snoc] at hsub
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨Δ₀', hΔ₀', χ, hqsub, rfl⟩
      rcases ih hΔ₀' with ⟨Γ₀', hΓ₀', hll'⟩
      refine ⟨Γ₀' ++ [χ], ?_, hll'.weak χ⟩
      rw [List.concat_eq_append, fenvSub_snoc_snoc]
      simp [hΓ₀', hqsub]
  | weak2 _ ih =>
    rcases List.eq_nil_or_concat Θ with rfl | ⟨Θ₀, ω, rfl⟩
    · have hlen := (length_of_fenvSub_eq_some hsub).1
      simp at hlen
    · rw [List.concat_eq_append, fenvSub_snoc_snoc] at hsub
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
      rcases hsub with ⟨Δ₀', hΔ₀', χ, hqsub, rfl⟩
      rcases ih hΔ₀' with ⟨Γ₀', hΓ₀', hll'⟩
      refine ⟨Γ₀' ++ [χ], ?_, hll'.weak χ⟩
      rw [List.concat_eq_append, fenvSub_snoc_snoc]
      simp [hΓ₀', hqsub]
  | app _ _ ih₁ ih₂ =>
    rcases ih₂ hsub with ⟨M', hM', hll₂'⟩
    rcases ih₁ hM' with ⟨Γ', hΓ', hll₁'⟩
    exact ⟨Γ', hΓ', .app hll₁' hll₂'⟩
  | @abs Γ₀ Δ₀ t₁ α₁ α₂ _ ih =>
    have hsub' :
        Papers.arxiv_2607_20181.fenvSub (Δ₀ ++ [.bot]) (Θ ++ [.bot]) =
          some (Δ' ++ [.bot]) := by
      rw [fenvSub_snoc_snoc]
      simp [hsub]
    rcases ih hsub' with ⟨Ξ', hΞ', hll₁'⟩
    rw [fenvSub_snoc_snoc] at hΞ'
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, qtySub_bot_right,
      Option.some.injEq] at hΞ'
    rcases hΞ' with ⟨Γ', hΓ', _, rfl, rfl⟩
    exact ⟨Γ', hΓ', .abs hll₁'⟩

/-- Definedness-predicate form of `LLTyping.fenvSub`: if `Δ - Θ` is defined, then `Γ - Θ` is
defined and `⊢_ll (Γ - Θ) ↣ t : α | (Δ - Θ)`. -/
theorem LLTyping.fenvSub_isSome_and_llTyping {C A : Type*} {τ : C → Ty A}
    {Γ Δ Θ : FEnv A} {t : Term C} {α : Ty A}
    (h : LLTyping τ Γ t α Δ) (hsub : (Papers.arxiv_2607_20181.fenvSub Δ Θ).isSome) :
    (Papers.arxiv_2607_20181.fenvSub Γ Θ).isSome ∧
      ∃ Γ' Δ' : FEnv A,
        Papers.arxiv_2607_20181.fenvSub Γ Θ = some Γ' ∧
          Papers.arxiv_2607_20181.fenvSub Δ Θ = some Δ' ∧
          LLTyping τ Γ' t α Δ' := by
  rcases Option.isSome_iff_exists.mp hsub with ⟨Δ', hΔ'⟩
  rcases h.fenvSub hΔ' with ⟨Γ', hΓ', hll'⟩
  exact ⟨by simp [hΓ'], Γ', Δ', hΓ', hΔ', hll'⟩

/-- Nonempty-environment benchmark: in `[α → β]`, the η-expanded term `(λ (1 0))` satisfies
`IsMinimalEnvLiteral`, `IsMinimalEnv`, `IsCompatible`, and `LLTyping` with output `minEnv 1`. -/
theorem llTyping_abs_app_var_one_zero {C A : Type*} (τ : C → Ty A) (α β : Ty A) :
    IsMinimalEnvLiteral [.arr α β] (.abs (.app (.var 1) (.var 0)) : Term C) ∧
      IsMinimalEnv [.arr α β] (.abs (.app (.var 1) (.var 0)) : Term C) ∧
      IsCompatible (envToFEnv [.arr α β]) (.abs (.app (.var 1) (.var 0)) : Term C) ∧
      LLTyping τ (envToFEnv [.arr α β]) (.abs (.app (.var 1) (.var 0))) (.arr α β) (minEnv 1) := by
  have hmin : IsMinimalEnv [.arr α β] (.abs (.app (.var 1) (.var 0)) : Term C) := by
    refine ⟨fun _ ↦ by simp, fun i hi ↦ ?_⟩
    simp only [mem_fv_abs_iff, fv_app, fv_var, Set.mem_union, Set.mem_singleton_iff] at hi
    simp only [List.length_singleton]
    omega
  have hminLit : IsMinimalEnvLiteral [.arr α β] (.abs (.app (.var 1) (.var 0)) : Term C) :=
    (isMinimalEnv_iff_isMinimalEnvLiteral_of_ne_nil (by simp)).mp hmin
  have hcomp : IsCompatible (envToFEnv [.arr α β]) (.abs (.app (.var 1) (.var 0)) : Term C) := by
    intro i hi
    have hi0 : i = 0 := by
      simp only [mem_fv_abs_iff, fv_app, fv_var, Set.mem_union, Set.mem_singleton_iff] at hi
      omega
    subst hi0
    simp
  have hll :
      LLTyping τ (envToFEnv [.arr α β]) (.abs (.app (.var 1) (.var 0))) (.arr α β) (minEnv 1) :=
    llTyping_minEnv_iff.mpr
      ⟨isLinear_abs_app_var_one_zero, hmin, stTyping_abs_app_var_one_zero τ α β⟩
  exact ⟨hminLit, hmin, hcomp, hll⟩

end Papers.arxiv_2607_20181
