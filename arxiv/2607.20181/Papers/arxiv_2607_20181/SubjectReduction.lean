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

public import Papers.arxiv_2607_20181.LinearTyping
public import Papers.arxiv_2607_20181.Reduction

/-!
# Substitution Lemmas and Subject Reduction for the Linear Lambda-Calculus

This module formalizes under standard Lean axioms the de Bruijn lifting and substitution lemmas
and the subject reduction theorem for the resource-threading linear typing system
`⊢_ll Γ ↣ t : α | Δ`, together with multi-step $\beta$-reduction corollaries for linear simply
typed $\lambda$-terms and a concrete multi-step $\beta$-reduction benchmark on the composition
combinator.

## Main declarations

* `Papers.arxiv_2607_20181.LLTyping.subst_unused`: substitution of an arbitrary term at an
  unconsumed fragmentary-environment entry `ω` removes `ω` and preserves `LLTyping`.
* `Papers.arxiv_2607_20181.LLTyping.lift_insert` and
  `Papers.arxiv_2607_20181.LLTyping.lift_append_right`: inserting a fragmentary environment `Θ`
  of length `k` at suffix depth `i` (or appending `Θ` on the right at depth `0`) preserves
  `LLTyping` under `lift t k i`.
* `Papers.arxiv_2607_20181.LLTyping.subst_consumed` and
  `Papers.arxiv_2607_20181.LLTyping.subst_zero`: linear substitution lemma replacing a consumed
  declaration `.ty β → .bot` at index `i` (or `0`) by an `LLTyping`-typed argument `u`.
* `Papers.arxiv_2607_20181.LLTyping.subject_reduction` and
  `Papers.arxiv_2607_20181.LLTyping.subject_reduction_betaReduce`: stability of `LLTyping` under
  one-step $\beta$-contraction `BetaContract` and reflexive-transitive $\beta$-reduction
  `BetaReduce`.
* `Papers.arxiv_2607_20181.isLinear_and_stTyping_of_betaReduce`,
  `Papers.arxiv_2607_20181.IsLinear.of_betaReduce_of_llTyping_minEnv`, and
  `Papers.arxiv_2607_20181.isLinear_and_isMinimalEnv_and_stTyping_of_betaReduce`: preservation of
  syntactic linearity, environment minimality, and simple typing under $\beta$-reduction.
* `Papers.arxiv_2607_20181.llTyping_compCombinator` and
  `Papers.arxiv_2607_20181.subjectReduction_compCombinator_benchmark`: resource-threading typing
  of the composition combinator and a concrete multi-step $\beta$-reduction non-vacuity benchmark
  over three distinct atomic types with both consumed and unconsumed fragmentary declarations.

## Source correspondence

Formalizes Section 6 of `LSFA9.tex` (lines 969–1279):
* Lemma 8 (`\label{lemma:l3}`, lines 988–1056): `LLTyping.subst_unused`.
* Lemma 9 (`\label{lemma:philippe}`, lines 1060–1135): `LLTyping.lift_insert` and
  `LLTyping.lift_append_right`.
* Lemma 10 (`\label{lemma:sr}`, lines 1139–1244): `LLTyping.subst_consumed` and
  `LLTyping.subst_zero`.
* Proposition 7 (lines 1248–1278) and reflexive-transitive subject reduction (lines 967–978):
  `LLTyping.subject_reduction`, `LLTyping.subject_reduction_betaReduce`,
  `isLinear_and_stTyping_of_betaReduce`, `IsLinear.of_betaReduce_of_llTyping_minEnv`, and
  `isLinear_and_isMinimalEnv_and_stTyping_of_betaReduce`.
* Intended-domain joint non-vacuity benchmark: `llTyping_compCombinator` and
  `subjectReduction_compCombinator_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20181

/-! ### Private list-splitting helpers for fragmentary environments -/

private lemma append_inj_of_length_right {α : Type*} {s₁ s₂ t₁ t₂ : List α}
    (h : s₁ ++ t₁ = s₂ ++ t₂) (ht : t₁.length = t₂.length) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hlen : (s₁ ++ t₁).length = (s₂ ++ t₂).length := congrArg List.length h
  rw [List.length_append, List.length_append] at hlen
  exact List.append_inj h (by omega)

private lemma eq_append_of_append_eq_append_of_le {α : Type*} {A B C D : List α}
    (h : A ++ B = C ++ D) (hle : D.length ≤ B.length) :
    ∃ B₁ : List α, B = B₁ ++ D ∧ C = A ++ B₁ := by
  let k := B.length - D.length
  have hB : B = B.take k ++ B.drop k := (List.take_append_drop k B).symm
  have hdrop : (B.drop k).length = D.length := by
    rw [List.length_drop]
    omega
  have h' : (A ++ B.take k) ++ B.drop k = C ++ D := by
    simpa [List.append_assoc, ← hB] using h
  rcases append_inj_of_length_right h' hdrop with ⟨hAC, hBD⟩
  exact ⟨B.take k, by rwa [← hBD], hAC.symm⟩

private lemma split_mid_of_fenvLE {A : Type*} {Γ₁ Γ₂ Ξ : FEnv A} {ψ : QTy A} {i : ℕ}
    (hΓ₂ : Γ₂.length = i) (hle : FEnvLE Ξ (Γ₁ ++ [ψ] ++ Γ₂)) :
    ∃ Ξ₁ Ξ₂ : FEnv A, ∃ χ : QTy A,
      Ξ = Ξ₁ ++ [χ] ++ Ξ₂ ∧ Ξ₁.length = Γ₁.length ∧ Ξ₂.length = i ∧
        QTyLE χ ψ ∧ FEnvLE Ξ₁ Γ₁ ∧ FEnvLE Ξ₂ Γ₂ := by
  rcases hle.split_append with ⟨L, Ξ₂, rfl, _, hlenΞ₂, hleL, hleΞ₂⟩
  rcases hleL.split_append with ⟨Ξ₁, M, rfl, hlenΞ₁, hlenM, hleΞ₁, hleM⟩
  rw [List.length_singleton] at hlenM
  rcases List.length_eq_one_iff.mp hlenM with ⟨χ, rfl⟩
  exact ⟨Ξ₁, Ξ₂, χ, rfl, hlenΞ₁, hlenΞ₂.trans hΓ₂, (fenvLE_cons_iff.mp hleM).1, hleΞ₁, hleΞ₂⟩

/-! ### Substitution at an unconsumed declaration -/

/-- Substituting an arbitrary term `u` at index `i` for an unconsumed quasi-type entry `ω` sitting
to the left of suffixes `Γ₂` and `Δ₂` of length `i` removes `ω` and preserves `LLTyping`. -/
theorem LLTyping.subst_unused {C A : Type*} {τ : C → Ty A}
    {Γ₁ Γ₂ Δ₁ Δ₂ : FEnv A} {ω : QTy A} {t u : Term C} {α : Ty A} {i : ℕ}
    (hΓ₂ : Γ₂.length = i) (hΔ₂ : Δ₂.length = i)
    (h : LLTyping τ (Γ₁ ++ [ω] ++ Γ₂) t α (Δ₁ ++ [ω] ++ Δ₂)) :
    LLTyping τ (Γ₁ ++ Γ₂) (subst t i u) α (Δ₁ ++ Δ₂) := by
  induction t generalizing Γ₁ Γ₂ Δ₁ Δ₂ α i with
  | const c =>
    rcases llTyping_const_iff.mp h with ⟨rfl, hEq⟩
    have hEq' : Δ₁ ++ ([ω] ++ Δ₂) = Γ₁ ++ ([ω] ++ Γ₂) := by
      simpa [List.append_assoc] using hEq
    rcases append_inj_of_length_right hEq' (by simp [hΔ₂, hΓ₂]) with ⟨rfl, hωEq⟩
    cases hωEq
    exact .const _ c
  | var j =>
    rcases llTyping_var_iff.mp h with ⟨P, Ξ, hΞ, hΓEq, hΔEq⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · rw [subst_var_of_lt u hji]
      have hΓEq' : (Γ₁ ++ [ω]) ++ Γ₂ = P ++ ([.ty α] ++ Ξ) := by
        simpa [List.append_assoc] using hΓEq
      have hΔEq' : (Δ₁ ++ [ω]) ++ Δ₂ = P ++ ([.bot] ++ Ξ) := by
        simpa [List.append_assoc] using hΔEq
      rcases eq_append_of_append_eq_append_of_le hΓEq' (by simp [hΞ, hΓ₂]; omega) with
        ⟨B₁, rfl, hP₁⟩
      rcases eq_append_of_append_eq_append_of_le hΔEq' (by simp [hΞ, hΔ₂]; omega) with
        ⟨D₁, rfl, hP₂⟩
      have hlenBD : B₁.length = D₁.length := by
        simp only [List.length_append, List.length_singleton, hΞ] at hΓ₂ hΔ₂
        omega
      have hP : Γ₁ ++ ([ω] ++ B₁) = Δ₁ ++ ([ω] ++ D₁) := by
        simpa [List.append_assoc] using hP₁.symm.trans hP₂
      rcases append_inj_of_length_right hP (by simp [hlenBD]) with ⟨rfl, hωBD⟩
      cases hωBD
      exact llTyping_var_iff.mpr
        ⟨Γ₁ ++ B₁, Ξ, hΞ, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    · have hΓEq' : Γ₁ ++ ([ω] ++ Γ₂) = P ++ ([.ty α] ++ Ξ) := by
        simpa [List.append_assoc] using hΓEq
      have hΔEq' : Δ₁ ++ ([ω] ++ Δ₂) = P ++ ([.bot] ++ Ξ) := by
        simpa [List.append_assoc] using hΔEq
      rcases append_inj_of_length_right hΓEq' (by simp [hΓ₂, hΞ]) with ⟨_, hω₁⟩
      rcases append_inj_of_length_right hΔEq' (by simp [hΔ₂, hΞ]) with ⟨_, hω₂⟩
      simp only [List.singleton_append, List.cons.injEq] at hω₁ hω₂
      exact absurd (hω₁.1.symm.trans hω₂.1) (by simp)
    · rw [subst_var_of_gt u hij]
      have hΓEq' : (P ++ [.ty α]) ++ Ξ = Γ₁ ++ ([ω] ++ Γ₂) := by
        simpa [List.append_assoc] using hΓEq.symm
      rcases eq_append_of_append_eq_append_of_le hΓEq' (by simp [hΓ₂, hΞ]; omega) with
        ⟨Ξ₁, rfl, rfl⟩
      have hΔEq' : Δ₁ ++ ([ω] ++ Δ₂) = ((P ++ [.bot]) ++ Ξ₁) ++ ([ω] ++ Γ₂) := by
        simpa [List.append_assoc] using hΔEq
      rcases append_inj_of_length_right hΔEq' (by simp [hΔ₂, hΓ₂]) with ⟨rfl, hωΔΓ⟩
      cases hωΔΓ
      have hlenΞ₁ : (Ξ₁ ++ Γ₂).length = j - 1 := by
        simp only [List.length_append, List.length_singleton, hΓ₂] at hΞ ⊢
        omega
      exact llTyping_var_iff.mpr
        ⟨P, Ξ₁ ++ Γ₂, hlenΞ₁, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  | app t₁ t₂ ih₁ ih₂ =>
    rcases llTyping_app_iff.mp h with ⟨Ξ, β, h₁, h₂⟩
    rcases split_mid_of_fenvLE hΓ₂ h₁.fenvLE with ⟨Ξ₁, Ξ₂, χ, rfl, _, hΞ₂, hχ₁, _, _⟩
    have hle₂ : FEnvLE ((Δ₁ ++ [ω]) ++ Δ₂) ((Ξ₁ ++ [χ]) ++ Ξ₂) := h₂.fenvLE
    have hlenL : (Δ₁ ++ [ω]).length = (Ξ₁ ++ [χ]).length := by
      have hlen := hle₂.length_eq
      simp only [List.length_append, hΔ₂, hΞ₂] at hlen ⊢
      omega
    have hχ₂ : QTyLE ω χ := (fenvLE_snoc_iff.mp ((fenvLE_append_iff hlenL).mp hle₂).1).2
    cases qtyLE_antisymm hχ₁ hχ₂
    exact .app (ih₁ hΓ₂ hΞ₂ h₁) (ih₂ hΞ₂ hΔ₂ h₂)
  | abs t₁ ih =>
    rcases llTyping_abs_iff.mp h with ⟨α₁, α₂, rfl, h₁⟩
    rw [subst_abs]
    apply LLTyping.abs
    have h₁' :
        LLTyping τ (Γ₁ ++ [ω] ++ (Γ₂ ++ [.ty α₁])) t₁ α₂ (Δ₁ ++ [ω] ++ (Δ₂ ++ [.bot])) := by
      simpa [List.append_assoc] using h₁
    have hres := ih (i := i + 1) (by simp [hΓ₂]) (by simp [hΔ₂]) h₁'
    simpa [List.append_assoc] using hres

/-! ### Lifting and fragmentary environment insertion -/

/-- Inserting a fragmentary environment `Θ` of length `k` to the left of suffixes `Γ₂` and `Δ₂` of
length `i` preserves `LLTyping` when the term is lifted via `lift t k i`. -/
theorem LLTyping.lift_insert {C A : Type*} {τ : C → Ty A}
    {Γ₁ Γ₂ Δ₁ Δ₂ Θ : FEnv A} {t : Term C} {α : Ty A} {k i : ℕ}
    (hΓ₂ : Γ₂.length = i) (hΔ₂ : Δ₂.length = i) (hΘ : Θ.length = k)
    (h : LLTyping τ (Γ₁ ++ Γ₂) t α (Δ₁ ++ Δ₂)) :
    LLTyping τ (Γ₁ ++ Θ ++ Γ₂) (lift t k i) α (Δ₁ ++ Θ ++ Δ₂) := by
  induction t generalizing Γ₁ Γ₂ Δ₁ Δ₂ α i with
  | const c =>
    rcases llTyping_const_iff.mp h with ⟨rfl, hEq⟩
    rcases append_inj_of_length_right hEq (hΔ₂.trans hΓ₂.symm) with ⟨rfl, rfl⟩
    exact .const _ c
  | var j =>
    rcases llTyping_var_iff.mp h with ⟨P, Ξ, hΞ, hΓEq, hΔEq⟩
    by_cases hji : j < i
    · rw [lift_var_of_lt k hji]
      have hΓEq' : Γ₁ ++ Γ₂ = P ++ ([.ty α] ++ Ξ) := by
        simpa [List.append_assoc] using hΓEq
      have hΔEq' : Δ₁ ++ Δ₂ = P ++ ([.bot] ++ Ξ) := by
        simpa [List.append_assoc] using hΔEq
      rcases eq_append_of_append_eq_append_of_le hΓEq' (by simp [hΞ, hΓ₂]; omega) with
        ⟨B₁, rfl, hP₁⟩
      rcases eq_append_of_append_eq_append_of_le hΔEq' (by simp [hΞ, hΔ₂]; omega) with
        ⟨D₁, rfl, hP₂⟩
      have hlenBD : B₁.length = D₁.length := by
        simp only [List.length_append, List.length_singleton, hΞ] at hΓ₂ hΔ₂
        omega
      rcases append_inj_of_length_right (hP₁.symm.trans hP₂) hlenBD with ⟨rfl, rfl⟩
      exact llTyping_var_iff.mpr
        ⟨Γ₁ ++ Θ ++ B₁, Ξ, hΞ, by simp [List.append_assoc], by simp [List.append_assoc]⟩
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      rw [lift_var_of_ge k hij]
      have hΓEq' : (P ++ [.ty α]) ++ Ξ = Γ₁ ++ Γ₂ := hΓEq.symm
      rcases eq_append_of_append_eq_append_of_le hΓEq' (by omega) with ⟨Ξ₁, rfl, rfl⟩
      have hΔEq' : Δ₁ ++ Δ₂ = ((P ++ [.bot]) ++ Ξ₁) ++ Γ₂ := by
        simpa [List.append_assoc] using hΔEq
      rcases append_inj_of_length_right hΔEq' (hΔ₂.trans hΓ₂.symm) with ⟨rfl, rfl⟩
      have hlen : (Ξ₁ ++ Θ ++ Δ₂).length = j + k := by
        simp only [List.length_append, hΔ₂, hΘ] at hΞ ⊢
        omega
      exact llTyping_var_iff.mpr
        ⟨P, Ξ₁ ++ Θ ++ Δ₂, hlen, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  | app t₁ t₂ ih₁ ih₂ =>
    rcases llTyping_app_iff.mp h with ⟨Ξ, β, h₁, h₂⟩
    rcases h₁.fenvLE.split_append with ⟨Ξ₁, Ξ₂, rfl, _, hΞ₂, _, _⟩
    exact .app (ih₁ hΓ₂ (hΞ₂.trans hΓ₂) h₁) (ih₂ (hΞ₂.trans hΓ₂) hΔ₂ h₂)
  | abs t₁ ih =>
    rcases llTyping_abs_iff.mp h with ⟨α₁, α₂, rfl, h₁⟩
    rw [lift_abs]
    apply LLTyping.abs
    have h₁' : LLTyping τ (Γ₁ ++ (Γ₂ ++ [.ty α₁])) t₁ α₂ (Δ₁ ++ (Δ₂ ++ [.bot])) := by
      simpa [List.append_assoc] using h₁
    have hres := ih (i := i + 1) (by simp [hΓ₂]) (by simp [hΔ₂]) h₁'
    simpa [List.append_assoc] using hres

/-- Appending a fragmentary environment `Θ` of length `k` on the right of an `LLTyping` derivation
preserves typing when the term is lifted at cutoff `0` by `k`. -/
theorem LLTyping.lift_append_right {C A : Type*} {τ : C → Ty A}
    {Γ₁ Δ₁ Θ : FEnv A} {t : Term C} {α : Ty A} {k : ℕ}
    (hΘ : Θ.length = k) (h : LLTyping τ Γ₁ t α Δ₁) :
    LLTyping τ (Γ₁ ++ Θ) (lift t k 0) α (Δ₁ ++ Θ) := by
  have h' : LLTyping τ (Γ₁ ++ []) t α (Δ₁ ++ []) := by simpa using h
  simpa using LLTyping.lift_insert (Γ₂ := []) (Δ₂ := []) rfl rfl hΘ h'

/-! ### Linear substitution lemma -/

/-- Linear substitution lemma for `LLTyping`: if `t` consumes `.ty β` to `.bot` at index `i`
(to the left of suffixes `Γ₂` and `Δ₂` of length `i`) and `u` has type `β` from `Δ₁` to `Θ`, then
`subst t i u` has type `α` from `Γ₁ ++ Γ₂` to `Θ ++ Δ₂`. -/
theorem LLTyping.subst_consumed {C A : Type*} {τ : C → Ty A}
    {Γ₁ Γ₂ Δ₁ Δ₂ Θ : FEnv A} {t u : Term C} {α β : Ty A} {i : ℕ}
    (hΓ₂ : Γ₂.length = i) (hΔ₂ : Δ₂.length = i)
    (ht : LLTyping τ (Γ₁ ++ [.ty β] ++ Γ₂) t α (Δ₁ ++ [.bot] ++ Δ₂))
    (hu : LLTyping τ Δ₁ u β Θ) :
    LLTyping τ (Γ₁ ++ Γ₂) (subst t i u) α (Θ ++ Δ₂) := by
  let sub := @Papers.arxiv_2607_20181.fenvSub A
  induction t generalizing Γ₁ Γ₂ Δ₁ Δ₂ Θ α i with
  | const c =>
    rcases llTyping_const_iff.mp ht with ⟨_, hEq⟩
    have hEq' : Δ₁ ++ ([.bot] ++ Δ₂) = Γ₁ ++ ([.ty β] ++ Γ₂) := by
      simpa [List.append_assoc] using hEq
    rcases append_inj_of_length_right hEq' (by simp [hΔ₂, hΓ₂]) with ⟨_, hbot⟩
    simp at hbot
  | var j =>
    have hΓget : envGet ((Γ₁ ++ [.ty β]) ++ Γ₂) i = some (.ty β) := by
      rw [envGet_append_left (by omega)]
      simp [hΓ₂]
    have hΔget : envGet ((Δ₁ ++ [.bot]) ++ Δ₂) i = some .bot := by
      rw [envGet_append_left (by omega)]
      simp [hΔ₂]
    have hocc : occ i (.var j : Term C) = 1 := ht.occ_eq_one_of_envGet_ty_bot hΓget hΔget
    have hij : i = j := by
      by_contra hne
      rw [occ_var_of_ne hne] at hocc
      omega
    subst hij
    rcases llTyping_var_iff.mp ht with ⟨P, Ξ, hΞ, hΓEq, hΔEq⟩
    have hΓEq' : Γ₁ ++ ([.ty β] ++ Γ₂) = P ++ ([.ty α] ++ Ξ) := by
      simpa [List.append_assoc] using hΓEq
    have hΔEq' : Δ₁ ++ ([.bot] ++ Δ₂) = P ++ ([.bot] ++ Ξ) := by
      simpa [List.append_assoc] using hΔEq
    rcases append_inj_of_length_right hΓEq' (by simp [hΓ₂, hΞ]) with ⟨rfl, htyEq⟩
    rcases append_inj_of_length_right hΔEq' (by simp [hΔ₂, hΞ]) with ⟨rfl, hbotEq⟩
    simp only [List.singleton_append, List.cons.injEq, QTy.ty.injEq] at htyEq hbotEq
    rcases htyEq with ⟨rfl, rfl⟩
    rcases hbotEq with ⟨_, rfl⟩
    rw [subst_var_self]
    exact LLTyping.lift_append_right hΞ hu
  | app t₁ t₂ ih₁ ih₂ =>
    rcases llTyping_app_iff.mp ht with ⟨Ξ, γ, h₁, h₂⟩
    rcases split_mid_of_fenvLE hΓ₂ h₁.fenvLE with ⟨Ξ₁, Ξ₂, χ, rfl, _, hΞ₂, hχ, _, _⟩
    rcases (qtyLE_def _ _).mp hχ with rfl | rfl
    · have hle₂ : FEnvLE ((Δ₁ ++ [.bot]) ++ Δ₂) ((Ξ₁ ++ [.bot]) ++ Ξ₂) := h₂.fenvLE
      have hlenL : (Δ₁ ++ [QTy.bot (A := A)]).length = (Ξ₁ ++ [QTy.bot]).length := by
        have hlen := hle₂.length_eq
        simp only [List.length_append, hΔ₂, hΞ₂] at hlen ⊢
        omega
      have hleΔΞ : FEnvLE Δ₁ Ξ₁ :=
        (fenvLE_snoc_iff.mp ((fenvLE_append_iff hlenL).mp hle₂).1).1
      rcases Option.isSome_iff_exists.mp ((fenvSub_isSome_iff Ξ₁ Δ₁).mpr hleΔΞ) with ⟨X, hX⟩
      rcases hu.fenvAdd (fenvAdd_fenvSub hX) with ⟨M, haddΘ, hu'⟩
      have ht₁' : LLTyping τ (Γ₁ ++ Γ₂) (subst t₁ i u) (.arr γ α) (M ++ Ξ₂) :=
        ih₁ hΓ₂ hΞ₂ h₁ hu'
      have ht₂_raw : LLTyping τ (Ξ₁ ++ Ξ₂) (subst t₂ i u) γ (Δ₁ ++ Δ₂) :=
        LLTyping.subst_unused hΞ₂ hΔ₂ h₂
      rcases Option.isSome_iff_exists.mp ((fenvSub_isSome_iff Δ₁ Θ).mpr hu.fenvLE) with ⟨Y, hY⟩
      have hsub_out :
          sub (Δ₁ ++ Δ₂) (Y ++ minEnv Δ₂.length) = some (Θ ++ Δ₂) :=
        fenvSub_append_append (fenvSub_fenvSub_self hY) (fenvSub_minEnv_right Δ₂)
      rcases ht₂_raw.fenvSub hsub_out with ⟨N, hsubN, ht₂'⟩
      have hΞ₁Y : sub Ξ₁ Y = some M :=
        (fenvAdd_fenvSub_eq_fenvSub_fenvSub hX hY).symm.trans haddΘ
      have hΞ₂min : sub Ξ₂ (minEnv Δ₂.length) = some Ξ₂ := by
        change Papers.arxiv_2607_20181.fenvSub Ξ₂ (minEnv Δ₂.length) = some Ξ₂
        rw [hΔ₂, ← hΞ₂]
        exact fenvSub_minEnv_right Ξ₂
      have hN : N = M ++ Ξ₂ :=
        Option.some.inj (hsubN.symm.trans (fenvSub_append_append hΞ₁Y hΞ₂min))
      subst hN
      exact .app ht₁' ht₂'
    · exact .app (LLTyping.subst_unused hΓ₂ hΞ₂ h₁) (ih₂ hΞ₂ hΔ₂ h₂ hu)
  | abs t₁ ih =>
    rcases llTyping_abs_iff.mp ht with ⟨α₁, α₂, rfl, h₁⟩
    rw [subst_abs]
    apply LLTyping.abs
    have h₁' :
        LLTyping τ (Γ₁ ++ [.ty β] ++ (Γ₂ ++ [.ty α₁])) t₁ α₂
          (Δ₁ ++ [.bot] ++ (Δ₂ ++ [.bot])) := by
      simpa [List.append_assoc] using h₁
    have hres := ih (i := i + 1) (by simp [hΓ₂]) (by simp [hΔ₂]) h₁' hu
    simpa [List.append_assoc] using hres

/-- Index-`0` specialization of the linear substitution lemma corresponding directly to contracting
a top-level $\beta$-redex `((λ t) u)`. -/
theorem LLTyping.subst_zero {C A : Type*} {τ : C → Ty A}
    {Γ Θ Δ : FEnv A} {t u : Term C} {α β : Ty A}
    (ht : LLTyping τ (Γ ++ [.ty β]) t α (Θ ++ [.bot]))
    (hu : LLTyping τ Θ u β Δ) :
    LLTyping τ Γ (subst t 0 u) α Δ := by
  have ht' : LLTyping τ (Γ ++ [.ty β] ++ []) t α (Θ ++ [.bot] ++ []) := by simpa using ht
  simpa using LLTyping.subst_consumed (Γ₂ := []) (Δ₂ := []) rfl rfl ht' hu

/-! ### Subject reduction for beta-contraction and beta-reduction -/

/-- Subject reduction for one-step $\beta$-contraction in `LLTyping`: if `⊢_ll Γ ↣ t : α | Δ` and
`t →_β u`, then `⊢_ll Γ ↣ u : α | Δ`. -/
theorem LLTyping.subject_reduction {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (ht : LLTyping τ Γ t α Δ) {u : Term C} (hred : BetaContract t u) :
    LLTyping τ Γ u α Δ := by
  induction hred generalizing Γ Δ α with
  | beta t₁ t₂ =>
    rcases llTyping_app_iff.mp ht with ⟨Θ, β, h₁, h₂⟩
    exact LLTyping.subst_zero (llTyping_abs_arr_iff.mp h₁) h₂
  | appLeft _ _ ih =>
    rcases llTyping_app_iff.mp ht with ⟨Θ, β, h₁, h₂⟩
    exact .app (ih h₁) h₂
  | appRight _ _ ih =>
    rcases llTyping_app_iff.mp ht with ⟨Θ, β, h₁, h₂⟩
    exact .app h₁ (ih h₂)
  | abs _ ih =>
    rcases llTyping_abs_iff.mp ht with ⟨α₁, α₂, rfl, h₁⟩
    exact .abs (ih h₁)

/-- Subject reduction for multi-step $\beta$-reduction in `LLTyping`: if `⊢_ll Γ ↣ t : α | Δ` and
`t →*_β u`, then `⊢_ll Γ ↣ u : α | Δ`. -/
theorem LLTyping.subject_reduction_betaReduce {C A : Type*} {τ : C → Ty A}
    {Γ Δ : FEnv A} {t : Term C} {α : Ty A}
    (ht : LLTyping τ Γ t α Δ) {u : Term C} (hred : BetaReduce t u) :
    LLTyping τ Γ u α Δ := by
  replace hred := betaReduce_iff.mp hred
  induction hred with
  | refl => exact ht
  | tail _ hstep ih => exact ih.subject_reduction hstep

/-- If `t` is typed in `LLTyping` from a simple environment `Γ` with minimal output environment
`minEnv Γ.length` and `t →*_β u`, then `u` retains the same `LLTyping` judgement and is linear, has
minimal environment `Γ`, and is simply typed with type `α` in `Γ`. -/
theorem isLinear_and_stTyping_of_betaReduce {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t u : Term C} {α : Ty A}
    (ht : LLTyping τ (envToFEnv Γ) t α (minEnv Γ.length))
    (hred : BetaReduce t u) :
    LLTyping τ (envToFEnv Γ) u α (minEnv Γ.length) ∧
      IsLinear u ∧ IsMinimalEnv Γ u ∧ STTyping τ Γ u α := by
  have hu : LLTyping τ (envToFEnv Γ) u α (minEnv Γ.length) :=
    ht.subject_reduction_betaReduce hred
  exact ⟨hu, llTyping_minEnv_iff.mp hu⟩

/-- Syntactic linearity is preserved by $\beta$-reduction for terms admitting a minimal-output
`LLTyping` derivation over a simple environment `Γ`. -/
theorem IsLinear.of_betaReduce_of_llTyping_minEnv {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t u : Term C} {α : Ty A}
    (ht : LLTyping τ (envToFEnv Γ) t α (minEnv Γ.length))
    (hred : BetaReduce t u) :
    IsLinear u :=
  (isLinear_and_stTyping_of_betaReduce ht hred).2.1

/-- Combining completeness on minimal environments with subject reduction: if `t` is a linear
simply typed $\lambda$-term with minimal environment `Γ` and `t →*_β u`, then `u` is also linear,
has minimal environment `Γ`, and satisfies `STTyping τ Γ u α`. -/
theorem isLinear_and_isMinimalEnv_and_stTyping_of_betaReduce {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} {t u : Term C} {α : Ty A}
    (hlin : IsLinear t) (hmin : IsMinimalEnv Γ t) (hst : STTyping τ Γ t α)
    (hred : BetaReduce t u) :
    IsLinear u ∧ IsMinimalEnv Γ u ∧ STTyping τ Γ u α :=
  (isLinear_and_stTyping_of_betaReduce (llTyping_minEnv_iff.mpr ⟨hlin, hmin, hst⟩) hred).2

/-! ### Non-vacuity benchmark: multi-step beta-reduction of the composition combinator -/

/-- In any fragmentary environment `Ξ`, the closed composition combinator `compCombinator` has type
`(a → b) → ((b → c) → (a → c))` without consuming any resources from `Ξ`. -/
theorem llTyping_compCombinator {C A : Type*} (τ : C → Ty A) (Ξ : FEnv A) (a b c : Ty A) :
    LLTyping τ Ξ compCombinator (.arr (.arr a b) (.arr (.arr b c) (.arr a c))) Ξ := by
  refine .abs (.abs (.abs ?_))
  have hvar₁ :
      LLTyping τ ((Ξ ++ [.ty (.arr a b)]) ++ [.ty (.arr b c)] ++ [.ty a]) (.var 1) (.arr b c)
        ((Ξ ++ [.ty (.arr a b)]) ++ [.bot] ++ [.ty a]) :=
    llTyping_var_iff.mpr ⟨Ξ ++ [.ty (.arr a b)], [.ty a], rfl, rfl, rfl⟩
  have hvar₂ :
      LLTyping τ (Ξ ++ [.ty (.arr a b)] ++ [.bot, .ty a]) (.var 2) (.arr a b)
        (Ξ ++ [.bot] ++ [.bot, .ty a]) :=
    llTyping_var_iff.mpr ⟨Ξ, [.bot, .ty a], rfl, rfl, rfl⟩
  have hvar₀ :
      LLTyping τ ((Ξ ++ [.bot, .bot]) ++ [.ty a]) (.var 0) a
        ((Ξ ++ [.bot, .bot]) ++ [.bot]) :=
    .var (Ξ ++ [.bot, .bot]) a
  have happ₂₀ :
      LLTyping τ ((Ξ ++ [.ty (.arr a b)]) ++ [.bot] ++ [.ty a]) (.app (.var 2) (.var 0)) b
        (Ξ ++ [.bot] ++ [.bot] ++ [.bot]) := by
    refine .app (α := a) (Δ := (Ξ ++ [.bot, .bot]) ++ [.ty a]) ?_ ?_
    · simpa [List.append_assoc] using hvar₂
    · simpa [List.append_assoc] using hvar₀
  simpa [List.append_assoc] using LLTyping.app hvar₁ happ₂₀

/-- Input fragmentary environment for the composition-combinator benchmark over `Fin 3`, containing
an already-discarded `.bot`, an unconsumed declaration `.ty (.atom 2)`, and three consumed
declarations `.ty (a → b)`, `.ty (b → c)`, and `.ty a` for distinct atoms `a, b, c`. -/
def srBenchmarkInEnv : FEnv (Fin 3) :=
  [.bot, .ty (.atom 2), .ty (.arr (.atom 0) (.atom 1)), .ty (.arr (.atom 1) (.atom 2)),
    .ty (.atom 0)]

/-- Unfolding equation for `srBenchmarkInEnv`. -/
lemma srBenchmarkInEnv_def :
    srBenchmarkInEnv =
      [.bot, .ty (.atom 2), .ty (.arr (.atom 0) (.atom 1)), .ty (.arr (.atom 1) (.atom 2)),
        .ty (.atom 0)] :=
  rfl

/-- Output fragmentary environment for `srBenchmarkInEnv` after consuming indices `2, 1, 0` while
retaining the unconsumed declaration `.ty (.atom 2)` at index `3`. -/
def srBenchmarkOutEnv : FEnv (Fin 3) :=
  [.bot, .ty (.atom 2), .bot, .bot, .bot]

/-- Unfolding equation for `srBenchmarkOutEnv`. -/
lemma srBenchmarkOutEnv_def :
    srBenchmarkOutEnv = [.bot, .ty (.atom 2), .bot, .bot, .bot] :=
  rfl

/-- Applied composition-combinator redex `(((compCombinator 2) 1) 0)` over `Empty` constants. -/
def srBenchmarkRedex : Term Empty :=
  .app (.app (.app compCombinator (.var 2)) (.var 1)) (.var 0)

/-- Unfolding equation for `srBenchmarkRedex`. -/
lemma srBenchmarkRedex_def :
    srBenchmarkRedex = .app (.app (.app compCombinator (.var 2)) (.var 1)) (.var 0) :=
  rfl

/-- First intermediate reduct `(((λ (λ (1 (4 0)))) 1) 0)` of `srBenchmarkRedex`. -/
def srBenchmarkStep1 : Term Empty :=
  .app (.app (.abs (.abs (.app (.var 1) (.app (.var 4) (.var 0))))) (.var 1)) (.var 0)

/-- Unfolding equation for `srBenchmarkStep1`. -/
lemma srBenchmarkStep1_def :
    srBenchmarkStep1 =
      .app (.app (.abs (.abs (.app (.var 1) (.app (.var 4) (.var 0))))) (.var 1)) (.var 0) :=
  rfl

/-- Second intermediate reduct `((λ (2 (3 0))) 0)` of `srBenchmarkRedex`. -/
def srBenchmarkStep2 : Term Empty :=
  .app (.abs (.app (.var 2) (.app (.var 3) (.var 0)))) (.var 0)

/-- Unfolding equation for `srBenchmarkStep2`. -/
lemma srBenchmarkStep2_def :
    srBenchmarkStep2 = .app (.abs (.app (.var 2) (.app (.var 3) (.var 0)))) (.var 0) :=
  rfl

/-- Normal-form reduct `(1 (2 0))` of `srBenchmarkRedex`. -/
def srBenchmarkNormal : Term Empty :=
  .app (.var 1) (.app (.var 2) (.var 0))

/-- Unfolding equation for `srBenchmarkNormal`. -/
lemma srBenchmarkNormal_def :
    srBenchmarkNormal = .app (.var 1) (.app (.var 2) (.var 0)) :=
  rfl

/-- Joint intended-domain non-vacuity benchmark over three distinct atomic types in `Fin 3` and a
fragmentary environment with both consumed declarations and an unconsumed leftover declaration
(`srBenchmarkInEnv ≠ srBenchmarkOutEnv` and `srBenchmarkOutEnv ≠ minEnv srBenchmarkInEnv.length`):
`srBenchmarkRedex` has type `.atom 2`, contracts in three explicit `BetaContract` steps (and under
`.abs` to `λ (1 (2 0))`) to `(1 (2 0))`, and `LLTyping.subject_reduction` /
`LLTyping.subject_reduction_betaReduce` preserve typing across all one-step and multi-step
reductions. -/
theorem subjectReduction_compCombinator_benchmark :
    let a : Ty (Fin 3) := .atom 0
    let b : Ty (Fin 3) := .atom 1
    let c : Ty (Fin 3) := .atom 2
    a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      srBenchmarkInEnv ≠ srBenchmarkOutEnv ∧
      srBenchmarkOutEnv ≠ minEnv srBenchmarkInEnv.length ∧
      LLTyping Empty.elim srBenchmarkInEnv srBenchmarkRedex c srBenchmarkOutEnv ∧
      BetaContract srBenchmarkRedex srBenchmarkStep1 ∧
      BetaContract srBenchmarkStep1 srBenchmarkStep2 ∧
      BetaContract srBenchmarkStep2 srBenchmarkNormal ∧
      BetaContract (.abs srBenchmarkRedex) (.abs srBenchmarkStep1) ∧
      BetaReduce srBenchmarkRedex srBenchmarkNormal ∧
      BetaReduce (.abs srBenchmarkRedex) (.abs srBenchmarkNormal) ∧
      LLTyping Empty.elim srBenchmarkInEnv srBenchmarkStep1 c srBenchmarkOutEnv ∧
      LLTyping Empty.elim srBenchmarkInEnv srBenchmarkNormal c srBenchmarkOutEnv := by
  dsimp only
  have hab : (.atom 0 : Ty (Fin 3)) ≠ .atom 1 := by decide
  have hbc : (.atom 1 : Ty (Fin 3)) ≠ .atom 2 := by decide
  have hac : (.atom 0 : Ty (Fin 3)) ≠ .atom 2 := by decide
  have hne₁ : srBenchmarkInEnv ≠ srBenchmarkOutEnv := by
    simp [srBenchmarkInEnv_def, srBenchmarkOutEnv_def]
  have hne₂ : srBenchmarkOutEnv ≠ minEnv srBenchmarkInEnv.length := by
    intro hEq
    have hmem : (QTy.ty (.atom 2) : QTy (Fin 3)) ∈ minEnv srBenchmarkInEnv.length := by
      rw [← hEq, srBenchmarkOutEnv_def]
      simp
    have hbot := isMinEnv_minEnv srBenchmarkInEnv.length _ hmem
    simp at hbot
  let E₁ : FEnv (Fin 3) :=
    [.bot, .ty (.atom 2), .bot, .ty (.arr (.atom 1) (.atom 2)), .ty (.atom 0)]
  let E₂ : FEnv (Fin 3) :=
    [.bot, .ty (.atom 2), .bot, .bot, .ty (.atom 0)]
  have hcomb :
      LLTyping Empty.elim srBenchmarkInEnv compCombinator
        (.arr (.arr (.atom 0) (.atom 1))
          (.arr (.arr (.atom 1) (.atom 2)) (.arr (.atom 0) (.atom 2))))
        srBenchmarkInEnv :=
    llTyping_compCombinator Empty.elim srBenchmarkInEnv (.atom 0) (.atom 1) (.atom 2)
  have harg₂ :
      LLTyping Empty.elim srBenchmarkInEnv (.var 2) (.arr (.atom 0) (.atom 1)) E₁ :=
    llTyping_var_iff.mpr
      ⟨[.bot, .ty (.atom 2)], [.ty (.arr (.atom 1) (.atom 2)), .ty (.atom 0)],
        rfl, rfl, rfl⟩
  have harg₁ :
      LLTyping Empty.elim E₁ (.var 1) (.arr (.atom 1) (.atom 2)) E₂ :=
    llTyping_var_iff.mpr ⟨[.bot, .ty (.atom 2), .bot], [.ty (.atom 0)], rfl, rfl, rfl⟩
  have harg₀ :
      LLTyping Empty.elim E₂ (.var 0) (.atom 0) srBenchmarkOutEnv :=
    .var [.bot, .ty (.atom 2), .bot, .bot] (.atom 0)
  have htyp :
      LLTyping Empty.elim srBenchmarkInEnv srBenchmarkRedex (.atom 2) srBenchmarkOutEnv :=
    .app (.app (.app hcomb harg₂) harg₁) harg₀
  have hstep₁ : BetaContract srBenchmarkRedex srBenchmarkStep1 := by
    rw [srBenchmarkRedex_def, srBenchmarkStep1_def]
    refine .appLeft (.var 0) (.appLeft (.var 1) ?_)
    have hbeta :=
      BetaContract.beta
        (.abs (.abs (.app (.var 1) (.app (.var 2) (.var 0)))) : Term Empty) (.var 2)
    have hs₁ : subst (.var 1 : Term Empty) 2 (.var 2) = .var 1 :=
      subst_var_of_lt (.var 2) (by decide)
    have hs₀ : subst (.var 0 : Term Empty) 2 (.var 2) = .var 0 :=
      subst_var_of_lt (.var 2) (by decide)
    rw [subst_abs, subst_abs, subst_app, subst_app, hs₁, subst_var_self, lift_var_zero, hs₀]
      at hbeta
    exact hbeta
  have hstep₂ : BetaContract srBenchmarkStep1 srBenchmarkStep2 := by
    rw [srBenchmarkStep1_def, srBenchmarkStep2_def]
    refine .appLeft (.var 0) ?_
    have hbeta :=
      BetaContract.beta
        (.abs (.app (.var 1) (.app (.var 4) (.var 0))) : Term Empty) (.var 1)
    have hs₄ : subst (.var 4 : Term Empty) 1 (.var 1) = .var 3 :=
      subst_var_of_gt (.var 1) (by decide)
    have hs₀ : subst (.var 0 : Term Empty) 1 (.var 1) = .var 0 :=
      subst_var_of_lt (.var 1) (by decide)
    rw [subst_abs, subst_app, subst_app, subst_var_self, lift_var_zero, hs₄, hs₀] at hbeta
    exact hbeta
  have hstep₃ : BetaContract srBenchmarkStep2 srBenchmarkNormal := by
    rw [srBenchmarkStep2_def, srBenchmarkNormal_def]
    have hbeta :=
      BetaContract.beta
        (.app (.var 2) (.app (.var 3) (.var 0)) : Term Empty) (.var 0)
    have hs₂ : subst (.var 2 : Term Empty) 0 (.var 0) = .var 1 :=
      subst_var_of_gt (.var 0) (by decide)
    have hs₃ : subst (.var 3 : Term Empty) 0 (.var 0) = .var 2 :=
      subst_var_of_gt (.var 0) (by decide)
    rw [subst_app, subst_app, hs₂, hs₃, subst_var_self, lift_var_zero] at hbeta
    exact hbeta
  have hred : BetaReduce srBenchmarkRedex srBenchmarkNormal :=
    BetaReduce.head hstep₁ (BetaReduce.head hstep₂ (BetaReduce.single hstep₃))
  exact ⟨hab, hbc, hac, hne₁, hne₂, htyp, hstep₁, hstep₂, hstep₃, .abs hstep₁,
    hred, hred.abs, htyp.subject_reduction hstep₁, htyp.subject_reduction_betaReduce hred⟩

end Papers.arxiv_2607_20181
