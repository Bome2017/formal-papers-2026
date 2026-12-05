module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.Syntax

/-!
# Individual-Variable Substitution for `L⁺`-Terms and Propositions

This module defines substitution `s.substInd t α` (`s[t/α]`) of an `L⁺`-term `t : Term L Γ .iota`
for a free individual variable `α : ℕ` inside `Term L Γ U` and `QfProp L Γ`, and proves its
commutation laws with context renaming (`ren`), de Bruijn substitution (`subst`, `subst0`),
free individual variables (`freeIndVars`), and another individual-variable substitution.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

mutual
  /-- Substitute an `L⁺`-term `t : Term L Γ .iota` for the free individual variable `α : ℕ` in
  a term `s : Term L Γ U` (`s[t/α]`). -/
  @[expose]
  def Term.substInd {Γ : List Ty} :
      ∀ {U}, Term L Γ U → Term L Γ .iota → ℕ → Term L Γ U
    | _, .bvar x, _, _ => .bvar x
    | _, .fvar β, t, α => if β = α then t else .fvar β
    | _, .func f ts, t, α => .func f (fun i ↦ (ts i).substInd t α)
    | _, .eps, _, _ => .eps
    | _, .pair s₁ s₂, t, α => .pair (s₁.substInd t α) (s₂.substInd t α)
    | _, .fst s, t, α => .fst (s.substInd t α)
    | _, .snd s, t, α => .snd (s.substInd t α)
    | _, .lam s, t, α => .lam (s.substInd t.weaken α)
    | _, .app s₁ s₂, t, α => .app (s₁.substInd t α) (s₂.substInd t α)
    | _, .ite A u v, t, α => .ite (A.substInd t α) (u.substInd t α) (v.substInd t α)

  /-- Substitute an `L⁺`-term `t : Term L Γ .iota` for the free individual variable `α : ℕ` in
  a quantifier-free proposition `A : QfProp L Γ` (`A[t/α]`). -/
  @[expose]
  def QfProp.substInd {Γ : List Ty} :
      QfProp L Γ → Term L Γ .iota → ℕ → QfProp L Γ
    | .rel r ts, t, α => .rel r (fun i ↦ (ts i).substInd t α)
    | .eq u v, t, α => .eq (u.substInd t α) (v.substInd t α)
    | .or A B, t, α => .or (A.substInd t α) (B.substInd t α)
    | .not A, t, α => .not (A.substInd t α)
end

mutual
  /-- Context renaming distributes over individual-variable substitution on terms. -/
  theorem Term.ren_substInd {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
      {U : Ty} (s : Term L Γ U) (t : Term L Γ .iota) (α : ℕ) :
      (s.substInd t α).ren ρ = (s.ren ρ).substInd (t.ren ρ) α := by
    match s with
    | .bvar _ => rfl
    | .fvar β =>
      simp only [Term.substInd, Term.ren]
      split_ifs <;> rfl
    | .func f ts =>
      simp only [Term.substInd, Term.ren]
      congr 1
      funext i
      exact Term.ren_substInd ρ (ts i) t α
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp [Term.substInd, Term.ren, Term.ren_substInd ρ s₁ t α, Term.ren_substInd ρ s₂ t α]
    | .fst s => simp [Term.substInd, Term.ren, Term.ren_substInd ρ s t α]
    | .snd s => simp [Term.substInd, Term.ren, Term.ren_substInd ρ s t α]
    | .lam s =>
      simp only [Term.substInd, Term.ren]
      congr 1
      rw [Term.ren_substInd (liftRen ρ) s t.weaken α]
      congr 1
      simp only [Term.weaken, Term.ren_ren]
      rfl
    | .app s₁ s₂ =>
      simp [Term.substInd, Term.ren, Term.ren_substInd ρ s₁ t α, Term.ren_substInd ρ s₂ t α]
    | .ite A u v =>
      simp [Term.substInd, Term.ren, QfProp.ren_substInd ρ A t α,
        Term.ren_substInd ρ u t α, Term.ren_substInd ρ v t α]

  /-- Context renaming distributes over individual-variable substitution on propositions. -/
  theorem QfProp.ren_substInd {Γ Δ : List Ty} (ρ : ∀ {U}, Var Γ U → Var Δ U)
      (A : QfProp L Γ) (t : Term L Γ .iota) (α : ℕ) :
      (A.substInd t α).ren ρ = (A.ren ρ).substInd (t.ren ρ) α := by
    match A with
    | .rel r ts =>
      simp only [QfProp.substInd, QfProp.ren]
      congr 1
      funext i
      exact Term.ren_substInd ρ (ts i) t α
    | .eq u v =>
      simp [QfProp.substInd, QfProp.ren, Term.ren_substInd ρ u t α, Term.ren_substInd ρ v t α]
    | .or A B =>
      simp [QfProp.substInd, QfProp.ren, QfProp.ren_substInd ρ A t α, QfProp.ren_substInd ρ B t α]
    | .not A =>
      simp [QfProp.substInd, QfProp.ren, QfProp.ren_substInd ρ A t α]
end

mutual
  /-- Substituting for an individual variable that does not occur free in a term is a no-op. -/
  theorem Term.substInd_not_mem {Γ : List Ty} {U : Ty} (s : Term L Γ U)
      (t : Term L Γ .iota) (α : ℕ) (h : α ∉ s.freeIndVars) :
      s.substInd t α = s := by
    match s with
    | .bvar _ => rfl
    | .fvar β =>
      simp only [Term.freeIndVars, Finset.mem_singleton] at h
      simp [Term.substInd, Ne.symm h]
    | .func f ts =>
      simp only [Term.freeIndVars, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at h
      simp only [Term.substInd]
      congr 1
      funext i
      exact Term.substInd_not_mem (ts i) t α (h i)
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp only [Term.freeIndVars, Finset.mem_union, not_or] at h
      simp [Term.substInd, Term.substInd_not_mem s₁ t α h.1, Term.substInd_not_mem s₂ t α h.2]
    | .fst s => simp [Term.substInd, Term.substInd_not_mem s t α h]
    | .snd s => simp [Term.substInd, Term.substInd_not_mem s t α h]
    | .lam s => simp [Term.substInd, Term.substInd_not_mem s t.weaken α h]
    | .app s₁ s₂ =>
      simp only [Term.freeIndVars, Finset.mem_union, not_or] at h
      simp [Term.substInd, Term.substInd_not_mem s₁ t α h.1, Term.substInd_not_mem s₂ t α h.2]
    | .ite A u v =>
      simp only [Term.freeIndVars, Finset.mem_union, not_or] at h
      simp [Term.substInd, QfProp.substInd_not_mem A t α h.1.1,
        Term.substInd_not_mem u t α h.1.2, Term.substInd_not_mem v t α h.2]

  /-- Substituting for an individual variable that does not occur free in a proposition is a no-op.
  -/
  theorem QfProp.substInd_not_mem {Γ : List Ty} (A : QfProp L Γ)
      (t : Term L Γ .iota) (α : ℕ) (h : α ∉ A.freeIndVars) :
      A.substInd t α = A := by
    match A with
    | .rel r ts =>
      simp only [QfProp.freeIndVars, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at h
      simp only [QfProp.substInd]
      congr 1
      funext i
      exact Term.substInd_not_mem (ts i) t α (h i)
    | .eq u v =>
      simp only [QfProp.freeIndVars, Finset.mem_union, not_or] at h
      simp [QfProp.substInd, Term.substInd_not_mem u t α h.1, Term.substInd_not_mem v t α h.2]
    | .or A B =>
      simp only [QfProp.freeIndVars, Finset.mem_union, not_or] at h
      simp [QfProp.substInd, QfProp.substInd_not_mem A t α h.1, QfProp.substInd_not_mem B t α h.2]
    | .not A => simp [QfProp.substInd, QfProp.substInd_not_mem A t α h]
end

mutual
  /-- Upper bound on the free individual variables of `s.substInd t α`. -/
  theorem Term.freeIndVars_substInd_subset {Γ : List Ty} {U : Ty} (s : Term L Γ U)
      (t : Term L Γ .iota) (α : ℕ) :
      (s.substInd t α).freeIndVars ⊆ (s.freeIndVars.erase α) ∪ t.freeIndVars := by
    match s with
    | .bvar _ => simp [Term.substInd, Term.freeIndVars]
    | .fvar β =>
      intro x hx
      simp only [Term.substInd] at hx
      split_ifs at hx with hβα
      · exact Finset.mem_union_right _ hx
      · simp only [Term.freeIndVars, Finset.mem_singleton] at hx
        subst hx
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hβα, Finset.mem_singleton_self _⟩)
    | .func _ ts =>
      intro x hx
      simp only [Term.substInd, Term.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset (ts i) t α hi) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1.2⟩⟩)
      · exact Finset.mem_union_right _ h2
    | .eps => simp [Term.substInd, Term.freeIndVars]
    | .pair s₁ s₂ =>
      intro x hx
      simp only [Term.substInd, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset s₁ t α h1) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inl ha.2⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset s₂ t α h2) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inr ha.2⟩
        · exact Or.inr hb
    | .fst s => exact Term.freeIndVars_substInd_subset s t α
    | .snd s => exact Term.freeIndVars_substInd_subset s t α
    | .lam s =>
      simpa [Term.substInd, Term.freeIndVars, Term.weaken] using
        Term.freeIndVars_substInd_subset s t.weaken α
    | .app s₁ s₂ =>
      intro x hx
      simp only [Term.substInd, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset s₁ t α h1) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inl ha.2⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset s₂ t α h2) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inr ha.2⟩
        · exact Or.inr hb
    | .ite A u v =>
      intro x hx
      simp only [Term.substInd, Term.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with (hA | hu) | hv
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_substInd_subset A t α hA) with ha | hb
        · left
          simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢
          exact ⟨ha.1, Or.inl (Or.inl ha.2)⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset u t α hu) with ha | hb
        · left
          simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢
          exact ⟨ha.1, Or.inl (Or.inr ha.2)⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset v t α hv) with ha | hb
        · left
          simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢
          exact ⟨ha.1, Or.inr ha.2⟩
        · exact Or.inr hb

  /-- Upper bound on the free individual variables of `A.substInd t α`. -/
  theorem QfProp.freeIndVars_substInd_subset {Γ : List Ty} (A : QfProp L Γ)
      (t : Term L Γ .iota) (α : ℕ) :
      (A.substInd t α).freeIndVars ⊆ (A.freeIndVars.erase α) ∪ t.freeIndVars := by
    match A with
    | .rel _ ts =>
      intro x hx
      simp only [QfProp.substInd, QfProp.freeIndVars, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset (ts i) t α hi) with h1 | h2
      · rw [Finset.mem_erase] at h1
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨h1.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1.2⟩⟩)
      · exact Finset.mem_union_right _ h2
    | .eq u v =>
      intro x hx
      simp only [QfProp.substInd, QfProp.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset u t α h1) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inl ha.2⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (Term.freeIndVars_substInd_subset v t α h2) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inr ha.2⟩
        · exact Or.inr hb
    | .or A B =>
      intro x hx
      simp only [QfProp.substInd, QfProp.freeIndVars, Finset.mem_union] at hx ⊢
      rcases hx with h1 | h2
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_substInd_subset A t α h1) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inl ha.2⟩
        · exact Or.inr hb
      · rcases Finset.mem_union.mp (QfProp.freeIndVars_substInd_subset B t α h2) with ha | hb
        · left; simp only [Finset.mem_erase, Finset.mem_union] at ha ⊢; exact ⟨ha.1, Or.inr ha.2⟩
        · exact Or.inr hb
    | .not A => exact QfProp.freeIndVars_substInd_subset A t α
end

mutual
  /-- Simultaneous `λ`-substitution commutes with `substInd` when `α` is not free in `σ`. -/
  theorem Term.subst_substInd {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) {U : Ty} (s : Term L Γ U) (t : Term L Γ .iota) (α : ℕ)
      (hσ : ∀ {V} (x : Var Γ V), α ∉ (σ x).freeIndVars) :
      (s.substInd t α).subst σ = (s.subst σ).substInd (t.subst σ) α := by
    match s with
    | .bvar x =>
      simp only [Term.substInd, Term.subst]
      exact (Term.substInd_not_mem (σ x) (t.subst σ) α (hσ x)).symm
    | .fvar β =>
      simp only [Term.substInd, Term.subst]
      split_ifs <;> rfl
    | .func f ts =>
      simp only [Term.substInd, Term.subst]
      congr 1
      funext i
      exact Term.subst_substInd σ (ts i) t α hσ
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp [Term.substInd, Term.subst, Term.subst_substInd σ s₁ t α hσ,
        Term.subst_substInd σ s₂ t α hσ]
    | .fst s => simp [Term.substInd, Term.subst, Term.subst_substInd σ s t α hσ]
    | .snd s => simp [Term.substInd, Term.subst, Term.subst_substInd σ s t α hσ]
    | @Term.lam _ _ A_ty _ s =>
      simp only [Term.substInd, Term.subst]
      congr 1
      have hσ' : ∀ {V} (x : Var (A_ty :: Γ) V), α ∉ (liftSubst σ x).freeIndVars := by
        intro V x
        cases x with
        | vz => simp [liftSubst, Term.freeIndVars]
        | vs y => simpa [liftSubst, Term.weaken] using hσ y
      rw [Term.subst_substInd (liftSubst σ) s t.weaken α hσ']
      congr 1
      simp only [Term.weaken, Term.subst_ren, Term.ren_subst]
      rfl
    | .app s₁ s₂ =>
      simp [Term.substInd, Term.subst, Term.subst_substInd σ s₁ t α hσ,
        Term.subst_substInd σ s₂ t α hσ]
    | .ite A u v =>
      simp [Term.substInd, Term.subst, QfProp.subst_substInd σ A t α hσ,
        Term.subst_substInd σ u t α hσ, Term.subst_substInd σ v t α hσ]

  /-- Simultaneous `λ`-substitution commutes with `substInd` on propositions when `α` is not free
  in `σ`. -/
  theorem QfProp.subst_substInd {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) (A : QfProp L Γ) (t : Term L Γ .iota) (α : ℕ)
      (hσ : ∀ {V} (x : Var Γ V), α ∉ (σ x).freeIndVars) :
      (A.substInd t α).subst σ = (A.subst σ).substInd (t.subst σ) α := by
    match A with
    | .rel r ts =>
      simp only [QfProp.substInd, QfProp.subst]
      congr 1
      funext i
      exact Term.subst_substInd σ (ts i) t α hσ
    | .eq u v =>
      simp [QfProp.substInd, QfProp.subst, Term.subst_substInd σ u t α hσ,
        Term.subst_substInd σ v t α hσ]
    | .or A B =>
      simp [QfProp.substInd, QfProp.subst, QfProp.subst_substInd σ A t α hσ,
        QfProp.subst_substInd σ B t α hσ]
    | .not A =>
      simp [QfProp.substInd, QfProp.subst, QfProp.subst_substInd σ A t α hσ]
end

/-- Single-variable `subst0` commutes with `substInd` when `α` is not free in `v`. -/
theorem Term.subst0_substInd {Γ : List Ty} {W U : Ty}
    (s : Term L (W :: Γ) U) (v : Term L Γ W) (t : Term L (W :: Γ) .iota) (α : ℕ)
    (hv : α ∉ v.freeIndVars) :
    (s.substInd t α).subst0 v = (s.subst0 v).substInd (t.subst0 v) α := by
  refine Term.subst_substInd (subst0Env v) s t α ?_
  intro V x
  cases x with
  | vz => exact hv
  | vs _ => simp [Term.freeIndVars]

mutual
  /-- Commutation of `substInd` after simultaneous `λ`-substitution `subst` on terms. -/
  theorem Term.substInd_subst {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) {U : Ty} (s : Term L Γ U)
      (t₀ : Term L Γ .iota) (t : Term L Δ .iota) (α : ℕ)
      (ht : t₀.subst (fun x ↦ (σ x).substInd t α) = t) :
      (s.subst σ).substInd t α = (s.substInd t₀ α).subst (fun x ↦ (σ x).substInd t α) := by
    match s with
    | .bvar _ => rfl
    | .fvar β =>
      simp only [Term.subst, Term.substInd]
      split_ifs with hβα
      · exact ht.symm
      · rfl
    | .func f ts =>
      simp only [Term.subst, Term.substInd]
      congr 1
      funext i
      exact Term.substInd_subst σ (ts i) t₀ t α ht
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp [Term.subst, Term.substInd, Term.substInd_subst σ s₁ t₀ t α ht,
        Term.substInd_subst σ s₂ t₀ t α ht]
    | .fst s => simp [Term.subst, Term.substInd, Term.substInd_subst σ s t₀ t α ht]
    | .snd s => simp [Term.subst, Term.substInd, Term.substInd_subst σ s t₀ t α ht]
    | @Term.lam _ _ A_ty _ s =>
      simp only [Term.subst, Term.substInd]
      congr 1
      have hlift :
          ∀ {W} (x : Var (A_ty :: Γ) W),
            (liftSubst σ x).substInd (t.weaken (W := A_ty)) α =
              liftSubst (fun y ↦ (σ y).substInd t α) x := by
        intro W x
        cases x with
        | vz => rfl
        | vs y =>
          simp only [liftSubst, Term.weaken]
          exact (Term.ren_substInd (fun z ↦ .vs z) (σ y) t α).symm
      have ht' :
          (t₀.weaken (W := A_ty)).subst (fun x ↦ (liftSubst σ x).substInd t.weaken α) =
            t.weaken := by
        rw [Term.subst_congr hlift]
        simp only [Term.weaken, Term.subst_ren, liftSubst]
        rw [← Term.ren_subst, ht]
      rw [Term.substInd_subst (liftSubst σ) s (t₀.weaken (W := A_ty)) (t.weaken (W := A_ty)) α ht']
      exact Term.subst_congr hlift (s.substInd t₀.weaken α)
    | .app s₁ s₂ =>
      simp [Term.subst, Term.substInd, Term.substInd_subst σ s₁ t₀ t α ht,
        Term.substInd_subst σ s₂ t₀ t α ht]
    | .ite A u v =>
      simp [Term.subst, Term.substInd, QfProp.substInd_subst σ A t₀ t α ht,
        Term.substInd_subst σ u t₀ t α ht, Term.substInd_subst σ v t₀ t α ht]

  /-- Commutation of `substInd` after simultaneous `λ`-substitution `subst` on propositions. -/
  theorem QfProp.substInd_subst {Γ Δ : List Ty}
      (σ : ∀ {U}, Var Γ U → Term L Δ U) (A : QfProp L Γ)
      (t₀ : Term L Γ .iota) (t : Term L Δ .iota) (α : ℕ)
      (ht : t₀.subst (fun x ↦ (σ x).substInd t α) = t) :
      (A.subst σ).substInd t α = (A.substInd t₀ α).subst (fun x ↦ (σ x).substInd t α) := by
    match A with
    | .rel r ts =>
      simp only [QfProp.subst, QfProp.substInd]
      congr 1
      funext i
      exact Term.substInd_subst σ (ts i) t₀ t α ht
    | .eq u v =>
      simp [QfProp.subst, QfProp.substInd, Term.substInd_subst σ u t₀ t α ht,
        Term.substInd_subst σ v t₀ t α ht]
    | .or A B =>
      simp [QfProp.subst, QfProp.substInd, QfProp.substInd_subst σ A t₀ t α ht,
        QfProp.substInd_subst σ B t₀ t α ht]
    | .not A =>
      simp [QfProp.subst, QfProp.substInd, QfProp.substInd_subst σ A t₀ t α ht]
end

/-- `substInd` distributes over single-variable `subst0` on terms. -/
theorem Term.substInd_subst0 {Γ : List Ty} {W U : Ty}
    (s : Term L (W :: Γ) U) (v : Term L Γ W) (t : Term L Γ .iota) (α : ℕ) :
    (s.subst0 v).substInd t α = (s.substInd t.weaken α).subst0 (v.substInd t α) := by
  have ht : t.weaken.subst (fun x ↦ (subst0Env v x).substInd t α) = t := by
    rw [Term.subst_weaken]
    simp only [subst0Env_vs, Term.substInd, Term.subst_bvar]
  rw [← Term.subst_subst0Env, Term.substInd_subst (subst0Env v) s t.weaken t α ht,
    ← Term.subst_subst0Env]
  refine Term.subst_congr (fun x ↦ ?_) _
  cases x <;> rfl

mutual
  /-- Commutation of two individual-variable substitutions on terms when `β ≠ α` and
  `β ∉ t.freeIndVars`. -/
  theorem Term.substInd_comm {Γ : List Ty} {U : Ty} (s : Term L Γ U)
      (u t : Term L Γ .iota) (β α : ℕ)
      (hne : β ≠ α) (hβ : β ∉ t.freeIndVars) :
      (s.substInd u β).substInd t α = (s.substInd t α).substInd (u.substInd t α) β := by
    match s with
    | .bvar _ => rfl
    | .fvar γ =>
      by_cases hγβ : γ = β
      · subst hγβ
        simp [Term.substInd, hne]
      · by_cases hγα : γ = α
        · subst hγα
          simp [Term.substInd, hγβ, Term.substInd_not_mem t (u.substInd t γ) β hβ]
        · simp [Term.substInd, hγβ, hγα]
    | .func f ts =>
      simp only [Term.substInd]
      congr 1
      funext i
      exact Term.substInd_comm (ts i) u t β α hne hβ
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp [Term.substInd, Term.substInd_comm s₁ u t β α hne hβ,
        Term.substInd_comm s₂ u t β α hne hβ]
    | .fst s => simp [Term.substInd, Term.substInd_comm s u t β α hne hβ]
    | .snd s => simp [Term.substInd, Term.substInd_comm s u t β α hne hβ]
    | @Term.lam _ _ A_ty _ s =>
      simp only [Term.substInd]
      congr 1
      have hβ' : β ∉ (t.weaken (W := A_ty)).freeIndVars := by simpa [Term.weaken] using hβ
      rw [Term.substInd_comm s (u.weaken (W := A_ty)) (t.weaken (W := A_ty)) β α hne hβ']
      congr 1
      exact (Term.ren_substInd (fun x ↦ .vs x) u t α).symm
    | .app s₁ s₂ =>
      simp [Term.substInd, Term.substInd_comm s₁ u t β α hne hβ,
        Term.substInd_comm s₂ u t β α hne hβ]
    | .ite A u₁ u₂ =>
      simp [Term.substInd, QfProp.substInd_comm A u t β α hne hβ,
        Term.substInd_comm u₁ u t β α hne hβ, Term.substInd_comm u₂ u t β α hne hβ]

  /-- Commutation of two individual-variable substitutions on propositions. -/
  theorem QfProp.substInd_comm {Γ : List Ty} (A : QfProp L Γ)
      (u t : Term L Γ .iota) (β α : ℕ)
      (hne : β ≠ α) (hβ : β ∉ t.freeIndVars) :
      (A.substInd u β).substInd t α = (A.substInd t α).substInd (u.substInd t α) β := by
    match A with
    | .rel r ts =>
      simp only [QfProp.substInd]
      congr 1
      funext i
      exact Term.substInd_comm (ts i) u t β α hne hβ
    | .eq v₁ v₂ =>
      simp [QfProp.substInd, Term.substInd_comm v₁ u t β α hne hβ,
        Term.substInd_comm v₂ u t β α hne hβ]
    | .or A B =>
      simp [QfProp.substInd, QfProp.substInd_comm A u t β α hne hβ,
        QfProp.substInd_comm B u t β α hne hβ]
    | .not A =>
      simp [QfProp.substInd, QfProp.substInd_comm A u t β α hne hβ]
end

mutual
  /-- Substituting an individual variable for itself is the identity on terms. -/
  @[simp]
  theorem Term.substInd_fvar_self {Γ : List Ty} {U : Ty} (s : Term L Γ U) (α : ℕ) :
      s.substInd (.fvar α) α = s := by
    match s with
    | .bvar _ => rfl
    | .fvar β => simp only [Term.substInd]; split_ifs with h <;> simp [h]
    | .func f ts =>
      simp only [Term.substInd]
      congr 1
      funext i
      exact Term.substInd_fvar_self (ts i) α
    | .eps => rfl
    | .pair s₁ s₂ =>
      simp [Term.substInd, Term.substInd_fvar_self s₁ α, Term.substInd_fvar_self s₂ α]
    | .fst s => simp [Term.substInd, Term.substInd_fvar_self s α]
    | .snd s => simp [Term.substInd, Term.substInd_fvar_self s α]
    | .lam s =>
      simpa [Term.substInd, Term.weaken, Term.ren] using Term.substInd_fvar_self s α
    | .app s₁ s₂ =>
      simp [Term.substInd, Term.substInd_fvar_self s₁ α, Term.substInd_fvar_self s₂ α]
    | .ite A u v =>
      simp [Term.substInd, QfProp.substInd_fvar_self A α,
        Term.substInd_fvar_self u α, Term.substInd_fvar_self v α]

  /-- Substituting an individual variable for itself is the identity on propositions. -/
  @[simp]
  theorem QfProp.substInd_fvar_self {Γ : List Ty} (A : QfProp L Γ) (α : ℕ) :
      A.substInd (.fvar α) α = A := by
    match A with
    | .rel r ts =>
      simp only [QfProp.substInd]
      congr 1
      funext i
      exact Term.substInd_fvar_self (ts i) α
    | .eq u v => simp [QfProp.substInd, Term.substInd_fvar_self u α, Term.substInd_fvar_self v α]
    | .or A B =>
      simp [QfProp.substInd, QfProp.substInd_fvar_self A α, QfProp.substInd_fvar_self B α]
    | .not A => simp [QfProp.substInd, QfProp.substInd_fvar_self A α]
end

/-- Substituting for an individual variable in a canonical type inhabitant leaves it unchanged. -/
@[simp]
theorem Term.substInd_inhabitant {Γ : List Ty} (c : L.Constants) (U : Ty)
    (t : Term L Γ .iota) (α : ℕ) :
    (Term.inhabitant c (Γ := Γ) U).substInd t α = Term.inhabitant c (Γ := Γ) U :=
  Term.substInd_not_mem _ t α (by simp)

/-- Substituting for an individual variable in an embedded closed first-order term is a no-op. -/
@[simp]
theorem Term.substInd_ofClosedFOTerm {Γ : List Ty} (s : L.Term Empty)
    (t : Term L Γ .iota) (α : ℕ) :
    (Term.ofClosedFOTerm (Γ := Γ) s).substInd t α = Term.ofClosedFOTerm (Γ := Γ) s :=
  Term.substInd_not_mem _ t α (by simp)

/-- `substInd` on an embedded first-order term matches `FirstOrder.Language.Term.subst` when
substituting another embedded first-order term. -/
theorem Term.substInd_ofFOTerm {Γ : List Ty} (s : L.Term ℕ) (t : L.Term ℕ) (α : ℕ) :
    (Term.ofFOTerm (Γ := Γ) s).substInd (Term.ofFOTerm t) α =
      Term.ofFOTerm (s.subst (fun β ↦ if β = α then t else .var β)) := by
  induction s with
  | var β =>
    simp only [Term.ofFOTerm_var, Term.substInd, FirstOrder.Language.Term.subst]
    split_ifs <;> rfl
  | func f ts ih =>
    simp only [Term.ofFOTerm_func, Term.substInd, FirstOrder.Language.Term.subst]
    congr 1
    funext i
    exact ih i

end Papers.arxiv_2603_14933
