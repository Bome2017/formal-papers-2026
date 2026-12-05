module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Petrukhin, "On Three-Valued
   Dependence-Like Logics", arXiv:2610.08293 (v1), https://arxiv.org/abs/2610.08293, DOI:
   https://doi.org/10.12775/LLP.2026.016. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08293.Invertibility

/-!
# Height-Preserving Invertibility for Disjunction Rules in **BSC** (Theorem 3.4)

This file continues the formalization of Theorem 3.4 of Yaroslav
Petrukhin, *"On Three-Valued Dependence-Like Logics"* (`arXiv:2610.08293v1`), Section 3,
establishing height-preserving invertibility in `BSCAtomicDeriv` for all
four disjunction inference rules $(\Rightarrow\vee\mid)$, $(\vee\Rightarrow\mid)$,
$(\mid\Rightarrow\vee)$, and $(\mid\vee\Rightarrow)$ (six premise lemmas).
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section HeightPreservingInvertibilityOr

variable {P : Type*}

private theorem inv_swapRL22 {n : ℕ} {A B C D : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ B ::ₘ C ::ₘ D ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, C ::ₘ D ::ₘ A ::ₘ B ::ₘ Δ), (Φ, Ψ)) := by
  rw [Multiset.cons_swap B C, Multiset.cons_swap A C,
    Multiset.cons_swap B D, Multiset.cons_swap A D] at h
  exact h

private theorem inv_swapRR22 {n : ℕ} {A B C D : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ B ::ₘ C ::ₘ D ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, C ::ₘ D ::ₘ A ::ₘ B ::ₘ Ψ)) := by
  rw [Multiset.cons_swap B C, Multiset.cons_swap A C,
    Multiset.cons_swap B D, Multiset.cons_swap A D] at h
  exact h

private theorem stepBin {n₁ n₂ : ℕ} {B₁' B₂' B' : Bisequent P}
    (rule : ∀ {k₁ k₂ : ℕ},
      BSCAtomicDeriv k₁ B₁' → BSCAtomicDeriv k₂ B₂' → BSCAtomicDeriv (max k₁ k₂ + 1) B')
    (h₁ : n₁ < max n₁ n₂ + 1 → ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁')
    (h₂ : n₂ < max n₁ n₂ + 1 → ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂') :
    ∃ m ≤ max n₁ n₂ + 1, BSCAtomicDeriv m B' :=
  invStepBinary rule
    (h₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)))
    (h₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)))

private theorem stepTern {n₁ n₂ n₃ : ℕ} {B₁' B₂' B₃' B' : Bisequent P}
    (rule : ∀ {k₁ k₂ k₃ : ℕ}, BSCAtomicDeriv k₁ B₁' → BSCAtomicDeriv k₂ B₂' →
      BSCAtomicDeriv k₃ B₃' → BSCAtomicDeriv (max (max k₁ k₂) k₃ + 1) B')
    (h₁ : n₁ < max (max n₁ n₂) n₃ + 1 → ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁')
    (h₂ : n₂ < max (max n₁ n₂) n₃ + 1 → ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂')
    (h₃ : n₃ < max (max n₁ n₂) n₃ + 1 → ∃ m₃ ≤ n₃, BSCAtomicDeriv m₃ B₃') :
    ∃ m ≤ max (max n₁ n₂) n₃ + 1, BSCAtomicDeriv m B' :=
  invStepTernary rule
    (h₁ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
    (h₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
    (h₃ (Nat.lt_succ_of_le (Nat.le_max_right _ _)))

/-- Height-preserving invertibility of $(\Rightarrow\vee\mid)$. -/
theorem bscAtomic_inv_orRightLeft {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.or A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ B ::ₘ Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, PropFormula.or A B ::ₘ Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h2))⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΔ.symm
      exact inv_swapRL2 (invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftRight
        (inv_swapRL2 (inv_swapRL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΔ.symm
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapRL2 (invStepBinary BSCAtomicDeriv.andRightLeft
        (inv_swapRL2 (inv_swapRL2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)))
        (inv_swapRL2 (inv_swapRL2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂))))
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΔ with ⟨hhead, htail⟩ | ⟨_, Δ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · rw [Multiset.cons_swap _ _ Δ', Multiset.cons_swap _ _ (_ ::ₘ Δ')] at hd₁
        have h1 := ih _ (Nat.lt_succ_self _) hd₁
        obtain ⟨m, hm, hd'⟩ := inv_swapRL22 (Δ := Δ') h1
        have hd'' := BSCAtomicDeriv.orRightLeft hd'
        exact inv_swapRL2 ⟨m + 1, Nat.succ_le_succ hm, hd''⟩
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΔ.symm
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact inv_swapRL2 (invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapRL2 (inv_swapRL2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)))
        (inv_swapRL2 (inv_swapRL2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)))
        (inv_swapRL2 (inv_swapRL2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (inv_swapRL2 (inv_swapRL2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)))
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\vee\Rightarrow\mid)$, left premise. -/
theorem bscAtomic_inv_orLeftLeft_left {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΓ.symm
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightRight
        (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΓ.symm
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.andLeftLeft
        (inv_swapLL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΓ with ⟨hhead, htail⟩ | ⟨_, Γ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_succ_of_le (Nat.le_max_left _ _), hd₁⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapLL (invStepBinary BSCAtomicDeriv.orLeftLeft
          (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impRightLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΓ.symm
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      rw [Multiset.cons_swap] at hd₃
      exact inv_swapLL (invStepTernary BSCAtomicDeriv.impLeftLeft
        (inv_swapLL2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.impLeftRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))

/-- Height-preserving invertibility of $(\vee\Rightarrow\mid)$, right premise. -/
theorem bscAtomic_inv_orLeftLeft_right {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((B ::ₘ Γ, Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΓ.symm
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightRight
        (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΓ.symm
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.andLeftLeft
        (inv_swapLL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΓ with ⟨hhead, htail⟩ | ⟨_, Γ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_succ_of_le (Nat.le_max_right _ _), hd₂⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapLL (invStepBinary BSCAtomicDeriv.orLeftLeft
          (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impRightLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΓ.symm
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      rw [Multiset.cons_swap] at hd₃
      exact inv_swapLL (invStepTernary BSCAtomicDeriv.impLeftLeft
        (inv_swapLL2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))

/-- Height-preserving invertibility of $(\mid\Rightarrow\vee)$. -/
theorem bscAtomic_inv_orRightRight {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.or A B ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (Φ, PropFormula.or A B ::ₘ Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h2))⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, Multiset.mem_cons_of_mem
          (Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h2))⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftLeft
        (inv_swapRR2 (inv_swapRR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΨ.symm
      exact inv_swapRR2 (invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΨ.symm
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapRR2 (invStepBinary BSCAtomicDeriv.andRightRight
        (inv_swapRR2 (inv_swapRR2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)))
        (inv_swapRR2 (inv_swapRR2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂))))
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      rcases Multiset.cons_eq_cons.mp hΨ with ⟨hhead, htail⟩ | ⟨_, Ψ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · rw [Multiset.cons_swap _ _ Ψ', Multiset.cons_swap _ _ (_ ::ₘ Ψ')] at hd₁
        have h1 := ih _ (Nat.lt_succ_self _) hd₁
        obtain ⟨m, hm, hd'⟩ := inv_swapRR22 (Ψ := Ψ') h1
        have hd'' := BSCAtomicDeriv.orRightRight hd'
        exact inv_swapRR2 ⟨m + 1, Nat.succ_le_succ hm, hd''⟩
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impRightLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap _ _ Ψ, Multiset.cons_swap _ _ (_ ::ₘ Ψ)] at hd₂
      rw [Multiset.cons_swap] at hd₃
      exact invStepTernary BSCAtomicDeriv.impLeftLeft
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)
        (inv_swapRR22 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapRR2 (inv_swapRR2 (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΨ.symm
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapRR2 (invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapRR2 (inv_swapRR2 (ih _ (Nat.lt_succ_self _) hd₁))))

/-- Height-preserving invertibility of $(\mid\vee\Rightarrow)$, left premise. -/
theorem bscAtomic_inv_orLeftRight_left {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightLeft
        (inv_swapLR (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΦ.symm
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΦ.symm
      rw [Multiset.cons_swap _ _ Φ', Multiset.cons_swap _ _ (_ ::ₘ Φ')] at hd₁
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.andLeftRight
        (inv_swapLR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_succ_of_le (Nat.le_max_left _ _), hd₁⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapLR (invStepBinary BSCAtomicDeriv.orLeftRight
          (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΦ.symm
      rw [Multiset.cons_swap] at hd₂
      exact inv_swapLR (invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\vee\Rightarrow)$, right premise. -/
theorem bscAtomic_inv_orLeftRight_right {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (B ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_or q A B) h1), h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightLeft
        (inv_swapLR (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or _ A B) hΦ.symm
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or _ _ A B) hΦ.symm
      rw [Multiset.cons_swap _ _ Φ', Multiset.cons_swap _ _ (_ ::ₘ Φ')] at hd₁
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.andLeftRight
        (inv_swapLR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_succ_of_le (Nat.le_max_right _ _), hd₂⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapLR (invStepBinary BSCAtomicDeriv.orLeftRight
          (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp A B _ _).symm hΦ.symm
      rw [Multiset.cons_swap] at hd₂
      exact inv_swapLR (invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

end HeightPreservingInvertibilityOr

end Papers.arxiv_2610_08293
