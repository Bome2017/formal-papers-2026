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
# Height-Preserving Invertibility for Conjunction Rules in **BSC**

This file proves height-preserving invertibility (Theorem 3.4 of Yaroslav Petrukhin, *"On
Three-Valued Dependence-Like Logics"*, `arXiv:2610.08293v1`, Section 3) in the atomic-axiom
bisequent calculus `BSCAtomicDeriv` for the four conjunction rules of **BSC**:

- `bscAtomic_inv_andLeftLeft` for $(\wedge\Rightarrow\mid)$;
- `bscAtomic_inv_andRightLeft_left` and `bscAtomic_inv_andRightLeft_right` for
  $(\Rightarrow\wedge\mid)$;
- `bscAtomic_inv_andLeftRight` for $(\mid\wedge\Rightarrow)$;
- `bscAtomic_inv_andRightRight_left` and `bscAtomic_inv_andRightRight_right` for
  $(\mid\Rightarrow\wedge)$.

All proofs are constructive over standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section ConjunctionInvertibility

variable {P : Type*}

private theorem inv_swapLL2r {n : ℕ} {X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Y ::ₘ Z ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Z ::ₘ X ::ₘ Y ::ₘ Γ, Δ), (Φ, Ψ)) :=
  inv_swapLL2 (inv_swapLL2 h)

private theorem inv_swapLR2r {n : ℕ} {X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Y ::ₘ Z ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Z ::ₘ X ::ₘ Y ::ₘ Φ, Ψ)) :=
  inv_swapLR2 (inv_swapLR2 h)

private theorem inv_swapLL22 {n : ℕ} {W X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((W ::ₘ X ::ₘ Y ::ₘ Z ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Y ::ₘ Z ::ₘ W ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap W Y,
    Multiset.cons_swap X Z, Multiset.cons_swap W Z] at h
  exact h

private theorem inv_swapLR22 {n : ℕ} {W X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (W ::ₘ X ::ₘ Y ::ₘ Z ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Y ::ₘ Z ::ₘ W ::ₘ X ::ₘ Φ, Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap W Y,
    Multiset.cons_swap X Z, Multiset.cons_swap W Z] at h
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

/-- Height-preserving invertibility of $(\wedge\Rightarrow\mid)$. -/
theorem bscAtomic_inv_andLeftLeft {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.and A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((PropFormula.and A B ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h1)), h2⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h1)), h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΓ
      exact inv_swapLL2 (invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁))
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
        (inv_swapLL2r (ih _ (Nat.lt_succ_self _) hd₁))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΓ with ⟨hhead, htail⟩ | ⟨_, Γ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · rw [Multiset.cons_swap _ (PropFormula.and A B),
          Multiset.cons_swap _ (PropFormula.and A B)] at hd₁
        have h1 := ih _ (Nat.lt_succ_self _) hd₁
        obtain ⟨m, hm, hd'⟩ := inv_swapLL22 (Γ := Γ') h1
        have hd'' := BSCAtomicDeriv.andLeftLeft hd'
        exact inv_swapLL2 ⟨m + 1, Nat.succ_le_succ hm, hd''⟩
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
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΓ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapLL2 (invStepBinary BSCAtomicDeriv.orLeftLeft
        (inv_swapLL2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapLL2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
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
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΓ
      rw [Multiset.cons_swap _ (PropFormula.and A B),
        Multiset.cons_swap _ (PropFormula.and A B)] at hd₁
      rw [Multiset.cons_swap] at hd₃
      exact inv_swapLL2 (invStepTernary BSCAtomicDeriv.impLeftLeft
        (inv_swapLL22 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (inv_swapLL2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.impLeftRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapLL2r (ih _ (Nat.lt_succ_self _) hd₁))

/-- Height-preserving invertibility of $(\Rightarrow\wedge\mid)$ (left premise). -/
theorem bscAtomic_inv_andRightLeft_left {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΔ
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΔ with ⟨hhead, htail⟩ | ⟨_, Δ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ_of_le (Nat.le_max_left _ _), hd₁⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapRL (invStepBinary BSCAtomicDeriv.andRightLeft
          (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΔ
      rw [Multiset.cons_swap _ _ Δ', Multiset.cons_swap _ _ (_ ::ₘ Δ')] at hd₁
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.orRightLeft
        (inv_swapRL2 (ih _ (Nat.lt_succ_self _) hd₁)))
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
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΔ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact inv_swapRL (invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapRL (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapRL (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\Rightarrow\wedge\mid)$ (right premise). -/
theorem bscAtomic_inv_andRightLeft_right {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩)
      · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΔ
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΔ with ⟨hhead, htail⟩ | ⟨_, Δ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ_of_le (Nat.le_max_right _ _), hd₂⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapRL (invStepBinary BSCAtomicDeriv.andRightLeft
          (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΔ
      rw [Multiset.cons_swap _ _ Δ', Multiset.cons_swap _ _ (_ ::ₘ Δ')] at hd₁
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.orRightLeft
        (inv_swapRL2 (ih _ (Nat.lt_succ_self _) hd₁)))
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
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΔ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact inv_swapRL (invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapRL (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapRL (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\wedge\Rightarrow)$. -/
theorem bscAtomic_inv_andLeftRight {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.and A B ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ B ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.and A B ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h1)), h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightLeft
        (inv_swapLR2r (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', hΦ1, hΦ2⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΦ
      subst hΦ1 hΦ2
      exact inv_swapLR2 (invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁))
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
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · rw [Multiset.cons_swap _ (PropFormula.and A B),
          Multiset.cons_swap _ (PropFormula.and A B)] at hd₁
        have h1 := ih _ (Nat.lt_succ_self _) hd₁
        obtain ⟨m, hm, hd'⟩ := inv_swapLR22 (Φ := Φ') h1
        have hd'' := BSCAtomicDeriv.andLeftRight hd'
        exact inv_swapLR2 ⟨m + 1, Nat.succ_le_succ hm, hd''⟩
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
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΦ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapLR2 (invStepBinary BSCAtomicDeriv.orLeftRight
        (inv_swapLR2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapLR2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapLR2r (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapLR2r (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapLR2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΦ
      rw [Multiset.cons_swap] at hd₂
      exact inv_swapLR2 (invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (inv_swapLR2r (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\Rightarrow\wedge)$ (left premise). -/
theorem bscAtomic_inv_andRightRight_left {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftLeft
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΨ
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁))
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
      rcases Multiset.cons_eq_cons.mp hΨ with ⟨hhead, htail⟩ | ⟨_, Ψ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ_of_le (Nat.le_max_left _ _), hd₁⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapRR (invStepBinary BSCAtomicDeriv.andRightRight
          (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΨ
      rw [Multiset.cons_swap _ _ Ψ', Multiset.cons_swap _ _ (_ ::ₘ Ψ')] at hd₁
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.orRightRight
        (inv_swapRR2 (ih _ (Nat.lt_succ_self _) hd₁)))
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
        (inv_swapRR2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁)))

/-- Height-preserving invertibility of $(\mid\Rightarrow\wedge)$ (right premise). -/
theorem bscAtomic_inv_andRightRight_right {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, B ::ₘ Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, Multiset.mem_cons_of_mem
          (mem_of_mem_cons_of_ne (fun q ↦ var_ne_and q A B) h2)⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negLeftLeft
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and _ A B).symm hΨ
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁))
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
      rcases Multiset.cons_eq_cons.mp hΨ with ⟨hhead, htail⟩ | ⟨_, Ψ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hhead
        subst htail; exact ⟨_, Nat.le_succ_of_le (Nat.le_max_right _ _), hd₂⟩
      · rw [Multiset.cons_swap] at hd₁ hd₂
        exact inv_swapRR (invStepBinary BSCAtomicDeriv.andRightRight
          (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_or A B _ _) hΨ
      rw [Multiset.cons_swap _ _ Ψ', Multiset.cons_swap _ _ (_ ::ₘ Ψ')] at hd₁
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.orRightRight
        (inv_swapRR2 (ih _ (Nat.lt_succ_self _) hd₁)))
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
        (inv_swapRR2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp A B _ _) hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁)))

end ConjunctionInvertibility

end Papers.arxiv_2610_08293
