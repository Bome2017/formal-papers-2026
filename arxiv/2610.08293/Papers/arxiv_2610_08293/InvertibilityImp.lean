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
# Height-Preserving Invertibility of Implication Rules in **BSC** (Theorem 3.4)

This file completes the height-preserving invertibility analysis of Theorem 3.4 in Yaroslav
Petrukhin, *"On Three-Valued Dependence-Like Logics"*
(`arXiv:2610.08293v1`), Section 3, for all four implication rules of the
atomic-axiom bisequent calculus `BSCAtomicDeriv`:

- `bscAtomic_inv_impRightLeft_first`, `bscAtomic_inv_impRightLeft_second`,
  `bscAtomic_inv_impRightLeft_third`: invertibility of $(\Rightarrow\rightarrow\mid)$ for all
  three premises.
- `bscAtomic_inv_impLeftLeft_first`, `bscAtomic_inv_impLeftLeft_second`,
  `bscAtomic_inv_impLeftLeft_third`: invertibility of $(\rightarrow\Rightarrow\mid)$ for all
  three premises.
- `bscAtomic_inv_impLeftRight_left`, `bscAtomic_inv_impLeftRight_right`: invertibility of
  $(\mid\rightarrow\Rightarrow)$ for both premises.
- `bscAtomic_inv_impRightRight`: invertibility of $(\mid\Rightarrow\rightarrow)$ for its
  premise.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section ImplicationInvertibility

variable {P : Type*}

private theorem inv_swapLL2r {n : ℕ} {X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Y ::ₘ Z ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Z ::ₘ X ::ₘ Y ::ₘ Γ, Δ), (Φ, Ψ)) :=
  inv_swapLL2 (inv_swapLL2 h)

private theorem inv_swapRR2r {n : ℕ} {X Y Z : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Y ::ₘ Z ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, Z ::ₘ X ::ₘ Y ::ₘ Ψ)) :=
  inv_swapRR2 (inv_swapRR2 h)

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

private theorem bscAtomic_inv_impRightLeft_gen {n : ℕ} {A B X Y : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hbase : ∀ {k₁ k₂ k₃ : ℕ} {Γ₀ Δ₀ Φ₀ Ψ₀ : Multiset (PropFormula P)},
      BSCAtomicDeriv k₁ ((Γ₀, B ::ₘ Δ₀), (A ::ₘ Φ₀, Ψ₀)) →
      BSCAtomicDeriv k₂ ((Γ₀, A ::ₘ Δ₀), (A ::ₘ Φ₀, Ψ₀)) →
      BSCAtomicDeriv k₃ ((Γ₀, B ::ₘ Δ₀), (B ::ₘ Φ₀, Ψ₀)) →
      ∃ m ≤ max (max k₁ k₂) k₃ + 1, BSCAtomicDeriv m ((Γ₀, Y ::ₘ Δ₀), (X ::ₘ Φ₀, Ψ₀)))
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Y ::ₘ Δ), (X ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1,
          Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h2)⟩)
      · exact Or.inr (Or.inr ⟨p, Multiset.mem_cons_of_mem h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp _ A B).symm hΔ
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.negRightLeft
        (inv_swapLR (ih _ (Nat.lt_succ_self _) hd₁)))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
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
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp _ _ A B).symm hΔ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapRL (invStepBinary BSCAtomicDeriv.andRightLeft
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.andLeftRight
        (inv_swapLR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp _ _ A B).symm hΔ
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
      exact inv_swapLR (invStepBinary BSCAtomicDeriv.orLeftRight
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΔ with ⟨hhead, htail⟩ | ⟨_, Δ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hhead; subst htail
        exact hbase hd₁ hd₂ hd₃
      · rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
        exact inv_swapRL (invStepTernary BSCAtomicDeriv.impRightLeft
          (inv_swapRL (inv_swapLR (ih _
            (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)))
          (inv_swapRL (inv_swapLR (ih _
            (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)))
          (inv_swapRL (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepTern BSCAtomicDeriv.impLeftLeft
        (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂) (fun h ↦ ih _ h hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapLR (invStepBinary BSCAtomicDeriv.impLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\Rightarrow\rightarrow\mid)$ for its first premise. -/
theorem bscAtomic_inv_impRightLeft_first {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (A ::ₘ Φ, Ψ)) :=
  bscAtomic_inv_impRightLeft_gen (fun hd₁ _ _ ↦ ⟨_,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)),
    hd₁⟩) hd

/-- Height-preserving invertibility of $(\Rightarrow\rightarrow\mid)$ for its second premise. -/
theorem bscAtomic_inv_impRightLeft_second {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (A ::ₘ Φ, Ψ)) :=
  bscAtomic_inv_impRightLeft_gen (fun _ hd₂ _ ↦ ⟨_,
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)),
    hd₂⟩) hd

/-- Height-preserving invertibility of $(\Rightarrow\rightarrow\mid)$ for its third premise. -/
theorem bscAtomic_inv_impRightLeft_third {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (B ::ₘ Φ, Ψ)) :=
  bscAtomic_inv_impRightLeft_gen (fun _ _ hd₃ ↦ ⟨_,
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _), hd₃⟩) hd

private theorem add_cons_two {α : Type*} (M : Multiset α) (X Y : α) (N : Multiset α) :
    M + (X ::ₘ Y ::ₘ N) = X ::ₘ Y ::ₘ (M + N) := by
  rw [Multiset.add_cons, Multiset.add_cons]

private theorem bscAtomic_inv_impLeftLeft_gen {n : ℕ} {A B : PropFormula P}
    {L R Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hbase : ∀ {k₁ k₂ k₃ : ℕ} {Γ₀ Δ₀ Φ₀ Ψ₀ : Multiset (PropFormula P)},
      BSCAtomicDeriv k₁ ((A ::ₘ B ::ₘ Γ₀, Δ₀), (Φ₀, Ψ₀)) →
      BSCAtomicDeriv k₂ ((Γ₀, Δ₀), (Φ₀, A ::ₘ B ::ₘ Ψ₀)) →
      BSCAtomicDeriv k₃ ((B ::ₘ Γ₀, Δ₀), (Φ₀, A ::ₘ Ψ₀)) →
      ∃ m ≤ max (max k₁ k₂) k₃ + 1, BSCAtomicDeriv m ((L + Γ₀, Δ₀), (Φ₀, R + Ψ₀)))
    (hd : BSCAtomicDeriv n ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((L + Γ, Δ), (Φ, R + Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_add.mpr
          (Or.inr (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h1)),
          Multiset.mem_add.mpr (Or.inr h2)⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_add.mpr
          (Or.inr (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h1)), h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, Multiset.mem_add.mpr (Or.inr h2)⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp _ A B).symm hΓ
      have h1 := ih _ (Nat.lt_succ_self _) hd₁
      rw [Multiset.add_cons] at h1; rw [Multiset.add_cons]
      exact invStepUnary BSCAtomicDeriv.negLeftLeft h1
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      have h1 := ih _ (Nat.lt_succ_self _) hd₁
      rw [Multiset.add_cons] at h1; rw [Multiset.add_cons]
      exact invStepUnary BSCAtomicDeriv.negRightRight h1
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp _ _ A B).symm hΓ
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      have h1 := ih _ (Nat.lt_succ_self _) hd₁
      rw [add_cons_two] at h1; rw [Multiset.add_cons]
      exact invStepUnary BSCAtomicDeriv.andLeftLeft h1
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      have h1 := ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁
      have h2 := ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂
      rw [Multiset.add_cons] at h1 h2; rw [Multiset.add_cons]
      exact invStepBinary BSCAtomicDeriv.andRightRight h1 h2
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp _ _ A B).symm hΓ
      rw [Multiset.cons_swap] at hd₁ hd₂
      have h1 := ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁
      have h2 := ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂
      rw [Multiset.add_cons] at h1 h2; rw [Multiset.add_cons]
      exact invStepBinary BSCAtomicDeriv.orLeftLeft h1 h2
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      have h1 := ih _ (Nat.lt_succ_self _) hd₁
      rw [add_cons_two] at h1; rw [Multiset.add_cons]
      exact invStepUnary BSCAtomicDeriv.orRightRight h1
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
      rcases Multiset.cons_eq_cons.mp hΓ with ⟨hhead, htail⟩ | ⟨_, Γ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hhead; subst htail
        exact hbase hd₁ hd₂ hd₃
      · rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
        rw [Multiset.cons_swap] at hd₃
        have h1 := ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁
        have h2 := ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂
        have h3 := ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃
        rw [add_cons_two] at h1
        rw [add_cons_two] at h2
        rw [Multiset.add_cons, Multiset.add_cons] at h3
        rw [Multiset.add_cons]
        exact invStepTernary BSCAtomicDeriv.impLeftLeft h1 h2 h3
    | impLeftRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.impLeftRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      have h1 := ih _ (Nat.lt_succ_self _) hd₁
      rw [Multiset.add_cons, Multiset.add_cons] at h1
      rw [Multiset.add_cons]
      exact invStepUnary BSCAtomicDeriv.impRightRight h1

/-- Height-preserving invertibility of $(\rightarrow\Rightarrow\mid)$ for its first premise. -/
theorem bscAtomic_inv_impLeftLeft_first {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) := by
  have h := bscAtomic_inv_impLeftLeft_gen (L := A ::ₘ B ::ₘ 0) (R := 0)
    (fun hd₁ _ _ ↦ by
      simp only [Multiset.cons_add, Multiset.zero_add]
      exact ⟨_, Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)), hd₁⟩) hd
  simpa only [Multiset.cons_add, Multiset.zero_add] using h

/-- Height-preserving invertibility of $(\rightarrow\Rightarrow\mid)$ for its second premise. -/
theorem bscAtomic_inv_impLeftLeft_second {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) := by
  have h := bscAtomic_inv_impLeftLeft_gen (L := 0) (R := A ::ₘ B ::ₘ 0)
    (fun _ hd₂ _ ↦ by
      simp only [Multiset.cons_add, Multiset.zero_add]
      exact ⟨_, Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)), hd₂⟩) hd
  simpa only [Multiset.cons_add, Multiset.zero_add] using h

/-- Height-preserving invertibility of $(\rightarrow\Rightarrow\mid)$ for its third premise. -/
theorem bscAtomic_inv_impLeftLeft_third {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((B ::ₘ Γ, Δ), (Φ, A ::ₘ Ψ)) := by
  have h := bscAtomic_inv_impLeftLeft_gen (L := B ::ₘ 0) (R := A ::ₘ 0)
    (fun _ _ hd₃ ↦ by
      simp only [Multiset.cons_add, Multiset.zero_add]
      exact ⟨_, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _), hd₃⟩) hd
  simpa only [Multiset.cons_add, Multiset.zero_add] using h

/-- Height-preserving invertibility of $(\mid\rightarrow\Rightarrow)$ for its left premise. -/
theorem bscAtomic_inv_impLeftRight_left {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, Multiset.mem_cons_of_mem h2⟩)
      · exact Or.inr (Or.inr ⟨p, mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp _ A B).symm hΦ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (inv_swapRL (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapRL (invStepBinary BSCAtomicDeriv.andRightLeft
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp _ _ A B).symm hΦ
      rw [Multiset.cons_swap _ _ Φ', Multiset.cons_swap _ _ (_ ::ₘ Φ')] at hd₁
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightRight (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.orRightLeft
        (inv_swapRL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | orLeftLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.orLeftLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp _ _ A B).symm hΦ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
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
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _), hd₁⟩
      · rw [Multiset.cons_swap] at hd₂
        exact invStepBinary BSCAtomicDeriv.impLeftRight
          (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
          (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\rightarrow\Rightarrow)$ for its right premise. -/
theorem bscAtomic_inv_impLeftRight_right {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (B ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p,
          Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h1), h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.negRightLeft (inv_swapLR (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp _ A B).symm hΦ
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
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp _ _ A B).symm hΦ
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
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp _ _ A B).symm hΦ
      rw [Multiset.cons_swap] at hd₁ hd₂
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
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _), hd₂⟩
      · rw [Multiset.cons_swap] at hd₂
        exact inv_swapLR (invStepBinary BSCAtomicDeriv.impLeftRight
          (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
          (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\Rightarrow\rightarrow)$. -/
theorem bscAtomic_inv_impRightRight {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.imp A B ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (Φ, PropFormula.imp A B ::ₘ Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem h1,
          Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h2)⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_cons_of_mem h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1,
          Multiset.mem_cons_of_mem (mem_of_mem_cons_of_ne (fun q ↦ var_ne_imp q A B) h2)⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.negLeftLeft
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁)))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp _ A B).symm hΨ
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.negRightRight
        (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁)))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.andLeftLeft
        (inv_swapLL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightLeft hd₁ hd₂ =>
      rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact stepBin BSCAtomicDeriv.andRightLeft (fun h ↦ ih _ h hd₁) (fun h ↦ ih _ h hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (and_ne_imp _ _ A B).symm hΨ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact inv_swapRR (invStepBinary BSCAtomicDeriv.andRightRight
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapLL (invStepBinary BSCAtomicDeriv.orLeftLeft
        (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapLL (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (or_ne_imp _ _ A B).symm hΨ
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
      exact inv_swapLL (invStepTernary BSCAtomicDeriv.impLeftLeft
        (inv_swapLL2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapRR2 (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapLL (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))))
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      rcases Multiset.cons_eq_cons.mp hΨ with ⟨hhead, htail⟩ | ⟨_, Ψ', rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hhead; subst htail
        exact ⟨_, Nat.le_succ _, hd₁⟩
      · rw [Multiset.cons_swap] at hd₁
        exact inv_swapRR (invStepUnary BSCAtomicDeriv.impRightRight
          (inv_swapLL (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁))))

end ImplicationInvertibility

end Papers.arxiv_2610_08293
