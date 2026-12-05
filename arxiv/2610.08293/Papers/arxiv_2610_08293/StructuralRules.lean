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

public import Papers.arxiv_2610_08293.InvertibilityAnd
public import Papers.arxiv_2610_08293.InvertibilityOr
public import Papers.arxiv_2610_08293.InvertibilityImp
public import Papers.arxiv_2610_08293.Weakening

/-!
# Contraction and Structural Admissibility in **BSC** (Theorem 3.3, Part II & Theorem 3.4)

This file completes Section 3 of Yaroslav Petrukhin, *"On Three-Valued
Dependence-Like Logics"* (`arXiv:2610.08293v1`), following Indrzejczak & Petrukhin (2024),
Theorems 6.1–6.2:

- **Theorem 3.3, Part II (Height-Preserving Contraction)**:
  Exact height-preserving admissibility of $(C\Rightarrow\mid)$, $(\Rightarrow C\mid)$,
  $(\mid C\Rightarrow)$, and $(\mid\Rightarrow C)$ in `BSCAtomicDeriv` (`bscAtomic_contr_ll`,
  `bscAtomic_contr_rl`, `bscAtomic_contr_lr`, `bscAtomic_contr_rr`), proved by outer structural
  induction on the contracted formula (`PropFormula.propInduction`) and inner strong induction on
  derivation height using the height-preserving inversion theorems of Theorem 3.4, together with
  admissibility on `BSCProvable` (`bsc_contr_ll`, `bsc_contr_rl`, `bsc_contr_lr`, `bsc_contr_rr`).
- **Theorem 3.4 (Height-Preserving Invertibility Summary)**:
  `bscAtomic_height_preserving_invertible` collects the height-preserving invertibility of all 16
  operational rules of **BSC** with atomic axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section ContractionRules

variable {P : Type*}

private def ContrAt (X : PropFormula P) (n : ℕ) : Prop :=
  (∀ {Γ Δ Φ Ψ : Multiset (PropFormula P)},
    BSCAtomicDeriv n ((X ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ)) →
    ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Γ, Δ), (Φ, Ψ))) ∧
  (∀ {Γ Δ Φ Ψ : Multiset (PropFormula P)},
    BSCAtomicDeriv n ((Γ, X ::ₘ X ::ₘ Δ), (Φ, Ψ)) →
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, X ::ₘ Δ), (Φ, Ψ))) ∧
  (∀ {Γ Δ Φ Ψ : Multiset (PropFormula P)},
    BSCAtomicDeriv n ((Γ, Δ), (X ::ₘ X ::ₘ Φ, Ψ)) →
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Φ, Ψ))) ∧
  (∀ {Γ Δ Φ Ψ : Multiset (PropFormula P)},
    BSCAtomicDeriv n ((Γ, Δ), (Φ, X ::ₘ X ::ₘ Ψ)) →
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Ψ)))

private theorem multiset_two_cons_eq_cons_of_ne {α : Type*} {X F : α} {M M₀ : Multiset α}
    (hne : X ≠ F) (h : X ::ₘ X ::ₘ M = F ::ₘ M₀) :
    ∃ M', M = F ::ₘ M' ∧ M₀ = X ::ₘ X ::ₘ M' := by
  rcases Multiset.cons_eq_cons.mp h with ⟨rfl, _⟩ | ⟨_, M₁, hM₁, rfl⟩
  · exact absurd rfl hne
  · rcases Multiset.cons_eq_cons.mp hM₁ with ⟨rfl, _⟩ | ⟨_, M', rfl, rfl⟩
    · exact absurd rfl hne
    · exact ⟨M', rfl, rfl⟩

private theorem contrStepUnary {n₁ : ℕ} {B₁ B' : Bisequent P}
    (rule : ∀ {k : ℕ}, BSCAtomicDeriv k B₁ → BSCAtomicDeriv (k + 1) B')
    (h₁ : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁) :
    ∃ m ≤ n₁ + 1, BSCAtomicDeriv m B' :=
  let ⟨m₁, hm₁, hd₁⟩ := h₁
  ⟨m₁ + 1, Nat.succ_le_succ hm₁, rule hd₁⟩

private theorem contrStepBinary {n₁ n₂ : ℕ} {B₁ B₂ B' : Bisequent P}
    (rule : ∀ {k₁ k₂ : ℕ}, BSCAtomicDeriv k₁ B₁ → BSCAtomicDeriv k₂ B₂ →
      BSCAtomicDeriv (max k₁ k₂ + 1) B')
    (h₁ : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁)
    (h₂ : ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂) :
    ∃ m ≤ max n₁ n₂ + 1, BSCAtomicDeriv m B' :=
  let ⟨m₁, hm₁, hd₁⟩ := h₁
  let ⟨m₂, hm₂, hd₂⟩ := h₂
  ⟨max m₁ m₂ + 1, Nat.succ_le_succ (max_le_max hm₁ hm₂), rule hd₁ hd₂⟩

private theorem contrStepTernary {n₁ n₂ n₃ : ℕ} {B₁ B₂ B₃ B' : Bisequent P}
    (rule : ∀ {k₁ k₂ k₃ : ℕ}, BSCAtomicDeriv k₁ B₁ → BSCAtomicDeriv k₂ B₂ →
      BSCAtomicDeriv k₃ B₃ → BSCAtomicDeriv (max (max k₁ k₂) k₃ + 1) B')
    (h₁ : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁)
    (h₂ : ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂)
    (h₃ : ∃ m₃ ≤ n₃, BSCAtomicDeriv m₃ B₃) :
    ∃ m ≤ max (max n₁ n₂) n₃ + 1, BSCAtomicDeriv m B' :=
  let ⟨m₁, hm₁, hd₁⟩ := h₁
  let ⟨m₂, hm₂, hd₂⟩ := h₂
  let ⟨m₃, hm₃, hd₃⟩ := h₃
  ⟨max (max m₁ m₂) m₃ + 1,
    Nat.succ_le_succ (max_le_max (max_le_max hm₁ hm₂) hm₃), rule hd₁ hd₂ hd₃⟩

private theorem contrStepBin {n₁ n₂ : ℕ} {B₁ B₂ B' : Bisequent P}
    (rule : ∀ {k₁ k₂ : ℕ}, BSCAtomicDeriv k₁ B₁ → BSCAtomicDeriv k₂ B₂ →
      BSCAtomicDeriv (max k₁ k₂ + 1) B')
    (h₁ : n₁ < max n₁ n₂ + 1 → ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁)
    (h₂ : n₂ < max n₁ n₂ + 1 → ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂) :
    ∃ m ≤ max n₁ n₂ + 1, BSCAtomicDeriv m B' :=
  contrStepBinary rule
    (h₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)))
    (h₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)))

private theorem contrStepTern {n₁ n₂ n₃ : ℕ} {B₁ B₂ B₃ B' : Bisequent P}
    (rule : ∀ {k₁ k₂ k₃ : ℕ}, BSCAtomicDeriv k₁ B₁ → BSCAtomicDeriv k₂ B₂ →
      BSCAtomicDeriv k₃ B₃ → BSCAtomicDeriv (max (max k₁ k₂) k₃ + 1) B')
    (h₁ : n₁ < max (max n₁ n₂) n₃ + 1 → ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁)
    (h₂ : n₂ < max (max n₁ n₂) n₃ + 1 → ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂)
    (h₃ : n₃ < max (max n₁ n₂) n₃ + 1 → ∃ m₃ ≤ n₃, BSCAtomicDeriv m₃ B₃) :
    ∃ m ≤ max (max n₁ n₂) n₃ + 1, BSCAtomicDeriv m B' :=
  contrStepTernary rule
    (h₁ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
    (h₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
    (h₃ (Nat.lt_succ_of_le (Nat.le_max_right _ _)))

private theorem contr_under_cons {α : Type*} (A X : α) (M : Multiset α) :
    A ::ₘ X ::ₘ X ::ₘ M = X ::ₘ X ::ₘ A ::ₘ M := by
  rw [Multiset.cons_swap A X, Multiset.cons_swap A X]

private theorem contr_ll_step {X : PropFormula P} {n : ℕ} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (ih : ∀ m < n, ContrAt X m)
    (hneg : ∀ {A : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.neg A → k < n →
      BSCAtomicDeriv k ((PropFormula.neg A ::ₘ Γ', Δ'), (Φ', A ::ₘ Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((PropFormula.neg A ::ₘ Γ', Δ'), (Φ', Ψ')))
    (hand : ∀ {A B : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.and A B → k < n →
      BSCAtomicDeriv k ((A ::ₘ B ::ₘ PropFormula.and A B ::ₘ Γ', Δ'), (Φ', Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((PropFormula.and A B ::ₘ Γ', Δ'), (Φ', Ψ')))
    (hor : ∀ {A B : PropFormula P} {k₁ k₂ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.or A B → k₁ < max k₁ k₂ + 1 → k₂ < max k₁ k₂ + 1 →
      BSCAtomicDeriv k₁ ((A ::ₘ PropFormula.or A B ::ₘ Γ', Δ'), (Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((B ::ₘ PropFormula.or A B ::ₘ Γ', Δ'), (Φ', Ψ')) →
      ∃ m ≤ max k₁ k₂ + 1, BSCAtomicDeriv m ((PropFormula.or A B ::ₘ Γ', Δ'), (Φ', Ψ')))
    (himp : ∀ {A B : PropFormula P} {k₁ k₂ k₃ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.imp A B →
      k₁ < max (max k₁ k₂) k₃ + 1 → k₂ < max (max k₁ k₂) k₃ + 1 → k₃ < max (max k₁ k₂) k₃ + 1 →
      BSCAtomicDeriv k₁ ((A ::ₘ B ::ₘ PropFormula.imp A B ::ₘ Γ', Δ'), (Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((PropFormula.imp A B ::ₘ Γ', Δ'), (Φ', A ::ₘ B ::ₘ Ψ')) →
      BSCAtomicDeriv k₃ ((B ::ₘ PropFormula.imp A B ::ₘ Γ', Δ'), (Φ', A ::ₘ Ψ')) →
      ∃ m ≤ max (max k₁ k₂) k₃ + 1, BSCAtomicDeriv m ((PropFormula.imp A B ::ₘ Γ', Δ'), (Φ', Ψ')))
    (hd : BSCAtomicDeriv n ((X ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Γ, Δ), (Φ, Ψ)) := by
  generalize hB : ((X ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
  cases hd with
  | ax hax =>
    subst hB
    refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
    rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨p, by simpa using h1, h2⟩
    · exact Or.inr (Or.inl ⟨p, by simpa using h1, h2⟩)
    · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
  | @negLeftLeft _ A' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
    by_cases hX : X = PropFormula.neg A'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΓ
      exact hneg rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Γ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΓ
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.negLeftLeft ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | negRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negRightLeft ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | negLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negLeftRight ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | negRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    have h1 := (ih _ (Nat.lt_succ_self _)).1 hd₁
    rw [Multiset.cons_swap X] at h1
    exact contrStepUnary BSCAtomicDeriv.negRightRight h1
  | @andLeftLeft _ A' B' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
    by_cases hX : X = PropFormula.and A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΓ
      exact hand rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Γ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΓ
      rw [contr_under_cons B', contr_under_cons A'] at hd₁
      have h1 := (ih _ (Nat.lt_succ_self _)).1 hd₁
      rw [Multiset.cons_swap X A', Multiset.cons_swap X B'] at h1
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.andLeftLeft h1
  | andRightLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightLeft
      (fun h ↦ (ih _ h).1 hd₁) (fun h ↦ (ih _ h).1 hd₂)
  | andLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftRight ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | andRightRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightRight
      (fun h ↦ (ih _ h).1 hd₁) (fun h ↦ (ih _ h).1 hd₂)
  | orRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightLeft ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | @orLeftLeft _ _ A' B' _ _ _ _ hd₁ hd₂ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
    by_cases hX : X = PropFormula.or A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΓ
      exact hor rfl (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂
    · obtain ⟨Γ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΓ
      rw [contr_under_cons] at hd₁ hd₂
      rw [Multiset.cons_swap X]
      refine contrStepBin BSCAtomicDeriv.orLeftLeft ?_ ?_
      · intro h; have h1 := (ih _ h).1 hd₁; rwa [Multiset.cons_swap X] at h1
      · intro h; have h2 := (ih _ h).1 hd₂; rwa [Multiset.cons_swap X] at h2
  | orRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightRight ((ih _ (Nat.lt_succ_self _)).1 hd₁)
  | orLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftRight
      (fun h ↦ (ih _ h).1 hd₁) (fun h ↦ (ih _ h).1 hd₂)
  | impRightLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepTern BSCAtomicDeriv.impRightLeft
      (fun h ↦ (ih _ h).1 hd₁) (fun h ↦ (ih _ h).1 hd₂) (fun h ↦ (ih _ h).1 hd₃)
  | @impLeftLeft _ _ _ A' B' _ _ _ _ hd₁ hd₂ hd₃ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
    by_cases hX : X = PropFormula.imp A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΓ
      exact himp rfl
        (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂ hd₃
    · obtain ⟨Γ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΓ
      rw [contr_under_cons B', contr_under_cons A'] at hd₁
      rw [contr_under_cons] at hd₃
      rw [Multiset.cons_swap X]
      refine contrStepTern BSCAtomicDeriv.impLeftLeft ?_ (fun h ↦ (ih _ h).1 hd₂) ?_
      · intro h; have h1 := (ih _ h).1 hd₁
        rwa [Multiset.cons_swap X A', Multiset.cons_swap X B'] at h1
      · intro h; have h3 := (ih _ h).1 hd₃; rwa [Multiset.cons_swap X] at h3
  | impLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.impLeftRight
      (fun h ↦ (ih _ h).1 hd₁) (fun h ↦ (ih _ h).1 hd₂)
  | impRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    have h1 := (ih _ (Nat.lt_succ_self _)).1 hd₁
    rw [Multiset.cons_swap X] at h1
    exact contrStepUnary BSCAtomicDeriv.impRightRight h1

private theorem contr_rl_step {X : PropFormula P} {n : ℕ} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (ih : ∀ m < n, ContrAt X m)
    (hneg : ∀ {A : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.neg A → k < n →
      BSCAtomicDeriv k ((Γ', PropFormula.neg A ::ₘ Δ'), (A ::ₘ Φ', Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', PropFormula.neg A ::ₘ Δ'), (Φ', Ψ')))
    (hand : ∀ {A B : PropFormula P} {k₁ k₂ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.and A B → k₁ < max k₁ k₂ + 1 → k₂ < max k₁ k₂ + 1 →
      BSCAtomicDeriv k₁ ((Γ', A ::ₘ PropFormula.and A B ::ₘ Δ'), (Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((Γ', B ::ₘ PropFormula.and A B ::ₘ Δ'), (Φ', Ψ')) →
      ∃ m ≤ max k₁ k₂ + 1, BSCAtomicDeriv m ((Γ', PropFormula.and A B ::ₘ Δ'), (Φ', Ψ')))
    (hor : ∀ {A B : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.or A B → k < n →
      BSCAtomicDeriv k ((Γ', A ::ₘ B ::ₘ PropFormula.or A B ::ₘ Δ'), (Φ', Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', PropFormula.or A B ::ₘ Δ'), (Φ', Ψ')))
    (himp : ∀ {A B : PropFormula P} {k₁ k₂ k₃ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.imp A B →
      k₁ < max (max k₁ k₂) k₃ + 1 → k₂ < max (max k₁ k₂) k₃ + 1 → k₃ < max (max k₁ k₂) k₃ + 1 →
      BSCAtomicDeriv k₁ ((Γ', B ::ₘ PropFormula.imp A B ::ₘ Δ'), (A ::ₘ Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((Γ', A ::ₘ PropFormula.imp A B ::ₘ Δ'), (A ::ₘ Φ', Ψ')) →
      BSCAtomicDeriv k₃ ((Γ', B ::ₘ PropFormula.imp A B ::ₘ Δ'), (B ::ₘ Φ', Ψ')) →
      ∃ m ≤ max (max k₁ k₂) k₃ + 1, BSCAtomicDeriv m ((Γ', PropFormula.imp A B ::ₘ Δ'), (Φ', Ψ')))
    (hd : BSCAtomicDeriv n ((Γ, X ::ₘ X ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, X ::ₘ Δ), (Φ, Ψ)) := by
  generalize hB : ((Γ, X ::ₘ X ::ₘ Δ), (Φ, Ψ)) = B at hd
  cases hd with
  | ax hax =>
    subst hB
    refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
    rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨p, h1, h2⟩
    · exact Or.inr (Or.inl ⟨p, h1, by simpa using h2⟩)
    · exact Or.inr (Or.inr ⟨p, h1, h2⟩)
  | negLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negLeftLeft ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | @negRightLeft _ A' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
    by_cases hX : X = PropFormula.neg A'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΔ
      exact hneg rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Δ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΔ
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.negRightLeft ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | negLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    have h1 := (ih _ (Nat.lt_succ_self _)).2.1 hd₁
    rw [Multiset.cons_swap X] at h1
    exact contrStepUnary BSCAtomicDeriv.negLeftRight h1
  | negRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negRightRight ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | andLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftLeft ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | @andRightLeft _ _ A' B' _ _ _ _ hd₁ hd₂ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
    by_cases hX : X = PropFormula.and A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΔ
      exact hand rfl (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂
    · obtain ⟨Δ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΔ
      rw [contr_under_cons] at hd₁ hd₂
      rw [Multiset.cons_swap X]
      refine contrStepBin BSCAtomicDeriv.andRightLeft ?_ ?_
      · intro h; have h1 := (ih _ h).2.1 hd₁; rwa [Multiset.cons_swap X] at h1
      · intro h; have h2 := (ih _ h).2.1 hd₂; rwa [Multiset.cons_swap X] at h2
  | andLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftRight ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | andRightRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightRight
      (fun h ↦ (ih _ h).2.1 hd₁) (fun h ↦ (ih _ h).2.1 hd₂)
  | @orRightLeft _ A' B' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
    by_cases hX : X = PropFormula.or A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΔ
      exact hor rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Δ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΔ
      rw [contr_under_cons B', contr_under_cons A'] at hd₁
      have h1 := (ih _ (Nat.lt_succ_self _)).2.1 hd₁
      rw [Multiset.cons_swap X A', Multiset.cons_swap X B'] at h1
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.orRightLeft h1
  | orLeftLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftLeft
      (fun h ↦ (ih _ h).2.1 hd₁) (fun h ↦ (ih _ h).2.1 hd₂)
  | orRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightRight ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)
  | orLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftRight
      (fun h ↦ (ih _ h).2.1 hd₁) (fun h ↦ (ih _ h).2.1 hd₂)
  | @impRightLeft _ _ _ A' B' _ _ _ _ hd₁ hd₂ hd₃ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
    by_cases hX : X = PropFormula.imp A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΔ
      exact himp rfl
        (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
        (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂ hd₃
    · obtain ⟨Δ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΔ
      rw [contr_under_cons] at hd₁ hd₂ hd₃
      rw [Multiset.cons_swap X]
      refine contrStepTern BSCAtomicDeriv.impRightLeft ?_ ?_ ?_
      · intro h; have h1 := (ih _ h).2.1 hd₁; rwa [Multiset.cons_swap X] at h1
      · intro h; have h2 := (ih _ h).2.1 hd₂; rwa [Multiset.cons_swap X] at h2
      · intro h; have h3 := (ih _ h).2.1 hd₃; rwa [Multiset.cons_swap X] at h3
  | impLeftLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepTern BSCAtomicDeriv.impLeftLeft
      (fun h ↦ (ih _ h).2.1 hd₁) (fun h ↦ (ih _ h).2.1 hd₂) (fun h ↦ (ih _ h).2.1 hd₃)
  | impLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    refine contrStepBin BSCAtomicDeriv.impLeftRight ?_ (fun h ↦ (ih _ h).2.1 hd₂)
    intro h; have h1 := (ih _ h).2.1 hd₁; rwa [Multiset.cons_swap X] at h1
  | impRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.impRightRight ((ih _ (Nat.lt_succ_self _)).2.1 hd₁)

private theorem contr_lr_step {X : PropFormula P} {n : ℕ} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (ih : ∀ m < n, ContrAt X m)
    (hneg : ∀ {A : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.neg A → k < n →
      BSCAtomicDeriv k ((Γ', A ::ₘ Δ'), (PropFormula.neg A ::ₘ Φ', Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', Δ'), (PropFormula.neg A ::ₘ Φ', Ψ')))
    (hand : ∀ {A B : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.and A B → k < n →
      BSCAtomicDeriv k ((Γ', Δ'), (A ::ₘ B ::ₘ PropFormula.and A B ::ₘ Φ', Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', Δ'), (PropFormula.and A B ::ₘ Φ', Ψ')))
    (hor : ∀ {A B : PropFormula P} {k₁ k₂ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.or A B → k₁ < max k₁ k₂ + 1 → k₂ < max k₁ k₂ + 1 →
      BSCAtomicDeriv k₁ ((Γ', Δ'), (A ::ₘ PropFormula.or A B ::ₘ Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((Γ', Δ'), (B ::ₘ PropFormula.or A B ::ₘ Φ', Ψ')) →
      ∃ m ≤ max k₁ k₂ + 1, BSCAtomicDeriv m ((Γ', Δ'), (PropFormula.or A B ::ₘ Φ', Ψ')))
    (himp : ∀ {A B : PropFormula P} {k₁ k₂ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.imp A B → k₁ < max k₁ k₂ + 1 → k₂ < max k₁ k₂ + 1 →
      BSCAtomicDeriv k₁ ((Γ', A ::ₘ Δ'), (PropFormula.imp A B ::ₘ Φ', Ψ')) →
      BSCAtomicDeriv k₂ ((Γ', Δ'), (B ::ₘ PropFormula.imp A B ::ₘ Φ', Ψ')) →
      ∃ m ≤ max k₁ k₂ + 1, BSCAtomicDeriv m ((Γ', Δ'), (PropFormula.imp A B ::ₘ Φ', Ψ')))
    (hd : BSCAtomicDeriv n ((Γ, Δ), (X ::ₘ X ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Φ, Ψ)) := by
  generalize hB : ((Γ, Δ), (X ::ₘ X ::ₘ Φ, Ψ)) = B at hd
  cases hd with
  | ax hax =>
    subst hB
    refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
    rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨p, h1, h2⟩
    · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨p, by simpa using h1, h2⟩)
  | negLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negLeftLeft ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | negRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    have h1 := (ih _ (Nat.lt_succ_self _)).2.2.1 hd₁
    rw [Multiset.cons_swap X] at h1
    exact contrStepUnary BSCAtomicDeriv.negRightLeft h1
  | @negLeftRight _ A' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
    by_cases hX : X = PropFormula.neg A'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΦ
      exact hneg rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Φ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΦ
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.negLeftRight ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | negRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negRightRight ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | andLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftLeft ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | andRightLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightLeft
      (fun h ↦ (ih _ h).2.2.1 hd₁) (fun h ↦ (ih _ h).2.2.1 hd₂)
  | @andLeftRight _ A' B' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
    by_cases hX : X = PropFormula.and A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΦ
      exact hand rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Φ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΦ
      rw [contr_under_cons B', contr_under_cons A'] at hd₁
      have h1 := (ih _ (Nat.lt_succ_self _)).2.2.1 hd₁
      rw [Multiset.cons_swap X A', Multiset.cons_swap X B'] at h1
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.andLeftRight h1
  | andRightRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightRight
      (fun h ↦ (ih _ h).2.2.1 hd₁) (fun h ↦ (ih _ h).2.2.1 hd₂)
  | orRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightLeft ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | orLeftLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftLeft
      (fun h ↦ (ih _ h).2.2.1 hd₁) (fun h ↦ (ih _ h).2.2.1 hd₂)
  | orRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightRight ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)
  | @orLeftRight _ _ A' B' _ _ _ _ hd₁ hd₂ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
    by_cases hX : X = PropFormula.or A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΦ
      exact hor rfl (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂
    · obtain ⟨Φ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΦ
      rw [contr_under_cons] at hd₁ hd₂
      rw [Multiset.cons_swap X]
      refine contrStepBin BSCAtomicDeriv.orLeftRight ?_ ?_
      · intro h; have h1 := (ih _ h).2.2.1 hd₁; rwa [Multiset.cons_swap X] at h1
      · intro h; have h2 := (ih _ h).2.2.1 hd₂; rwa [Multiset.cons_swap X] at h2
  | impRightLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁ hd₂ hd₃
    refine contrStepTern BSCAtomicDeriv.impRightLeft ?_ ?_ ?_
    · intro h; have h1 := (ih _ h).2.2.1 hd₁; rwa [Multiset.cons_swap X] at h1
    · intro h; have h2 := (ih _ h).2.2.1 hd₂; rwa [Multiset.cons_swap X] at h2
    · intro h; have h3 := (ih _ h).2.2.1 hd₃; rwa [Multiset.cons_swap X] at h3
  | impLeftLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepTern BSCAtomicDeriv.impLeftLeft
      (fun h ↦ (ih _ h).2.2.1 hd₁) (fun h ↦ (ih _ h).2.2.1 hd₂) (fun h ↦ (ih _ h).2.2.1 hd₃)
  | @impLeftRight _ _ A' B' _ _ _ _ hd₁ hd₂ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
    by_cases hX : X = PropFormula.imp A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΦ
      exact himp rfl (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂
    · obtain ⟨Φ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΦ
      rw [contr_under_cons] at hd₂
      rw [Multiset.cons_swap X]
      refine contrStepBin BSCAtomicDeriv.impLeftRight (fun h ↦ (ih _ h).2.2.1 hd₁) ?_
      intro h; have h2 := (ih _ h).2.2.1 hd₂; rwa [Multiset.cons_swap X] at h2
  | impRightRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.impRightRight ((ih _ (Nat.lt_succ_self _)).2.2.1 hd₁)

private theorem contr_rr_step {X : PropFormula P} {n : ℕ} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (ih : ∀ m < n, ContrAt X m)
    (hneg : ∀ {A : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.neg A → k < n →
      BSCAtomicDeriv k ((A ::ₘ Γ', Δ'), (Φ', PropFormula.neg A ::ₘ Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', Δ'), (Φ', PropFormula.neg A ::ₘ Ψ')))
    (hand : ∀ {A B : PropFormula P} {k₁ k₂ : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.and A B → k₁ < max k₁ k₂ + 1 → k₂ < max k₁ k₂ + 1 →
      BSCAtomicDeriv k₁ ((Γ', Δ'), (Φ', A ::ₘ PropFormula.and A B ::ₘ Ψ')) →
      BSCAtomicDeriv k₂ ((Γ', Δ'), (Φ', B ::ₘ PropFormula.and A B ::ₘ Ψ')) →
      ∃ m ≤ max k₁ k₂ + 1, BSCAtomicDeriv m ((Γ', Δ'), (Φ', PropFormula.and A B ::ₘ Ψ')))
    (hor : ∀ {A B : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.or A B → k < n →
      BSCAtomicDeriv k ((Γ', Δ'), (Φ', A ::ₘ B ::ₘ PropFormula.or A B ::ₘ Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', Δ'), (Φ', PropFormula.or A B ::ₘ Ψ')))
    (himp : ∀ {A B : PropFormula P} {k : ℕ} {Γ' Δ' Φ' Ψ' : Multiset (PropFormula P)},
      X = PropFormula.imp A B → k < n →
      BSCAtomicDeriv k ((A ::ₘ Γ', Δ'), (Φ', B ::ₘ PropFormula.imp A B ::ₘ Ψ')) →
      ∃ m ≤ k + 1, BSCAtomicDeriv m ((Γ', Δ'), (Φ', PropFormula.imp A B ::ₘ Ψ')))
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, X ::ₘ X ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Ψ)) := by
  generalize hB : ((Γ, Δ), (Φ, X ::ₘ X ::ₘ Ψ)) = B at hd
  cases hd with
  | ax hax =>
    subst hB
    refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
    rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
    · exact Or.inl ⟨p, h1, by simpa using h2⟩
    · exact Or.inr (Or.inl ⟨p, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨p, h1, by simpa using h2⟩)
  | negLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons] at hd₁
    have h1 := (ih _ (Nat.lt_succ_self _)).2.2.2 hd₁
    rw [Multiset.cons_swap X] at h1
    exact contrStepUnary BSCAtomicDeriv.negLeftLeft h1
  | negRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negRightLeft ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | negLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.negLeftRight ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | @negRightRight _ A' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
    by_cases hX : X = PropFormula.neg A'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΨ
      exact hneg rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Ψ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΨ
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.negRightRight ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | andLeftLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftLeft ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | andRightLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.andRightLeft
      (fun h ↦ (ih _ h).2.2.2 hd₁) (fun h ↦ (ih _ h).2.2.2 hd₂)
  | andLeftRight hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.andLeftRight ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | @andRightRight _ _ A' B' _ _ _ _ hd₁ hd₂ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
    by_cases hX : X = PropFormula.and A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΨ
      exact hand rfl (Nat.lt_succ_of_le (Nat.le_max_left _ _))
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₁ hd₂
    · obtain ⟨Ψ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΨ
      rw [contr_under_cons] at hd₁ hd₂
      rw [Multiset.cons_swap X]
      refine contrStepBin BSCAtomicDeriv.andRightRight ?_ ?_
      · intro h; have h1 := (ih _ h).2.2.2 hd₁; rwa [Multiset.cons_swap X] at h1
      · intro h; have h2 := (ih _ h).2.2.2 hd₂; rwa [Multiset.cons_swap X] at h2
  | orRightLeft hd₁ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepUnary BSCAtomicDeriv.orRightLeft ((ih _ (Nat.lt_succ_self _)).2.2.2 hd₁)
  | orLeftLeft hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftLeft
      (fun h ↦ (ih _ h).2.2.2 hd₁) (fun h ↦ (ih _ h).2.2.2 hd₂)
  | @orRightRight _ A' B' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
    by_cases hX : X = PropFormula.or A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΨ
      exact hor rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Ψ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΨ
      rw [contr_under_cons B', contr_under_cons A'] at hd₁
      have h1 := (ih _ (Nat.lt_succ_self _)).2.2.2 hd₁
      rw [Multiset.cons_swap X A', Multiset.cons_swap X B'] at h1
      rw [Multiset.cons_swap X]
      exact contrStepUnary BSCAtomicDeriv.orRightRight h1
  | orLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.orLeftRight
      (fun h ↦ (ih _ h).2.2.2 hd₁) (fun h ↦ (ih _ h).2.2.2 hd₂)
  | impRightLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepTern BSCAtomicDeriv.impRightLeft
      (fun h ↦ (ih _ h).2.2.2 hd₁) (fun h ↦ (ih _ h).2.2.2 hd₂) (fun h ↦ (ih _ h).2.2.2 hd₃)
  | impLeftLeft hd₁ hd₂ hd₃ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rw [contr_under_cons _ X, contr_under_cons _ X] at hd₂
    rw [contr_under_cons] at hd₃
    refine contrStepTern BSCAtomicDeriv.impLeftLeft (fun h ↦ (ih _ h).2.2.2 hd₁) ?_ ?_
    · intro h; have h2 := (ih _ h).2.2.2 hd₂
      rwa [Multiset.cons_swap X _, Multiset.cons_swap X _] at h2
    · intro h; have h3 := (ih _ h).2.2.2 hd₃; rwa [Multiset.cons_swap X] at h3
  | impLeftRight hd₁ hd₂ =>
    rcases hB with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact contrStepBin BSCAtomicDeriv.impLeftRight
      (fun h ↦ (ih _ h).2.2.2 hd₁) (fun h ↦ (ih _ h).2.2.2 hd₂)
  | @impRightRight _ A' B' _ _ _ _ hd₁ =>
    injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
    by_cases hX : X = PropFormula.imp A' B'
    · subst hX; obtain rfl := (Multiset.cons_inj_right _).mp hΨ
      exact himp rfl (Nat.lt_succ_self _) hd₁
    · obtain ⟨Ψ', rfl, rfl⟩ := multiset_two_cons_eq_cons_of_ne hX hΨ
      rw [contr_under_cons] at hd₁
      rw [Multiset.cons_swap X]
      refine contrStepUnary BSCAtomicDeriv.impRightRight ?_
      have h1 := (ih _ (Nat.lt_succ_self _)).2.2.2 hd₁; rwa [Multiset.cons_swap X] at h1

private theorem bscAtomic_contr_all (X : PropFormula P) (n : ℕ) : ContrAt X n := by
  induction X using PropFormula.propInduction generalizing n with
  | hvar p =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact contr_ll_step ih (fun h ↦ by cases h) (fun h ↦ by cases h)
          (fun h ↦ by cases h) (fun h ↦ by cases h)
      · exact contr_rl_step ih (fun h ↦ by cases h) (fun h ↦ by cases h)
          (fun h ↦ by cases h) (fun h ↦ by cases h)
      · exact contr_lr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h)
          (fun h ↦ by cases h) (fun h ↦ by cases h)
      · exact contr_rr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h)
          (fun h ↦ by cases h) (fun h ↦ by cases h)
  | hneg A ihA =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine contr_ll_step ih ?_ (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain rfl := PropFormula.neg_inj.mp hEq
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_negLeftLeft hd₁
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.2.2 h1
        exact ⟨m₂ + 1, Nat.succ_le_succ (le_trans hm₂ hm₁), BSCAtomicDeriv.negLeftLeft h2⟩
      · refine contr_rl_step ih ?_ (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain rfl := PropFormula.neg_inj.mp hEq
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_negRightLeft hd₁
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.2.1 h1
        exact ⟨m₂ + 1, Nat.succ_le_succ (le_trans hm₂ hm₁), BSCAtomicDeriv.negRightLeft h2⟩
      · refine contr_lr_step ih ?_ (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain rfl := PropFormula.neg_inj.mp hEq
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_negLeftRight hd₁
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.1 h1
        exact ⟨m₂ + 1, Nat.succ_le_succ (le_trans hm₂ hm₁), BSCAtomicDeriv.negLeftRight h2⟩
      · refine contr_rr_step ih ?_ (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain rfl := PropFormula.neg_inj.mp hEq
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_negRightRight hd₁
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).1 h1
        exact ⟨m₂ + 1, Nat.succ_le_succ (le_trans hm₂ hm₁), BSCAtomicDeriv.negRightRight h2⟩
  | hand A B ihA ihB =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine contr_ll_step ih (fun h ↦ by cases h) ?_ (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' B' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hEq
        rw [Multiset.cons_swap B, Multiset.cons_swap A] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_andLeftLeft hd₁
        rw [Multiset.cons_swap B A] at h1
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).1 h1
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h2
        obtain ⟨m₃, hm₃, h3⟩ := (ihB m₂).1 h2
        rw [Multiset.cons_swap B A] at h3
        exact ⟨m₃ + 1, Nat.succ_le_succ (le_trans hm₃ (le_trans hm₂ hm₁)),
          BSCAtomicDeriv.andLeftLeft h3⟩
      · refine contr_rl_step ih (fun h ↦ by cases h) ?_ (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' B' k₁ k₂ Γ' Δ' Φ' Ψ' hEq _ _ hd₁ hd₂
        obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁ hd₂
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_andRightLeft_left hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).2.1 h1
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_andRightLeft_right hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihB m₂).2.1 h2
        exact ⟨max m₁' m₂' + 1,
          Nat.succ_le_succ (max_le_max (le_trans hm₁' hm₁) (le_trans hm₂' hm₂)),
          BSCAtomicDeriv.andRightLeft h1' h2'⟩
      · refine contr_lr_step ih (fun h ↦ by cases h) ?_ (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' B' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hEq
        rw [Multiset.cons_swap B, Multiset.cons_swap A] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_andLeftRight hd₁
        rw [Multiset.cons_swap B A] at h1
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.2.1 h1
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h2
        obtain ⟨m₃, hm₃, h3⟩ := (ihB m₂).2.2.1 h2
        rw [Multiset.cons_swap B A] at h3
        exact ⟨m₃ + 1, Nat.succ_le_succ (le_trans hm₃ (le_trans hm₂ hm₁)),
          BSCAtomicDeriv.andLeftRight h3⟩
      · refine contr_rr_step ih (fun h ↦ by cases h) ?_ (fun h ↦ by cases h) (fun h ↦ by cases h)
        intro A' B' k₁ k₂ Γ' Δ' Φ' Ψ' hEq _ _ hd₁ hd₂
        obtain ⟨rfl, rfl⟩ := PropFormula.and_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁ hd₂
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_andRightRight_left hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).2.2.2 h1
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_andRightRight_right hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihB m₂).2.2.2 h2
        exact ⟨max m₁' m₂' + 1,
          Nat.succ_le_succ (max_le_max (le_trans hm₁' hm₁) (le_trans hm₂' hm₂)),
          BSCAtomicDeriv.andRightRight h1' h2'⟩
  | hor A B ihA ihB =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine contr_ll_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) ?_ (fun h ↦ by cases h)
        intro A' B' k₁ k₂ Γ' Δ' Φ' Ψ' hEq _ _ hd₁ hd₂
        obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁ hd₂
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_orLeftLeft_left hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).1 h1
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_orLeftLeft_right hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihB m₂).1 h2
        exact ⟨max m₁' m₂' + 1,
          Nat.succ_le_succ (max_le_max (le_trans hm₁' hm₁) (le_trans hm₂' hm₂)),
          BSCAtomicDeriv.orLeftLeft h1' h2'⟩
      · refine contr_rl_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) ?_ (fun h ↦ by cases h)
        intro A' B' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hEq
        rw [Multiset.cons_swap B, Multiset.cons_swap A] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_orRightLeft hd₁
        rw [Multiset.cons_swap B A] at h1
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.1 h1
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h2
        obtain ⟨m₃, hm₃, h3⟩ := (ihB m₂).2.1 h2
        rw [Multiset.cons_swap B A] at h3
        exact ⟨m₃ + 1, Nat.succ_le_succ (le_trans hm₃ (le_trans hm₂ hm₁)),
          BSCAtomicDeriv.orRightLeft h3⟩
      · refine contr_lr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) ?_ (fun h ↦ by cases h)
        intro A' B' k₁ k₂ Γ' Δ' Φ' Ψ' hEq _ _ hd₁ hd₂
        obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁ hd₂
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_orLeftRight_left hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).2.2.1 h1
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_orLeftRight_right hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihB m₂).2.2.1 h2
        exact ⟨max m₁' m₂' + 1,
          Nat.succ_le_succ (max_le_max (le_trans hm₁' hm₁) (le_trans hm₂' hm₂)),
          BSCAtomicDeriv.orLeftRight h1' h2'⟩
      · refine contr_rr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) ?_ (fun h ↦ by cases h)
        intro A' B' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain ⟨rfl, rfl⟩ := PropFormula.or_inj.mp hEq
        rw [Multiset.cons_swap B, Multiset.cons_swap A] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_orRightRight hd₁
        rw [Multiset.cons_swap B A] at h1
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).2.2.2 h1
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h2
        obtain ⟨m₃, hm₃, h3⟩ := (ihB m₂).2.2.2 h2
        rw [Multiset.cons_swap B A] at h3
        exact ⟨m₃ + 1, Nat.succ_le_succ (le_trans hm₃ (le_trans hm₂ hm₁)),
          BSCAtomicDeriv.orRightRight h3⟩
  | himp A B ihA ihB =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine contr_ll_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) ?_
        intro A' B' k₁ k₂ k₃ Γ' Δ' Φ' Ψ' hEq _ _ _ hd₁ hd₂ hd₃
        obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hEq
        rw [Multiset.cons_swap B, Multiset.cons_swap A] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_impLeftLeft_first hd₁
        rw [Multiset.cons_swap B A] at h1
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).1 h1
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h1'
        obtain ⟨m₁'', hm₁'', h1''⟩ := (ihB m₁').1 h1'
        rw [Multiset.cons_swap B A] at h1''
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_impLeftLeft_second hd₂
        rw [Multiset.cons_swap B A] at h2
        obtain ⟨m₂', hm₂', h2'⟩ := (ihA m₂).2.2.2 h2
        rw [Multiset.cons_swap A B, Multiset.cons_swap A B] at h2'
        obtain ⟨m₂'', hm₂'', h2''⟩ := (ihB m₂').2.2.2 h2'
        rw [Multiset.cons_swap B A] at h2''
        rw [Multiset.cons_swap] at hd₃
        obtain ⟨m₃, hm₃, h3⟩ := bscAtomic_inv_impLeftLeft_third hd₃
        obtain ⟨m₃', hm₃', h3'⟩ := (ihB m₃).1 h3
        obtain ⟨m₃'', hm₃'', h3''⟩ := (ihA m₃').2.2.2 h3'
        exact ⟨max (max m₁'' m₂'') m₃'' + 1,
          Nat.succ_le_succ (max_le_max
            (max_le_max (le_trans hm₁'' (le_trans hm₁' hm₁))
              (le_trans hm₂'' (le_trans hm₂' hm₂)))
            (le_trans hm₃'' (le_trans hm₃' hm₃))),
          BSCAtomicDeriv.impLeftLeft h1'' h2'' h3''⟩
      · refine contr_rl_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) ?_
        intro A' B' k₁ k₂ k₃ Γ' Δ' Φ' Ψ' hEq _ _ _ hd₁ hd₂ hd₃
        obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_impRightLeft_first hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihB m₁).2.1 h1
        obtain ⟨m₁'', hm₁'', h1''⟩ := (ihA m₁').2.2.1 h1'
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_impRightLeft_second hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihA m₂).2.1 h2
        obtain ⟨m₂'', hm₂'', h2''⟩ := (ihA m₂').2.2.1 h2'
        obtain ⟨m₃, hm₃, h3⟩ := bscAtomic_inv_impRightLeft_third hd₃
        obtain ⟨m₃', hm₃', h3'⟩ := (ihB m₃).2.1 h3
        obtain ⟨m₃'', hm₃'', h3''⟩ := (ihB m₃').2.2.1 h3'
        exact ⟨max (max m₁'' m₂'') m₃'' + 1,
          Nat.succ_le_succ (max_le_max
            (max_le_max (le_trans hm₁'' (le_trans hm₁' hm₁))
              (le_trans hm₂'' (le_trans hm₂' hm₂)))
            (le_trans hm₃'' (le_trans hm₃' hm₃))),
          BSCAtomicDeriv.impRightLeft h1'' h2'' h3''⟩
      · refine contr_lr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) ?_
        intro A' B' k₁ k₂ Γ' Δ' Φ' Ψ' hEq _ _ hd₁ hd₂
        obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hEq
        rw [Multiset.cons_swap] at hd₂
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_impLeftRight_left hd₁
        obtain ⟨m₁', hm₁', h1'⟩ := (ihA m₁).2.1 h1
        obtain ⟨m₂, hm₂, h2⟩ := bscAtomic_inv_impLeftRight_right hd₂
        obtain ⟨m₂', hm₂', h2'⟩ := (ihB m₂).2.2.1 h2
        exact ⟨max m₁' m₂' + 1,
          Nat.succ_le_succ (max_le_max (le_trans hm₁' hm₁) (le_trans hm₂' hm₂)),
          BSCAtomicDeriv.impLeftRight h1' h2'⟩
      · refine contr_rr_step ih (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h) ?_
        intro A' B' k Γ' Δ' Φ' Ψ' hEq _ hd₁
        obtain ⟨rfl, rfl⟩ := PropFormula.imp_inj.mp hEq
        rw [Multiset.cons_swap] at hd₁
        obtain ⟨m₁, hm₁, h1⟩ := bscAtomic_inv_impRightRight hd₁
        obtain ⟨m₂, hm₂, h2⟩ := (ihA m₁).1 h1
        obtain ⟨m₃, hm₃, h3⟩ := (ihB m₂).2.2.2 h2
        exact ⟨m₃ + 1, Nat.succ_le_succ (le_trans hm₃ (le_trans hm₂ hm₁)),
          BSCAtomicDeriv.impRightRight h3⟩

/-- **Theorem 3.3 ($(C\Rightarrow\mid)$)**: Exact height-preserving contraction on the left of the
left sequent in `BSCAtomicDeriv`. -/
theorem bscAtomic_contr_ll {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((X ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Γ, Δ), (Φ, Ψ)) :=
  (bscAtomic_contr_all X n).1 hd

/-- **Theorem 3.3 ($(\Rightarrow C\mid)$)**: Exact height-preserving contraction on the right of the
left sequent in `BSCAtomicDeriv`. -/
theorem bscAtomic_contr_rl {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, X ::ₘ X ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, X ::ₘ Δ), (Φ, Ψ)) :=
  (bscAtomic_contr_all X n).2.1 hd

/-- **Theorem 3.3 ($(\mid C\Rightarrow)$)**: Exact height-preserving contraction on the left of the
right sequent in `BSCAtomicDeriv`. -/
theorem bscAtomic_contr_lr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (X ::ₘ X ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Φ, Ψ)) :=
  (bscAtomic_contr_all X n).2.2.1 hd

/-- **Theorem 3.3 ($(\mid\Rightarrow C)$)**: Exact height-preserving contraction on the right of the
right sequent in `BSCAtomicDeriv`. -/
theorem bscAtomic_contr_rr {n : ℕ} {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, X ::ₘ X ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Ψ)) :=
  (bscAtomic_contr_all X n).2.2.2 hd

/-- Admissibility of contraction $(C\Rightarrow\mid)$ in **BSC** (`BSCProvable`). -/
theorem bsc_contr_ll {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hp : BSCProvable ((X ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ))) :
    BSCProvable ((X ::ₘ Γ, Δ), (Φ, Ψ)) := by
  rcases hp with ⟨n, hd⟩
  apply bsc_completeness
  intro v hv
  apply bsc_soundness hd v
  exact ⟨fun A hA ↦ hv.1 A (by simpa using hA), hv.2.1, hv.2.2.1, hv.2.2.2⟩

/-- Admissibility of contraction $(\Rightarrow C\mid)$ in **BSC** (`BSCProvable`). -/
theorem bsc_contr_rl {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hp : BSCProvable ((Γ, X ::ₘ X ::ₘ Δ), (Φ, Ψ))) :
    BSCProvable ((Γ, X ::ₘ Δ), (Φ, Ψ)) := by
  rcases hp with ⟨n, hd⟩
  apply bsc_completeness
  intro v hv
  apply bsc_soundness hd v
  exact ⟨hv.1, fun A hA ↦ hv.2.1 A (by simpa using hA), hv.2.2.1, hv.2.2.2⟩

/-- Admissibility of contraction $(\mid C\Rightarrow)$ in **BSC** (`BSCProvable`). -/
theorem bsc_contr_lr {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hp : BSCProvable ((Γ, Δ), (X ::ₘ X ::ₘ Φ, Ψ))) :
    BSCProvable ((Γ, Δ), (X ::ₘ Φ, Ψ)) := by
  rcases hp with ⟨n, hd⟩
  apply bsc_completeness
  intro v hv
  apply bsc_soundness hd v
  exact ⟨hv.1, hv.2.1, fun A hA ↦ hv.2.2.1 A (by simpa using hA), hv.2.2.2⟩

/-- Admissibility of contraction $(\mid\Rightarrow C)$ in **BSC** (`BSCProvable`). -/
theorem bsc_contr_rr {X : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hp : BSCProvable ((Γ, Δ), (Φ, X ::ₘ X ::ₘ Ψ))) :
    BSCProvable ((Γ, Δ), (Φ, X ::ₘ Ψ)) := by
  rcases hp with ⟨n, hd⟩
  apply bsc_completeness
  intro v hv
  apply bsc_soundness hd v
  exact ⟨hv.1, hv.2.1, hv.2.2.1, fun A hA ↦ hv.2.2.2 A (by simpa using hA)⟩

/-- **Theorem 3.4** (Height-preserving invertibility of all operational rules of **BSC** with
atomic axioms): for every operational rule of **BSC** (`BSCAtomicDeriv`), if the conclusion is
derivable in height `n`, then each premise is derivable in height `m ≤ n`. -/
theorem bscAtomic_height_preserving_invertible {n : ℕ} {A B : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
    (BSCAtomicDeriv n ((PropFormula.neg A ::ₘ Γ, Δ), (Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, PropFormula.neg A ::ₘ Δ), (Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (PropFormula.neg A ::ₘ Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.neg A ::ₘ Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((PropFormula.and A B ::ₘ Γ, Δ), (Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (Φ, Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (PropFormula.and A B ::ₘ Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ B ::ₘ Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, B ::ₘ Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, PropFormula.or A B ::ₘ Δ), (Φ, Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ B ::ₘ Δ), (Φ, Ψ))) ∧
    (BSCAtomicDeriv n ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((B ::ₘ Γ, Δ), (Φ, Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.or A B ::ₘ Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (B ::ₘ Φ, Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (A ::ₘ Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (A ::ₘ Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, B ::ₘ Δ), (B ::ₘ Φ, Ψ)))) ∧
    (BSCAtomicDeriv n ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((B ::ₘ Γ, Δ), (Φ, A ::ₘ Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ)) →
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ))) ∧
      (∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (B ::ₘ Φ, Ψ)))) ∧
    (BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.imp A B ::ₘ Ψ)) →
      ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ))) :=
  ⟨bscAtomic_inv_negLeftLeft,
   bscAtomic_inv_negRightLeft,
   bscAtomic_inv_negLeftRight,
   bscAtomic_inv_negRightRight,
   bscAtomic_inv_andLeftLeft,
   fun hd ↦ ⟨bscAtomic_inv_andRightLeft_left hd, bscAtomic_inv_andRightLeft_right hd⟩,
   bscAtomic_inv_andLeftRight,
   fun hd ↦ ⟨bscAtomic_inv_andRightRight_left hd, bscAtomic_inv_andRightRight_right hd⟩,
   bscAtomic_inv_orRightLeft,
   fun hd ↦ ⟨bscAtomic_inv_orLeftLeft_left hd, bscAtomic_inv_orLeftLeft_right hd⟩,
   bscAtomic_inv_orRightRight,
   fun hd ↦ ⟨bscAtomic_inv_orLeftRight_left hd, bscAtomic_inv_orLeftRight_right hd⟩,
   fun hd ↦ ⟨bscAtomic_inv_impRightLeft_first hd,
     bscAtomic_inv_impRightLeft_second hd, bscAtomic_inv_impRightLeft_third hd⟩,
   fun hd ↦ ⟨bscAtomic_inv_impLeftLeft_first hd,
     bscAtomic_inv_impLeftLeft_second hd, bscAtomic_inv_impLeftLeft_third hd⟩,
   fun hd ↦ ⟨bscAtomic_inv_impLeftRight_left hd, bscAtomic_inv_impLeftRight_right hd⟩,
   bscAtomic_inv_impRightRight⟩

end ContractionRules

end Papers.arxiv_2610_08293
