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

public import Papers.arxiv_2610_08293.BisequentCalculus

/-!
# Invertibility in the Bisequent Calculus **BSC** (Theorem 3.4)

This file formalizes Theorem 3.4 of Yaroslav Petrukhin, *"On
Three-Valued Dependence-Like Logics"* (`arXiv:2610.08293v1`), Section 3:

1. **Compound-axiom counterexample at height $n = 0$
   (`not_height_preserving_invertible_at_zero`)**:
   Because `Dependence.tex` defines axiomatic bisequents on arbitrary formulas
   ($\Gamma \cap \Sigma$, $\Gamma \cap \Delta$, or $\Phi \cap \Sigma$ nonempty), the
   $(\neg\Rightarrow\mid)$ inference from $\Rightarrow \neg p \mid\; \Rightarrow p$ to
   $\neg p \Rightarrow \neg p \mid\; \Rightarrow$ has an axiomatic conclusion of height `0`
   whose premise is not axiomatic (minimum height `1`).
2. **Atomic-axiom height-preserving invertibility (`BSCAtomicDeriv`, `bscAtomic_inv_*`)**:
   Restricting axioms to propositional variables (`IsAtomicAxiomatic`, matching Indrzejczak &
   Petrukhin 2024, Theorem 6.2), every logical rule of **BSC** is height-preserving invertible:
   if its conclusion has a derivation of height `n`, then each premise has a derivation of height
   at most `n`.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

section CounterexampleAtZero

variable {P : Type*}

private theorem not_isAxiomatic_counterexample (p : P) :
    ¬ IsAxiomatic
        (((0 : Multiset (PropFormula P)), {PropFormula.neg (PropFormula.var p)}),
         ((0 : Multiset (PropFormula P)), {PropFormula.var p})) := by
  rintro (⟨A, h1, _⟩ | ⟨A, h1, _⟩ | ⟨A, h1, _⟩) <;>
    exact Multiset.notMem_zero A h1

/-- **Theorem 3.4 (height-`0` compound-axiom counterexample)**:
When axiomatic bisequents allow arbitrary compound formulas (`IsAxiomatic`), the
$(\neg\Rightarrow\mid)$ inference from $\Rightarrow \neg p \mid\; \Rightarrow p$ to
$\neg p \Rightarrow \neg p \mid\; \Rightarrow$ has a proof of height `0`, whereas its premise
has no proof of height `0` (and has a proof of height `1`). -/
theorem not_height_preserving_invertible_at_zero (p : P) :
    BSCDeriv 0
        (({PropFormula.neg (PropFormula.var p)}, {PropFormula.neg (PropFormula.var p)}),
         ((0 : Multiset (PropFormula P)), (0 : Multiset (PropFormula P)))) ∧
      ¬ BSCDeriv 0
        (((0 : Multiset (PropFormula P)), {PropFormula.neg (PropFormula.var p)}),
         ((0 : Multiset (PropFormula P)), {PropFormula.var p})) ∧
      BSCDeriv 1
        (((0 : Multiset (PropFormula P)), {PropFormula.neg (PropFormula.var p)}),
         ((0 : Multiset (PropFormula P)), {PropFormula.var p})) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BSCDeriv.ax
    exact Or.inr (Or.inl ⟨PropFormula.neg (PropFormula.var p),
      Multiset.mem_singleton_self _, Multiset.mem_singleton_self _⟩)
  · intro hd
    cases hd with
    | ax hax => exact not_isAxiomatic_counterexample p hax
  · have hax : IsAxiomatic
        (((0 : Multiset (PropFormula P)), (0 : Multiset (PropFormula P))),
         ({PropFormula.var p}, {PropFormula.var p})) :=
      Or.inr (Or.inr ⟨PropFormula.var p,
        Multiset.mem_singleton_self _, Multiset.mem_singleton_self _⟩)
    exact BSCDeriv.negRightLeft (BSCDeriv.ax hax)

end CounterexampleAtZero

section AtomicAxiomCalculus

variable {P : Type*}

/-- A bisequent $\Gamma \Rightarrow \Delta \mid \Phi \Rightarrow \Sigma$ is atomically axiomatic
iff at least one of $\Gamma \cap \Sigma$, $\Gamma \cap \Delta$, and $\Phi \cap \Sigma$ contains
an atomic propositional variable `PropFormula.var p`. -/
def IsAtomicAxiomatic (B : Bisequent P) : Prop :=
  (∃ p : P, PropFormula.var p ∈ B.1.1 ∧ PropFormula.var p ∈ B.2.2) ∨
  (∃ p : P, PropFormula.var p ∈ B.1.1 ∧ PropFormula.var p ∈ B.1.2) ∨
  (∃ p : P, PropFormula.var p ∈ B.2.1 ∧ PropFormula.var p ∈ B.2.2)

/-- Every atomically axiomatic bisequent is axiomatic. -/
theorem IsAtomicAxiomatic.isAxiomatic {B : Bisequent P} (h : IsAtomicAxiomatic B) :
    IsAxiomatic B := by
  rcases h with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
  · exact Or.inl ⟨PropFormula.var p, h1, h2⟩
  · exact Or.inr (Or.inl ⟨PropFormula.var p, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨PropFormula.var p, h1, h2⟩)

/-- Height-indexed derivability `BSCAtomicDeriv n B` in **BSC** with atomic-variable initial
axioms (`IsAtomicAxiomatic`, Indrzejczak & Petrukhin 2024, Section 6). -/
inductive BSCAtomicDeriv : ℕ → Bisequent P → Prop where
  | ax {B : Bisequent P} : IsAtomicAxiomatic B → BSCAtomicDeriv 0 B
  | negLeftLeft {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCAtomicDeriv (n + 1) ((PropFormula.neg A ::ₘ Γ, Δ), (Φ, Ψ))
  | negRightLeft {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, Δ), (A ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, PropFormula.neg A ::ₘ Δ), (Φ, Ψ))
  | negLeftRight {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, Δ), (PropFormula.neg A ::ₘ Φ, Ψ))
  | negRightRight {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((A ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.neg A ::ₘ Ψ))
  | andLeftLeft {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((PropFormula.and A B ::ₘ Γ, Δ), (Φ, Ψ))
  | andRightLeft {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, B ::ₘ Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (max n₁ n₂ + 1) ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ))
  | andLeftRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, Δ), (A ::ₘ B ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, Δ), (PropFormula.and A B ::ₘ Φ, Ψ))
  | andRightRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, Δ), (Φ, B ::ₘ Ψ)) →
      BSCAtomicDeriv (max n₁ n₂ + 1) ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ))
  | orRightLeft {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, A ::ₘ B ::ₘ Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, PropFormula.or A B ::ₘ Δ), (Φ, Ψ))
  | orLeftLeft {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((A ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCAtomicDeriv (max n₁ n₂ + 1) ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ))
  | orRightRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.or A B ::ₘ Ψ))
  | orLeftRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((Γ, Δ), (A ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, Δ), (B ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv (max n₁ n₂ + 1) ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ))
  | impRightLeft {n₁ n₂ n₃ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((Γ, B ::ₘ Δ), (A ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, A ::ₘ Δ), (A ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv n₃ ((Γ, B ::ₘ Δ), (B ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv (max (max n₁ n₂) n₃ + 1) ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))
  | impLeftLeft {n₁ n₂ n₃ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) →
      BSCAtomicDeriv n₃ ((B ::ₘ Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCAtomicDeriv (max (max n₁ n₂) n₃ + 1) ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))
  | impLeftRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n₁ ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCAtomicDeriv n₂ ((Γ, Δ), (B ::ₘ Φ, Ψ)) →
      BSCAtomicDeriv (max n₁ n₂ + 1) ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ))
  | impRightRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCAtomicDeriv n ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ)) →
      BSCAtomicDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.imp A B ::ₘ Ψ))

/-- Every atomic-axiom derivation embeds into `BSCDeriv` with the exact same height. -/
theorem BSCAtomicDeriv.toBSCDeriv {n : ℕ} {B : Bisequent P} (hd : BSCAtomicDeriv n B) :
    BSCDeriv n B := by
  induction hd with
  | ax hax => exact BSCDeriv.ax hax.isAxiomatic
  | negLeftLeft _ ih => exact BSCDeriv.negLeftLeft ih
  | negRightLeft _ ih => exact BSCDeriv.negRightLeft ih
  | negLeftRight _ ih => exact BSCDeriv.negLeftRight ih
  | negRightRight _ ih => exact BSCDeriv.negRightRight ih
  | andLeftLeft _ ih => exact BSCDeriv.andLeftLeft ih
  | andRightLeft _ _ ih₁ ih₂ => exact BSCDeriv.andRightLeft ih₁ ih₂
  | andLeftRight _ ih => exact BSCDeriv.andLeftRight ih
  | andRightRight _ _ ih₁ ih₂ => exact BSCDeriv.andRightRight ih₁ ih₂
  | orRightLeft _ ih => exact BSCDeriv.orRightLeft ih
  | orLeftLeft _ _ ih₁ ih₂ => exact BSCDeriv.orLeftLeft ih₁ ih₂
  | orRightRight _ ih => exact BSCDeriv.orRightRight ih
  | orLeftRight _ _ ih₁ ih₂ => exact BSCDeriv.orLeftRight ih₁ ih₂
  | impRightLeft _ _ _ ih₁ ih₂ ih₃ => exact BSCDeriv.impRightLeft ih₁ ih₂ ih₃
  | impLeftLeft _ _ _ ih₁ ih₂ ih₃ => exact BSCDeriv.impLeftLeft ih₁ ih₂ ih₃
  | impLeftRight _ _ ih₁ ih₂ => exact BSCDeriv.impLeftRight ih₁ ih₂
  | impRightRight _ ih => exact BSCDeriv.impRightRight ih

end AtomicAxiomCalculus

section HeightPreservingInvertibility

variable {P : Type*}

/-- If `F ≠ G` and `F ::ₘ Γ₀ = G ::ₘ Γ`, then `F` occurs in `Γ` and `G` occurs in `Γ₀` with a
common remainder `Γ'`. -/
theorem multiset_cons_eq_cons_of_ne {α : Type*} {F G : α} {Γ₀ Γ : Multiset α}
    (hne : F ≠ G) (h : F ::ₘ Γ₀ = G ::ₘ Γ) :
    ∃ Γ', Γ₀ = G ::ₘ Γ' ∧ Γ = F ::ₘ Γ' := by
  rcases Multiset.cons_eq_cons.mp h with ⟨rfl, _⟩ | ⟨_, Γ', h1, h2⟩
  · exact False.elim (hne rfl)
  · exact ⟨Γ', h1, h2⟩

/-- Variables and negations are distinct formulas. -/
theorem var_ne_neg (p : P) (A : PropFormula P) :
    PropFormula.var p ≠ PropFormula.neg A := by
  rw [PropFormula.var_def, PropFormula.neg_def]; intro h; cases h

/-- Variables and conjunctions are distinct formulas. -/
theorem var_ne_and (p : P) (A B : PropFormula P) :
    PropFormula.var p ≠ PropFormula.and A B := by
  rw [PropFormula.var_def, PropFormula.and_def]; intro h; cases h

/-- Variables and disjunctions are distinct formulas. -/
theorem var_ne_or (p : P) (A B : PropFormula P) :
    PropFormula.var p ≠ PropFormula.or A B := by
  rw [PropFormula.var_def, PropFormula.or_def]; intro h; cases h

/-- Variables and implications are distinct formulas. -/
theorem var_ne_imp (p : P) (A B : PropFormula P) :
    PropFormula.var p ≠ PropFormula.imp A B := by
  rw [PropFormula.var_def, PropFormula.imp_def]; intro h; cases h

/-- Negations and conjunctions are distinct formulas. -/
theorem neg_ne_and (A B C : PropFormula P) :
    PropFormula.neg A ≠ PropFormula.and B C := by
  rw [PropFormula.neg_def, PropFormula.and_def]; intro h; cases h

/-- Negations and disjunctions are distinct formulas. -/
theorem neg_ne_or (A B C : PropFormula P) :
    PropFormula.neg A ≠ PropFormula.or B C := by
  rw [PropFormula.neg_def, PropFormula.or_def]; intro h; cases h

/-- Negations and implications are distinct formulas. -/
theorem neg_ne_imp (A B C : PropFormula P) :
    PropFormula.neg A ≠ PropFormula.imp B C := by
  rw [PropFormula.neg_def, PropFormula.imp_def]; intro h; cases h

/-- Conjunctions and disjunctions are distinct formulas. -/
theorem and_ne_or (A B C D : PropFormula P) :
    PropFormula.and A B ≠ PropFormula.or C D := by
  rw [PropFormula.and_def, PropFormula.or_def]; intro h; cases h

/-- Conjunctions and implications are distinct formulas. -/
theorem and_ne_imp (A B C D : PropFormula P) :
    PropFormula.and A B ≠ PropFormula.imp C D := by
  rw [PropFormula.and_def, PropFormula.imp_def]; intro h; cases h

/-- Disjunctions and implications are distinct formulas. -/
theorem or_ne_imp (A B C D : PropFormula P) :
    PropFormula.or A B ≠ PropFormula.imp C D := by
  rw [PropFormula.or_def, PropFormula.imp_def]; intro h; cases h

/-- If a compound formula `F` is distinct from every variable `var p`, then `var p ∈ F ::ₘ M`
implies `var p ∈ M`. -/
theorem mem_of_mem_cons_of_ne {F : PropFormula P} {M : Multiset (PropFormula P)}
    (hne : ∀ p : P, PropFormula.var p ≠ F) {p : P} (h : PropFormula.var p ∈ F ::ₘ M) :
    PropFormula.var p ∈ M := by
  rcases Multiset.mem_cons.mp h with heq | hmem
  · exact False.elim (hne p heq)
  · exact hmem

/-- Inductive step combinator for 1-premise rules in height-preserving invertibility. -/
theorem invStepUnary {n₁ : ℕ} {B₁' B' : Bisequent P}
    (rule : ∀ {k : ℕ}, BSCAtomicDeriv k B₁' → BSCAtomicDeriv (k + 1) B')
    (h : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁') :
    ∃ m ≤ n₁ + 1, BSCAtomicDeriv m B' := by
  obtain ⟨m₁, hm₁, hd₁'⟩ := h
  exact ⟨m₁ + 1, Nat.succ_le_succ hm₁, rule hd₁'⟩

/-- Inductive step combinator for 2-premise rules in height-preserving invertibility. -/
theorem invStepBinary {n₁ n₂ : ℕ} {B₁' B₂' B' : Bisequent P}
    (rule : ∀ {k₁ k₂ : ℕ},
      BSCAtomicDeriv k₁ B₁' → BSCAtomicDeriv k₂ B₂' → BSCAtomicDeriv (max k₁ k₂ + 1) B')
    (h₁ : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁')
    (h₂ : ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂') :
    ∃ m ≤ max n₁ n₂ + 1, BSCAtomicDeriv m B' := by
  obtain ⟨m₁, hm₁, hd₁'⟩ := h₁
  obtain ⟨m₂, hm₂, hd₂'⟩ := h₂
  exact ⟨max m₁ m₂ + 1, Nat.succ_le_succ (max_le_max hm₁ hm₂), rule hd₁' hd₂'⟩

/-- Inductive step combinator for 3-premise rules in height-preserving invertibility. -/
theorem invStepTernary {n₁ n₂ n₃ : ℕ} {B₁' B₂' B₃' B' : Bisequent P}
    (rule : ∀ {k₁ k₂ k₃ : ℕ}, BSCAtomicDeriv k₁ B₁' → BSCAtomicDeriv k₂ B₂' →
      BSCAtomicDeriv k₃ B₃' → BSCAtomicDeriv (max (max k₁ k₂) k₃ + 1) B')
    (h₁ : ∃ m₁ ≤ n₁, BSCAtomicDeriv m₁ B₁')
    (h₂ : ∃ m₂ ≤ n₂, BSCAtomicDeriv m₂ B₂')
    (h₃ : ∃ m₃ ≤ n₃, BSCAtomicDeriv m₃ B₃') :
    ∃ m ≤ max (max n₁ n₂) n₃ + 1, BSCAtomicDeriv m B' := by
  obtain ⟨m₁, hm₁, hd₁'⟩ := h₁
  obtain ⟨m₂, hm₂, hd₂'⟩ := h₂
  obtain ⟨m₃, hm₃, hd₃'⟩ := h₃
  exact ⟨max (max m₁ m₂) m₃ + 1,
    Nat.succ_le_succ (max_le_max (max_le_max hm₁ hm₂) hm₃), rule hd₁' hd₂' hd₃'⟩

/-- Swap the two leading formulas of the left-left multiset inside a bounded derivation. -/
theorem inv_swapLL {n : ℕ} {X Y : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Y ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Y ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ)) := by
  rwa [Multiset.cons_swap]

/-- Swap the two leading formulas of the right-left multiset inside a bounded derivation. -/
theorem inv_swapRL {n : ℕ} {X Y : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, X ::ₘ Y ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Y ::ₘ X ::ₘ Δ), (Φ, Ψ)) := by
  rwa [Multiset.cons_swap]

/-- Swap the two leading formulas of the left-right multiset inside a bounded derivation. -/
theorem inv_swapLR {n : ℕ} {X Y : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Y ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Y ::ₘ X ::ₘ Φ, Ψ)) := by
  rwa [Multiset.cons_swap]

/-- Swap the two leading formulas of the right-right multiset inside a bounded derivation. -/
theorem inv_swapRR {n : ℕ} {X Y : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Y ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, Y ::ₘ X ::ₘ Ψ)) := by
  rwa [Multiset.cons_swap]

/-- Move the leading formula past two formulas in the left-left multiset. -/
theorem inv_swapLL2 {n : ℕ} {X Y Z : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((X ::ₘ Y ::ₘ Z ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Y ::ₘ Z ::ₘ X ::ₘ Γ, Δ), (Φ, Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap X Z] at h; exact h

/-- Move the leading formula past two formulas in the right-left multiset. -/
theorem inv_swapRL2 {n : ℕ} {X Y Z : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, X ::ₘ Y ::ₘ Z ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Y ::ₘ Z ::ₘ X ::ₘ Δ), (Φ, Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap X Z] at h; exact h

/-- Move the leading formula past two formulas in the left-right multiset. -/
theorem inv_swapLR2 {n : ℕ} {X Y Z : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (X ::ₘ Y ::ₘ Z ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Y ::ₘ Z ::ₘ X ::ₘ Φ, Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap X Z] at h; exact h

/-- Move the leading formula past two formulas in the right-right multiset. -/
theorem inv_swapRR2 {n : ℕ} {X Y Z : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (h : ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, X ::ₘ Y ::ₘ Z ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, Y ::ₘ Z ::ₘ X ::ₘ Ψ)) := by
  rw [Multiset.cons_swap X Y, Multiset.cons_swap X Z] at h; exact h

/-- Height-preserving invertibility of $(\neg\Rightarrow\mid)$. -/
theorem bscAtomic_inv_negLeftLeft {n : ℕ} {A : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((PropFormula.neg A ::ₘ Γ, Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (Φ, A ::ₘ Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((PropFormula.neg A ::ₘ Γ, Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h1,
          Multiset.mem_cons_of_mem h2⟩
      · exact Or.inr (Or.inl ⟨p, mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, Multiset.mem_cons_of_mem h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΓ with ⟨hhead, htail⟩ | ⟨_, Γ', rfl, rfl⟩
      · obtain rfl := PropFormula.neg_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · exact invStepUnary BSCAtomicDeriv.negLeftLeft (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁))
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and A _ _) hΓ
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.andRightLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapRR (invStepBinary BSCAtomicDeriv.andRightRight
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (inv_swapRR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or A _ _) hΓ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact invStepBinary BSCAtomicDeriv.orLeftLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.orRightRight
        (inv_swapRR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΔ hΦ hΨ
      obtain ⟨Γ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp A _ _) hΓ
      rw [Multiset.cons_swap _ _ Γ', Multiset.cons_swap _ _ (_ ::ₘ Γ')] at hd₁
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
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapRR (invStepUnary BSCAtomicDeriv.impRightRight
        (inv_swapRR (ih _ (Nat.lt_succ_self _) hd₁)))

/-- Height-preserving invertibility of $(\Rightarrow\neg\mid)$. -/
theorem bscAtomic_inv_negRightLeft {n : ℕ} {A : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, PropFormula.neg A ::ₘ Δ), (Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, Δ), (A ::ₘ Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, PropFormula.neg A ::ₘ Δ), (Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h2⟩)
      · exact Or.inr (Or.inr ⟨p, Multiset.mem_cons_of_mem h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      rcases Multiset.cons_eq_cons.mp hΔ with ⟨hhead, htail⟩ | ⟨_, Δ', rfl, rfl⟩
      · obtain rfl := PropFormula.neg_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · exact invStepUnary BSCAtomicDeriv.negRightLeft (inv_swapLR (ih _ (Nat.lt_succ_self _) hd₁))
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and A _ _) hΔ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact invStepBinary BSCAtomicDeriv.andRightLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapLR (invStepUnary BSCAtomicDeriv.andLeftRight
        (inv_swapLR2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.andRightRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΦ hΨ
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or A _ _) hΔ
      rw [Multiset.cons_swap _ _ Δ', Multiset.cons_swap _ _ (_ ::ₘ Δ')] at hd₁
      exact invStepUnary BSCAtomicDeriv.orRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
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
      obtain ⟨Δ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp A _ _) hΔ
      rw [Multiset.cons_swap] at hd₁ hd₂ hd₃
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁))
        (inv_swapLR (ih _
          (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂))
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃))
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepTernary BSCAtomicDeriv.impLeftLeft
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁
      exact inv_swapLR (invStepBinary BSCAtomicDeriv.impLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (inv_swapLR (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)))
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\neg\Rightarrow)$. -/
theorem bscAtomic_inv_negLeftRight {n : ℕ} {A : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (PropFormula.neg A ::ₘ Φ, Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((Γ, A ::ₘ Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (PropFormula.neg A ::ₘ Φ, Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, h1, h2⟩
      · exact Or.inr (Or.inl ⟨p, h1, Multiset.mem_cons_of_mem h2⟩)
      · exact Or.inr (Or.inr ⟨p, mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h1, h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      rcases Multiset.cons_eq_cons.mp hΦ with ⟨hhead, htail⟩ | ⟨_, Φ', rfl, rfl⟩
      · obtain rfl := PropFormula.neg_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · exact invStepUnary BSCAtomicDeriv.negLeftRight (inv_swapRL (ih _ (Nat.lt_succ_self _) hd₁))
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
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and A _ _) hΦ
      rw [Multiset.cons_swap _ _ Φ', Multiset.cons_swap _ _ (_ ::ₘ Φ')] at hd₁
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.andRightRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | orRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapRL (invStepUnary BSCAtomicDeriv.orRightLeft
        (inv_swapRL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | orLeftLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | orRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or A _ _) hΦ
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
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepTernary BSCAtomicDeriv.impLeftLeft
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)
    | impLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΨ
      obtain ⟨Φ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp A _ _) hΦ
      rw [Multiset.cons_swap] at hd₂
      exact invStepBinary BSCAtomicDeriv.impLeftRight
        (inv_swapRL (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁))
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.impRightRight (ih _ (Nat.lt_succ_self _) hd₁)

/-- Height-preserving invertibility of $(\mid\Rightarrow\neg)$. -/
theorem bscAtomic_inv_negRightRight {n : ℕ} {A : PropFormula P}
    {Γ Δ Φ Ψ : Multiset (PropFormula P)}
    (hd : BSCAtomicDeriv n ((Γ, Δ), (Φ, PropFormula.neg A ::ₘ Ψ))) :
    ∃ m ≤ n, BSCAtomicDeriv m ((A ::ₘ Γ, Δ), (Φ, Ψ)) := by
  induction n using Nat.strong_induction_on generalizing Γ Δ Φ Ψ with
  | ind n ih =>
    generalize hB : ((Γ, Δ), (Φ, PropFormula.neg A ::ₘ Ψ)) = B at hd
    cases hd with
    | ax hax =>
      subst hB
      refine ⟨0, Nat.zero_le _, BSCAtomicDeriv.ax ?_⟩
      rcases hax with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
      · exact Or.inl ⟨p, Multiset.mem_cons_of_mem h1,
          mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h2⟩
      · exact Or.inr (Or.inl ⟨p, Multiset.mem_cons_of_mem h1, h2⟩)
      · exact Or.inr (Or.inr ⟨p, h1, mem_of_mem_cons_of_ne (fun q ↦ var_ne_neg q A) h2⟩)
    | negLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap] at hd₁; rw [Multiset.cons_swap]
      exact invStepUnary BSCAtomicDeriv.negLeftLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negRightLeft (ih _ (Nat.lt_succ_self _) hd₁)
    | negLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.negLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | negRightRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      rcases Multiset.cons_eq_cons.mp hΨ with ⟨hhead, htail⟩ | ⟨_, Ψ', rfl, rfl⟩
      · obtain rfl := PropFormula.neg_inj.mp hhead; subst htail; exact ⟨_, Nat.le_succ _, hd₁⟩
      · exact invStepUnary BSCAtomicDeriv.negRightRight (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))
    | andLeftLeft hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact inv_swapLL (invStepUnary BSCAtomicDeriv.andLeftLeft
        (inv_swapLL2 (ih _ (Nat.lt_succ_self _) hd₁)))
    | andRightLeft hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.andRightLeft
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | andLeftRight hd₁ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepUnary BSCAtomicDeriv.andLeftRight (ih _ (Nat.lt_succ_self _) hd₁)
    | andRightRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_and A _ _) hΨ
      rw [Multiset.cons_swap] at hd₁ hd₂
      exact invStepBinary BSCAtomicDeriv.andRightRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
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
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_or A _ _) hΨ
      rw [Multiset.cons_swap _ _ Ψ', Multiset.cons_swap _ _ (_ ::ₘ Ψ')] at hd₁
      exact invStepUnary BSCAtomicDeriv.orRightRight (ih _ (Nat.lt_succ_self _) hd₁)
    | orLeftRight hd₁ hd₂ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepBinary BSCAtomicDeriv.orLeftRight
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hd₁)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₂)
    | impRightLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      exact invStepTernary BSCAtomicDeriv.impRightLeft
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))) hd₁)
        (ih _ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))) hd₂)
        (ih _ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hd₃)
    | impLeftLeft hd₁ hd₂ hd₃ =>
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ hΨ
      rw [Multiset.cons_swap _ _ Ψ, Multiset.cons_swap _ _ (_ ::ₘ Ψ)] at hd₂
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
      injection hB with h1 h2; injection h1 with hΓ hΔ; injection h2 with hΦ hΨ; subst hΓ hΔ hΦ
      obtain ⟨Ψ', rfl, rfl⟩ := multiset_cons_eq_cons_of_ne (neg_ne_imp A _ _) hΨ
      rw [Multiset.cons_swap] at hd₁
      exact invStepUnary BSCAtomicDeriv.impRightRight (inv_swapLL (ih _ (Nat.lt_succ_self _) hd₁))

end HeightPreservingInvertibility

end Papers.arxiv_2610_08293
