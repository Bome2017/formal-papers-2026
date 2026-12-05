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

public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2610_08293.ThreeValued

/-!
# Bisequent Calculus **BSC** for $\mathbf{K_3^d}$ and $\mathbf{LP^d}$

This file formalizes Section 3 of Yaroslav Petrukhin, *"On Three-Valued
Dependence-Like Logics"* (`arXiv:2610.08293v1`), up to Theorems 3.1 and 3.2:

- Sequents $\Gamma \Rightarrow \Delta$ and bisequents
  $\Gamma \Rightarrow \Delta \mid \Phi \Rightarrow \Sigma$ built from finite multisets
  (`Multiset (PropFormula P)`).
- Axiomatic bisequents (`IsAxiomatic`, where $\Gamma \cap \Sigma$, $\Gamma \cap \Delta$, or
  $\Phi \cap \Sigma$ is nonempty) and the 16 logical inference rules of the bisequent calculus
  **BSC** (`BSCDeriv n B` for a proof-search tree of height `n`, and `BSCProvable B`).
- Semantic refutation (`BisequentRefutes`) and validity (`BisequentValid`) on `KleeneThreeChain`.
- **Theorem 3.1 (`bsc_soundness`, `bsc_completeness`, `k3d_sound_complete`, `lpd_sound_complete`)**:
  Soundness and completeness of **BSC** for both $\mathbf{K_3^d}$ and $\mathbf{LP^d}$.
- **Theorem 3.2 (`bsc_cut_left_admissible`, `bsc_cut_right_admissible`)**:
  Admissibility of the two cut rules $(Cut\mid)$ and $(\mid Cut)$ in **BSC**.
-/

@[expose] public section

namespace Papers.arxiv_2610_08293

open FirstOrder FirstOrder.Language MatrixLogic

/-- Local `propLang.Structure KleeneThreeChain` instance using `dep3Struct`. -/
@[instance_reducible]
local instance instDep3StructBSC : propLang.Structure KleeneThreeChain :=
  dep3Struct

section BisequentDefinitions

variable {P : Type*}

/-- A sequent $\Gamma \Rightarrow \Delta$ is an ordered pair of finite multisets of formulas. -/
abbrev Sequent (P : Type*) :=
  Multiset (PropFormula P) × Multiset (PropFormula P)

/-- A bisequent $\Gamma \Rightarrow \Delta \mid \Phi \Rightarrow \Sigma$ is an ordered pair of
sequents. -/
abbrev Bisequent (P : Type*) :=
  Sequent P × Sequent P

/-- A bisequent $\Gamma \Rightarrow \Delta \mid \Phi \Rightarrow \Sigma$ is axiomatic iff at least
one of $\Gamma \cap \Sigma$, $\Gamma \cap \Delta$, and $\Phi \cap \Sigma$ is nonempty. -/
def IsAxiomatic (B : Bisequent P) : Prop :=
  (∃ A, A ∈ B.1.1 ∧ A ∈ B.2.2) ∨
  (∃ A, A ∈ B.1.1 ∧ A ∈ B.1.2) ∨
  (∃ A, A ∈ B.2.1 ∧ A ∈ B.2.2)

/-- Inductive height-indexed derivability `BSCDeriv n B` in the bisequent calculus **BSC**:
there exists an axiomatic proof-search tree with root `B` and maximum branch length `n`. -/
inductive BSCDeriv : ℕ → Bisequent P → Prop where
  | ax {B : Bisequent P} : IsAxiomatic B → BSCDeriv 0 B
  | negLeftLeft {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCDeriv (n + 1) ((PropFormula.neg A ::ₘ Γ, Δ), (Φ, Ψ))
  | negRightLeft {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, Δ), (A ::ₘ Φ, Ψ)) →
      BSCDeriv (n + 1) ((Γ, PropFormula.neg A ::ₘ Δ), (Φ, Ψ))
  | negLeftRight {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCDeriv (n + 1) ((Γ, Δ), (PropFormula.neg A ::ₘ Φ, Ψ))
  | negRightRight {n : ℕ} {A : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((A ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.neg A ::ₘ Ψ))
  | andLeftLeft {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCDeriv (n + 1) ((PropFormula.and A B ::ₘ Γ, Δ), (Φ, Ψ))
  | andRightLeft {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCDeriv n₂ ((Γ, B ::ₘ Δ), (Φ, Ψ)) →
      BSCDeriv (max n₁ n₂ + 1) ((Γ, PropFormula.and A B ::ₘ Δ), (Φ, Ψ))
  | andLeftRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, Δ), (A ::ₘ B ::ₘ Φ, Ψ)) →
      BSCDeriv (n + 1) ((Γ, Δ), (PropFormula.and A B ::ₘ Φ, Ψ))
  | andRightRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCDeriv n₂ ((Γ, Δ), (Φ, B ::ₘ Ψ)) →
      BSCDeriv (max n₁ n₂ + 1) ((Γ, Δ), (Φ, PropFormula.and A B ::ₘ Ψ))
  | orRightLeft {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, A ::ₘ B ::ₘ Δ), (Φ, Ψ)) →
      BSCDeriv (n + 1) ((Γ, PropFormula.or A B ::ₘ Δ), (Φ, Ψ))
  | orLeftLeft {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((A ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCDeriv n₂ ((B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCDeriv (max n₁ n₂ + 1) ((PropFormula.or A B ::ₘ Γ, Δ), (Φ, Ψ))
  | orRightRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) →
      BSCDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.or A B ::ₘ Ψ))
  | orLeftRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((Γ, Δ), (A ::ₘ Φ, Ψ)) →
      BSCDeriv n₂ ((Γ, Δ), (B ::ₘ Φ, Ψ)) →
      BSCDeriv (max n₁ n₂ + 1) ((Γ, Δ), (PropFormula.or A B ::ₘ Φ, Ψ))
  | impRightLeft {n₁ n₂ n₃ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((Γ, B ::ₘ Δ), (A ::ₘ Φ, Ψ)) →
      BSCDeriv n₂ ((Γ, A ::ₘ Δ), (A ::ₘ Φ, Ψ)) →
      BSCDeriv n₃ ((Γ, B ::ₘ Δ), (B ::ₘ Φ, Ψ)) →
      BSCDeriv (max (max n₁ n₂) n₃ + 1) ((Γ, PropFormula.imp A B ::ₘ Δ), (Φ, Ψ))
  | impLeftLeft {n₁ n₂ n₃ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((A ::ₘ B ::ₘ Γ, Δ), (Φ, Ψ)) →
      BSCDeriv n₂ ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ)) →
      BSCDeriv n₃ ((B ::ₘ Γ, Δ), (Φ, A ::ₘ Ψ)) →
      BSCDeriv (max (max n₁ n₂) n₃ + 1) ((PropFormula.imp A B ::ₘ Γ, Δ), (Φ, Ψ))
  | impLeftRight {n₁ n₂ : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n₁ ((Γ, A ::ₘ Δ), (Φ, Ψ)) →
      BSCDeriv n₂ ((Γ, Δ), (B ::ₘ Φ, Ψ)) →
      BSCDeriv (max n₁ n₂ + 1) ((Γ, Δ), (PropFormula.imp A B ::ₘ Φ, Ψ))
  | impRightRight {n : ℕ} {A B : PropFormula P} {Γ Δ Φ Ψ : Multiset (PropFormula P)} :
      BSCDeriv n ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ)) →
      BSCDeriv (n + 1) ((Γ, Δ), (Φ, PropFormula.imp A B ::ₘ Ψ))

/-- A bisequent `B` is provable in **BSC** iff there exists an axiomatic proof-search tree of
some finite height `n`. -/
def BSCProvable (B : Bisequent P) : Prop :=
  ∃ n : ℕ, BSCDeriv n B

/-- $\vdash_{\mathbf{K_3^d}} \Gamma \Rightarrow A \mid\; \Rightarrow$. -/
def K3dProvable (Γ : Multiset (PropFormula P)) (A : PropFormula P) : Prop :=
  BSCProvable ((Γ, {A}), (0, 0))

/-- $\vdash_{\mathbf{LP^d}} \;\Rightarrow\; \mid \Gamma \Rightarrow A$. -/
def LPdProvable (Γ : Multiset (PropFormula P)) (A : PropFormula P) : Prop :=
  BSCProvable ((0, 0), (Γ, {A}))

end BisequentDefinitions

section BisequentSemantics

variable {P : Type*}

/-- A three-valued valuation `v : P → KleeneThreeChain` refutes the bisequent
$\Gamma \Rightarrow \Delta \mid \Phi \Rightarrow \Sigma$ iff every formula in $\Gamma$ takes value
`1` (`.top`), no formula in $\Delta$ takes value `1`, no formula in $\Phi$ takes value `0`
(`.bot`), and every formula in $\Sigma$ takes value `0`. -/
def BisequentRefutes (v : P → KleeneThreeChain) (B : Bisequent P) : Prop :=
  (∀ A ∈ B.1.1, A.realize (M := KleeneThreeChain) v = .top) ∧
  (∀ A ∈ B.1.2, A.realize (M := KleeneThreeChain) v ≠ .top) ∧
  (∀ A ∈ B.2.1, A.realize (M := KleeneThreeChain) v ≠ .bot) ∧
  (∀ A ∈ B.2.2, A.realize (M := KleeneThreeChain) v = .bot)

/-- A bisequent `B` is valid iff no three-valued valuation `v : P → KleeneThreeChain` refutes
`B`. -/
def BisequentValid (B : Bisequent P) : Prop :=
  ∀ v : P → KleeneThreeChain, ¬ BisequentRefutes v B

/-- No axiomatic bisequent can be refuted by any valuation. -/
theorem not_bisequentRefutes_of_isAxiomatic {v : P → KleeneThreeChain} {B : Bisequent P}
    (hax : IsAxiomatic B) : ¬ BisequentRefutes v B := by
  rintro ⟨hΓ, hΔ, hΦ, hΨ⟩
  rcases hax with ⟨A, h1, h2⟩ | ⟨A, h1, h2⟩ | ⟨A, h1, h2⟩
  · have htop := hΓ A h1
    have hbot := hΨ A h2
    rw [htop] at hbot
    cases hbot
  · exact hΔ A h2 (hΓ A h1)
  · exact hΦ A h1 (hΨ A h2)

/-- Semantic equivalence for `cons` in the first component $\Gamma$. -/
theorem bisequentRefutes_cons_ll (v : P → KleeneThreeChain) (A : PropFormula P)
    (Γ Δ Φ Ψ : Multiset (PropFormula P)) :
    BisequentRefutes v ((A ::ₘ Γ, Δ), (Φ, Ψ)) ↔
      A.realize (M := KleeneThreeChain) v = .top ∧ BisequentRefutes v ((Γ, Δ), (Φ, Ψ)) := by
  simp only [BisequentRefutes, Multiset.mem_cons, forall_eq_or_imp]
  tauto

/-- Semantic equivalence for `cons` in the second component $\Delta$. -/
theorem bisequentRefutes_cons_lr (v : P → KleeneThreeChain) (A : PropFormula P)
    (Γ Δ Φ Ψ : Multiset (PropFormula P)) :
    BisequentRefutes v ((Γ, A ::ₘ Δ), (Φ, Ψ)) ↔
      A.realize (M := KleeneThreeChain) v ≠ .top ∧ BisequentRefutes v ((Γ, Δ), (Φ, Ψ)) := by
  simp only [BisequentRefutes, Multiset.mem_cons, forall_eq_or_imp]
  tauto

/-- Semantic equivalence for `cons` in the third component $\Phi$. -/
theorem bisequentRefutes_cons_rl (v : P → KleeneThreeChain) (A : PropFormula P)
    (Γ Δ Φ Ψ : Multiset (PropFormula P)) :
    BisequentRefutes v ((Γ, Δ), (A ::ₘ Φ, Ψ)) ↔
      A.realize (M := KleeneThreeChain) v ≠ .bot ∧ BisequentRefutes v ((Γ, Δ), (Φ, Ψ)) := by
  simp only [BisequentRefutes, Multiset.mem_cons, forall_eq_or_imp]
  tauto

/-- Semantic equivalence for `cons` in the fourth component $\Sigma$. -/
theorem bisequentRefutes_cons_rr (v : P → KleeneThreeChain) (A : PropFormula P)
    (Γ Δ Φ Ψ : Multiset (PropFormula P)) :
    BisequentRefutes v ((Γ, Δ), (Φ, A ::ₘ Ψ)) ↔
      A.realize (M := KleeneThreeChain) v = .bot ∧ BisequentRefutes v ((Γ, Δ), (Φ, Ψ)) := by
  simp only [BisequentRefutes, Multiset.mem_cons, forall_eq_or_imp]
  tauto

private theorem wkInv_eq_top_iff (a : KleeneThreeChain) : wkNeg a = .top ↔ a = .bot := by
  cases a <;> decide

private theorem wkInv_ne_top_iff (a : KleeneThreeChain) : wkNeg a ≠ .top ↔ a ≠ .bot := by
  cases a <;> decide

private theorem wkInv_ne_bot_iff (a : KleeneThreeChain) : wkNeg a ≠ .bot ↔ a ≠ .top := by
  cases a <;> decide

private theorem wkInv_eq_bot_iff (a : KleeneThreeChain) : wkNeg a = .bot ↔ a = .top := by
  cases a <;> decide

private theorem inf_eq_top_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.inf a b = .top ↔ a = .top ∧ b = .top := by
  cases a <;> cases b <;> decide

private theorem inf_ne_top_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.inf a b ≠ .top ↔ a ≠ .top ∨ b ≠ .top := by
  cases a <;> cases b <;> decide

private theorem inf_ne_bot_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.inf a b ≠ .bot ↔ a ≠ .bot ∧ b ≠ .bot := by
  cases a <;> cases b <;> decide

private theorem inf_eq_bot_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.inf a b = .bot ↔ a = .bot ∨ b = .bot := by
  cases a <;> cases b <;> decide

private theorem sup_ne_top_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.sup a b ≠ .top ↔ a ≠ .top ∧ b ≠ .top := by
  cases a <;> cases b <;> decide

private theorem sup_eq_top_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.sup a b = .top ↔ a = .top ∨ b = .top := by
  cases a <;> cases b <;> decide

private theorem sup_eq_bot_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.sup a b = .bot ↔ a = .bot ∧ b = .bot := by
  cases a <;> cases b <;> decide

private theorem sup_ne_bot_iff (a b : KleeneThreeChain) :
    KleeneThreeChain.sup a b ≠ .bot ↔ a ≠ .bot ∨ b ≠ .bot := by
  cases a <;> cases b <;> decide

private theorem wkImp_ne_top_iff (a b : KleeneThreeChain) :
    wkImp a b ≠ .top ↔
      (b ≠ .top ∧ a ≠ .bot) ∨ (a ≠ .top ∧ a ≠ .bot) ∨ (b ≠ .top ∧ b ≠ .bot) := by
  cases a <;> cases b <;> decide

private theorem wkImp_eq_top_iff (a b : KleeneThreeChain) :
    wkImp a b = .top ↔
      (a = .top ∧ b = .top) ∨ (a = .bot ∧ b = .bot) ∨ (b = .top ∧ a = .bot) := by
  cases a <;> cases b <;> decide

private theorem wkImp_ne_bot_iff (a b : KleeneThreeChain) :
    wkImp a b ≠ .bot ↔ a ≠ .top ∨ b ≠ .bot := by
  cases a <;> cases b <;> decide

private theorem wkImp_eq_bot_iff (a b : KleeneThreeChain) :
    wkImp a b = .bot ↔ a = .top ∧ b = .bot := by
  cases a <;> cases b <;> decide

/-- Soundness of **BSC** derivations: every derivable bisequent is valid. -/
theorem bsc_soundness {n : ℕ} {B : Bisequent P} (hd : BSCDeriv n B) : BisequentValid B := by
  induction hd with
  | ax hax =>
    intro v hv
    exact not_bisequentRefutes_of_isAxiomatic hax hv
  | negLeftLeft _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_ll, realize_dep3_neg, wkInv_eq_top_iff] at hv
    exact ih v ((bisequentRefutes_cons_rr v _ _ _ _ _).mpr hv)
  | negRightLeft _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_lr, realize_dep3_neg, wkInv_ne_top_iff] at hv
    exact ih v ((bisequentRefutes_cons_rl v _ _ _ _ _).mpr hv)
  | negLeftRight _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_rl, realize_dep3_neg, wkInv_ne_bot_iff] at hv
    exact ih v ((bisequentRefutes_cons_lr v _ _ _ _ _).mpr hv)
  | negRightRight _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_rr, realize_dep3_neg, wkInv_eq_bot_iff] at hv
    exact ih v ((bisequentRefutes_cons_ll v _ _ _ _ _).mpr hv)
  | andLeftLeft _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_ll, realize_dep3_and, inf_eq_top_iff] at hv
    apply ih v
    rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_ll]
    tauto
  | andRightLeft _ _ ih₁ ih₂ =>
    intro v hv
    rw [bisequentRefutes_cons_lr, realize_dep3_and, inf_ne_top_iff] at hv
    rcases hv with ⟨hA | hB, hrest⟩
    · exact ih₁ v ((bisequentRefutes_cons_lr v _ _ _ _ _).mpr ⟨hA, hrest⟩)
    · exact ih₂ v ((bisequentRefutes_cons_lr v _ _ _ _ _).mpr ⟨hB, hrest⟩)
  | andLeftRight _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_rl, realize_dep3_and, inf_ne_bot_iff] at hv
    apply ih v
    rw [bisequentRefutes_cons_rl, bisequentRefutes_cons_rl]
    tauto
  | andRightRight _ _ ih₁ ih₂ =>
    intro v hv
    rw [bisequentRefutes_cons_rr, realize_dep3_and, inf_eq_bot_iff] at hv
    rcases hv with ⟨hA | hB, hrest⟩
    · exact ih₁ v ((bisequentRefutes_cons_rr v _ _ _ _ _).mpr ⟨hA, hrest⟩)
    · exact ih₂ v ((bisequentRefutes_cons_rr v _ _ _ _ _).mpr ⟨hB, hrest⟩)
  | orRightLeft _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_lr, realize_dep3_or, sup_ne_top_iff] at hv
    apply ih v
    rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_lr]
    tauto
  | orLeftLeft _ _ ih₁ ih₂ =>
    intro v hv
    rw [bisequentRefutes_cons_ll, realize_dep3_or, sup_eq_top_iff] at hv
    rcases hv with ⟨hA | hB, hrest⟩
    · exact ih₁ v ((bisequentRefutes_cons_ll v _ _ _ _ _).mpr ⟨hA, hrest⟩)
    · exact ih₂ v ((bisequentRefutes_cons_ll v _ _ _ _ _).mpr ⟨hB, hrest⟩)
  | orRightRight _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_rr, realize_dep3_or, sup_eq_bot_iff] at hv
    apply ih v
    rw [bisequentRefutes_cons_rr, bisequentRefutes_cons_rr]
    tauto
  | orLeftRight _ _ ih₁ ih₂ =>
    intro v hv
    rw [bisequentRefutes_cons_rl, realize_dep3_or, sup_ne_bot_iff] at hv
    rcases hv with ⟨hA | hB, hrest⟩
    · exact ih₁ v ((bisequentRefutes_cons_rl v _ _ _ _ _).mpr ⟨hA, hrest⟩)
    · exact ih₂ v ((bisequentRefutes_cons_rl v _ _ _ _ _).mpr ⟨hB, hrest⟩)
  | impRightLeft _ _ _ ih₁ ih₂ ih₃ =>
    intro v hv
    rw [bisequentRefutes_cons_lr, realize_dep3_imp, wkImp_ne_top_iff] at hv
    rcases hv with ⟨⟨hB, hA⟩ | ⟨hA₁, hA₂⟩ | ⟨hB₁, hB₂⟩, hrest⟩
    · apply ih₁ v
      rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl]
      exact ⟨hB, hA, hrest⟩
    · apply ih₂ v
      rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl]
      exact ⟨hA₁, hA₂, hrest⟩
    · apply ih₃ v
      rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl]
      exact ⟨hB₁, hB₂, hrest⟩
  | impLeftLeft _ _ _ ih₁ ih₂ ih₃ =>
    intro v hv
    rw [bisequentRefutes_cons_ll, realize_dep3_imp, wkImp_eq_top_iff] at hv
    rcases hv with ⟨⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hB, hA⟩, hrest⟩
    · apply ih₁ v
      rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_ll]
      exact ⟨hA, hB, hrest⟩
    · apply ih₂ v
      rw [bisequentRefutes_cons_rr, bisequentRefutes_cons_rr]
      exact ⟨hA, hB, hrest⟩
    · apply ih₃ v
      rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_rr]
      exact ⟨hB, hA, hrest⟩
  | impLeftRight _ _ ih₁ ih₂ =>
    intro v hv
    rw [bisequentRefutes_cons_rl, realize_dep3_imp, wkImp_ne_bot_iff] at hv
    rcases hv with ⟨hA | hB, hrest⟩
    · exact ih₁ v ((bisequentRefutes_cons_lr v _ _ _ _ _).mpr ⟨hA, hrest⟩)
    · exact ih₂ v ((bisequentRefutes_cons_rl v _ _ _ _ _).mpr ⟨hB, hrest⟩)
  | impRightRight _ ih =>
    intro v hv
    rw [bisequentRefutes_cons_rr, realize_dep3_imp, wkImp_eq_bot_iff] at hv
    apply ih v
    rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_rr]
    tauto

end BisequentSemantics

section CompletenessAndCut

variable {P : Type*}

/-- Termination weight for proof search in **BSC**: variables have weight `0`, while
implications receive `2 * (w A + w B) + 1` so that $(\Rightarrow\rightarrow\mid)$ strictly
decreases total bisequent weight. -/
def formulaWeight : PropFormula P → ℕ :=
  PropFormula.propRec
    (fun _ ↦ 0)
    (fun _ wA ↦ wA + 1)
    (fun _ _ wA wB ↦ wA + wB + 1)
    (fun _ _ wA wB ↦ wA + wB + 1)
    (fun _ _ wA wB ↦ 2 * (wA + wB) + 1)

@[simp, grind =]
theorem formulaWeight_var (p : P) : formulaWeight (PropFormula.var p) = 0 :=
  PropFormula.propRec_var _ _ _ _ _ p

@[simp, grind =]
theorem formulaWeight_neg (A : PropFormula P) :
    formulaWeight (PropFormula.neg A) = formulaWeight A + 1 :=
  PropFormula.propRec_neg _ _ _ _ _ A

@[simp, grind =]
theorem formulaWeight_and (A B : PropFormula P) :
    formulaWeight (PropFormula.and A B) = formulaWeight A + formulaWeight B + 1 :=
  PropFormula.propRec_and _ _ _ _ _ A B

@[simp, grind =]
theorem formulaWeight_or (A B : PropFormula P) :
    formulaWeight (PropFormula.or A B) = formulaWeight A + formulaWeight B + 1 :=
  PropFormula.propRec_or _ _ _ _ _ A B

@[simp, grind =]
theorem formulaWeight_imp (A B : PropFormula P) :
    formulaWeight (PropFormula.imp A B) = 2 * (formulaWeight A + formulaWeight B) + 1 :=
  PropFormula.propRec_imp _ _ _ _ _ A B

/-- Total termination weight of a bisequent. -/
def bisequentWeight (B : Bisequent P) : ℕ :=
  (B.1.1.map formulaWeight).sum + (B.1.2.map formulaWeight).sum +
  (B.2.1.map formulaWeight).sum + (B.2.2.map formulaWeight).sum

private theorem eq_var_of_formulaWeight_eq_zero :
    ∀ A : PropFormula P, formulaWeight A = 0 → ∃ p : P, A = PropFormula.var p := by
  intro A
  induction A using PropFormula.propInduction with
  | hvar p => intro _; exact ⟨p, rfl⟩
  | hneg A _ => simp
  | hand A B _ _ => simp
  | hor A B _ _ => simp
  | himp A B _ _ => simp

private theorem exists_nonvar_of_multiset_sum_pos (M : Multiset (PropFormula P))
    (h : 0 < (M.map formulaWeight).sum) :
    ∃ A M', M = A ::ₘ M' ∧ 0 < formulaWeight A := by
  induction M using Multiset.induction_on with
  | empty => simp at h
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    by_cases ha : 0 < formulaWeight a
    · exact ⟨a, s, rfl, ha⟩
    · have ha0 : formulaWeight a = 0 := Nat.eq_zero_of_not_pos ha
      rw [ha0, Nat.zero_add] at h
      obtain ⟨A, M', rfl, hA⟩ := ih h
      exact ⟨A, a ::ₘ M', Multiset.cons_swap a A M', hA⟩

private theorem completeness_base_of_weight_zero {B : Bisequent P}
    (hw : bisequentWeight B = 0) (hval : BisequentValid B) :
    BSCProvable B := by
  by_cases hax : IsAxiomatic B
  · exact ⟨0, BSCDeriv.ax hax⟩
  · exfalso
    have hΓ0 : (B.1.1.map formulaWeight).sum = 0 := by
      unfold bisequentWeight at hw; omega
    have hΔ0 : (B.1.2.map formulaWeight).sum = 0 := by
      unfold bisequentWeight at hw; omega
    have hΦ0 : (B.2.1.map formulaWeight).sum = 0 := by
      unfold bisequentWeight at hw; omega
    have hΨ0 : (B.2.2.map formulaWeight).sum = 0 := by
      unfold bisequentWeight at hw; omega
    have hΓvar : ∀ A ∈ B.1.1, ∃ p, A = PropFormula.var p := by
      intro A hA
      apply eq_var_of_formulaWeight_eq_zero
      have hle : formulaWeight A ≤ (B.1.1.map formulaWeight).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem formulaWeight hA)
      omega
    have hΔvar : ∀ A ∈ B.1.2, ∃ p, A = PropFormula.var p := by
      intro A hA
      apply eq_var_of_formulaWeight_eq_zero
      have hle : formulaWeight A ≤ (B.1.2.map formulaWeight).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem formulaWeight hA)
      omega
    have hΦvar : ∀ A ∈ B.2.1, ∃ p, A = PropFormula.var p := by
      intro A hA
      apply eq_var_of_formulaWeight_eq_zero
      have hle : formulaWeight A ≤ (B.2.1.map formulaWeight).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem formulaWeight hA)
      omega
    have hΨvar : ∀ A ∈ B.2.2, ∃ p, A = PropFormula.var p := by
      intro A hA
      apply eq_var_of_formulaWeight_eq_zero
      have hle : formulaWeight A ≤ (B.2.2.map formulaWeight).sum :=
        Multiset.le_sum_of_mem (Multiset.mem_map_of_mem formulaWeight hA)
      omega
    classical
    let v : P → KleeneThreeChain := fun p ↦
      if PropFormula.var p ∈ B.1.1 then .top
      else if PropFormula.var p ∈ B.2.2 then .bot
      else .mid
    apply hval v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨p, rfl⟩ := hΓvar A hA
      simp only [realize_dep3_var, v, hA, ↓reduceIte]
    · intro A hA
      obtain ⟨p, rfl⟩ := hΔvar A hA
      have hnotΓ : PropFormula.var p ∉ B.1.1 := fun hmem ↦ hax (Or.inr (Or.inl ⟨_, hmem, hA⟩))
      simp only [realize_dep3_var, v, hnotΓ, ↓reduceIte]
      split <;> intro h <;> cases h
    · intro A hA
      obtain ⟨p, rfl⟩ := hΦvar A hA
      have hnotΨ : PropFormula.var p ∉ B.2.2 := fun hmem ↦ hax (Or.inr (Or.inr ⟨_, hA, hmem⟩))
      simp only [realize_dep3_var, v, hnotΨ, ↓reduceIte]
      split <;> intro h <;> cases h
    · intro A hA
      obtain ⟨p, rfl⟩ := hΨvar A hA
      have hnotΓ : PropFormula.var p ∉ B.1.1 := fun hmem ↦ hax (Or.inl ⟨_, hmem, hA⟩)
      simp only [realize_dep3_var, v, hnotΓ, hA, ↓reduceIte]

private theorem completeness_by_weight :
    ∀ (w : ℕ) (B : Bisequent P), bisequentWeight B = w → BisequentValid B → BSCProvable B := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro B hw hval
    rcases B with ⟨⟨Γ, Δ⟩, ⟨Φ, Ψ⟩⟩
    by_cases hw0 : w = 0
    · exact completeness_base_of_weight_zero (hw.trans hw0) hval
    · have hsum_pos :
          0 < (Γ.map formulaWeight).sum + (Δ.map formulaWeight).sum +
              (Φ.map formulaWeight).sum + (Ψ.map formulaWeight).sum := by
        unfold bisequentWeight at hw
        dsimp only at hw
        omega
      if hΓ : 0 < (Γ.map formulaWeight).sum then
        obtain ⟨F, Γ', rfl, hF⟩ := exists_nonvar_of_multiset_sum_pos Γ hΓ
        induction F using PropFormula.propInduction with
        | hvar p => simp at hF
        | hneg A _ =>
          have hval₁ : BisequentValid ((Γ', Δ), (Φ, A ::ₘ Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_neg, wkInv_eq_top_iff]
            exact hv
          have hw₁ : bisequentWeight ((Γ', Δ), (Φ, A ::ₘ Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.negLeftLeft hd₁⟩
        | hand A B _ _ =>
          have hval₁ : BisequentValid ((A ::ₘ B ::ₘ Γ', Δ), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_ll] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_and, inf_eq_top_iff]
            tauto
          have hw₁ : bisequentWeight ((A ::ₘ B ::ₘ Γ', Δ), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.andLeftLeft hd₁⟩
        | hor A B _ _ =>
          have hval₁ : BisequentValid ((A ::ₘ Γ', Δ), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_ll] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_or, sup_eq_top_iff]
            exact ⟨Or.inl hv.1, hv.2⟩
          have hval₂ : BisequentValid ((B ::ₘ Γ', Δ), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_ll] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_or, sup_eq_top_iff]
            exact ⟨Or.inr hv.1, hv.2⟩
          have hw₁ : bisequentWeight ((A ::ₘ Γ', Δ), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          have hw₂ : bisequentWeight ((B ::ₘ Γ', Δ), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          exact ⟨max n₁ n₂ + 1, BSCDeriv.orLeftLeft hd₁ hd₂⟩
        | himp A B _ _ =>
          have hval₁ : BisequentValid ((A ::ₘ B ::ₘ Γ', Δ), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_ll] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_imp, wkImp_eq_top_iff]
            exact ⟨Or.inl ⟨hv.1, hv.2.1⟩, hv.2.2⟩
          have hval₂ : BisequentValid ((Γ', Δ), (Φ, A ::ₘ B ::ₘ Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rr, bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_imp, wkImp_eq_top_iff]
            exact ⟨Or.inr (Or.inl ⟨hv.1, hv.2.1⟩), hv.2.2⟩
          have hval₃ : BisequentValid ((B ::ₘ Γ', Δ), (Φ, A ::ₘ Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_ll, realize_dep3_imp, wkImp_eq_top_iff]
            exact ⟨Or.inr (Or.inr ⟨hv.1, hv.2.1⟩), hv.2.2⟩
          have hw₁ : bisequentWeight ((A ::ₘ B ::ₘ Γ', Δ), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          have hw₂ : bisequentWeight ((Γ', Δ), (Φ, A ::ₘ B ::ₘ Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          have hw₃ : bisequentWeight ((B ::ₘ Γ', Δ), (Φ, A ::ₘ Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          obtain ⟨n₃, hd₃⟩ := ih _ hw₃ _ rfl hval₃
          exact ⟨max (max n₁ n₂) n₃ + 1, BSCDeriv.impLeftLeft hd₁ hd₂ hd₃⟩
      else if hΔ : 0 < (Δ.map formulaWeight).sum then
        obtain ⟨F, Δ', rfl, hF⟩ := exists_nonvar_of_multiset_sum_pos Δ hΔ
        induction F using PropFormula.propInduction with
        | hvar p => simp at hF
        | hneg A _ =>
          have hval₁ : BisequentValid ((Γ, Δ'), (A ::ₘ Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_neg, wkInv_ne_top_iff]
            exact hv
          have hw₁ : bisequentWeight ((Γ, Δ'), (A ::ₘ Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.negRightLeft hd₁⟩
        | hand A B _ _ =>
          have hval₁ : BisequentValid ((Γ, A ::ₘ Δ'), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_and, inf_ne_top_iff]
            exact ⟨Or.inl hv.1, hv.2⟩
          have hval₂ : BisequentValid ((Γ, B ::ₘ Δ'), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_and, inf_ne_top_iff]
            exact ⟨Or.inr hv.1, hv.2⟩
          have hw₁ : bisequentWeight ((Γ, A ::ₘ Δ'), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          have hw₂ : bisequentWeight ((Γ, B ::ₘ Δ'), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          exact ⟨max n₁ n₂ + 1, BSCDeriv.andRightLeft hd₁ hd₂⟩
        | hor A B _ _ =>
          have hval₁ : BisequentValid ((Γ, A ::ₘ B ::ₘ Δ'), (Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_lr] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_or, sup_ne_top_iff]
            tauto
          have hw₁ : bisequentWeight ((Γ, A ::ₘ B ::ₘ Δ'), (Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.orRightLeft hd₁⟩
        | himp A B _ _ =>
          have hval₁ : BisequentValid ((Γ, B ::ₘ Δ'), (A ::ₘ Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_imp, wkImp_ne_top_iff]
            exact ⟨Or.inl ⟨hv.1, hv.2.1⟩, hv.2.2⟩
          have hval₂ : BisequentValid ((Γ, A ::ₘ Δ'), (A ::ₘ Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_imp, wkImp_ne_top_iff]
            exact ⟨Or.inr (Or.inl ⟨hv.1, hv.2.1⟩), hv.2.2⟩
          have hval₃ : BisequentValid ((Γ, B ::ₘ Δ'), (B ::ₘ Φ, Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr, bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_lr, realize_dep3_imp, wkImp_ne_top_iff]
            exact ⟨Or.inr (Or.inr ⟨hv.1, hv.2.1⟩), hv.2.2⟩
          have hw₁ : bisequentWeight ((Γ, B ::ₘ Δ'), (A ::ₘ Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          have hw₂ : bisequentWeight ((Γ, A ::ₘ Δ'), (A ::ₘ Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          have hw₃ : bisequentWeight ((Γ, B ::ₘ Δ'), (B ::ₘ Φ, Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          obtain ⟨n₃, hd₃⟩ := ih _ hw₃ _ rfl hval₃
          exact ⟨max (max n₁ n₂) n₃ + 1, BSCDeriv.impRightLeft hd₁ hd₂ hd₃⟩
      else if hΦ : 0 < (Φ.map formulaWeight).sum then
        obtain ⟨F, Φ', rfl, hF⟩ := exists_nonvar_of_multiset_sum_pos Φ hΦ
        induction F using PropFormula.propInduction with
        | hvar p => simp at hF
        | hneg A _ =>
          have hval₁ : BisequentValid ((Γ, A ::ₘ Δ), (Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_neg, wkInv_ne_bot_iff]
            exact hv
          have hw₁ : bisequentWeight ((Γ, A ::ₘ Δ), (Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.negLeftRight hd₁⟩
        | hand A B _ _ =>
          have hval₁ : BisequentValid ((Γ, Δ), (A ::ₘ B ::ₘ Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rl, bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_and, inf_ne_bot_iff]
            tauto
          have hw₁ : bisequentWeight ((Γ, Δ), (A ::ₘ B ::ₘ Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.andLeftRight hd₁⟩
        | hor A B _ _ =>
          have hval₁ : BisequentValid ((Γ, Δ), (A ::ₘ Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_or, sup_ne_bot_iff]
            exact ⟨Or.inl hv.1, hv.2⟩
          have hval₂ : BisequentValid ((Γ, Δ), (B ::ₘ Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_or, sup_ne_bot_iff]
            exact ⟨Or.inr hv.1, hv.2⟩
          have hw₁ : bisequentWeight ((Γ, Δ), (A ::ₘ Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          have hw₂ : bisequentWeight ((Γ, Δ), (B ::ₘ Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          exact ⟨max n₁ n₂ + 1, BSCDeriv.orLeftRight hd₁ hd₂⟩
        | himp A B _ _ =>
          have hval₁ : BisequentValid ((Γ, A ::ₘ Δ), (Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_lr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_imp, wkImp_ne_bot_iff]
            exact ⟨Or.inl hv.1, hv.2⟩
          have hval₂ : BisequentValid ((Γ, Δ), (B ::ₘ Φ', Ψ)) := by
            intro v hv
            rw [bisequentRefutes_cons_rl] at hv
            apply hval v
            rw [bisequentRefutes_cons_rl, realize_dep3_imp, wkImp_ne_bot_iff]
            exact ⟨Or.inr hv.1, hv.2⟩
          have hw₁ : bisequentWeight ((Γ, A ::ₘ Δ), (Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          have hw₂ : bisequentWeight ((Γ, Δ), (B ::ₘ Φ', Ψ)) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          exact ⟨max n₁ n₂ + 1, BSCDeriv.impLeftRight hd₁ hd₂⟩
      else
        have hΨ : 0 < (Ψ.map formulaWeight).sum := by omega
        obtain ⟨F, Ψ', rfl, hF⟩ := exists_nonvar_of_multiset_sum_pos Ψ hΨ
        induction F using PropFormula.propInduction with
        | hvar p => simp at hF
        | hneg A _ =>
          have hval₁ : BisequentValid ((A ::ₘ Γ, Δ), (Φ, Ψ')) := by
            intro v hv
            rw [bisequentRefutes_cons_ll] at hv
            apply hval v
            rw [bisequentRefutes_cons_rr, realize_dep3_neg, wkInv_eq_bot_iff]
            exact hv
          have hw₁ : bisequentWeight ((A ::ₘ Γ, Δ), (Φ, Ψ')) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.negRightRight hd₁⟩
        | hand A B _ _ =>
          have hval₁ : BisequentValid ((Γ, Δ), (Φ, A ::ₘ Ψ')) := by
            intro v hv
            rw [bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rr, realize_dep3_and, inf_eq_bot_iff]
            exact ⟨Or.inl hv.1, hv.2⟩
          have hval₂ : BisequentValid ((Γ, Δ), (Φ, B ::ₘ Ψ')) := by
            intro v hv
            rw [bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rr, realize_dep3_and, inf_eq_bot_iff]
            exact ⟨Or.inr hv.1, hv.2⟩
          have hw₁ : bisequentWeight ((Γ, Δ), (Φ, A ::ₘ Ψ')) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          have hw₂ : bisequentWeight ((Γ, Δ), (Φ, B ::ₘ Ψ')) < w := by
            rw [← hw]; unfold bisequentWeight; simp
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          obtain ⟨n₂, hd₂⟩ := ih _ hw₂ _ rfl hval₂
          exact ⟨max n₁ n₂ + 1, BSCDeriv.andRightRight hd₁ hd₂⟩
        | hor A B _ _ =>
          have hval₁ : BisequentValid ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ')) := by
            intro v hv
            rw [bisequentRefutes_cons_rr, bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rr, realize_dep3_or, sup_eq_bot_iff]
            tauto
          have hw₁ : bisequentWeight ((Γ, Δ), (Φ, A ::ₘ B ::ₘ Ψ')) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.orRightRight hd₁⟩
        | himp A B _ _ =>
          have hval₁ : BisequentValid ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ')) := by
            intro v hv
            rw [bisequentRefutes_cons_ll, bisequentRefutes_cons_rr] at hv
            apply hval v
            rw [bisequentRefutes_cons_rr, realize_dep3_imp, wkImp_eq_bot_iff]
            tauto
          have hw₁ : bisequentWeight ((A ::ₘ Γ, Δ), (Φ, B ::ₘ Ψ')) < w := by
            rw [← hw]; unfold bisequentWeight; simp; omega
          obtain ⟨n₁, hd₁⟩ := ih _ hw₁ _ rfl hval₁
          exact ⟨n₁ + 1, BSCDeriv.impRightRight hd₁⟩

/-- Completeness of **BSC**: every valid bisequent is provable in **BSC**. -/
theorem bsc_completeness {B : Bisequent P} (hval : BisequentValid B) : BSCProvable B :=
  completeness_by_weight (bisequentWeight B) B rfl hval

/-- **Theorem 3.1, Item (1)** (Soundness and Completeness for $\mathbf{K_3^d}$):
$\Gamma \models_{\mathbf{K_3^d}} A$ iff
$\vdash_{\mathbf{K_3^d}} \Gamma \Rightarrow A \mid\; \Rightarrow$. -/
theorem k3d_sound_complete (Γ : Multiset (PropFormula P)) (A : PropFormula P) :
    k3dMatrix.setFmlaRel P {γ | γ ∈ Γ} A ↔ K3dProvable Γ A := by
  rw [LogicalMatrix.setFmlaRel_iff]
  constructor
  · intro hsem
    apply bsc_completeness
    intro v ⟨hΓ, hΔ, _, _⟩
    have hA : A.realize (M := KleeneThreeChain) v = .top := by
      apply hsem v
      intro γ hγ
      exact hΓ γ hγ
    exact hΔ A (Multiset.mem_singleton_self A) hA
  · rintro ⟨n, hd⟩ v hv
    have hval := bsc_soundness hd v
    by_contra hA
    apply hval
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ hγ; exact hv γ hγ
    · intro δ hδ
      rw [Multiset.mem_singleton] at hδ
      subst hδ
      exact hA
    · intro _ h; exact False.elim (Multiset.notMem_zero _ h)
    · intro _ h; exact False.elim (Multiset.notMem_zero _ h)

/-- **Theorem 3.1, Item (2)** (Soundness and Completeness for $\mathbf{LP^d}$):
$\Gamma \models_{\mathbf{LP^d}} A$ iff
$\vdash_{\mathbf{LP^d}} \;\Rightarrow\; \mid \Gamma \Rightarrow A$. -/
theorem lpd_sound_complete (Γ : Multiset (PropFormula P)) (A : PropFormula P) :
    lpdMatrix.setFmlaRel P {γ | γ ∈ Γ} A ↔ LPdProvable Γ A := by
  rw [LogicalMatrix.setFmlaRel_iff]
  constructor
  · intro hsem
    apply bsc_completeness
    intro v ⟨_, _, hΦ, hΨ⟩
    have hA : A.realize (M := KleeneThreeChain) v ∈ lpdMatrix.designated := by
      apply hsem v
      intro γ hγ
      have hne := hΦ γ hγ
      cases hval : γ.realize (M := KleeneThreeChain) v with
      | top => exact Or.inl rfl
      | mid => exact Or.inr rfl
      | bot => exact False.elim (hne hval)
    have hAbot := hΨ A (Multiset.mem_singleton_self A)
    rw [hAbot] at hA
    rcases hA with h | h <;> cases h
  · rintro ⟨n, hd⟩ v hv
    have hval := bsc_soundness hd v
    by_contra hA
    have hAbot : A.realize (M := KleeneThreeChain) v = .bot := by
      cases hcase : A.realize (M := KleeneThreeChain) v with
      | top => rw [hcase] at hA; exact False.elim (hA (Or.inl rfl))
      | mid => rw [hcase] at hA; exact False.elim (hA (Or.inr rfl))
      | bot => rfl
    apply hval
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h; exact False.elim (Multiset.notMem_zero _ h)
    · intro _ h; exact False.elim (Multiset.notMem_zero _ h)
    · intro γ hγ
      rcases hv γ hγ with h | h <;> rw [h] <;> intro hc <;> cases hc
    · intro δ hδ
      rw [Multiset.mem_singleton] at hδ
      subst hδ
      exact hAbot

/-- **Theorem 3.2, Item (1)** (Admissibility of $(Cut\mid)$):
if $\Gamma \Rightarrow \Delta, A \mid \Lambda \Rightarrow \Theta$ and
$A, \Phi \Rightarrow \Sigma \mid \Xi \Rightarrow \Omega$ are provable in **BSC**, then so is
$\Gamma, \Phi \Rightarrow \Delta, \Sigma \mid \Lambda, \Xi \Rightarrow \Theta, \Omega$. -/
theorem bsc_cut_left_admissible {A : PropFormula P}
    {Γ Δ Λ Θ Φ Ψ Ξ Ω : Multiset (PropFormula P)}
    (h₁ : BSCProvable ((Γ, A ::ₘ Δ), (Λ, Θ)))
    (h₂ : BSCProvable ((A ::ₘ Φ, Ψ), (Ξ, Ω))) :
    BSCProvable ((Γ + Φ, Δ + Ψ), (Λ + Ξ, Θ + Ω)) := by
  obtain ⟨n₁, hd₁⟩ := h₁
  obtain ⟨n₂, hd₂⟩ := h₂
  apply bsc_completeness
  intro v ⟨hΓΦ, hΔΨ, hΛΞ, hΘΩ⟩
  by_cases hA : A.realize (M := KleeneThreeChain) v = .top
  · apply bsc_soundness hd₂ v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB'
      · exact hA
      · exact hΓΦ B (Multiset.mem_add.mpr (Or.inr hB'))
    · intro B hB; exact hΔΨ B (Multiset.mem_add.mpr (Or.inr hB))
    · intro B hB; exact hΛΞ B (Multiset.mem_add.mpr (Or.inr hB))
    · intro B hB; exact hΘΩ B (Multiset.mem_add.mpr (Or.inr hB))
  · apply bsc_soundness hd₁ v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB; exact hΓΦ B (Multiset.mem_add.mpr (Or.inl hB))
    · intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB'
      · exact hA
      · exact hΔΨ B (Multiset.mem_add.mpr (Or.inl hB'))
    · intro B hB; exact hΛΞ B (Multiset.mem_add.mpr (Or.inl hB))
    · intro B hB; exact hΘΩ B (Multiset.mem_add.mpr (Or.inl hB))

/-- **Theorem 3.2, Item (2)** (Admissibility of $(\mid Cut)$):
if $\Gamma \Rightarrow \Delta \mid \Lambda \Rightarrow \Theta, A$ and
$\Phi \Rightarrow \Sigma \mid A, \Xi \Rightarrow \Omega$ are provable in **BSC**, then so is
$\Gamma, \Phi \Rightarrow \Delta, \Sigma \mid \Lambda, \Xi \Rightarrow \Theta, \Omega$. -/
theorem bsc_cut_right_admissible {A : PropFormula P}
    {Γ Δ Λ Θ Φ Ψ Ξ Ω : Multiset (PropFormula P)}
    (h₁ : BSCProvable ((Γ, Δ), (Λ, A ::ₘ Θ)))
    (h₂ : BSCProvable ((Φ, Ψ), (A ::ₘ Ξ, Ω))) :
    BSCProvable ((Γ + Φ, Δ + Ψ), (Λ + Ξ, Θ + Ω)) := by
  obtain ⟨n₁, hd₁⟩ := h₁
  obtain ⟨n₂, hd₂⟩ := h₂
  apply bsc_completeness
  intro v ⟨hΓΦ, hΔΨ, hΛΞ, hΘΩ⟩
  by_cases hA : A.realize (M := KleeneThreeChain) v = .bot
  · apply bsc_soundness hd₁ v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB; exact hΓΦ B (Multiset.mem_add.mpr (Or.inl hB))
    · intro B hB; exact hΔΨ B (Multiset.mem_add.mpr (Or.inl hB))
    · intro B hB; exact hΛΞ B (Multiset.mem_add.mpr (Or.inl hB))
    · intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB'
      · exact hA
      · exact hΘΩ B (Multiset.mem_add.mpr (Or.inl hB'))
  · apply bsc_soundness hd₂ v
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB; exact hΓΦ B (Multiset.mem_add.mpr (Or.inr hB))
    · intro B hB; exact hΔΨ B (Multiset.mem_add.mpr (Or.inr hB))
    · intro B hB
      rcases Multiset.mem_cons.mp hB with rfl | hB'
      · exact hA
      · exact hΛΞ B (Multiset.mem_add.mpr (Or.inr hB'))
    · intro B hB; exact hΘΩ B (Multiset.mem_add.mpr (Or.inr hB))

end CompletenessAndCut

end Papers.arxiv_2610_08293
