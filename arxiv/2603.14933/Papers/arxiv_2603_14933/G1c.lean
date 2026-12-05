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

public import Papers.arxiv_2603_14933.Formula
public import Mathlib.Data.Multiset.Basic

/-!
# Two-Sided and One-Sided Sequent Calculi and Proof Translation

This module formalizes the sequent calculi and translation `τ` of Section 3 of
Sebastian Enqvist-Pyk, *From Herbrand schemes to functional interpretation*
(`arXiv:2603.14933`, `main.tex:535-857`):

- `G1c`: Gentzen's two-sided classical sequent calculus on multisets of `FOFormula L 0`
  (`main.tex:538-617`).
- `OneSidedProof`: the one-sided sequent calculus with explicit negation on lists of extended
  formulas `Formula L []` with data-carrying exchange (`main.tex:618-681`), plus equivalence with
  the multiset one-sided calculus `OneSidedMultiset`.
- `translateG1c`: the recursive proof translation `τ` from `G1c` to `OneSidedProof`
  (`main.tex:682-857`).
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Section 3.1: Two-Sided Sequent Calculus `G1c` -/

/-- Gentzen's two-sided sequent calculus `G1c` restricted to `∨`, `¬`, and `∃`, on pairs of
multisets of pure first-order formulas (`main.tex:538-617`). -/
inductive G1c (L : FirstOrder.Language.{u, v}) :
    Multiset (FOFormula L 0) → Multiset (FOFormula L 0) → Prop where
  /-- Axiom `id`: `A ⊢ A` (`main.tex:547`). -/
  | id (A : FOFormula L 0) : G1c L {A} {A}
  /-- Right disjunction introduction (left disjunct) `∨_R`. -/
  | orR₁ {Γ Δ : Multiset (FOFormula L 0)} (A B : FOFormula L 0) :
      G1c L Γ (A ::ₘ Δ) → G1c L Γ (A.or B ::ₘ Δ)
  /-- Right disjunction introduction (right disjunct) `∨_R`. -/
  | orR₂ {Γ Δ : Multiset (FOFormula L 0)} (A B : FOFormula L 0) :
      G1c L Γ (B ::ₘ Δ) → G1c L Γ (A.or B ::ₘ Δ)
  /-- Left disjunction introduction `∨_L`. -/
  | orL {Γ Δ : Multiset (FOFormula L 0)} (A B : FOFormula L 0) :
      G1c L (A ::ₘ Γ) Δ → G1c L (B ::ₘ Γ) Δ → G1c L (A.or B ::ₘ Γ) Δ
  /-- Right negation introduction `¬_R`. -/
  | notR {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L (A ::ₘ Γ) Δ → G1c L Γ (A.not ::ₘ Δ)
  /-- Left negation introduction `¬_L`. -/
  | notL {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L Γ (A ::ₘ Δ) → G1c L (A.not ::ₘ Γ) Δ
  /-- Right existential introduction `∃_R`. -/
  | exR {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 1) (t : L.Term ℕ) :
      G1c L Γ (A.subst0 t ::ₘ Δ) → G1c L Γ (A.ex ::ₘ Δ)
  /-- Left existential introduction `∃_L` with eigenvariable freshness condition (`main.tex:616`).
  -/
  | exL {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 1) (α : ℕ)
      (hΓ : ∀ B ∈ Γ, α ∉ B.freeVars)
      (hA : α ∉ A.ex.freeVars)
      (hΔ : ∀ B ∈ Δ, α ∉ B.freeVars) :
      G1c L (A.subst0 (.var α) ::ₘ Γ) Δ → G1c L (A.ex ::ₘ Γ) Δ
  /-- Right contraction `c_R`. -/
  | contrR {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L Γ (A ::ₘ A ::ₘ Δ) → G1c L Γ (A ::ₘ Δ)
  /-- Left contraction `c_L`. -/
  | contrL {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L (A ::ₘ A ::ₘ Γ) Δ → G1c L (A ::ₘ Γ) Δ
  /-- Right weakening `w_R`. -/
  | weakR {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L Γ Δ → G1c L Γ (A ::ₘ Δ)
  /-- Left weakening `w_L`. -/
  | weakL {Γ Δ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L Γ Δ → G1c L (A ::ₘ Γ) Δ
  /-- Multiplicative cut rule `cut`. -/
  | cut {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (FOFormula L 0)} (A : FOFormula L 0) :
      G1c L Γ₁ (A ::ₘ Δ₁) → G1c L (A ::ₘ Γ₂) Δ₂ → G1c L (Γ₁ + Γ₂) (Δ₁ + Δ₂)

/-! ### Section 3.2: One-Sided Sequent Calculus with Explicit Negation -/

/-- Data-carrying one-sided sequent calculus proof trees over extended `L⁺`-formulas
(`main.tex:618-681`), with explicit index-tracking exchange `exch` corresponding to multiset
sequents (`main.tex:973`). -/
inductive OneSidedProof (L : FirstOrder.Language.{u, v}) :
    List (Formula L []) → Type (max u v) where
  /-- Axiom `lem`: `¬A, A` (`main.tex:628`). -/
  | lem (A : Formula L []) : OneSidedProof L [A.not, A]
  /-- Disjunction introduction (left disjunct) `∨`. -/
  | or₁ {Γ : List (Formula L [])} (A B : Formula L []) :
      OneSidedProof L (Γ ++ [A]) → OneSidedProof L (Γ ++ [A.or B])
  /-- Disjunction introduction (right disjunct) `∨`. -/
  | or₂ {Γ : List (Formula L [])} (A B : Formula L []) :
      OneSidedProof L (Γ ++ [B]) → OneSidedProof L (Γ ++ [A.or B])
  /-- Multiplicative negated disjunction `¬∨`. -/
  | notOr {Γ Δ : List (Formula L [])} (A B : Formula L []) :
      OneSidedProof L (Γ ++ [A.not]) → OneSidedProof L (Δ ++ [B.not]) →
      OneSidedProof L (Γ ++ Δ ++ [(A.or B).not])
  /-- Existential introduction `∃` with an `L⁺`-term `t : Term L [] .iota` (`main.tex:680`). -/
  | ex {Γ : List (Formula L [])} (A : Formula L [.iota]) (t : Term L [] .iota) :
      OneSidedProof L (Γ ++ [A.subst0 t]) → OneSidedProof L (Γ ++ [A.ex])
  /-- Negated existential introduction `¬∃` with eigenvariable `α` fresh in the conclusion. -/
  | notEx {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
      (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars) :
      OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not]) → OneSidedProof L (Γ ++ [A.ex.not])
  /-- Contraction `c`. -/
  | contr {Γ : List (Formula L [])} (A : Formula L []) :
      OneSidedProof L (Γ ++ [A, A]) → OneSidedProof L (Γ ++ [A])
  /-- Weakening `w`. -/
  | weak {Γ : List (Formula L [])} (A : Formula L []) :
      OneSidedProof L Γ → OneSidedProof L (Γ ++ [A])
  /-- Double negation `¬¬`. -/
  | notNot {Γ : List (Formula L [])} (A : Formula L []) :
      OneSidedProof L (Γ ++ [A]) → OneSidedProof L (Γ ++ [A.not.not])
  /-- Multiplicative cut `cut`. -/
  | cut {Γ Δ : List (Formula L [])} (A : Formula L []) :
      OneSidedProof L (Γ ++ [A]) → OneSidedProof L (Δ ++ [A.not]) →
      OneSidedProof L (Γ ++ Δ)
  /-- Exchange along a formula-preserving index bijection `σ : Fin Γ.length ≃ Fin Δ.length`. -/
  | exch {Γ Δ : List (Formula L [])} (σ : Fin Γ.length ≃ Fin Δ.length)
      (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i]) :
      OneSidedProof L Γ → OneSidedProof L Δ

/-- Multiset presentation of the one-sided sequent calculus (`main.tex:623-677`). -/
inductive OneSidedMultiset (L : FirstOrder.Language.{u, v}) :
    Multiset (Formula L []) → Prop where
  /-- Axiom `lem`: `{¬A, A}`. -/
  | lem (A : Formula L []) : OneSidedMultiset L ({A.not, A} : Multiset _)
  /-- Disjunction introduction (left disjunct). -/
  | or₁ {Γ : Multiset (Formula L [])} (A B : Formula L []) :
      OneSidedMultiset L (A ::ₘ Γ) → OneSidedMultiset L (A.or B ::ₘ Γ)
  /-- Disjunction introduction (right disjunct). -/
  | or₂ {Γ : Multiset (Formula L [])} (A B : Formula L []) :
      OneSidedMultiset L (B ::ₘ Γ) → OneSidedMultiset L (A.or B ::ₘ Γ)
  /-- Multiplicative negated disjunction `¬∨`. -/
  | notOr {Γ Δ : Multiset (Formula L [])} (A B : Formula L []) :
      OneSidedMultiset L (A.not ::ₘ Γ) → OneSidedMultiset L (B.not ::ₘ Δ) →
      OneSidedMultiset L ((A.or B).not ::ₘ (Γ + Δ))
  /-- Existential introduction `∃`. -/
  | ex {Γ : Multiset (Formula L [])} (A : Formula L [.iota]) (t : Term L [] .iota) :
      OneSidedMultiset L (A.subst0 t ::ₘ Γ) → OneSidedMultiset L (A.ex ::ₘ Γ)
  /-- Negated existential introduction `¬∃`. -/
  | notEx {Γ : Multiset (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
      (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars) :
      OneSidedMultiset L ((A.subst0 (.fvar α)).not ::ₘ Γ) →
      OneSidedMultiset L (A.ex.not ::ₘ Γ)
  /-- Contraction `c`. -/
  | contr {Γ : Multiset (Formula L [])} (A : Formula L []) :
      OneSidedMultiset L (A ::ₘ A ::ₘ Γ) → OneSidedMultiset L (A ::ₘ Γ)
  /-- Weakening `w`. -/
  | weak {Γ : Multiset (Formula L [])} (A : Formula L []) :
      OneSidedMultiset L Γ → OneSidedMultiset L (A ::ₘ Γ)
  /-- Double negation `¬¬`. -/
  | notNot {Γ : Multiset (Formula L [])} (A : Formula L []) :
      OneSidedMultiset L (A ::ₘ Γ) → OneSidedMultiset L (A.not.not ::ₘ Γ)
  /-- Cut `cut`. -/
  | cut {Γ Δ : Multiset (Formula L [])} (A : Formula L []) :
      OneSidedMultiset L (A ::ₘ Γ) → OneSidedMultiset L (A.not ::ₘ Δ) →
      OneSidedMultiset L (Γ + Δ)

/-! ### Permutation-to-Exchange Machinery and Proof Translation `τ` -/

/-- Any `List.Perm` induces a formula-preserving index bijection `Fin Γ.length ≃ Fin Δ.length`. -/
theorem perm_to_indexEquiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    Nonempty { σ : Fin l₁.length ≃ Fin l₂.length // ∀ i : Fin l₁.length, l₂[σ i] = l₁[i] } := by
  induction h with
  | nil => exact ⟨⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨⟨σ, hσ⟩⟩ := ih
    let e : Fin (a :: l₁).length ≃ Fin (a :: l₂).length :=
      { toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
        left_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i
        right_inv := fun i ↦ Fin.cases rfl (fun j ↦ by simp) i }
    refine ⟨⟨e, fun i ↦ ?_⟩⟩
    refine Fin.cases rfl (fun j ↦ ?_) i
    simpa [e] using hσ j
  | @swap x y l =>
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      { toFun := fun i ↦
          if h0 : i.val = 0 then ⟨1, by simp⟩
          else if h1 : i.val = 1 then ⟨0, by simp⟩
          else ⟨i.val, by simp⟩
        invFun := fun i ↦
          if h0 : i.val = 0 then ⟨1, by simp⟩
          else if h1 : i.val = 1 then ⟨0, by simp⟩
          else ⟨i.val, by simp⟩
        left_inv := fun i ↦ by
          ext
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = 1
            · simp [h1]
            · simp [h0, h1]
        right_inv := fun i ↦ by
          ext
          by_cases h0 : i.val = 0
          · simp [h0]
          · by_cases h1 : i.val = 1
            · simp [h1]
            · simp [h0, h1] }
    refine ⟨⟨e, fun i ↦ ?_⟩⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => simp [e]
    | 1 => simp [e]
    | n + 2 => simp [e]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨⟨σ₁, hσ₁⟩⟩ := ih₁
    obtain ⟨⟨σ₂, hσ₂⟩⟩ := ih₂
    exact ⟨⟨σ₁.trans σ₂, fun i ↦ by simp [hσ₂, hσ₁]⟩⟩

private theorem perm_append_pair {α : Type*} (Γ : List α) (A : α) :
    (Γ ++ [A, A]).Perm (A :: A :: Γ) := by
  have h1 : (Γ ++ [A, A]) = (Γ ++ [A]) ++ [A] := by simp
  rw [h1]
  exact (List.perm_append_singleton A (Γ ++ [A])).trans
    (List.Perm.cons A (List.perm_append_singleton A Γ))

private theorem coe_append_singleton (Γ : List (Formula L [])) (A : Formula L []) :
    ((Γ ++ [A] : List (Formula L [])) : Multiset (Formula L [])) = A ::ₘ (Γ : Multiset _) :=
  Multiset.coe_eq_coe.mpr (List.perm_append_singleton A Γ)

/-- Every `OneSidedProof` yields a `OneSidedMultiset` derivation of the same multiset. -/
theorem OneSidedProof.toMultiset {Γ : List (Formula L [])} (p : OneSidedProof L Γ) :
    OneSidedMultiset L (Γ : Multiset _) := by
  induction p with
  | lem A => exact .lem A
  | @or₁ Γ A B _ ih =>
    rw [coe_append_singleton] at ih ⊢
    exact OneSidedMultiset.or₁ A B ih
  | @or₂ Γ A B _ ih =>
    rw [coe_append_singleton] at ih ⊢
    exact OneSidedMultiset.or₂ A B ih
  | @notOr Γ Δ A B _ _ ih₁ ih₂ =>
    rw [coe_append_singleton] at ih₁ ih₂ ⊢
    simpa [Multiset.coe_add] using OneSidedMultiset.notOr A B ih₁ ih₂
  | @ex Γ A t _ ih =>
    rw [coe_append_singleton] at ih ⊢
    exact OneSidedMultiset.ex A t ih
  | @notEx Γ A α hΓ hA _ ih =>
    rw [coe_append_singleton] at ih ⊢
    exact OneSidedMultiset.notEx A α (fun B hB ↦ hΓ B (Multiset.mem_coe.mp hB)) hA ih
  | @contr Γ A _ ih =>
    have h₁ : OneSidedMultiset L (A ::ₘ A ::ₘ (Γ : Multiset _)) := by
      rwa [Multiset.coe_eq_coe.mpr (perm_append_pair Γ A)] at ih
    rw [coe_append_singleton]
    exact OneSidedMultiset.contr A h₁
  | @weak Γ A _ ih =>
    rw [coe_append_singleton]
    exact OneSidedMultiset.weak A ih
  | @notNot Γ A _ ih =>
    rw [coe_append_singleton] at ih ⊢
    exact OneSidedMultiset.notNot A ih
  | @cut Γ Δ A _ _ ih₁ ih₂ =>
    rw [coe_append_singleton] at ih₁ ih₂
    simpa [Multiset.coe_add] using OneSidedMultiset.cut A ih₁ ih₂
  | @exch Γ Δ σ hσ _ ih =>
    have hpermFin : ((List.finRange Γ.length).map σ).Perm (List.finRange Δ.length) := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map σ.injective)
        (List.nodup_finRange _)).mpr (fun j ↦ ?_)
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨σ.symm j, σ.apply_symm_apply j⟩
    have hperm : Γ.Perm Δ := by
      have hΓ : Γ = (List.finRange Γ.length).map (fun i ↦ Γ[i]) := by
        refine List.ext_getElem (by simp) (fun i hi _ ↦ by simp)
      have hΔ : Δ = (List.finRange Δ.length).map (fun j ↦ Δ[j]) := by
        refine List.ext_getElem (by simp) (fun i hi _ ↦ by simp)
      rw [hΓ, hΔ]
      have hcomp : (List.finRange Γ.length).map (fun i ↦ Γ[i]) =
          ((List.finRange Γ.length).map σ).map (fun j ↦ Δ[j]) := by
        rw [List.map_map]
        refine List.map_congr_left (fun i _ ↦ (hσ i).symm)
      rw [hcomp]
      exact hpermFin.map (fun j ↦ Δ[j])
    rwa [← Multiset.coe_eq_coe.mpr hperm]

private theorem exch_of_perm {Γ Δ : List (Formula L [])} (h : Γ.Perm Δ)
    (p : OneSidedProof L Γ) : Nonempty (OneSidedProof L Δ) := by
  obtain ⟨⟨σ, hσ⟩⟩ := perm_to_indexEquiv h
  exact ⟨.exch σ hσ p⟩

private theorem multiset_exists_list {α : Type*} (M : Multiset α) :
    ∃ l : List α, (l : Multiset α) = M :=
  Quotient.exists_rep M

/-- Every `OneSidedMultiset` derivation lifts to a data-carrying `OneSidedProof` on any list
representing the same multiset. -/
theorem OneSidedMultiset.toProof {M : Multiset (Formula L [])} (h : OneSidedMultiset L M) :
    ∀ (Γ : List (Formula L [])), (Γ : Multiset _) = M → Nonempty (OneSidedProof L Γ) := by
  induction h with
  | lem A =>
    intro Γ hΓ
    have hperm : [A.not, A].Perm Γ := Multiset.coe_eq_coe.mp hΓ.symm
    exact exch_of_perm hperm (.lem A)
  | @or₁ M₀ A B _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [A]) (coe_append_singleton Γ₀ A)
    have hperm : (Γ₀ ++ [A.or B]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.or₁ A B p₀)
  | @or₂ M₀ A B _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [B]) (coe_append_singleton Γ₀ B)
    have hperm : (Γ₀ ++ [A.or B]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.or₂ A B p₀)
  | @notOr M₁ M₂ A B _ _ ih₁ ih₂ =>
    intro Γ hΓ
    obtain ⟨Γ₁, rfl⟩ := multiset_exists_list M₁
    obtain ⟨Γ₂, rfl⟩ := multiset_exists_list M₂
    obtain ⟨p₁⟩ := ih₁ (Γ₁ ++ [A.not]) (coe_append_singleton Γ₁ A.not)
    obtain ⟨p₂⟩ := ih₂ (Γ₂ ++ [B.not]) (coe_append_singleton Γ₂ B.not)
    have hperm : (Γ₁ ++ Γ₂ ++ [(A.or B).not]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton, Multiset.coe_add])
    exact exch_of_perm hperm (.notOr A B p₁ p₂)
  | @ex M₀ A t _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [A.subst0 t]) (coe_append_singleton Γ₀ (A.subst0 t))
    have hperm : (Γ₀ ++ [A.ex]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.ex A t p₀)
  | @notEx M₀ A α hM₀ hA _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [(A.subst0 (.fvar α)).not])
      (coe_append_singleton Γ₀ (A.subst0 (.fvar α)).not)
    have hperm : (Γ₀ ++ [A.ex.not]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.notEx A α (fun B hB ↦ hM₀ B (Multiset.mem_coe.mpr hB)) hA p₀)
  | @contr M₀ A _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [A, A]) (Multiset.coe_eq_coe.mpr (perm_append_pair Γ₀ A))
    have hperm : (Γ₀ ++ [A]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.contr A p₀)
  | @weak M₀ A _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih Γ₀ rfl
    have hperm : (Γ₀ ++ [A]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.weak A p₀)
  | @notNot M₀ A _ ih =>
    intro Γ hΓ
    obtain ⟨Γ₀, rfl⟩ := multiset_exists_list M₀
    obtain ⟨p₀⟩ := ih (Γ₀ ++ [A]) (coe_append_singleton Γ₀ A)
    have hperm : (Γ₀ ++ [A.not.not]).Perm Γ :=
      Multiset.coe_eq_coe.mp (by rw [hΓ, coe_append_singleton])
    exact exch_of_perm hperm (.notNot A p₀)
  | @cut M₁ M₂ A _ _ ih₁ ih₂ =>
    intro Γ hΓ
    obtain ⟨Γ₁, rfl⟩ := multiset_exists_list M₁
    obtain ⟨Γ₂, rfl⟩ := multiset_exists_list M₂
    obtain ⟨p₁⟩ := ih₁ (Γ₁ ++ [A]) (coe_append_singleton Γ₁ A)
    obtain ⟨p₂⟩ := ih₂ (Γ₂ ++ [A.not]) (coe_append_singleton Γ₂ A.not)
    have hperm : (Γ₁ ++ Γ₂).Perm Γ :=
      Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hΓ.symm)
    exact exch_of_perm hperm (.cut A p₁ p₂)

/-- Exact equivalence between multiset and list-with-exchange one-sided provability. -/
theorem oneSidedMultiset_iff_nonempty_proof (Γ : List (Formula L [])) :
    OneSidedMultiset L (Γ : Multiset _) ↔ Nonempty (OneSidedProof L Γ) :=
  ⟨fun h ↦ h.toProof Γ rfl, fun ⟨p⟩ ↦ p.toMultiset⟩

/-- Iterated contraction `c*` in the multiset one-sided calculus (`main.tex:784`). -/
theorem OneSidedMultiset.contrMultiset {Γ Δ : Multiset (Formula L [])}
    (h : OneSidedMultiset L (Γ + Δ + Δ)) : OneSidedMultiset L (Γ + Δ) := by
  induction Δ using Multiset.induction_on generalizing Γ with
  | empty => simpa using h
  | @cons A Δ ih =>
    have h1 : OneSidedMultiset L (A ::ₘ A ::ₘ (Γ + Δ + Δ)) := by
      have heq : A ::ₘ A ::ₘ (Γ + Δ + Δ) = Γ + (A ::ₘ Δ) + (A ::ₘ Δ) := by
        simp [Multiset.cons_add, Multiset.add_cons, add_assoc]
      rwa [heq]
    have h2 : OneSidedMultiset L ((A ::ₘ Γ) + Δ + Δ) := by
      have heq : (A ::ₘ Γ) + Δ + Δ = A ::ₘ (Γ + Δ + Δ) := by
        simp [Multiset.cons_add]
      rw [heq]
      exact .contr A h1
    have h3 := ih h2
    have heq : (A ::ₘ Γ) + Δ = Γ + (A ::ₘ Δ) := by
      simp [Multiset.cons_add, Multiset.add_cons]
    rwa [heq] at h3

/-- Recursive translation `τ` from Gentzen's two-sided `G1c` to the multiset one-sided calculus
(`main.tex:682-857`). -/
theorem translateG1c_multiset {Γ Δ : Multiset (FOFormula L 0)} (h : G1c L Γ Δ) :
    OneSidedMultiset L
      (Γ.map (fun A ↦ A.toFormula.not) + Δ.map FOFormula.toFormula) := by
  induction h with
  | id A =>
    simpa using OneSidedMultiset.lem A.toFormula
  | @orR₁ Γ Δ A B _ ih =>
    have h1 : OneSidedMultiset L
        (A.toFormula ::ₘ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.add_cons] using ih
    simpa [Multiset.add_cons] using
      OneSidedMultiset.or₁ A.toFormula B.toFormula h1
  | @orR₂ Γ Δ A B _ ih =>
    have h1 : OneSidedMultiset L
        (B.toFormula ::ₘ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.add_cons] using ih
    simpa [Multiset.add_cons] using
      OneSidedMultiset.or₂ A.toFormula B.toFormula h1
  | @orL Γ Δ A B _ _ ih₁ ih₂ =>
    have h1 : OneSidedMultiset L
        (A.toFormula.not ::ₘ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.cons_add] using ih₁
    have h2 : OneSidedMultiset L
        (B.toFormula.not ::ₘ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.cons_add] using ih₂
    have h3 := OneSidedMultiset.notOr A.toFormula B.toFormula h1 h2
    let M : Multiset (Formula L []) :=
      Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula
    have h4 : OneSidedMultiset L
        (({(A.or B).toFormula.not} : Multiset (Formula L [])) + M + M) := by
      simpa [M, Multiset.singleton_add, add_assoc] using h3
    simpa [M, Multiset.singleton_add, Multiset.cons_add, add_assoc] using
      OneSidedMultiset.contrMultiset h4
  | @notR Γ Δ A _ ih =>
    simpa [Multiset.cons_add, Multiset.add_cons] using ih
  | @notL Γ Δ A _ ih =>
    have h1 : OneSidedMultiset L
        (A.toFormula ::ₘ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.add_cons] using ih
    simpa [Multiset.cons_add] using
      OneSidedMultiset.notNot A.toFormula h1
  | @exR Γ Δ A t _ ih =>
    have h1 : OneSidedMultiset L
        (A.toFormula.subst0 (Term.ofFOTerm t) ::ₘ
          (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [FOFormula.toFormula_subst0, Multiset.add_cons] using ih
    simpa [Multiset.add_cons] using
      OneSidedMultiset.ex A.toFormula (Term.ofFOTerm t) h1
  | @exL Γ Δ A α hΓ hA hΔ _ ih =>
    have h1 : OneSidedMultiset L
        ((A.toFormula.subst0 (.fvar α)).not ::ₘ
          (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [FOFormula.toFormula_subst0, Multiset.cons_add] using ih
    have hfresh : ∀ B ∈ (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula),
        α ∉ B.freeIndVars := by
      intro B hB
      rcases Multiset.mem_add.mp hB with hB1 | hB2
      · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB1
        simpa using hΓ C hC
      · obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB2
        simpa using hΔ C hC
    have hA' : α ∉ A.toFormula.ex.freeIndVars := by
      simpa using hA
    simpa [Multiset.cons_add] using
      OneSidedMultiset.notEx A.toFormula α hfresh hA' h1
  | @contrR Γ Δ A _ ih =>
    have h1 : OneSidedMultiset L
        (A.toFormula ::ₘ A.toFormula ::ₘ
          (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.add_cons] using ih
    simpa [Multiset.add_cons] using OneSidedMultiset.contr A.toFormula h1
  | @contrL Γ Δ A _ ih =>
    have h1 : OneSidedMultiset L
        (A.toFormula.not ::ₘ A.toFormula.not ::ₘ
          (Γ.map (fun C ↦ C.toFormula.not) + Δ.map FOFormula.toFormula)) := by
      simpa [Multiset.cons_add] using ih
    simpa [Multiset.cons_add] using OneSidedMultiset.contr A.toFormula.not h1
  | @weakR Γ Δ A _ ih =>
    simpa [Multiset.add_cons] using OneSidedMultiset.weak A.toFormula ih
  | @weakL Γ Δ A _ ih =>
    simpa [Multiset.cons_add] using OneSidedMultiset.weak A.toFormula.not ih
  | @cut Γ₁ Γ₂ Δ₁ Δ₂ A _ _ ih₁ ih₂ =>
    have h1 : OneSidedMultiset L
        (A.toFormula ::ₘ
          (Γ₁.map (fun C ↦ C.toFormula.not) + Δ₁.map FOFormula.toFormula)) := by
      simpa [Multiset.add_cons] using ih₁
    have h2 : OneSidedMultiset L
        (A.toFormula.not ::ₘ
          (Γ₂.map (fun C ↦ C.toFormula.not) + Δ₂.map FOFormula.toFormula)) := by
      simpa [Multiset.cons_add] using ih₂
    have h3 := OneSidedMultiset.cut A.toFormula h1 h2
    have heq : (Γ₁ + Γ₂).map (fun C ↦ C.toFormula.not) + (Δ₁ + Δ₂).map FOFormula.toFormula =
        (Γ₁.map (fun C ↦ C.toFormula.not) + Δ₁.map FOFormula.toFormula) +
        (Γ₂.map (fun C ↦ C.toFormula.not) + Δ₂.map FOFormula.toFormula) := by
      simp [Multiset.map_add, add_left_comm, add_comm, add_assoc]
    rwa [heq]

/-- Translation from two-sided `G1c` proofs to data-carrying `OneSidedProof` trees
(`main.tex:682-857`). -/
theorem translateG1c {Γ Δ : Multiset (FOFormula L 0)} (h : G1c L Γ Δ)
    (lΓ lΔ : List (FOFormula L 0))
    (hΓ : (lΓ : Multiset _) = Γ) (hΔ : (lΔ : Multiset _) = Δ) :
    Nonempty (OneSidedProof L
      (lΓ.map (fun A ↦ A.toFormula.not) ++ lΔ.map FOFormula.toFormula)) := by
  have hm := translateG1c_multiset h
  refine hm.toProof (lΓ.map (fun A ↦ A.toFormula.not) ++ lΔ.map FOFormula.toFormula) ?_
  rw [← hΓ, ← hΔ]
  simp [Multiset.coe_add]

end Papers.arxiv_2603_14933
