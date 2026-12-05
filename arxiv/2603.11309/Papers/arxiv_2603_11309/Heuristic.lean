module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexa Gopaulsingh, "When are Two Subgroups
   Independent?", arXiv:2603.11309 (v2), https://arxiv.org/abs/2603.11309v2. Original paper
   copyright (c) 2026 Alexa Gopaulsingh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2603_11309.NormalityCriteria

/-!
# Section 5 — Heuristic Algorithm for Detecting Subgroup Independence

Formalizes the four-step heuristic decision procedure from Section 5 (`\label{S5}`, lines 758–800)
of Alexa Gopaulsingh, *When are Two Subgroups Independent?* (`arXiv:2603.11309v2`,
`When_are_Two_Subgroups_Independent.tex`), together with its
soundness theorem proving that every decision returned in Steps 1–3 certifies independence or
dependence and that reaching Step 4 guarantees `(id, triv)` and `(triv, id)` are already compatible.

## Main declarations

- `Papers.arxiv_2603_11309.HeuristicOutcome`: tri-valued outcome (`independent`, `dependent`,
  `undecided`) of Steps 1–3 of the heuristic procedure.
- `Papers.arxiv_2603_11309.independenceHeuristic`: classical formalization of Steps 1, 2(i),
  2(ii), and 3(i)–(iv).
- `Papers.arxiv_2603_11309.independenceHeuristic_def`: explicit unfolding equation for
  `independenceHeuristic`.
- `Papers.arxiv_2603_11309.independenceHeuristic_sound`: full soundness theorem matching
  Section 5:
  - `independent` implies `IsIndependent A B`,
  - `dependent` implies `¬ IsIndependent A B`,
  - `undecided` implies `IsJoinCompatible A B (MonoidHom.id A) 1`,
    `IsJoinCompatible A B 1 (MonoidHom.id B)`, and that `IsIndependent A B` reduces to checking
    only the remaining endomorphism pairs `(α, β) ∉ {(id, id), (1, 1), (id, 1), (1, id)}`.

## Source correspondence

- `When_are_Two_Subgroups_Independent.tex`, Section 5 (`\label{S5}`,
  lines 758–800): `HeuristicOutcome`, `independenceHeuristic`, `independenceHeuristic_sound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_11309

open Subgroup

variable {G : Type*} [Group G]

/-- Tri-valued outcome of Steps 1–3 of the subgroup-independence heuristic test. -/
inductive HeuristicOutcome : Type
  /-- Certified independent via trivial intersection and elementwise commutativity. -/
  | independent
  /-- Certified dependent via nontrivial intersection, order non-divisibility, non-separation,
  or merged conjugacy classes in the join. -/
  | dependent
  /-- Undecided by Steps 1–3; remaining endomorphism pairs must be checked. -/
  | undecided
  deriving DecidableEq

/-- Multi-stage heuristic test for deciding whether two subgroups `A` and `B` of `G` are
independent. -/
noncomputable def independenceHeuristic (A B : Subgroup G) : HeuristicOutcome := by
  classical
  -- Step 1: Check whether `A ∩ B ≠ {e}`.
  exact if A ⊓ B ≠ ⊥ then .dependent
  -- Step 2(i): Check whether every `a ∈ A` and `b ∈ B` commute.
  else if ∀ a ∈ A, ∀ b ∈ B, a * b = b * a then .independent
  -- Step 2(ii): Check whether any non-commuting pair has `|ab|` finite with `|a| ∤ |ab|` or
  -- `|b| ∤ |ab|`.
  else if ∃ a ∈ A, ∃ b ∈ B, a * b ≠ b * a ∧ IsOfFinOrder (a * b) ∧
      (¬ orderOf a ∣ orderOf (a * b) ∨ ¬ orderOf b ∣ orderOf (a * b)) then .dependent
  -- Step 3(i): Check whether `B ∩ ⟨Conj(A)⟩ ≠ {e}`.
  else if ¬ IsSeparatedFrom B A then .dependent
  -- Step 3(ii): Check whether `A ∩ ⟨Conj(B)⟩ ≠ {e}`.
  else if ¬ IsSeparatedFrom A B then .dependent
  -- Step 3(iii): Check whether two non-conjugate elements of `A` become conjugate in `A ⊔ B`.
  else if ∃ (a₁ a₂ : A), ¬ IsConj a₁ a₂ ∧
      IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
        (inclusion (le_sup_left : A ≤ A ⊔ B) a₂) then .dependent
  -- Step 3(iv): Check whether two non-conjugate elements of `B` become conjugate in `A ⊔ B`.
  else if ∃ (b₁ b₂ : B), ¬ IsConj b₁ b₂ ∧
      IsConj (inclusion (le_sup_right : B ≤ A ⊔ B) b₁)
        (inclusion (le_sup_right : B ≤ A ⊔ B) b₂) then .dependent
  -- Step 4: Fall through to checking the remaining endomorphism pairs.
  else .undecided

/-- Explicit unfolding formula for `independenceHeuristic`. -/
theorem independenceHeuristic_def (A B : Subgroup G) :
    independenceHeuristic A B = by
      classical
      exact if A ⊓ B ≠ ⊥ then .dependent
      else if ∀ a ∈ A, ∀ b ∈ B, a * b = b * a then .independent
      else if ∃ a ∈ A, ∃ b ∈ B, a * b ≠ b * a ∧ IsOfFinOrder (a * b) ∧
          (¬ orderOf a ∣ orderOf (a * b) ∨ ¬ orderOf b ∣ orderOf (a * b)) then .dependent
      else if ¬ IsSeparatedFrom B A then .dependent
      else if ¬ IsSeparatedFrom A B then .dependent
      else if ∃ (a₁ a₂ : A), ¬ IsConj a₁ a₂ ∧
          IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
            (inclusion (le_sup_left : A ≤ A ⊔ B) a₂) then .dependent
      else if ∃ (b₁ b₂ : B), ¬ IsConj b₁ b₂ ∧
          IsConj (inclusion (le_sup_right : B ≤ A ⊔ B) b₁)
            (inclusion (le_sup_right : B ≤ A ⊔ B) b₂) then .dependent
      else .undecided := by
  rfl

/-- Soundness of `independenceHeuristic`: `.independent` certifies `IsIndependent A B`,
`.dependent` certifies `¬ IsIndependent A B`, and `.undecided` certifies that `(id, 1)` and
`(1, id)` are compatible on `A ⊔ B` so independence reduces to checking the remaining
endomorphism pairs. -/
theorem independenceHeuristic_sound (A B : Subgroup G) :
    match independenceHeuristic A B with
    | .independent => IsIndependent A B
    | .dependent => ¬ IsIndependent A B
    | .undecided =>
        IsJoinCompatible A B (MonoidHom.id A) 1 ∧
        IsJoinCompatible A B 1 (MonoidHom.id B) ∧
        (IsIndependent A B ↔
          ∀ (α : A →* A) (β : B →* B),
            ¬ (α = MonoidHom.id A ∧ β = MonoidHom.id B) →
            ¬ (α = 1 ∧ β = 1) →
            ¬ (α = MonoidHom.id A ∧ β = 1) →
            ¬ (α = 1 ∧ β = MonoidHom.id B) →
            IsJoinCompatible A B α β) := by
  classical
  rw [independenceHeuristic_def]
  by_cases h1 : A ⊓ B ≠ ⊥
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    exact fun hind ↦ h1 (disjoint_of_isIndependent hind)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  by_cases h2i : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2i h)]
    exact isIndependent_of_disjoint_commute (not_ne_iff.mp h1) h2i
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2i)]
  by_cases h2ii : ∃ a ∈ A, ∃ b ∈ B, a * b ≠ b * a ∧ IsOfFinOrder (a * b) ∧
      (¬ orderOf a ∣ orderOf (a * b) ∨ ¬ orderOf b ∣ orderOf (a * b))
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2ii h)]
    rcases h2ii with ⟨a, ha, b, hb, _, hfin, hdvd⟩
    exact not_isIndependent_of_orderOf_not_dvd ha hb hfin hdvd
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2ii)]
  by_cases h3i : IsSeparatedFrom B A
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h3i h)]
    by_cases h3ii : IsSeparatedFrom A B
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h3ii h)]
      by_cases h3iii : ∃ (a₁ a₂ : A), ¬ IsConj a₁ a₂ ∧
          IsConj (inclusion (le_sup_left : A ≤ A ⊔ B) a₁)
            (inclusion (le_sup_left : A ≤ A ⊔ B) a₂)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3iii h)]
        rcases h3iii with ⟨a₁, a₂, hnc, hcj⟩
        exact fun hind ↦ hnc (hind.isConj_left hcj)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3iii)]
      by_cases h3iv : ∃ (b₁ b₂ : B), ¬ IsConj b₁ b₂ ∧
          IsConj (inclusion (le_sup_right : B ≤ A ⊔ B) b₁)
            (inclusion (le_sup_right : B ≤ A ⊔ B) b₂)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3iv h)]
        rcases h3iv with ⟨b₁, b₂, hnc, hcj⟩
        exact fun hind ↦ hnc (hind.isConj_right hcj)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3iv)]
      have hid1 : IsJoinCompatible A B (MonoidHom.id A) 1 :=
        (isSeparatedFrom_iff_isJoinCompatible_id_one A B).mp h3ii
      have h1id : IsJoinCompatible A B 1 (MonoidHom.id B) :=
        (isSeparatedFrom_symm_iff_isJoinCompatible_one_id A B).mp h3i
      refine ⟨hid1, h1id, ?_⟩
      constructor
      · intro hind α β _ _ _ _
        exact ((isIndependent_iff A B).mp hind) α β
      · intro hrem
        rw [isIndependent_iff]
        intro α β
        by_cases hA1 : α = MonoidHom.id A
        · by_cases hB1 : β = MonoidHom.id B
          · subst hA1 hB1; exact isJoinCompatible_id_id A B
          · by_cases hB0 : β = 1
            · subst hA1 hB0; exact hid1
            · exact hrem α β (by tauto) (by tauto) (by tauto) (by tauto)
        · by_cases hA0 : α = 1
          · by_cases hB1 : β = MonoidHom.id B
            · subst hA0 hB1; exact h1id
            · by_cases hB0 : β = 1
              · subst hA0 hB0; exact isJoinCompatible_one_one A B
              · exact hrem α β (by tauto) (by tauto) (by tauto) (by tauto)
          · exact hrem α β (by tauto) (by tauto) (by tauto) (by tauto)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3ii h)]
      exact fun hind ↦ h3ii hind.isSeparatedFrom
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3i h)]
    exact fun hind ↦ h3i hind.isSeparatedFrom_symm

end Papers.arxiv_2603_11309
