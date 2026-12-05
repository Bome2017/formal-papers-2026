module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Gorbunov, Mikhail Rybakov, "Semantics
   for the minimal well-determined logic", arXiv:2607.15664, https://arxiv.org/abs/2607.15664v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_15664/README.md.
-/

public import Mathlib.Order.Closure
public import Papers.arxiv_2607_15664.Defs

/-!
# Minimal Well-Determined Logic: Consequence Operations and Well-Determinedness

This module formalizes standard consequence operations via `ClosureOperator`, their equivalence
with finitary structural consequence relations, consistency of theories and logics, Wójcicki's
well-determinedness conditions `(B1)`–`(B2)`, condition `(WD)` and the implication
`(B1) ∧ (B2) → (WD)`, deductive sets, conditions `(C1)`–`(C3)` (together with their necessity for
deductive sets and variable-instance equivalence over `ℕ`), and the induced consequence mapping
`extConsequence` ($\vec{L}$).

## Main declarations

- `Papers.arxiv_2607_15664.IsStandardConsequence`,
  `Papers.arxiv_2607_15664.consequenceRel`,
  `Papers.arxiv_2607_15664.IsStandardConsequenceRel`,
  `Papers.arxiv_2607_15664.consequenceOfRel`,
  `Papers.arxiv_2607_15664.standardConsequenceEquivRel`,
  `Papers.arxiv_2607_15664.IsConsistentTheory`,
  `Papers.arxiv_2607_15664.IsConsistentLogic`: standard consequence operations, finitary
  consequence relations, their bundled equivalence, and consistency.
- `Papers.arxiv_2607_15664.IsWellDeterminedB12`,
  `Papers.arxiv_2607_15664.IsWellDeterminedB12.closure_and_self`,
  `Papers.arxiv_2607_15664.IsWellDeterminedB12.closure_and_comm`,
  `Papers.arxiv_2607_15664.IsWellDeterminedB12.closure_and_assoc`,
  `Papers.arxiv_2607_15664.SatisfiesWD`,
  `Papers.arxiv_2607_15664.IsWellDeterminedB12.satisfiesWD`: Wójcicki's `(B1)`–`(B2)`
  conditions, conjunction laws, property `(WD)`, and `(B1) ∧ (B2) → (WD)`.
- `Papers.arxiv_2607_15664.IsDeductive`, `Papers.arxiv_2607_15664.IsC1C2C3`,
  `Papers.arxiv_2607_15664.IsDeductive.isC1C2C3`,
  `Papers.arxiv_2607_15664.isC1C2C3_iff_var_nat`,
  `Papers.arxiv_2607_15664.extConsequence`: deductive sets, `(C1)`–`(C3)`, necessity of
  `(C1)`–`(C3)`, variable-schema equivalence over `ℕ`, and $\vec{L}(X)$.

## Source correspondence

- `main-v9-eng-arXiv.tex`, `sec:2`: consequence operations
  (`ClosureOperator`), standard consequences (`IsStandardConsequence`), equivalence with
  consequence relations (`consequenceRel`, `consequenceOfRel`, `standardConsequenceEquivRel`), and
  consistency (`IsConsistentTheory`, `IsConsistentLogic`).
- `sec:3` (`eq:WD`, `eq:8`): well-determined logics (`IsWellDeterminedB12`, `SatisfiesWD`,
  `IsWellDeterminedB12.satisfiesWD`), conjunction laws (`closure_and_self`, `closure_and_comm`,
  `closure_and_assoc`), deductive sets (`IsDeductive`), `(C1)`–`(C3)` (`IsC1C2C3`,
  `isC1C2C3_iff_var_nat`), and $\vec{L}$ (`extConsequence`).
- `sec:A` / `2:IG`: necessity of `(C1)`–`(C3)` for deductive sets (`IsDeductive.isC1C2C3`).

## Formalization Notes

In `sec:3` (discussion following `eq:WD`), `(WD)` alone does not imply `(B2)` without `(C2)`; see
`Papers/arxiv_2607_15664/Counterexample.lean` and `README.md#formalization-notes`. Defining
well-determinedness via Wójcicki's `(B1)`–`(B2)` (`IsWellDeterminedB12`) implies `(WD)`
unconditionally (`IsWellDeterminedB12.satisfiesWD`) and yields `IsDeductive.isC1C2C3` (`2:IG`).
-/

@[expose] public section

namespace Papers.arxiv_2607_15664

universe u

section ConsequenceOperations

variable {α : Type u}

/-- A closure operator `C` on `Set (WFormula α)` (which already satisfies `(A1)`–`(A3)`) is a
standard consequence operation if it satisfies `(A4)` structurality under substitutions and `(A5)`
finitariness. -/
def IsStandardConsequence (C : ClosureOperator (Set (WFormula α))) : Prop :=
  (∀ (ε : WSubst α) (X : Set (WFormula α)),
    WFormula.subst ε '' C X ⊆ C (WFormula.subst ε '' X)) ∧
  (∀ (X : Set (WFormula α)) (φ : WFormula α),
    φ ∈ C X → ∃ Δ : Finset (WFormula α), (Δ : Set (WFormula α)) ⊆ X ∧ φ ∈ C Δ)

lemma isStandardConsequence_def (C : ClosureOperator (Set (WFormula α))) :
    IsStandardConsequence C =
      ((∀ (ε : WSubst α) (X : Set (WFormula α)),
          WFormula.subst ε '' C X ⊆ C (WFormula.subst ε '' X)) ∧
        (∀ (X : Set (WFormula α)) (φ : WFormula α),
          φ ∈ C X → ∃ Δ : Finset (WFormula α), (Δ : Set (WFormula α)) ⊆ X ∧ φ ∈ C Δ)) := rfl

@[simp, grind =]
lemma isStandardConsequence_iff {C : ClosureOperator (Set (WFormula α))} :
    IsStandardConsequence C ↔
      (∀ (ε : WSubst α) (X : Set (WFormula α)),
        WFormula.subst ε '' C X ⊆ C (WFormula.subst ε '' X)) ∧
      (∀ (X : Set (WFormula α)) (φ : WFormula α),
        φ ∈ C X → ∃ Δ : Finset (WFormula α), (Δ : Set (WFormula α)) ⊆ X ∧ φ ∈ C Δ) := Iff.rfl

/-- The set of tautologies `C ∅` of a standard consequence operation is substitution-invariant. -/
theorem IsStandardConsequence.isInvariant_empty {C : ClosureOperator (Set (WFormula α))}
    (hC : IsStandardConsequence C) : IsInvariant (C ∅) :=
  fun ε ↦ by simpa using hC.1 ε ∅

/-- Logical consequence relation `Γ ⊢_C φ` induced by a consequence operation `C`: `φ ∈ C Γ`. -/
def consequenceRel (C : ClosureOperator (Set (WFormula α)))
    (Γ : Finset (WFormula α)) (φ : WFormula α) : Prop :=
  φ ∈ C (Γ : Set (WFormula α))

lemma consequenceRel_def (C : ClosureOperator (Set (WFormula α)))
    (Γ : Finset (WFormula α)) (φ : WFormula α) :
    consequenceRel C Γ φ = (φ ∈ C (Γ : Set (WFormula α))) := rfl

@[simp, grind =]
lemma consequenceRel_iff {C : ClosureOperator (Set (WFormula α))}
    {Γ : Finset (WFormula α)} {φ : WFormula α} :
    consequenceRel C Γ φ ↔ φ ∈ C (Γ : Set (WFormula α)) := Iff.rfl

section ConsequenceRelEquiv

variable [DecidableEq α]

/-- Axiomatic characterization of a finitary structural consequence relation: reflexivity,
monotonicity, cut, and substitution structurality. -/
def IsStandardConsequenceRel (R : Finset (WFormula α) → WFormula α → Prop) : Prop :=
  (∀ {Γ : Finset (WFormula α)} {φ : WFormula α}, φ ∈ Γ → R Γ φ) ∧
  (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
  (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, (∀ ψ ∈ Δ, R Γ ψ) → R Δ φ → R Γ φ) ∧
  (∀ {ε : WSubst α} {Γ : Finset (WFormula α)} {φ : WFormula α},
    R Γ φ → R (Γ.image (WFormula.subst ε)) (φ.subst ε))

lemma isStandardConsequenceRel_def (R : Finset (WFormula α) → WFormula α → Prop) :
    IsStandardConsequenceRel R =
      ((∀ {Γ : Finset (WFormula α)} {φ : WFormula α}, φ ∈ Γ → R Γ φ) ∧
        (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
        (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, (∀ ψ ∈ Δ, R Γ ψ) → R Δ φ → R Γ φ) ∧
        (∀ {ε : WSubst α} {Γ : Finset (WFormula α)} {φ : WFormula α},
          R Γ φ → R (Γ.image (WFormula.subst ε)) (φ.subst ε))) := rfl

@[simp, grind =]
lemma isStandardConsequenceRel_iff {R : Finset (WFormula α) → WFormula α → Prop} :
    IsStandardConsequenceRel R ↔
      (∀ {Γ : Finset (WFormula α)} {φ : WFormula α}, φ ∈ Γ → R Γ φ) ∧
      (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, Γ ⊆ Δ → R Γ φ → R Δ φ) ∧
      (∀ {Γ Δ : Finset (WFormula α)} {φ : WFormula α}, (∀ ψ ∈ Δ, R Γ ψ) → R Δ φ → R Γ φ) ∧
      (∀ {ε : WSubst α} {Γ : Finset (WFormula α)} {φ : WFormula α},
        R Γ φ → R (Γ.image (WFormula.subst ε)) (φ.subst ε)) := Iff.rfl

/-- The logical consequence relation of a standard consequence operation satisfies
`IsStandardConsequenceRel`. -/
theorem IsStandardConsequence.isStandardConsequenceRel
    {C : ClosureOperator (Set (WFormula α))} (hC : IsStandardConsequence C) :
    IsStandardConsequenceRel (consequenceRel C) :=
  ⟨fun hφ ↦ C.le_closure _ hφ, fun hSub hR ↦ C.monotone hSub hR,
    fun hAll hR ↦ C.closure_min (fun ψ hψ ↦ hAll ψ hψ) (C.isClosed_closure _) hR,
    fun {ε _ _} hR ↦ by rw [consequenceRel_iff, Finset.coe_image]; exact hC.1 ε _ ⟨_, hR, rfl⟩⟩

/-- Consequence operation `C_⊢` induced by a standard consequence relation `R`. -/
def consequenceOfRel (R : Finset (WFormula α) → WFormula α → Prop)
    (hR : IsStandardConsequenceRel R) : ClosureOperator (Set (WFormula α)) :=
  ClosureOperator.mk₂
    (fun X ↦ {φ | ∃ Γ : Finset (WFormula α), (Γ : Set (WFormula α)) ⊆ X ∧ R Γ φ})
    (fun _ φ hφ ↦ ⟨{φ}, Finset.coe_singleton φ ▸ Set.singleton_subset_iff.mpr hφ,
      hR.1 (Finset.mem_singleton_self φ)⟩)
    (by
      intro X Y hXY φ ⟨Δ, hΔX, hΔφ⟩
      classical
      choose Θ hΘSub hΘR using fun ψ (hψ : ψ ∈ Δ) ↦ hXY (hΔX hψ)
      refine ⟨Δ.biUnion fun ψ ↦ if h : ψ ∈ Δ then Θ ψ h else ∅, fun χ hχ ↦ ?_,
        hR.2.2.1 (fun ψ hψ ↦ hR.2.1 (fun χ hχ ↦
          Finset.mem_biUnion.mpr ⟨ψ, hψ, by rw [dite_eq_left hψ]; exact hχ⟩) (hΘR ψ hψ)) hΔφ⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hχ) with ⟨ψ, hψ, hχΘ⟩
      rw [dite_eq_left hψ] at hχΘ
      exact hΘSub ψ hψ hχΘ)

lemma consequenceOfRel_def (R : Finset (WFormula α) → WFormula α → Prop)
    (hR : IsStandardConsequenceRel R) (X : Set (WFormula α)) :
    consequenceOfRel R hR X =
      {φ | ∃ Γ : Finset (WFormula α), (Γ : Set (WFormula α)) ⊆ X ∧ R Γ φ} := rfl

@[simp, grind =]
lemma mem_consequenceOfRel_iff {R : Finset (WFormula α) → WFormula α → Prop}
    {hR : IsStandardConsequenceRel R} {X : Set (WFormula α)} {φ : WFormula α} :
    φ ∈ consequenceOfRel R hR X ↔
      ∃ Γ : Finset (WFormula α), (Γ : Set (WFormula α)) ⊆ X ∧ R Γ φ := Iff.rfl

/-- On any finite premise set `Γ`, `consequenceOfRel R hR Γ` coincides with `{φ | R Γ φ}`. -/
theorem consequenceOfRel_finset (R : Finset (WFormula α) → WFormula α → Prop)
    (hR : IsStandardConsequenceRel R) (Γ : Finset (WFormula α)) :
    consequenceOfRel R hR (Γ : Set (WFormula α)) = {φ | R Γ φ} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hSub, hRΔ⟩ ↦ hR.2.1 (Finset.coe_subset.mp hSub) hRΔ,
    fun hRΓ ↦ ⟨Γ, Set.Subset.rfl, hRΓ⟩⟩

/-- `consequenceOfRel R hR` is a standard consequence operation. -/
theorem consequenceOfRel_isStandard (R : Finset (WFormula α) → WFormula α → Prop)
    (hR : IsStandardConsequenceRel R) : IsStandardConsequence (consequenceOfRel R hR) :=
  ⟨by rintro ε X _ ⟨_, ⟨Γ, hΓSub, hΓR⟩, rfl⟩
      exact ⟨Γ.image (WFormula.subst ε), by rw [Finset.coe_image]; exact Set.image_mono hΓSub,
        hR.2.2.2 hΓR⟩,
    fun _ _ ⟨Γ, hΓSub, hΓR⟩ ↦ ⟨Γ, hΓSub, Γ, Set.Subset.rfl, hΓR⟩⟩

/-- Equivalence between standard consequence operations and standard logical consequence
relations. -/
noncomputable def standardConsequenceEquivRel :
    {C : ClosureOperator (Set (WFormula α)) // IsStandardConsequence C} ≃
      {R : Finset (WFormula α) → WFormula α → Prop // IsStandardConsequenceRel R} where
  toFun C := ⟨consequenceRel C.1, C.2.isStandardConsequenceRel⟩
  invFun R := ⟨consequenceOfRel R.1 R.2, consequenceOfRel_isStandard R.1 R.2⟩
  left_inv C := by
    ext X φ
    simp only [consequenceOfRel_def, consequenceRel_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hΓSub, hΓφ⟩ ↦ C.1.monotone hΓSub hΓφ, fun hφ ↦ C.2.2 X φ hφ⟩
  right_inv R := by
    ext Γ φ; simp only [consequenceRel_def, consequenceOfRel_finset, Set.mem_ofPred_eq]

end ConsequenceRelEquiv

/-- A theory `C X` of a consequence operation `C` is consistent if `C X ≠ Set.univ`. -/
def IsConsistentTheory (C : ClosureOperator (Set (WFormula α))) (X : Set (WFormula α)) : Prop :=
  C X ≠ Set.univ

lemma isConsistentTheory_def (C : ClosureOperator (Set (WFormula α))) (X : Set (WFormula α)) :
    IsConsistentTheory C X = (C X ≠ Set.univ) := rfl

@[simp, grind =]
lemma isConsistentTheory_iff {C : ClosureOperator (Set (WFormula α))} {X : Set (WFormula α)} :
    IsConsistentTheory C X ↔ C X ≠ Set.univ := Iff.rfl

/-- A logic `C` is consistent if its set of tautologies `C ∅` is consistent. -/
def IsConsistentLogic (C : ClosureOperator (Set (WFormula α))) : Prop :=
  IsConsistentTheory C ∅

lemma isConsistentLogic_def (C : ClosureOperator (Set (WFormula α))) :
    IsConsistentLogic C = IsConsistentTheory C ∅ := rfl

@[simp, grind =]
lemma isConsistentLogic_iff {C : ClosureOperator (Set (WFormula α))} :
    IsConsistentLogic C ↔ C ∅ ≠ Set.univ := Iff.rfl

/-- Wójcicki's well-determinedness conditions `(B1)` and `(B2)` for a consequence operation `C`. -/
def IsWellDeterminedB12 (C : ClosureOperator (Set (WFormula α))) : Prop :=
  (∀ α₀ β₀ : WFormula α, β₀.imp α₀ ∈ C ∅ ↔ α₀ ∈ C {β₀}) ∧
  (∀ α₀ β₀ : WFormula α, C {α₀.and β₀} = C {α₀, β₀})

lemma isWellDeterminedB12_def (C : ClosureOperator (Set (WFormula α))) :
    IsWellDeterminedB12 C =
      ((∀ α₀ β₀ : WFormula α, β₀.imp α₀ ∈ C ∅ ↔ α₀ ∈ C {β₀}) ∧
        (∀ α₀ β₀ : WFormula α, C {α₀.and β₀} = C {α₀, β₀})) := rfl

@[simp, grind =]
lemma isWellDeterminedB12_iff {C : ClosureOperator (Set (WFormula α))} :
    IsWellDeterminedB12 C ↔
      (∀ α₀ β₀ : WFormula α, β₀.imp α₀ ∈ C ∅ ↔ α₀ ∈ C {β₀}) ∧
      (∀ α₀ β₀ : WFormula α, C {α₀.and β₀} = C {α₀, β₀}) := Iff.rfl

/-- Under `(B2)`, `C ({α₀ ∧ β₀} ∪ X) = C ({α₀, β₀} ∪ X)` for every auxiliary set `X`. -/
theorem IsWellDeterminedB12.closure_insert_and {C : ClosureOperator (Set (WFormula α))}
    (hB : IsWellDeterminedB12 C) (α₀ β₀ : WFormula α) (X : Set (WFormula α)) :
    C ({α₀.and β₀} ∪ X) = C ({α₀, β₀} ∪ X) := by
  rw [← C.closure_sup_closure_left {α₀.and β₀} X, ← C.closure_sup_closure_left {α₀, β₀} X,
    hB.2 α₀ β₀]

/-- Under `(B2)`, `C {α₀ ∧ α₀} = C {α₀}`. -/
theorem IsWellDeterminedB12.closure_and_self {C : ClosureOperator (Set (WFormula α))}
    (hB : IsWellDeterminedB12 C) (α₀ : WFormula α) :
    C {α₀.and α₀} = C {α₀} := by
  rw [hB.2, Set.pair_eq_singleton]

/-- Under `(B2)`, `C {α₀ ∧ β₀} = C {β₀ ∧ α₀}`. -/
theorem IsWellDeterminedB12.closure_and_comm {C : ClosureOperator (Set (WFormula α))}
    (hB : IsWellDeterminedB12 C) (α₀ β₀ : WFormula α) :
    C {α₀.and β₀} = C {β₀.and α₀} := by
  rw [hB.2, hB.2, Set.pair_comm]

/-- Under `(B2)`, `C {(α₀ ∧ β₀) ∧ γ₀} = C {α₀ ∧ (β₀ ∧ γ₀)}`. -/
theorem IsWellDeterminedB12.closure_and_assoc {C : ClosureOperator (Set (WFormula α))}
    (hB : IsWellDeterminedB12 C) (α₀ β₀ γ₀ : WFormula α) :
    C {(α₀.and β₀).and γ₀} = C {α₀.and (β₀.and γ₀)} := by
  rw [hB.2 (α₀.and β₀) γ₀, show ({α₀.and β₀, γ₀} : Set (WFormula α)) = {α₀.and β₀} ∪ {γ₀} from
    Set.insert_eq _ _, hB.closure_insert_and]
  rw [hB.2 α₀ (β₀.and γ₀), show ({α₀, β₀.and γ₀} : Set (WFormula α)) = {β₀.and γ₀} ∪ {α₀} from by
    ext; simp, hB.closure_insert_and]
  congr 1; ext; simp [or_comm, or_left_comm]

/-- A set of formulas `L` is deductive if it is the set of tautologies `C ∅` of some standard,
well-determined (`(B1)`–`(B2)`) consequence operation `C`. -/
def IsDeductive (L : Set (WFormula α)) : Prop :=
  ∃ C : ClosureOperator (Set (WFormula α)),
    IsStandardConsequence C ∧ IsWellDeterminedB12 C ∧ C ∅ = L

lemma isDeductive_def (L : Set (WFormula α)) :
    IsDeductive L =
      (∃ C : ClosureOperator (Set (WFormula α)),
        IsStandardConsequence C ∧ IsWellDeterminedB12 C ∧ C ∅ = L) := rfl

@[simp, grind =]
lemma isDeductive_iff {L : Set (WFormula α)} :
    IsDeductive L ↔
      ∃ C : ClosureOperator (Set (WFormula α)),
        IsStandardConsequence C ∧ IsWellDeterminedB12 C ∧ C ∅ = L := Iff.rfl

/-- Conditions `(C1)`–`(C3)` for a set of formulas `L`: substitution invariance `(C1)`, the axiom
schemata `φ → φ ∧ φ` and `φ ∧ ψ → ψ` `(C2)`, and closure under the inference rules `TR`, `CM`,
`AD`, `CV`, `MP`, and `EA` `(C3)`. -/
def IsC1C2C3 (L : Set (WFormula α)) : Prop :=
  IsInvariant L ∧
  (∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
  (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
  (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
  (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
    φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
  (∀ {φ ψ : WFormula α}, φ ∈ L → ψ ∈ L → φ.and ψ ∈ L) ∧
  (∀ {φ ψ χ : WFormula α}, φ ∈ L → (φ.and ψ).imp χ ∈ L → ψ.imp χ ∈ L) ∧
  (∀ {φ ψ : WFormula α}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
  (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L)

lemma isC1C2C3_def (L : Set (WFormula α)) :
    IsC1C2C3 L =
      (IsInvariant L ∧
        (∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
        (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
        (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
        (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
          φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
        (∀ {φ ψ : WFormula α}, φ ∈ L → ψ ∈ L → φ.and ψ ∈ L) ∧
        (∀ {φ ψ χ : WFormula α}, φ ∈ L → (φ.and ψ).imp χ ∈ L → ψ.imp χ ∈ L) ∧
        (∀ {φ ψ : WFormula α}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
        (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L)) := rfl

@[simp, grind =]
lemma isC1C2C3_iff {L : Set (WFormula α)} :
    IsC1C2C3 L ↔
      IsInvariant L ∧
      (∀ φ : WFormula α, φ.imp (φ.and φ) ∈ L) ∧
      (∀ φ ψ : WFormula α, (φ.and ψ).imp ψ ∈ L) ∧
      (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → ψ.imp χ ∈ L → φ.imp χ ∈ L) ∧
      (∀ {φ₁ ψ₁ φ₂ ψ₂ : WFormula α},
        φ₁.imp ψ₁ ∈ L → φ₂.imp ψ₂ ∈ L → (φ₁.and φ₂).imp (ψ₁.and ψ₂) ∈ L) ∧
      (∀ {φ ψ : WFormula α}, φ ∈ L → ψ ∈ L → φ.and ψ ∈ L) ∧
      (∀ {φ ψ χ : WFormula α}, φ ∈ L → (φ.and ψ).imp χ ∈ L → ψ.imp χ ∈ L) ∧
      (∀ {φ ψ : WFormula α}, φ ∈ L → φ.imp ψ ∈ L → ψ ∈ L) ∧
      (∀ {φ ψ χ : WFormula α}, φ.imp ψ ∈ L → (φ.and χ).imp ψ ∈ L) := Iff.rfl

/-- Classical tautologies satisfy `(C1)`–`(C3)`. -/
theorem classicalTautologies_isC1C2C3 : IsC1C2C3 (ClassicalTautologies α) :=
  ⟨classicalTautologies_isInvariant,
    classicalTautologies_ax1,
    classicalTautologies_ax2,
    fun h₁ h₂ ↦ classicalTautologies_tr h₁ h₂,
    fun h₁ h₂ ↦ classicalTautologies_cm h₁ h₂,
    fun h₁ h₂ ↦ classicalTautologies_ad h₁ h₂,
    fun h₁ h₂ ↦ classicalTautologies_cv h₁ h₂,
    fun h₁ h₂ ↦ classicalTautologies_mp h₁ h₂,
    fun h ↦ classicalTautologies_ea h⟩

/-- Every deductive set of formulas satisfies conditions `(C1)`, `(C2)`, and `(C3)`. -/
theorem IsDeductive.isC1C2C3 {L : Set (WFormula α)} (hDed : IsDeductive L) : IsC1C2C3 L := by
  rcases hDed with ⟨C, hStd, ⟨hB1, hB2⟩, rfl⟩
  refine ⟨hStd.isInvariant_empty, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ
    rw [hB1]
    have hEq : C {φ.and φ} = C {φ} := by rw [hB2, Set.pair_eq_singleton]
    rw [← hEq]
    exact C.le_closure {φ.and φ} (Set.mem_singleton _)
  · intro φ ψ
    rw [hB1, hB2]
    exact C.le_closure {φ, ψ} (Set.mem_insert_of_mem φ (Set.mem_singleton ψ))
  · intro φ ψ χ h₁ h₂
    rw [hB1] at h₁ h₂ ⊢
    exact C.closure_min (Set.singleton_subset_iff.mpr h₁) (C.isClosed_closure {φ}) h₂
  · intro φ₁ ψ₁ φ₂ ψ₂ h₁ h₂
    rw [hB1] at h₁ h₂ ⊢
    rw [hB2]
    have hψ₁ : ψ₁ ∈ C {φ₁, φ₂} :=
      C.monotone (Set.singleton_subset_iff.mpr (Set.mem_insert φ₁ {φ₂})) h₁
    have hψ₂ : ψ₂ ∈ C {φ₁, φ₂} := C.monotone (Set.subset_insert φ₁ {φ₂}) h₂
    have hSub : {ψ₁, ψ₂} ⊆ C {φ₁, φ₂} := by
      rintro ξ (rfl | hξ)
      · exact hψ₁
      · rw [Set.mem_singleton_iff] at hξ; rwa [hξ]
    have hCSub : C {ψ₁.and ψ₂} ⊆ C {φ₁, φ₂} := by
      rw [hB2]
      exact C.closure_min hSub (C.isClosed_closure {φ₁, φ₂})
    exact hCSub (C.le_closure {ψ₁.and ψ₂} (Set.mem_singleton _))
  · intro φ ψ h₁ h₂
    have hSub : {φ, ψ} ⊆ C ∅ := by
      rintro ξ (rfl | hξ)
      · exact h₁
      · rw [Set.mem_singleton_iff] at hξ; rwa [hξ]
    have hCSub : C {φ.and ψ} ⊆ C ∅ := by
      rw [hB2]
      exact C.closure_min hSub (C.isClosed_closure ∅)
    exact hCSub (C.le_closure {φ.and ψ} (Set.mem_singleton _))
  · intro φ ψ χ h₁ h₂
    rw [hB1] at h₂ ⊢
    rw [hB2] at h₂
    have hSub : {φ, ψ} ⊆ C {ψ} := by
      rintro ξ (rfl | hξ)
      · exact C.monotone (Set.empty_subset {ψ}) h₁
      · rw [Set.mem_singleton_iff] at hξ
        rw [hξ]
        exact C.le_closure {ψ} (Set.mem_singleton ψ)
    exact C.closure_min hSub (C.isClosed_closure {ψ}) h₂
  · intro φ ψ h₁ h₂
    rw [hB1] at h₂
    exact C.closure_min (Set.singleton_subset_iff.mpr h₁) (C.isClosed_closure ∅) h₂
  · intro φ ψ χ h₁
    rw [hB1] at h₁ ⊢
    rw [hB2]
    exact C.monotone (Set.singleton_subset_iff.mpr (Set.mem_insert φ {χ})) h₁

end ConsequenceOperations

section ConsequenceDecidable

variable {α : Type u} [DecidableEq α]

/-- Under `(B2)`, every conjunction `φ` built from `Γ` generates the same theory as `Γ`:
`C {φ} = C (Γ : Set (WFormula α))`. -/
theorem IsWellDeterminedB12.closure_singleton_eq_of_buildsConj
    {C : ClosureOperator (Set (WFormula α))} (hB : IsWellDeterminedB12 C)
    {Γ : Finset (WFormula α)} {φ : WFormula α} (hφ : BuildsConj Γ φ) :
    C {φ} = C (Γ : Set (WFormula α)) := by
  induction hφ with
  | single _ => simp
  | @and _ _ φ₁ φ₂ _ _ ih₁ ih₂ =>
    have h12 : C {φ₁.and φ₂} = C ({φ₁} ∪ {φ₂}) := hB.2 φ₁ φ₂
    rw [h12, ← C.closure_sup_closure {φ₁} {φ₂}, ih₁, ih₂, C.closure_sup_closure, Finset.coe_union]

/-- Property `(WD)`: for every nonempty finite set `Γ` and formula `α₀`,
`[Γ → α₀]^∧ ⊆ C ∅ ↔ α₀ ∈ C Γ`. -/
def SatisfiesWD (C : ClosureOperator (Set (WFormula α))) : Prop :=
  ∀ (Γ : Finset (WFormula α)), Γ.Nonempty → ∀ α₀ : WFormula α,
    impConjSet Γ α₀ ⊆ C ∅ ↔ α₀ ∈ C (Γ : Set (WFormula α))

lemma satisfiesWD_def (C : ClosureOperator (Set (WFormula α))) :
    SatisfiesWD C =
      (∀ (Γ : Finset (WFormula α)), Γ.Nonempty → ∀ α₀ : WFormula α,
        impConjSet Γ α₀ ⊆ C ∅ ↔ α₀ ∈ C (Γ : Set (WFormula α))) := rfl

@[simp, grind =]
lemma satisfiesWD_iff {C : ClosureOperator (Set (WFormula α))} :
    SatisfiesWD C ↔
      ∀ (Γ : Finset (WFormula α)), Γ.Nonempty → ∀ α₀ : WFormula α,
        impConjSet Γ α₀ ⊆ C ∅ ↔ α₀ ∈ C (Γ : Set (WFormula α)) := Iff.rfl

/-- Every consequence operation satisfying `(B1)` and `(B2)` satisfies `(WD)`. -/
theorem IsWellDeterminedB12.satisfiesWD
    {C : ClosureOperator (Set (WFormula α))} (hB : IsWellDeterminedB12 C) : SatisfiesWD C := by
  intro Γ hΓ α₀
  constructor
  · intro hSub
    have hBuild : BuildsConj Γ (bigConj Γ hΓ) := buildsConj_bigConj Γ hΓ
    have hMem : α₀ ∈ C {bigConj Γ hΓ} :=
      (hB.1 α₀ _).mp (hSub (imp_mem_impConjSet hBuild α₀))
    rwa [hB.closure_singleton_eq_of_buildsConj hBuild] at hMem
  · rintro hMem _ ⟨φ, hBuild, rfl⟩
    rw [hB.1 α₀ φ, hB.closure_singleton_eq_of_buildsConj hBuild]
    exact hMem

/-- The consequence mapping $\vec{L}(X)$ induced by a set of formulas $L$:
$\alpha_0 \in \vec{L}(X)$ iff there exists a nonempty finite $\Gamma \subseteq X \cup L$ with
$[\Gamma \to \alpha_0]^\wedge \subseteq L$. -/
def extConsequence (L : Set (WFormula α)) (X : Set (WFormula α)) : Set (WFormula α) :=
  {α₀ | ∃ Γ : Finset (WFormula α),
    Γ.Nonempty ∧ (Γ : Set (WFormula α)) ⊆ X ∪ L ∧ impConjSet Γ α₀ ⊆ L}

lemma extConsequence_def (L : Set (WFormula α)) (X : Set (WFormula α)) :
    extConsequence L X =
      {α₀ | ∃ Γ : Finset (WFormula α),
        Γ.Nonempty ∧ (Γ : Set (WFormula α)) ⊆ X ∪ L ∧ impConjSet Γ α₀ ⊆ L} := rfl

@[simp, grind =]
lemma mem_extConsequence_iff {L X : Set (WFormula α)} {α₀ : WFormula α} :
    α₀ ∈ extConsequence L X ↔
      ∃ Γ : Finset (WFormula α),
        Γ.Nonempty ∧ (Γ : Set (WFormula α)) ⊆ X ∪ L ∧ impConjSet Γ α₀ ⊆ L := Iff.rfl

end ConsequenceDecidable

/-- Over `ℕ`, schematic `(C1)`–`(C3)` is equivalent to substitution invariance `(C1)` together
with `(C2)` and `(C3)` checked strictly on the variable instances `var 0`, `var 1`, `var 2`, and
`var 3`. -/
theorem isC1C2C3_iff_var_nat {L : Set (WFormula ℕ)} :
    IsC1C2C3 L ↔
      IsInvariant L ∧
      (WFormula.var 0).imp ((WFormula.var 0).and (WFormula.var 0)) ∈ L ∧
      ((WFormula.var 0).and (WFormula.var 1)).imp (WFormula.var 1) ∈ L ∧
      (∀ ε : WSubst ℕ,
        ((WFormula.var 0).imp (WFormula.var 1)).subst ε ∈ L →
        ((WFormula.var 1).imp (WFormula.var 2)).subst ε ∈ L →
        ((WFormula.var 0).imp (WFormula.var 2)).subst ε ∈ L) ∧
      (∀ ε : WSubst ℕ,
        ((WFormula.var 0).imp (WFormula.var 1)).subst ε ∈ L →
        ((WFormula.var 2).imp (WFormula.var 3)).subst ε ∈ L →
        (((WFormula.var 0).and (WFormula.var 2)).imp
          ((WFormula.var 1).and (WFormula.var 3))).subst ε ∈ L) ∧
      (∀ ε : WSubst ℕ,
        (WFormula.var 0).subst ε ∈ L →
        (WFormula.var 1).subst ε ∈ L →
        ((WFormula.var 0).and (WFormula.var 1)).subst ε ∈ L) ∧
      (∀ ε : WSubst ℕ,
        (WFormula.var 0).subst ε ∈ L →
        (((WFormula.var 0).and (WFormula.var 1)).imp (WFormula.var 2)).subst ε ∈ L →
        ((WFormula.var 1).imp (WFormula.var 2)).subst ε ∈ L) ∧
      (∀ ε : WSubst ℕ,
        (WFormula.var 0).subst ε ∈ L →
        ((WFormula.var 0).imp (WFormula.var 1)).subst ε ∈ L →
        (WFormula.var 1).subst ε ∈ L) ∧
      (∀ ε : WSubst ℕ,
        ((WFormula.var 0).imp (WFormula.var 1)).subst ε ∈ L →
        (((WFormula.var 0).and (WFormula.var 2)).imp (WFormula.var 1)).subst ε ∈ L) := by
  constructor
  · rintro ⟨hInv, hAx1, hAx2, hTR, hCM, hAD, hCV, hMP, hEA⟩
    exact ⟨hInv, hAx1 _, hAx2 _ _, fun _ ↦ hTR, fun _ ↦ hCM, fun _ ↦ hAD,
      fun _ ↦ hCV, fun _ ↦ hMP, fun _ ↦ hEA⟩
  · rintro ⟨hInv, hAx1, hAx2, hTR, hCM, hAD, hCV, hMP, hEA⟩
    have hInv' := isInvariant_iff.mp hInv
    refine ⟨hInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun φ ↦ by simpa using hInv' (fun _ ↦ φ) hAx1
    · exact fun φ ψ ↦ by simpa using hInv' (fun n ↦ if n = 0 then φ else ψ) hAx2
    · exact fun {φ ψ χ} h₁ h₂ ↦ hTR (fun | 0 => φ | 1 => ψ | _ => χ) h₁ h₂
    · exact fun {φ₁ ψ₁ φ₂ ψ₂} h₁ h₂ ↦
        hCM (fun | 0 => φ₁ | 1 => ψ₁ | 2 => φ₂ | _ => ψ₂) h₁ h₂
    · exact fun {φ ψ} h₁ h₂ ↦ hAD (fun | 0 => φ | _ => ψ) h₁ h₂
    · exact fun {φ ψ χ} h₁ h₂ ↦ hCV (fun | 0 => φ | 1 => ψ | _ => χ) h₁ h₂
    · exact fun {φ ψ} h₁ h₂ ↦ hMP (fun | 0 => φ | _ => ψ) h₁ h₂
    · exact fun {φ ψ χ} h₁ ↦ hEA (fun | 0 => φ | 1 => ψ | _ => χ) h₁

end Papers.arxiv_2607_15664
