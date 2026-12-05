module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic

/-!
# Flat Partially Ordered Patterns, Restricted Permutations, and $k$-Fibonacci Enumeration

Formalization of the foundational definitions and structural theorems for partially ordered patterns
(POPs) and flat POPs from Section 1, Section 2, Section 3, and the opening proposition of
Section 4 of
`main.tex`, proved under standard Lean axioms.

## Main declarations

- **General partially ordered patterns**: `ContainsPOP`, `AvoidsPOP`, computable `Decidable`
  instances, `patternPOP` linking classical `PatternPerm` avoidance to linear-order POPs, and
  poset-extension monotonicity.
- **Flat POPs `P_j` and `\widetilde{P}_\ell`**: `flatTopPOP` (`P_j`, top element `0` above
  incomparable `1, ..., j - 1`) and `flatBotPOP` (`\widetilde{P}_\ell`, bottom element `l - 1`
  below incomparable `0, ..., l - 2`), together with index and cardinality characterizations.
- **Dihedral reverse-complement duality**: `avoidsPOP_revComplement_flatTopPOP_iff`,
  `avoidsPOP_revComplement_flatBotPOP_iff`, and `card_filter_avoidsPOP_flatTop_flatBot_symm`.
- **Restricted permutations bijection**: `IsRestrictedPerm`, `avoidsPOP_flatTopPOP_iff_sub_le`,
  `avoidsPOP_flatBotPOP_iff_le_sub`, and `avoidsPOP_flatTop_and_flatBot_iff_restricted`.
- **$k$-Fibonacci enumeration**: `kFib`, `kFib_two_eq_fib`, `card_avoid_flatTop_flatBot3`, and
  `card_avoid_flatTop3_flatBot`.
- **Separability reduction**: `isSeparablePerm_of_avoidsPOP_flatBotPOP_three`,
  `isSeparablePerm_of_avoidsPOP_flatTopPOP_three`, `filter_separable_avoid_flatTop_flatBot3`,
  and `filter_separable_avoid_flatTop3_flatBot`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{intro-sec}` (`pic-Pk`, `\eqref{k-Fib-rec}`): `ContainsPOP`, `AvoidsPOP`, `flatTopPOP`,
  `flatBotPOP`, `kFib`, `kFib_rec_Icc`, `IsRestrictedPerm`,
  `card_filter_avoidsPOP_flatTop_flatBot_symm`.
- `\label{thmt3}`: `card_avoid_flatTop_flatBot3`, `card_avoid_flatTop3_flatBot`.
- `\label{bij}`: `avoidsPOP_flatTopPOP_iff_sub_le`, `avoidsPOP_flatBotPOP_iff_le_sub`,
  `avoidsPOP_flatTop_and_flatBot_iff_restricted`,
  `avoidsPOP_flatTop_and_flatBot_iff_isRestrictedPerm`.
- `\label{Proposition1}`: `isSeparablePerm_of_avoidsPOP_flatBotPOP_three`,
  `isSeparablePerm_of_avoidsPOP_flatTopPOP_three`, `filter_separable_avoid_flatTop_flatBot3`,
  `filter_separable_avoid_flatTop3_flatBot`, `card_filter_separable_avoid_flatTop_flatBot3`,
  `card_filter_separable_avoid_flatTop3_flatBot`.

## Formalization Notes

None for the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. General Partially Ordered Patterns -/

section GeneralPOP

/-- A permutation `σ : Equiv.Perm (Fin n)` contains a partially ordered pattern `P` on `Fin k`
when there is a strictly increasing position embedding `e : Fin k ↪o Fin n` such that every strict
relation `P.lt a b` is preserved by the values `σ (e a) < σ (e b)`. -/
def ContainsPOP {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k)) : Prop :=
  ∃ e : Fin k ↪o Fin n, ∀ a b : Fin k, P.lt a b → σ (e a) < σ (e b)

/-- A permutation `σ : Equiv.Perm (Fin n)` avoids a partially ordered pattern `P` on `Fin k` when
it does not contain `P`. -/
def AvoidsPOP {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k)) : Prop :=
  ¬ ContainsPOP σ P

/-- Definitional unfolding of `ContainsPOP`. -/
theorem containsPOP_def {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k)) :
    ContainsPOP σ P ↔
      ∃ e : Fin k ↪o Fin n, ∀ a b : Fin k, P.lt a b → σ (e a) < σ (e b) := Iff.rfl

/-- Definitional unfolding of `AvoidsPOP`. -/
theorem avoidsPOP_def {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k)) :
    AvoidsPOP σ P ↔ ¬ ContainsPOP σ P := Iff.rfl

@[simp, grind =] theorem avoidsPOP_iff {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (P : PartialOrder (Fin k)) :
    AvoidsPOP σ P ↔ ¬ ContainsPOP σ P := Iff.rfl

private lemma enumFinset_cast_eq_of_map {n k : ℕ} (e : Fin k ↪o Fin n)
    (hS : (Finset.univ.map e.toEmbedding).card = k) (i : Fin k) :
    PatternPerm.enumFinset (Finset.univ.map e.toEmbedding) (i.cast hS.symm) = e i := by
  let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
  let g₁ : Fin k → Fin k := fun t ↦
    (S.orderIsoOfFin hS).symm
      ⟨PatternPerm.enumFinset S (t.cast hS.symm), PatternPerm.enumFinset_mem S _⟩
  let g₂ : Fin k → Fin k := fun t ↦
    (S.orderIsoOfFin hS).symm ⟨e t, Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  have hg₁ : StrictMono g₁ := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨PatternPerm.enumFinset S _, _⟩ : S) < ⟨PatternPerm.enumFinset S _, _⟩ from
        (PatternPerm.enumFinset S).strictMono hij)
  have hg₂ : StrictMono g₂ := fun _ _ hij ↦
    (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono hij)
  exact congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective
    ((congrFun hg₁.eq_id i).trans (congrFun hg₂.eq_id i).symm))

/-- Computable decidability of `ContainsPOP` whenever `P.lt` is decidable. -/
instance instDecidableContainsPOP {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (P : PartialOrder (Fin k)) [DecidableRel P.lt] : Decidable (ContainsPOP σ P) :=
  decidable_of_iff
    (∃ S ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
      ∀ a b : Fin k, P.lt a b →
        σ (PatternPerm.enumFinset S.1 (a.cast (Finset.mem_powersetCard.mp S.2).2.symm)) <
          σ (PatternPerm.enumFinset S.1 (b.cast (Finset.mem_powersetCard.mp S.2).2.symm)))
    (by
      constructor
      · rintro ⟨⟨S, hS⟩, _, hP⟩
        have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        refine ⟨(Fin.castOrderIso hcard.symm).toOrderEmbedding.trans
          (PatternPerm.enumFinset S), fun a b hab ↦ ?_⟩
        exact hP a b hab
      · rintro ⟨e, he⟩
        let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
        have hS : S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, by simp [S]⟩
        refine ⟨⟨S, hS⟩, Finset.mem_attach _ _, fun a b hab ↦ ?_⟩
        rw [enumFinset_cast_eq_of_map e (Finset.mem_powersetCard.mp hS).2 a,
          enumFinset_cast_eq_of_map e (Finset.mem_powersetCard.mp hS).2 b]
        exact he a b hab)

/-- Computable decidability of `AvoidsPOP` whenever `P.lt` is decidable. -/
instance instDecidableAvoidsPOP {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (P : PartialOrder (Fin k)) [DecidableRel P.lt] : Decidable (AvoidsPOP σ P) :=
  inferInstanceAs (Decidable (¬ ContainsPOP σ P))

/-- Any permutation containing a `k`-element POP has length at least `k`. -/
theorem le_of_containsPOP {n k : ℕ} {σ : Equiv.Perm (Fin n)} {P : PartialOrder (Fin k)}
    (h : ContainsPOP σ P) : k ≤ n := by
  rcases h with ⟨e, _⟩
  simpa using Fintype.card_le_of_injective e e.injective

/-- No permutation of length `< k` contains a `k`-element POP. -/
theorem not_containsPOP_of_lt {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k))
    (hn : n < k) : ¬ ContainsPOP σ P :=
  fun hc ↦ not_le_of_gt hn (le_of_containsPOP hc)

/-- Every permutation of length `< k` avoids every `k`-element POP. -/
theorem avoidsPOP_of_lt {n k : ℕ} (σ : Equiv.Perm (Fin n)) (P : PartialOrder (Fin k))
    (hn : n < k) : AvoidsPOP σ P :=
  not_containsPOP_of_lt σ P hn

@[simp] theorem not_containsPOP_zero {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin 0))
    (P : PartialOrder (Fin k)) : ¬ ContainsPOP σ P :=
  not_containsPOP_of_lt σ P hk

/-- The empty permutation avoids every nonempty POP. -/
theorem avoidsPOP_zero {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin 0))
    (P : PartialOrder (Fin k)) : AvoidsPOP σ P :=
  not_containsPOP_zero hk σ P

/-- If `Q` extends `P` on `Fin k`, containing `Q` implies containing `P`. -/
theorem containsPOP_of_lt_imp {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {P Q : PartialOrder (Fin k)} (hPQ : ∀ a b : Fin k, P.lt a b → Q.lt a b)
    (hQ : ContainsPOP σ Q) : ContainsPOP σ P := by
  rcases hQ with ⟨e, he⟩
  exact ⟨e, fun a b hab ↦ he a b (hPQ a b hab)⟩

/-- If `Q` extends `P` on `Fin k`, avoiding `P` implies avoiding `Q`. -/
theorem avoidsPOP_of_lt_imp {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {P Q : PartialOrder (Fin k)} (hPQ : ∀ a b : Fin k, P.lt a b → Q.lt a b)
    (hP : AvoidsPOP σ P) : AvoidsPOP σ Q :=
  fun hQ ↦ hP (containsPOP_of_lt_imp hPQ hQ)

/-- For a linear order `L` on `Fin k`, `ContainsPOP` strengthens to an order-isomorphism. -/
theorem containsPOP_linearOrder_iff {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (L : LinearOrder (Fin k)) :
    ContainsPOP σ L.toPartialOrder ↔
      ∃ e : Fin k ↪o Fin n, ∀ a b : Fin k, σ (e a) < σ (e b) ↔ L.lt a b := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun a b ↦ ⟨fun hlt ↦ ?_, he a b⟩⟩
    rcases @lt_trichotomy _ L a b with hab | rfl | hba
    · exact hab
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (he b a hba) (not_lt_of_gt hlt)
  · rintro ⟨e, he⟩
    exact ⟨e, fun a b hab ↦ (he a b).mpr hab⟩

/-- View a classical permutation pattern `τ : PatternPerm` as a linear partial order on
`Fin τ.size`. -/
@[instance_reducible]
def patternPOP (τ : PatternPerm) : PartialOrder (Fin τ.size) where
  le a b := τ.perm a ≤ τ.perm b
  lt a b := τ.perm a < τ.perm b
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := τ.perm.injective (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

@[simp, grind =] theorem patternPOP_lt_iff (τ : PatternPerm) (a b : Fin τ.size) :
    (patternPOP τ).lt a b ↔ τ.perm a < τ.perm b := Iff.rfl

@[simp, grind =] theorem patternPOP_le_iff (τ : PatternPerm) (a b : Fin τ.size) :
    (patternPOP τ).le a b ↔ τ.perm a ≤ τ.perm b := Iff.rfl

/-- Computable decidability of `(patternPOP τ).lt`. -/
instance instDecidableLTPatternPOP (τ : PatternPerm) :
    DecidableRel (patternPOP τ).lt :=
  fun a b ↦ inferInstanceAs (Decidable (τ.perm a < τ.perm b))

/-- A classical permutation pattern `τ` occurs as a POP iff it occurs as a classical pattern. -/
theorem containsPOP_patternPOP_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : PatternPerm) :
    ContainsPOP σ (patternPOP τ) ↔ σ.ContainsPattern τ := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, fun a b ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ he a b hlt⟩⟩
    rcases lt_trichotomy (τ.perm a) (τ.perm b) with hab | heq | hba
    · exact hab
    · have : a = b := τ.perm.injective heq
      subst this
      exact absurd hlt (lt_irrefl _)
    · exact absurd (he b a hba) (not_lt_of_gt hlt)
  · rintro ⟨e, he⟩
    exact ⟨e, fun a b hab ↦ (he a b).mpr hab⟩

/-- Classical pattern avoidance agrees with POP avoidance for `patternPOP τ`. -/
theorem avoidsPOP_patternPOP_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (τ : PatternPerm) :
    AvoidsPOP σ (patternPOP τ) ↔ σ.AvoidsPattern τ :=
  (avoidsPOP_iff σ (patternPOP τ)).trans
    ((containsPOP_patternPOP_iff σ τ).not.trans (Equiv.Perm.avoidsPattern_iff σ τ).symm)

/-- For `0 < n`, avoiding `patternPOP τ` on `Equiv.Perm (Fin n)` agrees with
`PatternPerm.Avoids` on `PatternPerm.ofPerm hn σ`. -/
theorem avoidsPOP_patternPOP_iff_avoids_ofPerm {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (τ : PatternPerm) :
    AvoidsPOP σ (patternPOP τ) ↔ (PatternPerm.ofPerm hn σ).Avoids τ :=
  (avoidsPOP_patternPOP_iff σ τ).trans (Equiv.Perm.avoidsPattern_iff_avoids_ofPerm hn σ τ)

end GeneralPOP

/-! ### 2. The Flat POPs `flatTopPOP` (`P_j`) and `flatBotPOP` (`\widetilde{P}_\ell`) -/

section FlatPOPs

/-- The flat POP `P_j` on `Fin j` (0-indexed): element `0` lies strictly above `1, ..., j - 1`,
which are mutually incomparable. -/
@[instance_reducible]
def flatTopPOP (j : ℕ) : PartialOrder (Fin j) where
  le a b := a = b ∨ b.val = 0
  lt a b := a.val ≠ 0 ∧ b.val = 0
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | hb
    · exact h2
    · rcases h2 with rfl | hc
      · exact Or.inr hb
      · exact Or.inr hc
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | hb
    · rfl
    · rcases h2 with rfl | ha
      · rfl
      · exact Fin.ext (ha.trans hb.symm)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨Or.inr hb, ?_⟩
      rintro (rfl | ha0)
      · exact ha hb
      · exact ha ha0
    · rintro ⟨h1, h2⟩
      have ha : a.val ≠ 0 := fun h ↦ h2 (Or.inr h)
      have hne : a ≠ b := fun h ↦ h2 (Or.inl h.symm)
      rcases h1 with rfl | hb
      · exact absurd rfl hne
      · exact ⟨ha, hb⟩

@[simp, grind =] theorem flatTopPOP_lt_iff (j : ℕ) (a b : Fin j) :
    (flatTopPOP j).lt a b ↔ a.val ≠ 0 ∧ b.val = 0 := Iff.rfl

@[simp, grind =] theorem flatTopPOP_le_iff (j : ℕ) (a b : Fin j) :
    (flatTopPOP j).le a b ↔ a = b ∨ b.val = 0 := Iff.rfl

/-- Computable decidability of `(flatTopPOP j).lt`. -/
instance instDecidableLTFlatTopPOP (j : ℕ) : DecidableRel (flatTopPOP j).lt :=
  fun a b ↦ inferInstanceAs (Decidable (a.val ≠ 0 ∧ b.val = 0))

/-- The flat POP `\widetilde{P}_\ell` on `Fin l` (0-indexed): element `l - 1` lies strictly
below `0, ..., l - 2`, which are mutually incomparable. -/
@[instance_reducible]
def flatBotPOP (l : ℕ) : PartialOrder (Fin l) where
  le a b := a = b ∨ a.val + 1 = l
  lt a b := a.val + 1 = l ∧ b.val + 1 < l
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | ha
    · exact h2
    · exact Or.inr ha
  le_antisymm a b h1 h2 := by
    rcases h1 with rfl | ha
    · rfl
    · rcases h2 with rfl | hb
      · rfl
      · exact Fin.ext (by omega)
  lt_iff_le_not_ge a b := by
    have hbLt : b.val < l := b.isLt
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨Or.inr ha, ?_⟩
      rintro (rfl | hbEq) <;> omega
    · rintro ⟨h1, h2⟩
      have hbNe : b.val + 1 ≠ l := fun h ↦ h2 (Or.inr h)
      have hne : a ≠ b := fun h ↦ h2 (Or.inl h.symm)
      rcases h1 with rfl | ha
      · exact absurd rfl hne
      · exact ⟨ha, by omega⟩

@[simp, grind =] theorem flatBotPOP_lt_iff (l : ℕ) (a b : Fin l) :
    (flatBotPOP l).lt a b ↔ a.val + 1 = l ∧ b.val + 1 < l := Iff.rfl

@[simp, grind =] theorem flatBotPOP_le_iff (l : ℕ) (a b : Fin l) :
    (flatBotPOP l).le a b ↔ a = b ∨ a.val + 1 = l := Iff.rfl

/-- Computable decidability of `(flatBotPOP l).lt`. -/
instance instDecidableLTFlatBotPOP (l : ℕ) : DecidableRel (flatBotPOP l).lt :=
  fun a b ↦ inferInstanceAs (Decidable (a.val + 1 = l ∧ b.val + 1 < l))

/-- Order-dual correspondence between `flatBotPOP l` and `flatTopPOP l` via `Fin.rev`. -/
theorem flatBotPOP_lt_iff_flatTopPOP_lt_rev (l : ℕ) (a b : Fin l) :
    (flatBotPOP l).lt a b ↔ (flatTopPOP l).lt b.rev a.rev := by
  have ha : a.val < l := a.isLt
  have hb : b.val < l := b.isLt
  simp only [flatBotPOP_lt_iff, flatTopPOP_lt_iff, Fin.val_rev]
  omega

/-- Index-embedding characterization of `ContainsPOP σ (flatTopPOP j)` for `1 ≤ j`. -/
theorem containsPOP_flatTopPOP_iff_exists {n j : ℕ} (hj : 1 ≤ j) (σ : Equiv.Perm (Fin n)) :
    ContainsPOP σ (flatTopPOP j) ↔
      ∃ (i₀ : Fin n) (f : Fin (j - 1) ↪o Fin n), ∀ t : Fin (j - 1), i₀ < f t ∧ σ (f t) < σ i₀ := by
  constructor
  · rintro ⟨e, he⟩
    let i₀ : Fin n := e ⟨0, hj⟩
    let step : Fin (j - 1) ↪o Fin j :=
      { toFun := fun t ↦ ⟨t.val + 1, by omega⟩
        inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
        map_rel_iff' := fun {a b} ↦ by
          change a.val + 1 ≤ b.val + 1 ↔ a.val ≤ b.val
          omega }
    refine ⟨i₀, step.trans e, fun t ↦
      ⟨e.strictMono (Fin.lt_def.mpr (Nat.zero_lt_succ t.val)), ?_⟩⟩
    exact he (step t) ⟨0, hj⟩ ((flatTopPOP_lt_iff _ _ _).mpr ⟨Nat.succ_ne_zero t.val, rfl⟩)
  · rintro ⟨i₀, f, hf⟩
    let g : Fin j → Fin n := fun a ↦
      if ha : a.val = 0 then i₀ else f ⟨a.val - 1, by omega⟩
    have hg : StrictMono g := by
      intro a b hab
      dsimp only [g]
      split_ifs with ha hb hb
      · exfalso
        have hlt : a.val < b.val := hab
        omega
      · exact (hf ⟨b.val - 1, by omega⟩).1
      · exfalso
        have hlt : a.val < b.val := hab
        omega
      · exact f.strictMono (Fin.lt_def.mpr (by have hlt : a.val < b.val := hab; dsimp; omega))
    refine ⟨OrderEmbedding.ofStrictMono g hg, fun a b hab ↦ ?_⟩
    rw [flatTopPOP_lt_iff] at hab
    dsimp only [OrderEmbedding.coe_ofStrictMono, g]
    rw [dite_eq_right hab.1, dite_eq_left hab.2]
    exact (hf ⟨a.val - 1, by omega⟩).2

/-- Cardinality characterization of `ContainsPOP σ (flatTopPOP j)` for `1 ≤ j`. -/
theorem containsPOP_flatTopPOP_iff_card {n j : ℕ} (hj : 1 ≤ j) (σ : Equiv.Perm (Fin n)) :
    ContainsPOP σ (flatTopPOP j) ↔
      ∃ i₀ : Fin n, j - 1 ≤ #{i : Fin n | i₀ < i ∧ σ i < σ i₀} := by
  rw [containsPOP_flatTopPOP_iff_exists hj]
  constructor
  · rintro ⟨i₀, f, hf⟩
    refine ⟨i₀, ?_⟩
    have hsub : Finset.univ.map f.toEmbedding ⊆ Finset.univ.filter (fun i ↦ i₀ < i ∧ σ i < σ i₀) :=
      fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf t⟩
    simpa using Finset.card_le_card hsub
  · rintro ⟨i₀, hcard⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ i₀ < i ∧ σ i < σ i₀)
    let castEmb : Fin (j - 1) ↪o Fin S.card :=
      { toFun := fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hcard⟩
        inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
        map_rel_iff' := Iff.rfl }
    let f : Fin (j - 1) ↪o Fin n := castEmb.trans (PatternPerm.enumFinset S)
    refine ⟨i₀, f, fun t ↦ ?_⟩
    have hmem : f t ∈ S := PatternPerm.enumFinset_mem S (castEmb t)
    exact (Finset.mem_filter.mp hmem).2

/-- Avoidance characterization of `flatTopPOP j` (`1 ≤ j`) via strict cardinality bound
`< j - 1`. -/
theorem avoidsPOP_flatTopPOP_iff_card_lt {n j : ℕ} (hj : 1 ≤ j) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatTopPOP j) ↔
      ∀ i₀ : Fin n, #{i : Fin n | i₀ < i ∧ σ i < σ i₀} < j - 1 := by
  rw [avoidsPOP_iff, containsPOP_flatTopPOP_iff_card hj, not_exists]
  exact forall_congr' fun _ ↦ not_le

/-- Avoidance characterization of `flatTopPOP j` (`2 ≤ j`) via cardinality bound `≤ j - 2`. -/
theorem avoidsPOP_flatTopPOP_iff_card {n j : ℕ} (hj : 2 ≤ j) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatTopPOP j) ↔
      ∀ i₀ : Fin n, #{i : Fin n | i₀ < i ∧ σ i < σ i₀} ≤ j - 2 := by
  rw [avoidsPOP_flatTopPOP_iff_card_lt (by omega) σ]
  exact forall_congr' fun _ ↦ by omega

/-- Monotonicity of `ContainsPOP (flatTopPOP ·)` for `j₁ ≤ j₂`. -/
theorem containsPOP_flatTopPOP_of_le {n j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {σ : Equiv.Perm (Fin n)}
    (h : ContainsPOP σ (flatTopPOP j₂)) : ContainsPOP σ (flatTopPOP j₁) := by
  rcases h with ⟨e, he⟩
  refine ⟨(Fin.castLEOrderEmb hle).trans e, fun a b hab ↦ ?_⟩
  rw [flatTopPOP_lt_iff] at hab
  exact he (Fin.castLE hle a) (Fin.castLE hle b) (by simp [hab.1, hab.2])

/-- Monotonicity of `AvoidsPOP (flatTopPOP ·)` for `j₁ ≤ j₂`. -/
theorem avoidsPOP_flatTopPOP_of_le {n j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {σ : Equiv.Perm (Fin n)}
    (h : AvoidsPOP σ (flatTopPOP j₁)) : AvoidsPOP σ (flatTopPOP j₂) :=
  fun hc ↦ h (containsPOP_flatTopPOP_of_le hle hc)

/-- Monotonicity of `ContainsPOP (flatBotPOP ·)` for `l₁ ≤ l₂`. -/
theorem containsPOP_flatBotPOP_of_le {n l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) {σ : Equiv.Perm (Fin n)}
    (h : ContainsPOP σ (flatBotPOP l₂)) : ContainsPOP σ (flatBotPOP l₁) := by
  by_cases hl₁ : l₁ = 0
  · subst hl₁
    exact ⟨⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩, fun a ↦ Fin.elim0 a⟩
  · have hl₁_pos : 1 ≤ l₁ := Nat.pos_of_ne_zero hl₁
    rcases h with ⟨e, he⟩
    let step : Fin l₁ ↪o Fin l₂ :=
      { toFun := fun t ↦ if t.val + 1 = l₁ then ⟨l₂ - 1, by omega⟩ else ⟨t.val, by omega⟩
        inj' := fun a b hab ↦ Fin.ext <| by
          have haLt := a.isLt
          have hbLt := b.isLt
          dsimp only at hab
          split_ifs at hab with ha hb hb <;> simp only [Fin.ext_iff] at hab <;> omega
        map_rel_iff' := fun {a b} ↦ by
          have haLt := a.isLt
          have hbLt := b.isLt
          change (if a.val + 1 = l₁ then (⟨l₂ - 1, by omega⟩ : Fin l₂) else ⟨a.val, by omega⟩) ≤
            (if b.val + 1 = l₁ then (⟨l₂ - 1, by omega⟩ : Fin l₂) else ⟨b.val, by omega⟩) ↔ a ≤ b
          rw [Fin.le_def, Fin.le_def]
          split_ifs with ha hb hb <;> dsimp <;> omega }
    refine ⟨step.trans e, fun a b hab ↦ ?_⟩
    rw [flatBotPOP_lt_iff] at hab
    refine he (step a) (step b) ?_
    rw [flatBotPOP_lt_iff]
    have hstep_a : (step a).val = l₂ - 1 := by
      change (if a.val + 1 = l₁ then (⟨l₂ - 1, by omega⟩ : Fin l₂) else ⟨a.val, by omega⟩).val = _
      rw [ite_eq_left hab.1]
    have hstep_b : (step b).val = b.val := by
      change (if b.val + 1 = l₁ then (⟨l₂ - 1, by omega⟩ : Fin l₂) else ⟨b.val, by omega⟩).val = _
      rw [ite_eq_right (by omega : ¬ (b.val + 1 = l₁))]
    rw [hstep_a, hstep_b]
    exact ⟨by omega, by omega⟩

/-- Monotonicity of `AvoidsPOP (flatBotPOP ·)` for `l₁ ≤ l₂`. -/
theorem avoidsPOP_flatBotPOP_of_le {n l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) {σ : Equiv.Perm (Fin n)}
    (h : AvoidsPOP σ (flatBotPOP l₁)) : AvoidsPOP σ (flatBotPOP l₂) :=
  fun hc ↦ h (containsPOP_flatBotPOP_of_le hle hc)

end FlatPOPs

/-! ### 3. Reverse-Complement Duality -/

section DihedralDuality

private lemma revComplement_revComplement_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) * Fin.revPerm = σ := by
  ext x
  simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]

private def revOrderEmb {n j : ℕ} (e : Fin j ↪o Fin n) : Fin j ↪o Fin n where
  toFun a := (e a.rev).rev
  inj' _ _ hab := Fin.rev_injective (e.injective (Fin.rev_injective hab))
  map_rel_iff' {a b} := by
    change (e a.rev).rev ≤ (e b.rev).rev ↔ a ≤ b
    rw [Fin.rev_le_rev, e.le_iff_le, Fin.rev_le_rev]

private theorem revOrderEmb_apply {n j : ℕ} (e : Fin j ↪o Fin n) (a : Fin j) :
    revOrderEmb e a = (e a.rev).rev := rfl

private lemma containsPOP_revComplement_flatTopPOP_imp {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ContainsPOP (Fin.revPerm * σ * Fin.revPerm) (flatTopPOP j)) :
    ContainsPOP σ (flatBotPOP j) := by
  rcases h with ⟨e, he⟩
  refine ⟨revOrderEmb e, fun a b hab ↦ ?_⟩
  have htop : (flatTopPOP j).lt b.rev a.rev := (flatBotPOP_lt_iff_flatTopPOP_lt_rev j a b).mp hab
  have hlt := he b.rev a.rev htop
  rw [revOrderEmb_apply, revOrderEmb_apply]
  simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_rev] using hlt

private lemma containsPOP_flatBotPOP_imp_revComplement {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ContainsPOP σ (flatBotPOP j)) :
    ContainsPOP (Fin.revPerm * σ * Fin.revPerm) (flatTopPOP j) := by
  rcases h with ⟨e, he⟩
  refine ⟨revOrderEmb e, fun a b hab ↦ ?_⟩
  have hbot : (flatBotPOP j).lt b.rev a.rev := by
    rw [flatBotPOP_lt_iff_flatTopPOP_lt_rev, Fin.rev_rev, Fin.rev_rev]
    exact hab
  have hlt := he b.rev a.rev hbot
  rw [revOrderEmb_apply, revOrderEmb_apply]
  simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_rev] using hlt

/-- Reverse-complement exchanges `flatTopPOP j` and `flatBotPOP j` under `ContainsPOP`. -/
theorem containsPOP_revComplement_flatTopPOP_iff {n j : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsPOP (Fin.revPerm * σ * Fin.revPerm) (flatTopPOP j) ↔
      ContainsPOP σ (flatBotPOP j) :=
  ⟨containsPOP_revComplement_flatTopPOP_imp σ, containsPOP_flatBotPOP_imp_revComplement σ⟩

/-- Reverse-complement exchanges `flatBotPOP l` and `flatTopPOP l` under `ContainsPOP`. -/
theorem containsPOP_revComplement_flatBotPOP_iff {n l : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsPOP (Fin.revPerm * σ * Fin.revPerm) (flatBotPOP l) ↔
      ContainsPOP σ (flatTopPOP l) := by
  rw [← containsPOP_revComplement_flatTopPOP_iff (Fin.revPerm * σ * Fin.revPerm),
    revComplement_revComplement_eq]

/-- Reverse-complement exchanges `flatTopPOP j` and `flatBotPOP j` under `AvoidsPOP`. -/
theorem avoidsPOP_revComplement_flatTopPOP_iff {n j : ℕ} (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP (Fin.revPerm * σ * Fin.revPerm) (flatTopPOP j) ↔
      AvoidsPOP σ (flatBotPOP j) :=
  (avoidsPOP_iff _ _).trans
    ((containsPOP_revComplement_flatTopPOP_iff σ).not.trans (avoidsPOP_iff _ _).symm)

/-- Reverse-complement exchanges `flatBotPOP l` and `flatTopPOP l` under `AvoidsPOP`. -/
theorem avoidsPOP_revComplement_flatBotPOP_iff {n l : ℕ} (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP (Fin.revPerm * σ * Fin.revPerm) (flatBotPOP l) ↔
      AvoidsPOP σ (flatTopPOP l) :=
  (avoidsPOP_iff _ _).trans
    ((containsPOP_revComplement_flatBotPOP_iff σ).not.trans (avoidsPOP_iff _ _).symm)

/-- Cardinality characterization of `ContainsPOP σ (flatBotPOP l)` for `1 ≤ l`. -/
theorem containsPOP_flatBotPOP_iff_card {n l : ℕ} (hl : 1 ≤ l) (σ : Equiv.Perm (Fin n)) :
    ContainsPOP σ (flatBotPOP l) ↔
      ∃ k₀ : Fin n, l - 1 ≤ #{i : Fin n | i < k₀ ∧ σ k₀ < σ i} := by
  rw [← containsPOP_revComplement_flatTopPOP_iff, containsPOP_flatTopPOP_iff_card hl]
  constructor
  · rintro ⟨i₀, hi₀⟩
    refine ⟨i₀.rev, le_trans hi₀ (Finset.card_le_card_of_injOn Fin.rev ?_ ?_)⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨Fin.rev_lt_rev.mpr hx.1, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
        Fin.rev_rev] using hx.2
    · intro a _ b _ h; exact Fin.rev_injective h
  · rintro ⟨k₀, hk₀⟩
    refine ⟨k₀.rev, le_trans hk₀ (Finset.card_le_card_of_injOn Fin.rev ?_ ?_)⟩
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨Fin.rev_lt_rev.mpr hx.1, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
        Fin.rev_rev] using hx.2
    · intro a _ b _ h; exact Fin.rev_injective h

/-- Index-embedding characterization of `ContainsPOP σ (flatBotPOP l)` for `1 ≤ l`. -/
theorem containsPOP_flatBotPOP_iff_exists {n l : ℕ} (hl : 1 ≤ l) (σ : Equiv.Perm (Fin n)) :
    ContainsPOP σ (flatBotPOP l) ↔
      ∃ (k₀ : Fin n) (f : Fin (l - 1) ↪o Fin n),
        ∀ t : Fin (l - 1), f t < k₀ ∧ σ k₀ < σ (f t) := by
  constructor
  · rw [containsPOP_flatBotPOP_iff_card hl]
    rintro ⟨k₀, hk₀⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ i < k₀ ∧ σ k₀ < σ i)
    let castEmb : Fin (l - 1) ↪o Fin S.card :=
      { toFun := fun t ↦ ⟨t.val, lt_of_lt_of_le t.isLt hk₀⟩
        inj' := fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
        map_rel_iff' := Iff.rfl }
    let f : Fin (l - 1) ↪o Fin n := castEmb.trans (PatternPerm.enumFinset S)
    exact ⟨k₀, f, fun t ↦ (Finset.mem_filter.mp (PatternPerm.enumFinset_mem S (castEmb t))).2⟩
  · rintro ⟨k₀, f, hf⟩
    let g : Fin l → Fin n := fun a ↦
      if ha : a.val + 1 = l then k₀ else f ⟨a.val, by omega⟩
    have hg : StrictMono g := by
      intro a b hab
      dsimp only [g]
      split_ifs with ha hb hb
      · exfalso; have : a.val < b.val := hab; omega
      · exfalso; have : a.val < b.val := hab; have := b.isLt; omega
      · exact (hf ⟨a.val, by omega⟩).1
      · exact f.strictMono (Fin.lt_def.mpr (by exact hab))
    refine ⟨OrderEmbedding.ofStrictMono g hg, fun a b hab ↦ ?_⟩
    rw [flatBotPOP_lt_iff] at hab
    dsimp only [OrderEmbedding.coe_ofStrictMono, g]
    rw [dite_eq_left hab.1, dite_eq_right (by omega : ¬ (b.val + 1 = l))]
    exact (hf ⟨b.val, by omega⟩).2

/-- Avoidance characterization of `flatBotPOP l` (`1 ≤ l`) via strict cardinality bound
`< l - 1`. -/
theorem avoidsPOP_flatBotPOP_iff_card_lt {n l : ℕ} (hl : 1 ≤ l) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatBotPOP l) ↔
      ∀ k₀ : Fin n, #{i : Fin n | i < k₀ ∧ σ k₀ < σ i} < l - 1 := by
  rw [avoidsPOP_iff, containsPOP_flatBotPOP_iff_card hl, not_exists]
  exact forall_congr' fun _ ↦ not_le

/-- Avoidance characterization of `flatBotPOP l` (`2 ≤ l`) via cardinality bound `≤ l - 2`. -/
theorem avoidsPOP_flatBotPOP_iff_card {n l : ℕ} (hl : 2 ≤ l) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatBotPOP l) ↔
      ∀ k₀ : Fin n, #{i : Fin n | i < k₀ ∧ σ k₀ < σ i} ≤ l - 2 := by
  rw [avoidsPOP_flatBotPOP_iff_card_lt (by omega) σ]
  exact forall_congr' fun _ ↦ by omega

/-- Symmetry of the count of permutations in `S_n` avoiding both `P_j` and `\widetilde{P}_\ell`:
`|S_n(P_j, \widetilde{P}_\ell)| = |S_n(P_\ell, \widetilde{P}_j)|`. -/
theorem card_filter_avoidsPOP_flatTop_flatBot_symm (n j l : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l)).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP l) ∧ AvoidsPOP σ (flatBotPOP j)).card := by
  refine Finset.card_bij'
    (fun σ _ ↦ Fin.revPerm * σ * Fin.revPerm)
    (fun σ _ ↦ Fin.revPerm * σ * Fin.revPerm)
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
    (fun σ _ ↦ revComplement_revComplement_eq σ)
    (fun σ _ ↦ revComplement_revComplement_eq σ)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_revComplement_flatBotPOP_iff]
    exact ⟨hσ.2, hσ.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_revComplement_flatBotPOP_iff]
    exact ⟨hσ.2, hσ.1⟩

/-- Symmetry under reverse-complement restricted to separable permutations in `S_n`. -/
theorem card_filter_separable_avoidsPOP_flatTop_flatBot_symm (n j l : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l)).card =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP l) ∧ AvoidsPOP σ (flatBotPOP j)).card := by
  refine Finset.card_bij'
    (fun σ _ ↦ Fin.revPerm * σ * Fin.revPerm)
    (fun σ _ ↦ Fin.revPerm * σ * Fin.revPerm)
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
    (fun σ _ ↦ revComplement_revComplement_eq σ)
    (fun σ _ ↦ revComplement_revComplement_eq σ)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.isSeparablePerm_revComplement_iff,
      avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_revComplement_flatBotPOP_iff]
    exact ⟨hσ.1, hσ.2.2, hσ.2.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [Equiv.Perm.isSeparablePerm_revComplement_iff,
      avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_revComplement_flatBotPOP_iff]
    exact ⟨hσ.1, hσ.2.2, hσ.2.1⟩

end DihedralDuality

/-! ### 4. Restricted Permutations Characterization -/

section RestrictedPermutations

/-- A permutation `σ : Equiv.Perm (Fin n)` is `(a, b)`-restricted when `-a < σ(i) - i < b` for all
positions `i : Fin n`. -/
def IsRestrictedPerm {n : ℕ} (a b : ℤ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, -a < (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) < b

/-- Definitional unfolding of `IsRestrictedPerm`. -/
theorem isRestrictedPerm_def {n : ℕ} (a b : ℤ) (σ : Equiv.Perm (Fin n)) :
    IsRestrictedPerm a b σ ↔
      ∀ i : Fin n, -a < (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) < b := Iff.rfl

/-- Computable decidability of `IsRestrictedPerm`. -/
instance instDecidableIsRestrictedPerm {n : ℕ} (a b : ℤ) (σ : Equiv.Perm (Fin n)) :
    Decidable (IsRestrictedPerm a b σ) :=
  inferInstanceAs (Decidable (∀ i : Fin n, -a < (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) < b))

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    #{v : Fin n | v.val < m} = m := by
  calc #{v : Fin n | v.val < m}
      = (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_bij (fun v hv ↦ ⟨v.val, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
          (fun k _ ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
    _ = m := Finset.card_fin m

private lemma card_filter_perm_val_lt {n m : ℕ} (σ : Equiv.Perm (Fin n)) (hm : m ≤ n) :
    #{k : Fin n | (σ k).val < m} = m := by
  calc #{k : Fin n | (σ k).val < m}
      = #{v : Fin n | v.val < m} :=
        Finset.card_bij (fun k _ ↦ σ k)
          (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun v hv ↦ ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hv).2⟩, by simp⟩)
    _ = m := card_filter_val_lt hm

private lemma card_filter_fin_lt {n : ℕ} (i₀ : Fin n) :
    #{k : Fin n | k < i₀} = i₀.val := by
  simpa only [Fin.lt_def] using card_filter_val_lt i₀.isLt.le

private lemma card_filter_fin_gt {n : ℕ} (i₀ : Fin n) :
    #{k : Fin n | i₀ < k} = n - 1 - i₀.val := by
  calc #{k : Fin n | i₀ < k}
      = #{r : Fin n | r < i₀.rev} :=
        Finset.card_bij (fun k _ ↦ k.rev)
          (fun _ hk ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ _ _ h ↦ Fin.rev_injective h)
          (fun r hr ↦ ⟨r.rev, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hr).2⟩,
            Fin.rev_rev r⟩)
    _ = i₀.rev.val := card_filter_fin_lt i₀.rev
    _ = n - 1 - i₀.val := by
      have hi₀ : i₀.val < n := i₀.isLt
      rw [Fin.val_rev]
      omega

/-- A permutation `σ : Equiv.Perm (Fin n)` avoids `flatTopPOP j` (`2 ≤ j`) iff
`σ(i) - i ≤ j - 2` for every `i : Fin n`. -/
theorem avoidsPOP_flatTopPOP_iff_sub_le {n j : ℕ} (hj : 2 ≤ j) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatTopPOP j) ↔ ∀ i : Fin n, (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2 := by
  rw [avoidsPOP_flatTopPOP_iff_card hj]
  have hle_nat : (∀ i : Fin n, (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2) ↔
      ∀ i : Fin n, (σ i).val ≤ i.val + (j - 2) := by
    refine forall_congr' fun i ↦ ?_; omega
  rw [hle_nat]
  constructor
  · intro hcard i₀
    by_contra! hgt
    let m : ℕ := i₀.val + (j - 1)
    have hm_le_val : m ≤ (σ i₀).val := by omega
    have hm_lt_n : m < n := lt_of_le_of_lt hm_le_val (σ i₀).isLt
    have hsplit : #{k : Fin n | (σ k).val < m} =
        #{k : Fin n | (σ k).val < m ∧ i₀ < k} +
          #{k : Fin n | (σ k).val < m ∧ ¬ (i₀ < k)} := by
      simpa only [Finset.filter_filter] using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun k ↦ (σ k).val < m) (p := fun k ↦ i₀ < k)).symm
    have hright : #{k : Fin n | (σ k).val < m ∧ i₀ < k} ≤ j - 2 := by
      refine le_trans (Finset.card_le_card fun k hk ↦ ?_) (hcard i₀)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.2, Fin.lt_def.mpr (lt_of_lt_of_le hk.1 hm_le_val)⟩
    have hleft : #{k : Fin n | (σ k).val < m ∧ ¬ (i₀ < k)} ≤ i₀.val := by
      refine le_trans (Finset.card_le_card fun k hk ↦ ?_) (card_filter_fin_lt i₀).le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk ⊢
      refine lt_of_le_of_ne hk.2 fun heq ↦ ?_
      subst heq
      omega
    rw [card_filter_perm_val_lt σ hm_lt_n.le] at hsplit
    omega
  · intro hbound i₀
    by_contra! hgt
    have hj1 : j - 1 ≤ #{k : Fin n | i₀ < k ∧ σ k < σ i₀} := by omega
    have hcount_le : #{k : Fin n | i₀ < k ∧ σ k < σ i₀} ≤ n - 1 - i₀.val := by
      refine le_trans (Finset.card_le_card fun k hk ↦ ?_) (card_filter_fin_gt i₀).le
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
    let m : ℕ := i₀.val + (j - 1)
    have hm_lt_n : m < n := by have := i₀.isLt; omega
    have hsplit : #{k : Fin n | (σ k).val < m} =
        #{k : Fin n | (σ k).val < m ∧ k < i₀} +
          #{k : Fin n | (σ k).val < m ∧ ¬ (k < i₀)} := by
      simpa only [Finset.filter_filter] using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun k ↦ (σ k).val < m) (p := fun k ↦ k < i₀)).symm
    let S₁ : Finset (Fin n) := Finset.univ.filter (fun k ↦ i₀ < k ∧ σ k < σ i₀)
    let S₂ : Finset (Fin n) := insert i₀ S₁
    have hS1 : S₁.card = #{k : Fin n | i₀ < k ∧ σ k < σ i₀} := rfl
    have hi₀_notMem : i₀ ∉ S₁ := fun hmem ↦ lt_irrefl i₀ (Finset.mem_filter.mp hmem).2.1
    have hS₂_sub : S₂ ⊆ Finset.univ.filter (fun k ↦ (σ k).val < m ∧ ¬ (k < i₀)) := by
      intro k hk
      simp only [S₂, Finset.mem_insert, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hk ⊢
      rcases hk with rfl | ⟨hik, hval⟩
      · exact ⟨lt_of_le_of_lt (hbound k) (by omega), le_rfl⟩
      · have hi₀_lt : (σ i₀).val < m := lt_of_le_of_lt (hbound i₀) (by omega)
        have hlt : (σ k).val < (σ i₀).val := hval
        exact ⟨lt_trans hlt hi₀_lt, le_of_lt hik⟩
    have hj_le_right : j ≤ #{k : Fin n | (σ k).val < m ∧ ¬ (k < i₀)} := by
      have hc : S₂.card = S₁.card + 1 := Finset.card_insert_of_notMem hi₀_notMem
      have hle := Finset.card_le_card hS₂_sub
      omega
    rw [card_filter_perm_val_lt σ hm_lt_n.le] at hsplit
    have hleft_lt : #{k : Fin n | (σ k).val < m ∧ k < i₀} < #{k : Fin n | k < i₀} := by
      rw [card_filter_fin_lt i₀]
      omega
    have hnot_sub : ¬ (Finset.univ.filter (fun k ↦ k < i₀) ⊆
        Finset.univ.filter (fun k ↦ (σ k).val < m ∧ k < i₀)) :=
      fun hsub ↦ not_le_of_gt hleft_lt (Finset.card_le_card hsub)
    rw [Finset.not_subset] at hnot_sub
    rcases hnot_sub with ⟨k₀, hk₀_lt, hk₀_not⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hk₀_lt hk₀_not
    have hk₀_ge : m ≤ (σ k₀).val := not_lt.mp fun hlt ↦ hk₀_not hlt hk₀_lt
    have hk₀_bound := hbound k₀
    have hk₀_val_lt : k₀.val < i₀.val := hk₀_lt
    omega

/-- A permutation `σ : Equiv.Perm (Fin n)` avoids `flatBotPOP l` (`2 ≤ l`) iff
`-l + 2 ≤ σ(i) - i` for every `i : Fin n`. -/
theorem avoidsPOP_flatBotPOP_iff_le_sub {n l : ℕ} (hl : 2 ≤ l) (σ : Equiv.Perm (Fin n)) :
    AvoidsPOP σ (flatBotPOP l) ↔ ∀ i : Fin n, -(l : ℤ) + 2 ≤ (σ i : ℤ) - (i : ℤ) := by
  rw [← avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_flatTopPOP_iff_sub_le hl]
  constructor
  · intro h i
    have hi := h i.rev
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at hi
    have h1 : (σ i).val < n := (σ i).isLt
    have h2 : i.val < n := i.isLt
    omega
  · intro h i
    have hi := h i.rev
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev] at hi ⊢
    have h1 : (σ i.rev).val < n := (σ i.rev).isLt
    have h2 : i.val < n := i.isLt
    omega

/-- Restricted-permutation characterization of simultaneous avoidance of `P_j` and
`\widetilde{P}_\ell` for `2 ≤ j` and `2 ≤ l`. -/
theorem avoidsPOP_flatTop_and_flatBot_iff_restricted {n j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l)
    (σ : Equiv.Perm (Fin n)) :
    (AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l)) ↔
      ∀ i : Fin n, -(l : ℤ) + 2 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2 := by
  rw [avoidsPOP_flatTopPOP_iff_sub_le hj, avoidsPOP_flatBotPOP_iff_le_sub hl]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

/-- Equivalence between `AvoidsPOP (flatTopPOP j) ∧ AvoidsPOP (flatBotPOP l)` and
`IsRestrictedPerm (l - 1) (j - 1)`. -/
theorem avoidsPOP_flatTop_and_flatBot_iff_isRestrictedPerm {n j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l)
    (σ : Equiv.Perm (Fin n)) :
    (AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l)) ↔
      IsRestrictedPerm ((l : ℤ) - 1) ((j : ℤ) - 1) σ := by
  rw [avoidsPOP_flatTop_and_flatBot_iff_restricted hj hl, isRestrictedPerm_def]
  exact forall_congr' fun i ↦ by omega

end RestrictedPermutations

/-! ### 5. $k$-Fibonacci Numbers and Enumeration of `S_n(P_j, \widetilde{P}_3)` -/

section KFibonacciEnumeration

/-- The `k`-Fibonacci sequence `{F_n^{(k)}}_{n ≥ 0}` with `F_0^{(k)} = 0`, `F_1^{(k)} = 1`, and
for `n ≥ 2`, `F_n^{(k)} = ∑_{i=1}^{k} F_{n-i}^{(k)}` under the convention `F_r^{(k)} = 0` for
`r ≤ 0`. -/
def kFib (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ i ∈ Finset.range k, kFib k (n + 1 - i)
termination_by n => n

@[simp, grind =] theorem kFib_zero (k : ℕ) : kFib k 0 = 0 := by rw [kFib]

@[simp, grind =] theorem kFib_one (k : ℕ) : kFib k 1 = 1 := by rw [kFib]

/-- Recurrence for `kFib k (n + 2)` indexed over `Finset.range k`. -/
theorem kFib_add_two (k n : ℕ) :
    kFib k (n + 2) = ∑ i ∈ Finset.range k, kFib k (n + 1 - i) := by
  rw [kFib]

/-- Recurrence for `kFib k n` (`2 ≤ n`) indexed over `Finset.range k`. -/
theorem kFib_rec (k n : ℕ) (hn : 2 ≤ n) :
    kFib k n = ∑ i ∈ Finset.range k, kFib k (n - 1 - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact kFib_add_two k m

/-- Recurrence for `kFib k n` (`2 ≤ n`) indexed over `Finset.Icc 1 k`. -/
theorem kFib_rec_Icc (k n : ℕ) (hn : 2 ≤ n) :
    kFib k n = ∑ i ∈ Finset.Icc 1 k, kFib k (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [kFib_add_two]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega), by
      rw [Finset.mem_Icc] at hr; omega⟩)
    (fun i _ ↦ by congr 1; omega)

/-- The `2`-Fibonacci sequence coincides with the classical Fibonacci sequence `Nat.fib`. -/
theorem kFib_two_eq_fib (n : ℕ) : kFib 2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [kFib_add_two, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      rw [ih (m + 1) (by omega), ih m (by omega), Nat.fib_add_two, add_comm]

private lemma prefix_values_of_restricted {m s j : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hres : ∀ i : Fin (m + 1), -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2)
    (h0 : (σ 0).val = s) :
    ∀ v : ℕ, (hv : v < s) → (σ ⟨v + 1, by
      have hs_lt : s < m + 1 := h0 ▸ (σ 0).isLt
      have hv_lt : v < m := lt_of_lt_of_le hv (Nat.le_of_lt_succ hs_lt)
      omega⟩).val = v := by
  have hs_lt : s < m + 1 := h0 ▸ (σ 0).isLt
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv
    have hv_lt : v < m + 1 := lt_trans hv hs_lt
    let i : Fin (m + 1) := σ.symm ⟨v, hv_lt⟩
    have hi_val : (σ i).val = v := congrArg Fin.val (σ.apply_symm_apply ⟨v, hv_lt⟩)
    have hlow : -1 ≤ (σ i : ℤ) - (i : ℤ) := (hres i).1
    have hi_le : i.val ≤ v + 1 := by omega
    have hi_ne0 : i.val ≠ 0 := by
      intro h0'
      have hi0 : i = 0 := Fin.ext h0'
      rw [hi0, h0] at hi_val
      omega
    have hi_ge : v + 1 ≤ i.val := by
      by_contra! hlt
      let u : ℕ := i.val - 1
      have hu_lt_v : u < v := by omega
      have hu_lt_s : u < s := lt_trans hu_lt_v hv
      have hu_eq := ih u hu_lt_v hu_lt_s
      have hi_eq : (⟨u + 1, by
        have := lt_of_lt_of_le hu_lt_s (Nat.le_of_lt_succ hs_lt); omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hi_eq, hi_val] at hu_eq
      omega
    have hi_eq : i = ⟨v + 1, by
      have := lt_of_lt_of_le hv (Nat.le_of_lt_succ hs_lt); omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [← hi_eq, hi_val]

private lemma suffix_gt_of_restricted {m s j : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hres : ∀ i : Fin (m + 1), -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2)
    (h0 : (σ 0).val = s) :
    ∀ x : Fin (m + 1), s < x.val → s < (σ x).val := by
  intro x hx
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hprev := prefix_values_of_restricted σ hres h0 (σ x).val hlt
    have hinj : (⟨(σ x).val + 1, by
      have hs : s < m + 1 := h0 ▸ (σ 0).isLt
      omega⟩ : Fin (m + 1)) = x :=
      σ.injective (Fin.ext (by simp [hprev]))
    have := congrArg Fin.val hinj
    dsimp at this
    omega
  · have hinj : (0 : Fin (m + 1)) = x := σ.injective (Fin.ext (by simp [h0, heq]))
    have := congrArg Fin.val hinj
    dsimp at this
    omega

private lemma suffix_symm_gt_of_restricted {m s j : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (hres : ∀ i : Fin (m + 1), -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2)
    (h0 : (σ 0).val = s) :
    ∀ y : Fin (m + 1), s < y.val → s < (σ.symm y).val := by
  intro y hy
  by_contra! hle
  rcases Nat.eq_zero_or_pos (σ.symm y).val with h0' | hpos
  · have hsym0 : σ.symm y = 0 := Fin.ext h0'
    have hy0 : y = σ 0 := (Equiv.symm_apply_eq σ).mp hsym0
    have := congrArg Fin.val hy0
    rw [h0] at this
    omega
  · have hv : (σ.symm y).val - 1 < s := by omega
    have hprev := prefix_values_of_restricted σ hres h0 ((σ.symm y).val - 1) hv
    have heq : (⟨((σ.symm y).val - 1) + 1, by
      have := (σ.symm y).isLt; omega⟩ : Fin (m + 1)) = σ.symm y :=
      Fin.ext (by dsimp; omega)
    rw [heq, σ.apply_symm_apply] at hprev
    omega

private def tailPermOfPrefix {m s : ℕ} (hsm : s ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (hgt : ∀ x : Fin (m + 1), s < x.val → s < (σ x).val)
    (hgtS : ∀ y : Fin (m + 1), s < y.val → s < (σ.symm y).val) :
    Equiv.Perm (Fin (m - s)) where
  toFun x := ⟨(σ ⟨s + 1 + x.val, by omega⟩).val - (s + 1), by
    have h1 := hgt ⟨s + 1 + x.val, by omega⟩ (by dsimp; omega)
    have h2 := (σ ⟨s + 1 + x.val, by omega⟩).isLt
    omega⟩
  invFun y := ⟨(σ.symm ⟨s + 1 + y.val, by omega⟩).val - (s + 1), by
    have h1 := hgtS ⟨s + 1 + y.val, by omega⟩ (by dsimp; omega)
    have h2 := (σ.symm ⟨s + 1 + y.val, by omega⟩).isLt
    omega⟩
  left_inv x := Fin.ext <| by
    have h1 := hgt ⟨s + 1 + x.val, by omega⟩ (by dsimp; omega)
    have hEq : (⟨s + 1 + ((σ ⟨s + 1 + x.val, by omega⟩).val - (s + 1)), by
        have h2 := (σ ⟨s + 1 + x.val, by omega⟩).isLt; omega⟩ : Fin (m + 1)) =
        σ ⟨s + 1 + x.val, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp only
    rw [hEq, σ.symm_apply_apply]
    dsimp; omega
  right_inv y := Fin.ext <| by
    have h1 := hgtS ⟨s + 1 + y.val, by omega⟩ (by dsimp; omega)
    have hEq : (⟨s + 1 + ((σ.symm ⟨s + 1 + y.val, by omega⟩).val - (s + 1)), by
        have h2 := (σ.symm ⟨s + 1 + y.val, by omega⟩).isLt; omega⟩ : Fin (m + 1)) =
        σ.symm ⟨s + 1 + y.val, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp only
    rw [hEq, σ.apply_symm_apply]
    dsimp; omega

private lemma tailPermOfPrefix_val {m s : ℕ} (hsm : s ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (hgt : ∀ x : Fin (m + 1), s < x.val → s < (σ x).val)
    (hgtS : ∀ y : Fin (m + 1), s < y.val → s < (σ.symm y).val) (x : Fin (m - s)) :
    (tailPermOfPrefix hsm σ hgt hgtS x).val =
      (σ ⟨s + 1 + x.val, by omega⟩).val - (s + 1) := rfl

private def prependFun {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    (i : Fin (m + 1)) : Fin (m + 1) :=
  if hi0 : i.val = 0 then ⟨s, by omega⟩
  else if his : i.val ≤ s then ⟨i.val - 1, by have := i.isLt; omega⟩
  else ⟨s + 1 + (τ ⟨i.val - (s + 1), by have := i.isLt; omega⟩).val, by
    have := (τ ⟨i.val - (s + 1), by have := i.isLt; omega⟩).isLt; omega⟩

private def prependInv {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    (y : Fin (m + 1)) : Fin (m + 1) :=
  if hys : y.val = s then 0
  else if hylt : y.val < s then ⟨y.val + 1, by omega⟩
  else ⟨s + 1 + (τ.symm ⟨y.val - (s + 1), by have := y.isLt; omega⟩).val, by
    have := (τ.symm ⟨y.val - (s + 1), by have := y.isLt; omega⟩).isLt; omega⟩

private lemma prependFun_val_zero {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {i : Fin (m + 1)} (hi0 : i.val = 0) : (prependFun hsm τ i).val = s := by
  unfold prependFun; rw [dite_eq_left hi0]

private lemma prependFun_val_le {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {i : Fin (m + 1)} (hi0 : i.val ≠ 0) (his : i.val ≤ s) :
    (prependFun hsm τ i).val = i.val - 1 := by
  unfold prependFun; rw [dite_eq_right hi0, dite_eq_left his]

private lemma prependFun_val_gt {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {i : Fin (m + 1)} (hi : s < i.val) :
    (prependFun hsm τ i).val = s + 1 + (τ ⟨i.val - (s + 1), by have := i.isLt; omega⟩).val := by
  unfold prependFun; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma prependInv_val_eq {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {y : Fin (m + 1)} (hys : y.val = s) : (prependInv hsm τ y).val = 0 := by
  unfold prependInv; rw [dite_eq_left hys]; rfl

private lemma prependInv_val_lt {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {y : Fin (m + 1)} (hylt : y.val < s) : (prependInv hsm τ y).val = y.val + 1 := by
  unfold prependInv; rw [dite_eq_right (by omega), dite_eq_left hylt]

private lemma prependInv_val_gt {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    {y : Fin (m + 1)} (hy : s < y.val) :
    (prependInv hsm τ y).val =
      s + 1 + (τ.symm ⟨y.val - (s + 1), by have := y.isLt; omega⟩).val := by
  unfold prependInv; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private def prependCyclePerm {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s))) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := prependFun hsm τ
  invFun := prependInv hsm τ
  left_inv i := Fin.ext <| by
    by_cases hi0 : i.val = 0
    · rw [prependInv_val_eq hsm τ (prependFun_val_zero hsm τ hi0), hi0]
    · by_cases his : i.val ≤ s
      · have hle := prependFun_val_le hsm τ hi0 his
        rw [prependInv_val_lt hsm τ (by omega), hle]; omega
      · have hgt := prependFun_val_gt hsm τ (by omega : s < i.val)
        rw [prependInv_val_gt hsm τ (by omega)]
        have hFin : (⟨(prependFun hsm τ i).val - (s + 1),
            by have := (prependFun hsm τ i).isLt; omega⟩ : Fin (m - s)) =
            τ ⟨i.val - (s + 1), by have := i.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hFin, τ.symm_apply_apply]; dsimp; omega
  right_inv y := Fin.ext <| by
    by_cases hys : y.val = s
    · rw [prependFun_val_zero hsm τ (prependInv_val_eq hsm τ hys), hys]
    · by_cases hylt : y.val < s
      · have hlt := prependInv_val_lt hsm τ hylt
        rw [prependFun_val_le hsm τ (by omega) (by omega), hlt]; omega
      · have hgt := prependInv_val_gt hsm τ (by omega : s < y.val)
        rw [prependFun_val_gt hsm τ (by omega)]
        have hFin : (⟨(prependInv hsm τ y).val - (s + 1),
            by have := (prependInv hsm τ y).isLt; omega⟩ : Fin (m - s)) =
            τ.symm ⟨y.val - (s + 1), by have := y.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hFin, τ.apply_symm_apply]; dsimp; omega

private lemma prependCyclePerm_apply {m s : ℕ} (hsm : s ≤ m) (τ : Equiv.Perm (Fin (m - s)))
    (i : Fin (m + 1)) : prependCyclePerm hsm τ i = prependFun hsm τ i := rfl

private lemma card_restricted_eq_kFib (j n : ℕ) (hj : 3 ≤ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      ∀ i : Fin n, -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2).card =
    kFib (j - 1) (n + 1) := by
  let R (r : ℕ) : Finset (Equiv.Perm (Fin r)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin r) ↦
      ∀ i : Fin r, -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2
  change (R n).card = kFib (j - 1) (n + 1)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have hR0 : R 0 = Finset.univ := by
        ext σ; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩
      rw [hR0, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero,
        zero_add, kFib_one]
    · rw [show m + 1 + 1 = m + 2 from rfl, kFib_add_two]
      have hmaps : ∀ σ ∈ R (m + 1), (σ 0).val ∈ Finset.range (j - 1) := by
        intro σ hσ
        rw [Finset.mem_range]
        have h0 := (Finset.mem_filter.mp hσ).2 0
        dsimp at h0
        omega
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      by_cases hsm : s ≤ m
      · rw [show m + 1 - s = (m - s) + 1 by omega, ← ih (m - s) (by omega)]
        refine Finset.card_bij'
          (fun σ hσ ↦
            have hres : ∀ i : Fin (m + 1),
                -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2 :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have h0 : (σ 0).val = s := (Finset.mem_filter.mp hσ).2
            tailPermOfPrefix hsm σ
              (suffix_gt_of_restricted σ hres h0)
              (suffix_symm_gt_of_restricted σ hres h0))
          (fun τ _ ↦ prependCyclePerm hsm τ)
          (fun σ hσ ↦ ?_) (fun τ hτ ↦ ?_) (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
        · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          intro x
          have hx := hσ.1 ⟨s + 1 + x.val, by omega⟩
          have hgt := suffix_gt_of_restricted σ hσ.1 hσ.2 ⟨s + 1 + x.val, by omega⟩
            (by dsimp; omega)
          rw [tailPermOfPrefix_val]
          dsimp at hx ⊢
          omega
        · simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          refine ⟨fun i ↦ ?_, by rw [prependCyclePerm_apply, prependFun_val_zero hsm τ rfl]⟩
          rw [prependCyclePerm_apply]
          by_cases hi0 : i.val = 0
          · rw [prependFun_val_zero hsm τ hi0]; omega
          · by_cases his : i.val ≤ s
            · rw [prependFun_val_le hsm τ hi0 his]; omega
            · rw [prependFun_val_gt hsm τ (by omega)]
              have htau := hτ ⟨i.val - (s + 1), by have := i.isLt; omega⟩
              dsimp at htau
              omega
        · ext i
          have hres : ∀ k : Fin (m + 1),
              -1 ≤ (σ k : ℤ) - (k : ℤ) ∧ (σ k : ℤ) - (k : ℤ) ≤ (j : ℤ) - 2 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have h0 : (σ 0).val = s := (Finset.mem_filter.mp hσ).2
          rw [prependCyclePerm_apply]
          by_cases hi0 : i.val = 0
          · rw [prependFun_val_zero hsm _ hi0, show i = 0 from Fin.ext hi0, h0]
          · by_cases his : i.val ≤ s
            · rw [prependFun_val_le hsm _ hi0 his]
              have hprev := prefix_values_of_restricted σ hres h0 (i.val - 1) (by omega)
              have heq : (⟨(i.val - 1) + 1, by have := i.isLt; omega⟩ : Fin (m + 1)) = i :=
                Fin.ext (by dsimp; omega)
              rw [heq] at hprev
              exact hprev.symm
            · rw [prependFun_val_gt hsm _ (by omega), tailPermOfPrefix_val]
              have hgt := suffix_gt_of_restricted σ hres h0 i (by omega)
              have heq : (⟨s + 1 + (i.val - (s + 1)), by have := i.isLt; omega⟩ : Fin (m + 1)) =
                  i := Fin.ext (by dsimp; omega)
              dsimp only
              rw [heq]
              omega
        · ext x
          rw [tailPermOfPrefix_val, prependCyclePerm_apply,
            prependFun_val_gt hsm τ (by dsimp; omega)]
          have hFin : (⟨(⟨s + 1 + x.val, by omega⟩ : Fin (m + 1)).val - (s + 1),
              by dsimp; omega⟩ : Fin (m - s)) = x := Fin.ext (by dsimp; omega)
          rw [hFin]
          omega
      · have hemp : Finset.filter (fun σ ↦ (σ 0).val = s) (R (m + 1)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro σ _ h0
          have hlt := (σ 0).isLt
          omega
        rw [hemp, Finset.card_empty, show m + 1 - s = 0 by omega, kFib_zero]

/-- For `j ≥ 3` and `n ≥ 0`, the number of permutations in `S_n` simultaneously avoiding `P_j`
and `\widetilde{P}_3` equals the `(j - 1)`-Fibonacci number `F_{n + 1}^{(j - 1)}`. -/
theorem card_avoid_flatTop_flatBot3 (j n : ℕ) (hj : 3 ≤ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)).card =
    kFib (j - 1) (n + 1) := by
  have hfilter :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ i : Fin n, -1 ≤ (σ i : ℤ) - (i : ℤ) ∧ (σ i : ℤ) - (i : ℤ) ≤ (j : ℤ) - 2 := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using avoidsPOP_flatTop_and_flatBot_iff_restricted
      (by omega : 2 ≤ j) (by decide : 2 ≤ 3) σ
  rw [hfilter]
  exact card_restricted_eq_kFib j n hj

/-- For `j ≥ 3` and `n ≥ 0`, the number of permutations in `S_n` simultaneously avoiding `P_3`
and `\widetilde{P}_j` equals the `(j - 1)`-Fibonacci number `F_{n + 1}^{(j - 1)}`. -/
theorem card_avoid_flatTop3_flatBot (j n : ℕ) (hj : 3 ≤ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP j)).card =
    kFib (j - 1) (n + 1) := by
  rw [card_filter_avoidsPOP_flatTop_flatBot_symm]
  exact card_avoid_flatTop_flatBot3 j n hj

end KFibonacciEnumeration

/-! ### 6. Separability of `(P_j, \widetilde{P}_3)`- and `(P_3, \widetilde{P}_\ell)`-Avoiding
Permutations -/

section Separability

private def emb3 {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j, k] fun a b hab ↦ by
    have hik : i < k := lt_trans hij hjk
    fin_cases a <;> fin_cases b <;> simp_all

private lemma emb3_apply {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) (x : Fin 3) :
    emb3 i j k hij hjk x = ![i, j, k] x := rfl

/-- Every permutation avoiding `\widetilde{P}_3` is separable (avoids both `2413` and `3142`). -/
theorem isSeparablePerm_of_avoidsPOP_flatBotPOP_three {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : AvoidsPOP σ (flatBotPOP 3)) : σ.IsSeparablePerm := by
  rw [Equiv.Perm.isSeparablePerm_iff]
  refine ⟨?_, ?_⟩
  · rw [Equiv.Perm.avoidsPattern_iff]
    intro hc
    rcases (Equiv.Perm.containsPattern_perm2413_iff σ).mp hc with
      ⟨i, j, k, l, hij, hjk, _, hki, hil, hlj⟩
    have hkj : σ k < σ j := lt_trans hki (lt_trans hil hlj)
    refine h ⟨emb3 i j k hij hjk, fun a b hab ↦ ?_⟩
    rw [flatBotPOP_lt_iff] at hab
    fin_cases a <;> fin_cases b <;> simp_all [emb3_apply]
  · rw [Equiv.Perm.avoidsPattern_iff]
    intro hc
    rcases (Equiv.Perm.containsPattern_perm3142_iff σ).mp hc with
      ⟨i, j, k, l, hij, hjk, hkl, _, hli, hik⟩
    have hlk : σ l < σ k := lt_trans hli hik
    refine h ⟨emb3 i k l (lt_trans hij hjk) hkl, fun a b hab ↦ ?_⟩
    rw [flatBotPOP_lt_iff] at hab
    fin_cases a <;> fin_cases b <;> simp_all [emb3_apply]

/-- Every permutation avoiding `P_3` is separable (avoids both `2413` and `3142`). -/
theorem isSeparablePerm_of_avoidsPOP_flatTopPOP_three {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : AvoidsPOP σ (flatTopPOP 3)) : σ.IsSeparablePerm := by
  have hrev : AvoidsPOP (Fin.revPerm * σ * Fin.revPerm) (flatBotPOP 3) :=
    (avoidsPOP_revComplement_flatBotPOP_iff σ).mpr h
  exact (Equiv.Perm.isSeparablePerm_revComplement_iff σ).mp
    (isSeparablePerm_of_avoidsPOP_flatBotPOP_three hrev)

/-- Separable permutations avoiding `(P_j, \widetilde{P}_3)` coincide with all permutations
avoiding `(P_j, \widetilde{P}_3)`. -/
theorem filter_separable_avoid_flatTop_flatBot3 (n j : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)) =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSeparablePerm_of_avoidsPOP_flatBotPOP_three h.2, h⟩⟩

/-- Separable permutations avoiding `(P_3, \widetilde{P}_\ell)` coincide with all permutations
avoiding `(P_3, \widetilde{P}_\ell)`. -/
theorem filter_separable_avoid_flatTop3_flatBot (n l : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP l)) =
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP l)) := by
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSeparablePerm_of_avoidsPOP_flatTopPOP_three h.1, h⟩⟩

/-- Cardinality of separable permutations in `S_n` avoiding `(P_j, \widetilde{P}_3)` (`j ≥ 3`). -/
theorem card_filter_separable_avoid_flatTop_flatBot3 (n j : ℕ) (hj : 3 ≤ j) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)).card =
    kFib (j - 1) (n + 1) := by
  rw [filter_separable_avoid_flatTop_flatBot3 n j]
  exact card_avoid_flatTop_flatBot3 j n hj

/-- Cardinality of separable permutations in `S_n` avoiding `(P_3, \widetilde{P}_\ell)`
(`l ≥ 3`). -/
theorem card_filter_separable_avoid_flatTop3_flatBot (n l : ℕ) (hl : 3 ≤ l) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP l)).card =
    kFib (l - 1) (n + 1) := by
  rw [filter_separable_avoid_flatTop3_flatBot n l]
  exact card_avoid_flatTop3_flatBot l n hl

end Separability

/-! ### 7. Concrete Sanity Checks -/

section SanityChecks

/-- The 3-element partially ordered pattern with `2 < 0` and `1` incomparable. -/
@[instance_reducible]
def introExamplePOP : PartialOrder (Fin 3) where
  le a b := a = b ∨ (a.val = 2 ∧ b.val = 0)
  lt a b := a.val = 2 ∧ b.val = 0
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h1 h2 := by
    rcases h1 with rfl | ⟨ha, hb⟩
    · exact h2
    · rcases h2 with rfl | ⟨hb', _⟩
      · exact Or.inr ⟨ha, hb⟩
      · omega
  le_antisymm _ _ h1 h2 := by
    rcases h1 with rfl | ⟨ha, _⟩
    · rfl
    · rcases h2 with rfl | ⟨hb', _⟩
      · rfl
      · omega
  lt_iff_le_not_ge _ _ := by
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨Or.inr ⟨ha, hb⟩, ?_⟩
      rintro (rfl | ⟨_, _⟩) <;> omega
    · rintro ⟨h1, h2⟩
      rcases h1 with rfl | ⟨ha, hb⟩
      · exact absurd (Or.inl rfl) h2
      · exact ⟨ha, hb⟩

/-- Computable decidability of `introExamplePOP.lt`. -/
instance instDecidableLTIntroExamplePOP : DecidableRel introExamplePOP.lt :=
  fun a b ↦ inferInstanceAs (Decidable (a.val = 2 ∧ b.val = 0))

/-- Non-flat POP sanity check: the 3-element POP with `2 < 0` and `1` incomparable occurs in
`34152`, and avoiding it on `S_4` coincides with avoiding `312`, `321`, and `231`. -/
theorem sanity_intro_pop_example :
    ContainsPOP (PatternPerm.ofList [3, 4, 1, 5, 2] (by decide) (by decide) (by decide)).perm
      introExamplePOP ∧
    ∀ σ : Equiv.Perm (Fin 4),
      AvoidsPOP σ introExamplePOP ↔
        σ.AvoidsPattern PatternPerm.perm312 ∧
        σ.AvoidsPattern PatternPerm.perm321 ∧
        σ.AvoidsPattern PatternPerm.perm231 := by
  decide

/-- For `j = 2` and `l = 2` on `Fin 4`, only the identity permutation avoids both `P_2` and
`\widetilde{P}_2`. -/
theorem sanity_flatPOP_two_fin4 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      AvoidsPOP σ (flatTopPOP 2) ∧ AvoidsPOP σ (flatBotPOP 2)) = {1} := by
  decide

/-- Exact counts in `S_4` for `(P_3, \widetilde{P}_3)` (`5 = F_5^{(2)}`) and
`(P_4, \widetilde{P}_3)` (`7 = F_5^{(3)}`), together with restricted-permutation counts. -/
theorem sanity_flatPOP_three_four_fin4 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP 3)).card = 5 ∧
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      AvoidsPOP σ (flatTopPOP 4) ∧ AvoidsPOP σ (flatBotPOP 3)).card = 7 ∧
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      IsRestrictedPerm 2 2 σ).card = 5 ∧
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      IsRestrictedPerm 2 3 σ).card = 7 := by
  decide

/-- Separable permutations in `S_4` avoiding `(P_3, \widetilde{P}_4)` have cardinality `7`, and
every `(P_3, \widetilde{P}_3)`-avoiding permutation in `S_4` is separable. -/
theorem sanity_separable_flatPOP_fin4 :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP 4)).card = 7 ∧
    ∀ σ : Equiv.Perm (Fin 4),
      AvoidsPOP σ (flatTopPOP 3) → σ.IsSeparablePerm := by
  decide

end SanityChecks

end Papers.arxiv_2603_03474
