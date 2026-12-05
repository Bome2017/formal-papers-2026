

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04846.GaleRyserLambda
public import Papers.arxiv_2605_04846.GriggsReid
public import Papers.arxiv_2605_04846.RegularCofinality
public import Papers.arxiv_2605_04846.TypeOneCofinality

/-!
# Type-II Regular Tournament Cofinality and Combined Cofinality Theorems

Formalization of Section 4 (Type-II regular tournament cofinality) and the Section 1 main
cofinality theorems of Omar Hatem, Sara Mohamed, Isabel Müller, and Daoud Siniora,
*Cofinality of Regular Tournaments* (`arXiv:2605.04846`):

1. **Type-II block matrix existence (`Digraph.exists_typeIIBlockMatrix`)**: for any finite
   tournament `D` on `V`, sorting `V` along `TauCeti.exists_perm_incSort` to match `D.scoreSeq`,
   applying the Griggs--Reid Gale--Ryser theorem
   `Digraph.IsTournament.scoreSeq_satisfiesGaleRyserCriterion` and
   `Matrix.exists_zeroOne_matrix_of_antitone_iff` to `complementScore D.scoreSeq`, and
   transporting back produces a `{0, 1}`-matrix `C : Matrix V V ℕ` whose `x`-th row sum and
   `x`-th column sum both equal `Fintype.card V - D.outDegree x`.
2. **Type-II regular tournament cofinality (`Digraph.exists_embedding_isTypeIIRegularTournament`)**:
   instantiating `Digraph.typeIIBlockTournament D C` on `V ⊕ V ⊕ Unit` embeds every finite
   tournament `D` into a Type-II regular tournament on `2 * Fintype.card V + 1` vertices. We also
   provide `[Finite V]` variants `Digraph.exists_embedding_isTypeIRegularTournament_of_finite` and
   `Digraph.exists_embedding_isTypeIIRegularTournament_of_finite`.
3. **Section 1 combined cofinality theorems**: `Digraph.cofinal_typeI_and_typeII_regularTournaments`
   and `Digraph.cofinal_regular_typeI_typeII_tournaments`, combining Section 3 regular cofinality
   with Section 4 Type-I and Type-II cofinality.
4. **Concrete witnesses**: explicit `7`-vertex Type-II regular extensions of
   `cycTournamentFinThree` and `ofLinearOrder (Fin 3)`, a non-transitive `Fin 4` tournament
   `Digraph.nontransFinFour` with score sequence `(1, 1, 2, 2)` embedding into a `9`-vertex
   Type-II regular tournament via `Digraph.typeIIWitnessCFinFour`, and Section 1 cofinality
   witnesses.

## Main declarations

- `Digraph.exists_typeIIBlockMatrix`
- `Digraph.exists_embedding_isTypeIIRegularTournament`
- `Digraph.exists_embedding_isTypeIRegularTournament_of_finite`
- `Digraph.exists_embedding_isTypeIIRegularTournament_of_finite`
- `Digraph.cofinal_typeI_and_typeII_regularTournaments`
- `Digraph.cofinal_regular_typeI_typeII_tournaments`
- `Digraph.typeIIWitnessCCycFinThree`,
  `Digraph.isTypeIIRegularTournament_typeIIBlockTournament_cycTournamentFinThree`
- `Digraph.isTypeIIRegularTournament_ofLinearOrder_fin3_witness`
- `Digraph.nontransFinFour`, `Digraph.isTournament_nontransFinFour`,
  `Digraph.not_isTrans_nontransFinFour`, `Digraph.scoreSeq_nontransFinFour`,
  `Digraph.typeIIWitnessCFinFour`,
  `Digraph.isTypeIIRegularTournament_typeIIBlockTournament_nontransFinFour`,
  `Digraph.exists_embedding_fin9_typeIIRegular_nontransFinFour`
- `Digraph.cofinal_witness_cycTournamentFinThree`, `Digraph.cofinal_witness_ofLinearOrder_fin3`

## Source correspondence

- `arxiv.tex` (`arXiv:2605.04846`):
  - Section 4, Type-II cofinality corollary: `Digraph.exists_typeIIBlockMatrix`,
    `Digraph.exists_embedding_isTypeIIRegularTournament`,
    `Digraph.exists_embedding_isTypeIIRegularTournament_of_finite`.
  - Section 1, first main theorem (cofinality of regular tournaments) and second main theorem
    (cofinality of Type-I and Type-II regular tournaments):
    `Digraph.cofinal_typeI_and_typeII_regularTournaments`,
    `Digraph.cofinal_regular_typeI_typeII_tournaments`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Digraph

universe u

/-! ### 1. Type-II Block Matrix Existence and Cofinality -/

section TypeIICofinality

/-- For every finite tournament `D` on `V`, there exists a `{0, 1}`-matrix `C : Matrix V V ℕ`
whose `x`-th row sum and `x`-th column sum both equal `Fintype.card V - D.outDegree x`. -/
theorem exists_typeIIBlockMatrix {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ C : Matrix V V ℕ,
      (∀ x y, C x y = 0 ∨ C x y = 1) ∧
        (∀ x, ∑ y : V, C x y = Fintype.card V - D.outDegree x) ∧
        (∀ y, ∑ x : V, C x y = Fintype.card V - D.outDegree y) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort (D.outDegree ∘ (Fintype.equivFin V).symm)
  let e : Fin (Fintype.card V) ≃ V := σ.trans (Fintype.equivFin V).symm
  have hscore (i : Fin (Fintype.card V)) : D.outDegree (e i) = D.scoreSeq i := by
    change ((D.outDegree ∘ (Fintype.equivFin V).symm) ∘ σ) i = D.scoreSeq i
    rw [← hσ, ← D.scoreSeq_def]
  let r : Fin (Fintype.card V) → ℕ := complementScore D.scoreSeq
  have hr_anti : Antitone r := antitone_complementScore D.scoreSeq_monotone
  have hsum : ∑ i : Fin (Fintype.card V), r i = ∑ j : Fin (Fintype.card V), r j := rfl
  have hgr : SatisfiesGaleRyserCriterion r := hD.scoreSeq_satisfiesGaleRyserCriterion
  obtain ⟨C₀, hC₀01, hC₀row, hC₀col⟩ :=
    (Matrix.exists_zeroOne_matrix_of_antitone_iff r hr_anti hsum).mpr
      (satisfiesGaleRyserCriterion_iff.mp hgr)
  let C : Matrix V V ℕ := Matrix.of fun x y ↦ C₀ (e.symm x) (e.symm y)
  refine ⟨C, fun x y ↦ hC₀01 (e.symm x) (e.symm y), fun x ↦ ?_, fun y ↦ ?_⟩
  · have hsum_row : ∑ y : V, C x y = ∑ j : Fin (Fintype.card V), C₀ (e.symm x) j := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [C]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hsum_row, hC₀row (e.symm x)]
    simp only [r, complementScore_apply, ← hscore (e.symm x), Equiv.apply_symm_apply]
  · have hsum_col : ∑ x : V, C x y = ∑ i : Fin (Fintype.card V), C₀ i (e.symm y) := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [C]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
    rw [hsum_col, hC₀col (e.symm y)]
    simp only [r, complementScore_apply, ← hscore (e.symm y), Equiv.apply_symm_apply]

/-- Every finite tournament `D` embeds into a Type-II regular tournament on
`2 * Fintype.card V + 1` vertices. -/
theorem exists_embedding_isTypeIIRegularTournament {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsTypeIIRegularTournament ∧ Fintype.card W = 2 * Fintype.card V + 1 ∧
        Nonempty (D.Embedding R) := by
  obtain ⟨C, hC01, hCrow, hCcol⟩ := exists_typeIIBlockMatrix hD
  refine ⟨V ⊕ V ⊕ Unit, inferInstance, typeIIBlockTournament D C,
    (hD.typeIIBlockTournament_isTypeIIRegularTournament_iff hC01).mpr ⟨hCrow, hCcol⟩, ?_,
    ⟨D.typeIIBlockTournamentEmbedding C⟩⟩
  simp only [Fintype.card_sum, Fintype.card_unique]
  ring

/-- Every tournament on a finite vertex type `[Finite V]` embeds into a Type-I regular tournament
on `2 * Nat.card V + 1` vertices. -/
theorem exists_embedding_isTypeIRegularTournament_of_finite {V : Type u} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsTypeIRegularTournament ∧ Fintype.card W = 2 * Nat.card V + 1 ∧
        Nonempty (D.Embedding R) := by
  cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using exists_embedding_isTypeIRegularTournament hD

/-- Every tournament on a finite vertex type `[Finite V]` embeds into a Type-II regular tournament
on `2 * Nat.card V + 1` vertices. -/
theorem exists_embedding_isTypeIIRegularTournament_of_finite {V : Type u} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) :
    ∃ (W : Type u) (_ : Fintype W) (R : Digraph W),
      R.IsTypeIIRegularTournament ∧ Fintype.card W = 2 * Nat.card V + 1 ∧
        Nonempty (D.Embedding R) := by
  cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using exists_embedding_isTypeIIRegularTournament hD

end TypeIICofinality

/-! ### 2. Combined Cofinality Main Theorems -/

section MainCofinalityTheorems

/-- Both Type-I and Type-II regular tournaments are cofinal in the class of finite tournaments,
each realized on `2 * Fintype.card V + 1` vertices. -/
theorem cofinal_typeI_and_typeII_regularTournaments {V : Type u} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) :
    (∃ (W₁ : Type u) (_ : Fintype W₁) (R₁ : Digraph W₁),
        R₁.IsTypeIRegularTournament ∧ Fintype.card W₁ = 2 * Fintype.card V + 1 ∧
          Nonempty (D.Embedding R₁)) ∧
      (∃ (W₂ : Type u) (_ : Fintype W₂) (R₂ : Digraph W₂),
        R₂.IsTypeIIRegularTournament ∧ Fintype.card W₂ = 2 * Fintype.card V + 1 ∧
          Nonempty (D.Embedding R₂)) :=
  ⟨exists_embedding_isTypeIRegularTournament hD,
    exists_embedding_isTypeIIRegularTournament hD⟩

/-- Combined cofinality theorem on `[Finite V]`: every finite tournament embeds into a regular
tournament, a Type-I regular tournament, and a Type-II regular tournament. -/
theorem cofinal_regular_typeI_typeII_tournaments {V : Type u} [Finite V] {D : Digraph V}
    (hD : D.IsTournament) :
    (∃ (W₀ : Type u) (_ : Fintype W₀) (R₀ : Digraph W₀),
        R₀.IsRegularTournament ∧ Nonempty (D.Embedding R₀)) ∧
      (∃ (W₁ : Type u) (_ : Fintype W₁) (R₁ : Digraph W₁),
        R₁.IsTypeIRegularTournament ∧ Nonempty (D.Embedding R₁)) ∧
      (∃ (W₂ : Type u) (_ : Fintype W₂) (R₂ : Digraph W₂),
        R₂.IsTypeIIRegularTournament ∧ Nonempty (D.Embedding R₂)) := by
  refine ⟨exists_embedding_regularTournament hD, ?_, ?_⟩
  · obtain ⟨W₁, hF₁, R₁, hR₁, _, hemb₁⟩ := exists_embedding_isTypeIRegularTournament_of_finite hD
    exact ⟨W₁, hF₁, R₁, hR₁, hemb₁⟩
  · obtain ⟨W₂, hF₂, R₂, hR₂, _, hemb₂⟩ := exists_embedding_isTypeIIRegularTournament_of_finite hD
    exact ⟨W₂, hF₂, R₂, hR₂, hemb₂⟩

end MainCofinalityTheorems

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Explicit `3 × 3` `{0, 1}`-matrix `J - I` with all row and column sums equal to `2`, realizing
the Type-II block construction for `cycTournamentFinThree`. -/
def typeIIWitnessCCycFinThree : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `Digraph.typeIIWitnessCCycFinThree`. -/
lemma typeIIWitnessCCycFinThree_def :
    typeIIWitnessCCycFinThree = Matrix.of fun i j : Fin 3 ↦ if i = j then 0 else 1 := rfl

@[simp, grind =] theorem typeIIWitnessCCycFinThree_apply (i j : Fin 3) :
    typeIIWitnessCCycFinThree i j = if i = j then 0 else 1 := rfl

/-- Explicit `7`-vertex Type-II regular tournament extending `cycTournamentFinThree` via
`typeIIWitnessCCycFinThree`. -/
theorem isTypeIIRegularTournament_typeIIBlockTournament_cycTournamentFinThree :
    (typeIIBlockTournament cycTournamentFinThree
        typeIIWitnessCCycFinThree).IsTypeIIRegularTournament ∧
      Fintype.card (Fin 3 ⊕ Fin 3 ⊕ Unit) = 7 ∧
      Nonempty (cycTournamentFinThree.Embedding
        (typeIIBlockTournament cycTournamentFinThree typeIIWitnessCCycFinThree)) := by
  have hC : ∀ i j, typeIIWitnessCCycFinThree i j = 0 ∨ typeIIWitnessCCycFinThree i j = 1 :=
    fun i j ↦ by
      rw [typeIIWitnessCCycFinThree_apply]
      split_ifs <;> simp
  have hout (i : Fin 3) : cycTournamentFinThree.outDegree i = 1 := by
    have hmul := isRegularTournament_cycTournamentFinThree.two_mul_outDegree i
    rw [Fintype.card_fin] at hmul
    omega
  refine ⟨(isTournament_cycTournamentFinThree.typeIIBlockTournament_isTypeIIRegularTournament_iff
      hC).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_,
    ⟨cycTournamentFinThree.typeIIBlockTournamentEmbedding typeIIWitnessCCycFinThree⟩⟩
  · rw [Fintype.card_fin, hout i]
    simp only [typeIIWitnessCCycFinThree_apply]
    fin_cases i <;> decide
  · rw [Fintype.card_fin, hout j]
    simp only [typeIIWitnessCCycFinThree_apply]
    fin_cases j <;> decide
  · simp [Fintype.card_sum]

/-- Explicit `7`-vertex Type-II regular tournament extending the non-regular transitive tournament
`ofLinearOrder (Fin 3)` via `typeIIWitnessCFinThree`. -/
theorem isTypeIIRegularTournament_ofLinearOrder_fin3_witness :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsRegularTournament ∧
      (typeIIBlockTournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
        typeIIWitnessCFinThree).IsTypeIIRegularTournament ∧
      Fintype.card (Fin 3 ⊕ Fin 3 ⊕ Unit) = 7 ∧
      Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding
        (typeIIBlockTournament (ofLinearOrder (inferInstance : LinearOrder (Fin 3)))
          typeIIWitnessCFinThree)) :=
  ⟨not_isRegularTournament_ofLinearOrder_fin3,
    isTypeIIRegularTournament_typeIIBlockTournament_ofLinearOrder_fin3,
    by simp [Fintype.card_sum],
    ⟨(ofLinearOrder (inferInstance : LinearOrder (Fin 3))).typeIIBlockTournamentEmbedding
      typeIIWitnessCFinThree⟩⟩

/-- Non-transitive `4`-vertex tournament with score sequence `(1, 1, 2, 2)` and directed cycle
`0 → 1 → 2 → 0`. -/
def nontransFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1)

/-- Definitional unfolding of `Digraph.nontransFinFour`. -/
lemma nontransFinFour_def :
    nontransFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1)⟩ := rfl

@[simp, grind =] theorem nontransFinFour_adj (u v : Fin 4) :
    nontransFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) := .rfl

/-- Decidable adjacency instance for `nontransFinFour`. -/
instance instDecidableRelNontransFinFourAdj : DecidableRel nontransFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1)))

/-- `nontransFinFour` is a tournament on `Fin 4`. -/
theorem isTournament_nontransFinFour : nontransFinFour.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `nontransFinFour` is not transitive (`0 → 1 → 2` without `0 → 2`). -/
theorem not_isTrans_nontransFinFour : ¬ IsTrans (Fin 4) nontransFinFour.Adj := by
  intro htrans
  have h02 : nontransFinFour.Adj 0 2 := htrans.trans 0 1 2 (by decide) (by decide)
  revert h02
  decide

private lemma outDegree_nontransFinFour (i : Fin 4) :
    nontransFinFour.outDegree i = (![1, 1, 2, 2] : Fin 4 → ℕ) i := by
  have hfilter : nontransFinFour.outDegree i =
      #(Finset.univ.filter fun j : Fin 4 ↦ nontransFinFour.Adj i j) := by
    classical
    rw [outDegree_eq_card_filter]
  rw [hfilter]
  fin_cases i <;> decide

/-- `nontransFinFour` has score sequence `(1, 1, 2, 2)`. -/
theorem scoreSeq_nontransFinFour : nontransFinFour.scoreSeq = ![1, 1, 2, 2] := by
  let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  rw [nontransFinFour.scoreSeq_eq_incSort e]
  have hcomp : nontransFinFour.outDegree ∘ e =
      fun i : Fin (Fintype.card (Fin 4)) ↦ (![1, 1, 2, 2] : Fin 4 → ℕ) (e i) :=
    funext fun i ↦ outDegree_nontransFinFour (e i)
  rw [hcomp]
  have hmono4 : Monotone (![1, 1, 2, 2] : Fin 4 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmono : Monotone fun i : Fin (Fintype.card (Fin 4)) ↦
      (![1, 1, 2, 2] : Fin 4 → ℕ) (e i) := fun _ _ hij ↦ hmono4 hij
  rw [TauCeti.incSort_eq_self_of_monotone hmono]
  ext i
  rfl

/-- Explicit `4 × 4` `{0, 1}`-matrix with row sums and column sums `(3, 3, 2, 2)` realizing the
Type-II block construction for `nontransFinFour`. -/
def typeIIWitnessCFinFour : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ if (i.1 + j.1) % 2 = 0 ∨ i.1 + j.1 ≤ 2 then 1 else 0

/-- Definitional unfolding of `Digraph.typeIIWitnessCFinFour`. -/
lemma typeIIWitnessCFinFour_def :
    typeIIWitnessCFinFour =
      Matrix.of fun i j : Fin 4 ↦ if (i.1 + j.1) % 2 = 0 ∨ i.1 + j.1 ≤ 2 then 1 else 0 := rfl

@[simp, grind =] theorem typeIIWitnessCFinFour_apply (i j : Fin 4) :
    typeIIWitnessCFinFour i j = if (i.1 + j.1) % 2 = 0 ∨ i.1 + j.1 ≤ 2 then 1 else 0 := rfl

/-- Explicit `9`-vertex Type-II regular tournament extending `nontransFinFour` via
`typeIIWitnessCFinFour`. -/
theorem isTypeIIRegularTournament_typeIIBlockTournament_nontransFinFour :
    (typeIIBlockTournament nontransFinFour typeIIWitnessCFinFour).IsTypeIIRegularTournament ∧
      Fintype.card (Fin 4 ⊕ Fin 4 ⊕ Unit) = 9 ∧
      Nonempty (nontransFinFour.Embedding
        (typeIIBlockTournament nontransFinFour typeIIWitnessCFinFour)) := by
  have hC : ∀ i j, typeIIWitnessCFinFour i j = 0 ∨ typeIIWitnessCFinFour i j = 1 :=
    fun i j ↦ by
      rw [typeIIWitnessCFinFour_apply]
      split_ifs <;> simp
  refine ⟨(isTournament_nontransFinFour.typeIIBlockTournament_isTypeIIRegularTournament_iff
      hC).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_,
    ⟨nontransFinFour.typeIIBlockTournamentEmbedding typeIIWitnessCFinFour⟩⟩
  · rw [Fintype.card_fin, outDegree_nontransFinFour i]
    simp only [typeIIWitnessCFinFour_apply]
    fin_cases i <;> decide
  · rw [Fintype.card_fin, outDegree_nontransFinFour j]
    simp only [typeIIWitnessCFinFour_apply]
    fin_cases j <;> decide
  · simp [Fintype.card_sum]

/-- Witness that the non-transitive `4`-vertex tournament `nontransFinFour` with score sequence
`(1, 1, 2, 2)` embeds into a `9`-vertex Type-II regular tournament. -/
theorem exists_embedding_fin9_typeIIRegular_nontransFinFour :
    nontransFinFour.IsTournament ∧
      ¬ IsTrans (Fin 4) nontransFinFour.Adj ∧
      nontransFinFour.scoreSeq = ![1, 1, 2, 2] ∧
      ∃ (W : Type) (_ : Fintype W) (R : Digraph W),
        R.IsTypeIIRegularTournament ∧ Fintype.card W = 9 ∧
          Nonempty (nontransFinFour.Embedding R) :=
  ⟨isTournament_nontransFinFour, not_isTrans_nontransFinFour, scoreSeq_nontransFinFour,
    Fin 4 ⊕ Fin 4 ⊕ Unit, inferInstance,
    typeIIBlockTournament nontransFinFour typeIIWitnessCFinFour,
    isTypeIIRegularTournament_typeIIBlockTournament_nontransFinFour⟩

/-- Combined Section 1 cofinality witness on `cycTournamentFinThree`, producing `7`-vertex Type-I
and Type-II regular extensions alongside general regular cofinality. -/
theorem cofinal_witness_cycTournamentFinThree :
    (∃ (W₀ : Type) (_ : Fintype W₀) (R₀ : Digraph W₀),
        R₀.IsRegularTournament ∧ Nonempty (cycTournamentFinThree.Embedding R₀)) ∧
      (∃ (W₁ : Type) (_ : Fintype W₁) (R₁ : Digraph W₁),
        R₁.IsTypeIRegularTournament ∧ Fintype.card W₁ = 7 ∧
          Nonempty (cycTournamentFinThree.Embedding R₁)) ∧
      (∃ (W₂ : Type) (_ : Fintype W₂) (R₂ : Digraph W₂),
        R₂.IsTypeIIRegularTournament ∧ Fintype.card W₂ = 7 ∧
          Nonempty (cycTournamentFinThree.Embedding R₂)) := by
  have h12 := cofinal_typeI_and_typeII_regularTournaments isTournament_cycTournamentFinThree
  rw [Fintype.card_fin] at h12
  exact ⟨exists_embedding_regularTournament isTournament_cycTournamentFinThree, h12.1, h12.2⟩

/-- Combined Section 1 cofinality witness on `ofLinearOrder (Fin 3)`, producing `7`-vertex Type-I
and Type-II regular extensions alongside general regular cofinality. -/
theorem cofinal_witness_ofLinearOrder_fin3 :
    (∃ (W₀ : Type) (_ : Fintype W₀) (R₀ : Digraph W₀),
        R₀.IsRegularTournament ∧
          Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding R₀)) ∧
      (∃ (W₁ : Type) (_ : Fintype W₁) (R₁ : Digraph W₁),
        R₁.IsTypeIRegularTournament ∧ Fintype.card W₁ = 7 ∧
          Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding R₁)) ∧
      (∃ (W₂ : Type) (_ : Fintype W₂) (R₂ : Digraph W₂),
        R₂.IsTypeIIRegularTournament ∧ Fintype.card W₂ = 7 ∧
          Nonempty ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).Embedding R₂)) := by
  have hD : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsTournament :=
    isTournament_ofLinearOrder _
  have h12 := cofinal_typeI_and_typeII_regularTournaments hD
  rw [Fintype.card_fin] at h12
  exact ⟨exists_embedding_regularTournament hD, h12.1, h12.2⟩

end Witnesses

end Digraph
