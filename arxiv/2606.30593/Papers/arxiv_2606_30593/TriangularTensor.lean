module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omran Ahmadi, Hassan Norouzi, "A Polynomial
   Improvement of Naslund--Sawin Bound for Sunflower-Free Families Using Triangular Tensors",
   arXiv:2606.30593, https://arxiv.org/abs/2606.30593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.PartitionRank.TriangularRank
public import Papers.arxiv_2606_30593.NaslundSawin

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Triangular Tensors and the `1`-Triangular Sunflower Tensor

This module formalizes Sections 2 and 4 of Ahmadi and Norouzi (`arXiv:2606.30593`):

1. **Section 2 slice-rank lemmas and `k = 1` counterexample**:
   paper-facing bridges for Tao's diagonal tensor lemma (`diagonalTensor_sliceRank_eq_card`),
   the Tao–Sawin cover lemma (`tao_cover_lemma`), and the `i`-triangular slice-rank theorem
   (`triangularTensor_sliceRank_eq_card`), plus `diagonalTensor_sliceRank_counterexample_one`
   witnessing that `k ≥ 2` is necessary in Lemma `\label{diagonalTensor}`.
2. **Size-respecting total orders**:
   `sizeOrder`, extending any tie-breaking order `tie` on `Finset α` to order sets by increasing
   cardinality, and a concrete instantiation `defaultSizeOrder n` via `defaultTieOrder n`.
3. **Equality filter and `1`-triangular sunflower tensor**:
   `eqCardIndicator B C = 1_{|B| = |C|}` and
   `sunflowerTriTensor A B C = sunflowerP A B C * eqCardIndicator B C`.
4. **Triangularity and slice-rank lower bound**:
   `isTriangularAt_sunflowerTriTensor`, `prop_triangularity`,
   `isTriangularAt_sunflowerTriTensor_default`, and `cor_triangular_lower`, along with the
   non-vacuity witness `sunflowerTriWitness_nonvacuity` on `Fin 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2606_30593

public section

open PaperLib

/-! ### 1. Section 2 Slice-Rank Bridges and `k = 1` Counterexample -/

/-- **Diagonal tensor slice-rank lemma** (Tao): for `2 ≤ Fintype.card ι`, every diagonal tensor
`T : (ι → A) → F` over a field `F` on a finite alphabet `A` satisfies
`Function.sliceRank T = Fintype.card A`. -/
theorem diagonalTensor_sliceRank_eq_card
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [Field F]
    {T : (ι → A) → F} (hT : Function.IsDiagonalTensor T) :
    Function.sliceRank T = Fintype.card A :=
  hT.sliceRank_eq_card hι

/-- Counterexample showing that `2 ≤ Fintype.card ι` cannot be omitted in Tao's diagonal
slice-rank lemma: `Function.constOneWitness12` on `Fin 1 → Fin 2 → ℚ` is diagonal with nonzero
diagonal entries, yet `Function.sliceRank Function.constOneWitness12 < Fintype.card (Fin 2)`. -/
theorem diagonalTensor_sliceRank_counterexample_one :
    Function.IsDiagonalTensor Function.constOneWitness12 ∧
      (∀ a : Fin 2, Function.constOneWitness12 (fun _ ↦ a) ≠ 0) ∧
      Function.sliceRank Function.constOneWitness12 < Fintype.card (Fin 2) := by
  refine ⟨⟨fun _ ↦ ?_, fun x _ i j ↦ ?_⟩, fun _ ↦ ?_, ?_⟩
  · simp only [Function.constOneWitness12_apply, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [Subsingleton.elim i j]
  · simp only [Function.constOneWitness12_apply, ne_eq, one_ne_zero, not_false_eq_true]
  · simp only [Function.sliceRank_constOneWitness12, Fintype.card_fin]
    decide

/-- **Tao–Sawin cover lemma**: for finite linearly ordered alphabets `A i` and nonempty finite
mode set `ι`, `Function.sliceRank T` is bounded below by the minimum sum of coordinate projection
sizes over coverings of `Function.maximalSupport T`. -/
theorem tao_cover_lemma
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Finite (A i)] [∀ i, LinearOrder (A i)]
    {F : Type*} [Field F] (T : ((i : ι) → A i) → F) :
    sInf {n : ℕ | ∃ Γ : ι → Set ((i : ι) → A i),
      Function.maximalSupport T = ⋃ j, Γ j ∧
        n = ∑ j : ι, Set.ncard ((fun x ↦ x j) '' Γ j)} ≤ Function.sliceRank T :=
  Function.sInf_cover_card_le_sliceRank T

/-- **Triangular tensor slice-rank lemma**: for `2 ≤ Fintype.card ι`, every `i`-triangular tensor
`T : (ι → A) → F` over a field `F` on a finite linearly ordered alphabet `A` with nonzero diagonal
entries has `Function.sliceRank T = Fintype.card A`. -/
theorem triangularTensor_sliceRank_eq_card
    {ι A F : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) [Fintype A] [LinearOrder A]
    [Field F] (i : ι) {T : (ι → A) → F} (hdiag : ∀ a : A, T (fun _ ↦ a) ≠ 0)
    (htri : Function.IsTriangularAt i T) :
    Function.sliceRank T = Fintype.card A :=
  htri.sliceRank_eq_card hι i hdiag

/-! ### 2. Size-Respecting Total Orders -/

/-- Given a tie-breaking linear order `tie` on `Finset α`, `sizeOrder tie` orders finite sets by
increasing cardinality and breaks ties using `tie`. -/
@[instance_reducible]
noncomputable def sizeOrder {α : Type*} (tie : LinearOrder (Finset α)) :
    LinearOrder (Finset α) :=
  @LinearOrder.lift' (Finset α) (Lex (ℕ × Finset α))
    (@Prod.Lex.instLinearOrder ℕ (Finset α) _ tie)
    (fun S : Finset α ↦ toLex (S.card, S)) fun A B h ↦ by
      have hpair : (A.card, A) = (B.card, B) := (Equiv.apply_eq_iff_eq toLex).mp h
      exact congrArg Prod.snd hpair

/-- Order comparison characterization for `sizeOrder tie`. -/
theorem sizeOrder_le_iff {α : Type*} (tie : LinearOrder (Finset α)) (A B : Finset α) :
    (sizeOrder tie).le A B ↔ A.card < B.card ∨ (A.card = B.card ∧ tie.le A B) := by
  unfold sizeOrder
  exact @Prod.Lex.le_iff ℕ (Finset α) _ tie.toLE (toLex (A.card, A)) (toLex (B.card, B))

/-- Every relation `(sizeOrder tie).le A B` implies `A.card ≤ B.card`. -/
theorem sizeOrder_card_le {α : Type*} (tie : LinearOrder (Finset α)) {A B : Finset α}
    (h : (sizeOrder tie).le A B) : A.card ≤ B.card := by
  rcases (sizeOrder_le_iff tie A B).mp h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private def binaryWeight {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ (i : ℕ)

private theorem sum_range_two_pow_lt (m : ℕ) :
    ∑ i ∈ Finset.range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem binaryWeight_ne_of_max {n : ℕ} {A B : Finset (Fin n)} {m : Fin n}
    (hmA : m ∈ A) (hmB : m ∉ B) (hagree : ∀ i : Fin n, m < i → (i ∈ A ↔ i ∈ B)) :
    binaryWeight A ≠ binaryWeight B := by
  classical
  have hsplit : ∀ S : Finset (Fin n),
      binaryWeight S =
        (∑ i ∈ S.filter (fun i ↦ i ≤ m), 2 ^ (i : ℕ)) +
          (∑ i ∈ S.filter (fun i ↦ m < i), 2 ^ (i : ℕ)) := by
    intro S
    simp only [binaryWeight]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i ↦ i ≤ m)]
    congr 2
    ext i
    simp [not_le]
  have hhi : A.filter (fun i ↦ m < i) = B.filter (fun i ↦ m < i) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiA, him⟩ ↦ ⟨(hagree i him).mp hiA, him⟩,
      fun ⟨hiB, him⟩ ↦ ⟨(hagree i him).mpr hiB, him⟩⟩
  have hlo_A : 2 ^ (m : ℕ) ≤ ∑ i ∈ A.filter (fun i ↦ i ≤ m), 2 ^ (i : ℕ) :=
    Finset.single_le_sum (f := fun i : Fin n ↦ 2 ^ (i : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hmA, le_rfl⟩)
  have hlo_B : ∑ i ∈ B.filter (fun i ↦ i ≤ m), 2 ^ (i : ℕ) < 2 ^ (m : ℕ) := by
    have himg : ∑ i ∈ B.filter (fun i ↦ i ≤ m), 2 ^ (i : ℕ) =
        ∑ k ∈ (B.filter (fun i ↦ i ≤ m)).image Fin.val, 2 ^ k := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Fin.ext hab
    have hsub : (B.filter (fun i ↦ i ≤ m)).image Fin.val ⊆ Finset.range (m : ℕ) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hiB, him⟩ := Finset.mem_filter.mp hi
      have hine : i ≠ m := fun hEq ↦ hmB (hEq ▸ hiB)
      exact Finset.mem_range.mpr (lt_of_le_of_ne him (fun hval ↦ hine (Fin.ext hval)))
    calc ∑ i ∈ B.filter (fun i ↦ i ≤ m), 2 ^ (i : ℕ)
        = ∑ k ∈ (B.filter (fun i ↦ i ≤ m)).image Fin.val, 2 ^ k := himg
      _ ≤ ∑ k ∈ Finset.range (m : ℕ), 2 ^ k := Finset.sum_le_sum_of_subset hsub
      _ < 2 ^ (m : ℕ) := sum_range_two_pow_lt (m : ℕ)
  intro hEq
  rw [hsplit A, hsplit B, hhi] at hEq
  omega

private theorem binaryWeight_injective {n : ℕ} :
    Function.Injective (binaryWeight : Finset (Fin n) → ℕ) := by
  classical
  intro A B hEq
  by_contra hne
  let D : Finset (Fin n) := (A \ B) ∪ (B \ A)
  have hD : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext i
    have hi : i ∉ D := hemp ▸ Finset.notMem_empty i
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hi
    exact ⟨hi.1, hi.2⟩
  let m : Fin n := D.max' hD
  have hmD : m ∈ D := Finset.max'_mem D hD
  have hagree : ∀ i : Fin n, m < i → (i ∈ A ↔ i ∈ B) := by
    intro i him
    have hiD : i ∉ D := fun hiD ↦ not_lt_of_ge (Finset.le_max' D i hiD) him
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hiD
    exact ⟨hiD.1, hiD.2⟩
  rcases Finset.mem_union.mp hmD with hmAB | hmBA
  · obtain ⟨hmA, hmB⟩ := Finset.mem_sdiff.mp hmAB
    exact binaryWeight_ne_of_max hmA hmB hagree hEq
  · obtain ⟨hmB, hmA⟩ := Finset.mem_sdiff.mp hmBA
    exact binaryWeight_ne_of_max hmB hmA (fun i hi ↦ (hagree i hi).symm) hEq.symm

/-- Concrete binary-weight tie-breaking linear order on `Finset (Fin n)`. -/
@[instance_reducible]
noncomputable def defaultTieOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' binaryWeight binaryWeight_injective

/-- Concrete size-respecting linear order on `Finset (Fin n)` using `defaultTieOrder n` to break
ties among sets of equal cardinality. -/
@[instance_reducible]
noncomputable def defaultSizeOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  sizeOrder (defaultTieOrder n)

/-- Definitional equation for `defaultSizeOrder`. -/
theorem defaultSizeOrder_def (n : ℕ) :
    defaultSizeOrder n = sizeOrder (defaultTieOrder n) := by
  rfl

/-- `defaultSizeOrder n` respects set cardinality. -/
theorem defaultSizeOrder_card_le {n : ℕ} {A B : Finset (Fin n)}
    (h : (defaultSizeOrder n).le A B) : A.card ≤ B.card :=
  sizeOrder_card_le (defaultTieOrder n) h

/-! ### 3. Equality Filter and `1`-Triangular Sunflower Tensor -/

/-- Equality filter `E(B, C) = 1_{|B| = |C|}` over `ℚ`. -/
def eqCardIndicator {α : Type*} (B C : Finset α) : ℚ :=
  if B.card = C.card then 1 else 0

/-- Unapplied definitional equality for `eqCardIndicator`. -/
theorem eqCardIndicator_def {α : Type*} :
    (eqCardIndicator : Finset α → Finset α → ℚ) =
      fun B C ↦ if B.card = C.card then 1 else 0 := by
  rfl

/-- Evaluation formula for `eqCardIndicator`. -/
@[simp]
theorem eqCardIndicator_apply {α : Type*} (B C : Finset α) :
    eqCardIndicator B C = if B.card = C.card then 1 else 0 := by
  rfl

/-- The `1`-triangular sunflower `3`-tensor `T(A, B, C) = P(A, B, C) E(B, C)` over `ℚ`. -/
def sunflowerTriTensor {n : ℕ} (A B C : Finset (Fin n)) : ℚ :=
  sunflowerP A B C * eqCardIndicator B C

/-- Unapplied definitional equality for `sunflowerTriTensor`. -/
theorem sunflowerTriTensor_def {n : ℕ} :
    (sunflowerTriTensor : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℚ) =
      fun A B C ↦ sunflowerP A B C * eqCardIndicator B C := by
  rfl

/-- Evaluation formula for `sunflowerTriTensor`. -/
@[simp]
theorem sunflowerTriTensor_apply {n : ℕ} (A B C : Finset (Fin n)) :
    sunflowerTriTensor A B C = sunflowerP A B C * eqCardIndicator B C := by
  rfl

/-- Every diagonal entry `sunflowerTriTensor A A A` is nonzero over `ℚ`. -/
theorem sunflowerTriTensor_self_ne_zero {n : ℕ} (A : Finset (Fin n)) :
    sunflowerTriTensor A A A ≠ 0 := by
  simp only [sunflowerTriTensor_apply, eqCardIndicator_apply, ↓reduceIte, mul_one]
  exact sunflowerP_self_ne_zero A

/-! ### 4. Triangularity and Slice-Rank Lower Bound -/

/-- Restriction of a linear order `ord` on `Finset (Fin n)` to the subtype `↥ℱ`. -/
@[instance_reducible]
noncomputable def subtypeSizeOrder {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (ord : LinearOrder (Finset (Fin n))) : LinearOrder ↥ℱ :=
  @LinearOrder.lift' ↥ℱ (Finset (Fin n)) ord Subtype.val Subtype.coe_injective

/-- Comparison characterization for `subtypeSizeOrder ℱ ord`. -/
theorem subtypeSizeOrder_le_iff {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (ord : LinearOrder (Finset (Fin n))) (A B : ↥ℱ) :
    (subtypeSizeOrder ℱ ord).le A B ↔ ord.le A.1 B.1 := by
  unfold subtypeSizeOrder
  rfl

/-- For any `3`-sunflower-free family `ℱ` and any cardinality-respecting linear order `ord` on
`Finset (Fin n)`, `sunflowerTriTensor` restricted to `(↥ℱ)^3` is `0`-triangular (1st mode). -/
theorem isTriangularAt_sunflowerTriTensor {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) (ord : LinearOrder (Finset (Fin n)))
    (hcard : ∀ A B : Finset (Fin n), ord.le A B → A.card ≤ B.card) :
    @Function.IsTriangularAt (Fin 3) ↥ℱ ℚ (subtypeSizeOrder ℱ ord).toLE _ 0
      (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) := by
  rw [@Function.isTriangularAt_iff (Fin 3) ↥ℱ ℚ (subtypeSizeOrder ℱ ord).toLE]
  rintro x hle ⟨a, b, hab⟩
  have hAB_card : (x 0).1.card ≤ (x 1).1.card :=
    hcard _ _ ((subtypeSizeOrder_le_iff ℱ ord (x 0) (x 1)).mp (hle 1))
  have hAC_card : (x 0).1.card ≤ (x 2).1.card :=
    hcard _ _ ((subtypeSizeOrder_le_iff ℱ ord (x 0) (x 2)).mp (hle 2))
  let A := (x 0).1
  let B := (x 1).1
  let C := (x 2).1
  change sunflowerTriTensor A B C = 0
  by_cases hAB : A = B
  · by_cases hAC : A = C
    · exfalso
      have hx01 : x 0 = x 1 := Subtype.ext hAB
      have hx02 : x 0 = x 2 := Subtype.ext hAC
      fin_cases a <;> fin_cases b <;> exact hab (by simp_all)
    · by_cases hcardBC : B.card = C.card
      · simp only [sunflowerTriTensor_apply, eqCardIndicator_apply, hcardBC, ↓reduceIte, mul_one]
        by_contra hp
        have hinter := (sunflowerP_ne_zero_iff_inter A B C).mp hp
        have hAC_sub : A ⊆ C := by
          apply Finset.inter_eq_left.mp
          rw [← hinter.1, ← hAB, Finset.inter_self]
        have hCA_card : C.card ≤ A.card := by
          rw [← hcardBC, ← hAB]
        exact hAC (Finset.eq_of_subset_of_card_le hAC_sub hCA_card)
      · simp [sunflowerTriTensor_apply, eqCardIndicator_apply, hcardBC]
  · by_cases hAC : A = C
    · by_cases hcardBC : B.card = C.card
      · simp only [sunflowerTriTensor_apply, eqCardIndicator_apply, hcardBC, ↓reduceIte, mul_one]
        by_contra hp
        have hinter := (sunflowerP_ne_zero_iff_inter A B C).mp hp
        have hAB_sub : A ⊆ B := by
          apply Finset.inter_eq_left.mp
          rw [hinter.1, ← hAC, Finset.inter_self]
        have hBA_card : B.card ≤ A.card := by
          rw [hcardBC, ← hAC]
        exact hAB (Finset.eq_of_subset_of_card_le hAB_sub hBA_card)
      · simp [sunflowerTriTensor_apply, eqCardIndicator_apply, hcardBC]
    · by_cases hBC : B = C
      · rw [sunflowerTriTensor_apply]
        suffices sunflowerP A B C = 0 by rw [this, zero_mul]
        by_contra hp
        have hinter := (sunflowerP_ne_zero_iff_inter A B C).mp hp
        have hBA_sub : B ⊆ A := by
          apply Finset.inter_eq_right.mp
          rw [hinter.2, ← hBC, Finset.inter_self]
        exact hAB (Finset.eq_of_subset_of_card_le hBA_sub hAB_card).symm
      · rw [sunflowerTriTensor_apply,
          sunflowerP_eq_zero_of_pairwise_ne hℱ (x 0).2 (x 1).2 (x 2).2 hAB hBC hAC, zero_mul]

/-- **Proposition `prop:triangularity`**: for any `3`-sunflower-free family `ℱ` and any
cardinality-respecting linear order `ord`, `sunflowerTriTensor` restricted to `(↥ℱ)^3` is
`0`-triangular (1st mode) with nonzero diagonal entries. -/
theorem prop_triangularity {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) (ord : LinearOrder (Finset (Fin n)))
    (hcard : ∀ A B : Finset (Fin n), ord.le A B → A.card ≤ B.card) :
    @Function.IsTriangularAt (Fin 3) ↥ℱ ℚ (subtypeSizeOrder ℱ ord).toLE _ 0
        (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) ∧
      (∀ A : ↥ℱ, sunflowerTriTensor A.1 A.1 A.1 ≠ 0) :=
  ⟨isTriangularAt_sunflowerTriTensor hℱ ord hcard, fun A ↦ sunflowerTriTensor_self_ne_zero A.1⟩

/-- Specialization of `isTriangularAt_sunflowerTriTensor` to `defaultSizeOrder n`. -/
theorem isTriangularAt_sunflowerTriTensor_default {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    @Function.IsTriangularAt (Fin 3) ↥ℱ ℚ (subtypeSizeOrder ℱ (defaultSizeOrder n)).toLE _ 0
      (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) :=
  isTriangularAt_sunflowerTriTensor hℱ (defaultSizeOrder n)
    (fun _ _ h ↦ defaultSizeOrder_card_le h)

/-- **Corollary `cor:triangular-lower`**: for every `3`-sunflower-free family `ℱ ⊆ 2^[n]`,
`ℱ.card ≤ Function.sliceRank T` where `T` is `sunflowerTriTensor` restricted to `(↥ℱ)^3`. -/
theorem cor_triangular_lower {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    ℱ.card ≤
      Function.sliceRank
        (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) := by
  have hsr :=
    @Function.IsTriangularAt.sliceRank_eq_card (Fin 3) ↥ℱ ℚ _ (by decide) _
      (subtypeSizeOrder ℱ (defaultSizeOrder n)) _ 0
      (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1)
      (fun A ↦ sunflowerTriTensor_self_ne_zero A.1)
      (isTriangularAt_sunflowerTriTensor_default hℱ)
  simpa [Fintype.card_coe] using hsr.ge

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

/-- Non-uniform `3`-sunflower-free family `{{0}, {1}, {0, 1}}` on `Fin 2`. -/
def sunflowerTriWitnessFamily : Finset (Finset (Fin 2)) :=
  {({0} : Finset (Fin 2)), {1}, {0, 1}}

/-- Definitional equation for `sunflowerTriWitnessFamily`. -/
theorem sunflowerTriWitnessFamily_def :
    sunflowerTriWitnessFamily =
      ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2))) := by
  rfl

/-- Concrete non-vacuity witness on `Fin 2`: `{{0}, {1}, {0, 1}}` is `3`-sunflower-free,
`sunflowerTriTensor` is `0`-triangular but not diagonal on it, and `3 ≤ sliceRank`. -/
theorem sunflowerTriWitness_nonvacuity :
    sunflowerTriWitnessFamily.IsThreeSunflowerFree ∧
      @Function.IsTriangularAt (Fin 3) ↥sunflowerTriWitnessFamily ℚ
        (subtypeSizeOrder sunflowerTriWitnessFamily (defaultSizeOrder 2)).toLE _ 0
        (fun x : Fin 3 → ↥sunflowerTriWitnessFamily ↦
          sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) ∧
      ¬ Function.IsDiagonalTensor
        (fun x : Fin 3 → ↥sunflowerTriWitnessFamily ↦
          sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) ∧
      sunflowerTriWitnessFamily.card ≤
        Function.sliceRank
          (fun x : Fin 3 → ↥sunflowerTriWitnessFamily ↦
            sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) := by
  have hfree : sunflowerTriWitnessFamily.IsThreeSunflowerFree := by
    rw [sunflowerTriWitnessFamily_def]
    exact Finset.isThreeSunflowerFree_finTwo_witness
  have htri :
      @Function.IsTriangularAt (Fin 3) ↥sunflowerTriWitnessFamily ℚ
        (subtypeSizeOrder sunflowerTriWitnessFamily (defaultSizeOrder 2)).toLE _ 0
        (fun x : Fin 3 → ↥sunflowerTriWitnessFamily ↦
          sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) :=
    isTriangularAt_sunflowerTriTensor_default hfree
  have hnotdiag :
      ¬ Function.IsDiagonalTensor
        (fun x : Fin 3 → ↥sunflowerTriWitnessFamily ↦
          sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) := by
    intro hdiag
    let A : ↥sunflowerTriWitnessFamily := ⟨{0, 1}, by simp [sunflowerTriWitnessFamily_def]⟩
    let B : ↥sunflowerTriWitnessFamily := ⟨{0}, by simp [sunflowerTriWitnessFamily_def]⟩
    have hPne : sunflowerP A.1 B.1 B.1 ≠ 0 :=
      sunflowerP_self_right_ne_zero (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})
    have hTne : sunflowerTriTensor A.1 B.1 B.1 ≠ 0 := by
      simp only [sunflowerTriTensor_apply, eqCardIndicator_apply, ↓reduceIte, mul_one]
      exact hPne
    have h01 := hdiag.2 ![A, B, B] (by simpa using hTne) 0 1
    have hval : ({0, 1} : Finset (Fin 2)) = {0} := congrArg Subtype.val h01
    exact absurd hval (by decide)
  exact ⟨hfree, htri, hnotdiag, cor_triangular_lower hfree⟩

end

end Papers.arxiv_2606_30593
