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

public import Papers.arxiv_2606_30593.TriangularTensor
public import Papers.arxiv_2606_30593.DimensionCounts

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Parameterized Slice-Rank Bound for `3`-Sunflower-Free Families

This module formalizes Section 5.0 (`\eqref{eq:three-slice}`) and Section 5.2 of Ahmadi and
Norouzi (`arXiv:2606.30593`), establishing the
parameterized upper bound on the slice rank of the `1`-triangular sunflower tensor `T = P ⋅ E`
and the resulting bound on `3`-sunflower-free families `ℱ ⊆ 2^[n]`:

1. **Equality-filter expansion**: `eqCardIndicator_eq_sum` expresses `eqCardIndicator B C` as
   `∑ l ∈ Finset.range (n + 1), 1_{|B|=l} * 1_{|C|=l}` on `Finset (Fin n)`.
2. **Submodule-slicing helper**: `hasSliceRankLe_sum_mem_submodule` shows that any finite sum of
   products `u p (x i).1 * v p (fun j ↦ x j.1)` with `u p ∈ W` has slice rank at most
   `Module.finrank ℚ W`.
3. **Slice-rank upper bound (`sunflowerTriTensor_sliceRank_le`)**: partitioning monomials of
   `sunflowerP` according to `|I| ≤ rA`, `|I| > rA ∧ |J| ≤ rB`, and `|I| > rA ∧ |J| > rB`
   (which forces `|K| ≤ rC` when `n ≤ rA + rB + rC`) slices the three parts through
   `monomialSubspace ℚ n rA`, `layerSubspace ℚ n rB`, and `layerSubspace ℚ n rC`.
4. **Parameterized theorem (`thm_parameterized`)**: combining `cor_triangular_lower` with
   `sunflowerTriTensor_sliceRank_le` proves
   `ℱ.card ≤ monomialCount n rA + layerDim n rB + layerDim n rC`, instantiated at
   `n = 4, rA = 2, rB = 1, rC = 1` in `thm_parameterized_fin_four`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2606_30593

public section

open PaperLib

/-! ### 1. Equality-Filter and Monomial Expansion Helpers -/

/-- Expansion of the equality filter `eqCardIndicator B C = ∑_{l=0}^n 1_{|B|=l} 1_{|C|=l}` on
subsets of `Fin n`. -/
theorem eqCardIndicator_eq_sum (n : ℕ) (B C : Finset (Fin n)) :
    eqCardIndicator B C =
      ∑ l ∈ Finset.range (n + 1),
        (if B.card = l then (1 : ℚ) else 0) * (if C.card = l then 1 else 0) := by
  have hB : B.card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using B.card_le_univ))
  have hsum :
      (∑ l ∈ Finset.range (n + 1),
        (if B.card = l then (1 : ℚ) else 0) * (if C.card = l then 1 else 0)) =
        ∑ l ∈ Finset.range (n + 1),
          if l = B.card then (if C.card = B.card then (1 : ℚ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l = B.card
    · subst hl
      simp
    · have hne : B.card ≠ l := Ne.symm hl
      simp [hl, hne]
  rw [hsum, Finset.sum_ite_eq' (Finset.range (n + 1)) B.card _]
  simp only [hB, ↓reduceIte, eqCardIndicator_apply]
  by_cases hBC : B.card = C.card
  · simp [hBC]
  · simp [hBC, Ne.symm hBC]

private lemma indicator_mul_subsetMonomial_eq_layerMonomial {n l : ℕ}
    (S A : Finset (Fin n)) :
    (if A.card = l then (1 : ℚ) else 0) * Finset.subsetMonomial ℚ S A =
      layerMonomial ℚ n l S A := by
  rw [layerMonomial_apply, Finset.subsetMonomial_apply]
  split_ifs <;> simp

private def ptCoeff4 : Fin 4 → ℚ
  | 0 => 2
  | 1 => -1
  | 2 => -1
  | 3 => -1

private def ptTerm (a b c : ℚ) (s : Fin 4) : ℚ :=
  ptCoeff4 s * (if s = 1 then a else 1) * (if s = 2 then b else 1) *
    (if s = 3 then c else 1)

private lemma two_sub_eq_sum_ptTerm (a b c : ℚ) :
    2 - a - b - c = ∑ s : Fin 4, ptTerm a b c s := by
  simp only [Fin.sum_univ_four, ptTerm, ptCoeff4]
  norm_num
  ring

private def ptSupp (k : Fin 4) {n : ℕ} (φ : Fin n → Fin 4) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ φ i = k

private def ptCoeffProd {n : ℕ} (φ : Fin n → Fin 4) : ℚ :=
  ∏ i : Fin n, ptCoeff4 (φ i)

private lemma ptSupp_card_sum_le {n : ℕ} (φ : Fin n → Fin 4) :
    (ptSupp 1 φ).card + (ptSupp 2 φ).card + (ptSupp 3 φ).card ≤ n := by
  simp only [ptSupp, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ i : Fin n,
        ((if φ i = 1 then 1 else 0) + (if φ i = 2 then 1 else 0) +
          (if φ i = 3 then 1 else 0))
      ≤ ∑ _i : Fin n, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h1 : φ i = 1
        · simp [h1]
        · by_cases h2 : φ i = 2
          · simp [h2]
          · by_cases h3 : φ i = 3
            · simp [h3]
            · simp [h1, h2, h3]
    _ = n := by simp

private lemma prod_ite_eq_subsetMonomial {n : ℕ} (k : Fin 4) (φ : Fin n → Fin 4)
    (A : Finset (Fin n)) :
    (∏ i : Fin n, if φ i = k then (if i ∈ A then (1 : ℚ) else 0) else 1) =
      Finset.subsetMonomial ℚ (ptSupp k φ) A := by
  have hprod :
      (∏ i : Fin n, if φ i = k then (if i ∈ A then (1 : ℚ) else 0) else 1) =
        ∏ i ∈ ptSupp k φ, (if i ∈ A then (1 : ℚ) else 0) := by
    symm
    rw [ptSupp, Finset.prod_filter]
  rw [hprod, Finset.subsetMonomial_apply]
  by_cases hsub : ptSupp k φ ⊆ A
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
    exact Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hsub hi) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub]
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨i, hi, hiA⟩
    exact Finset.prod_eq_zero hi (ite_eq_right_iff.mpr fun h ↦ absurd h hiA)

private lemma sunflowerP_eq_sum_subsetMonomial {n : ℕ} (A B C : Finset (Fin n)) :
    sunflowerP A B C =
      ∑ φ : Fin n → Fin 4,
        ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
          Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
          Finset.subsetMonomial ℚ (ptSupp 3 φ) C := by
  rw [sunflowerP_apply]
  simp_rw [two_sub_eq_sum_ptTerm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [ptTerm, ptCoeffProd, ← prod_ite_eq_subsetMonomial, ← Finset.prod_mul_distrib]

/-! ### 2. Submodule-Slicing Helper (`\eqref{eq:three-slice}`) -/

private lemma hasSliceRankLe_sum_mem_submodule {α : Type*} {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (S : Finset α)
    (W : Submodule ℚ (Finset (Fin n) → ℚ)) (u : α → Finset (Fin n) → ℚ)
    (hu : ∀ p ∈ S, u p ∈ W) (i : Fin 3)
    (v : α → ((j : {j : Fin 3 // j ≠ i}) → ↥ℱ) → ℚ) :
    Function.HasSliceRankLe
        (fun x : Fin 3 → ↥ℱ ↦ ∑ p ∈ S, u p (x i).1 * v p (fun j ↦ x j.1))
      (Module.finrank ℚ W) := by
  classical
  let b := Module.finBasis ℚ W
  have hu_eq : ∀ (p : ↥S) (A : Finset (Fin n)),
      u p.1 A = ∑ k : Fin (Module.finrank ℚ W),
        b.repr ⟨u p.1, hu p.1 p.2⟩ k * (b k).1 A := by
    intro p A
    have hrep : (⟨u p.1, hu p.1 p.2⟩ : W) =
        ∑ k : Fin (Module.finrank ℚ W), b.repr ⟨u p.1, hu p.1 p.2⟩ k • b k :=
      (b.sum_repr ⟨u p.1, hu p.1 p.2⟩).symm
    have hval : u p.1 =
        ∑ k : Fin (Module.finrank ℚ W), b.repr ⟨u p.1, hu p.1 p.2⟩ k • (b k).1 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hrep
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hval A
  let T : Fin (Module.finrank ℚ W) → (Fin 3 → ↥ℱ) → ℚ := fun k x ↦
    (b k).1 (x i).1 *
      ∑ p ∈ S.attach, b.repr ⟨u p.1, hu p.1 p.2⟩ k * v p.1 (fun j ↦ x j.1)
  have hsum_eq :
      (fun x : Fin 3 → ↥ℱ ↦ ∑ p ∈ S, u p (x i).1 * v p (fun j ↦ x j.1)) =
        ∑ k : Fin (Module.finrank ℚ W), T k := by
    ext x
    rw [← Finset.sum_attach S fun p ↦ u p (x i).1 * v p (fun j ↦ x j.1)]
    calc ∑ p ∈ S.attach, u p.1 (x i).1 * v p.1 (fun j ↦ x j.1)
        = ∑ p ∈ S.attach,
            (∑ k : Fin (Module.finrank ℚ W),
              b.repr ⟨u p.1, hu p.1 p.2⟩ k * (b k).1 (x i).1) *
              v p.1 (fun j ↦ x j.1) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hu_eq p (x i).1]
      _ = ∑ p ∈ S.attach, ∑ k : Fin (Module.finrank ℚ W),
            (b k).1 (x i).1 *
              (b.repr ⟨u p.1, hu p.1 p.2⟩ k * v p.1 (fun j ↦ x j.1)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin (Module.finrank ℚ W), ∑ p ∈ S.attach,
            (b k).1 (x i).1 *
              (b.repr ⟨u p.1, hu p.1 p.2⟩ k * v p.1 (fun j ↦ x j.1)) :=
          Finset.sum_comm
      _ = ∑ k : Fin (Module.finrank ℚ W), T k x := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [T, Finset.mul_sum]
      _ = (∑ k : Fin (Module.finrank ℚ W), T k) x := by
          simp only [Finset.sum_apply]
  have hslice : ∀ k : Fin (Module.finrank ℚ W), Function.HasSliceRankLe (T k) 1 := fun k ↦
    Function.IsModeSlice.hasSliceRankLe_one (i := i)
      ⟨fun A ↦ (b k).1 A.1,
       fun xrest ↦ ∑ p ∈ S.attach, b.repr ⟨u p.1, hu p.1 p.2⟩ k * v p.1 xrest,
       fun _ ↦ rfl⟩
  rw [hsum_eq]
  have hle :=
    Function.hasSliceRankLe_sum (Finset.univ : Finset (Fin (Module.finrank ℚ W)))
      fun k _ ↦ hslice k
  simpa using hle

/-! ### 3. Parameterized Slice-Rank Upper Bound -/

/-- **Slice-rank upper bound for `sunflowerTriTensor`**: for integers `rA, rB, rC` satisfying
`2 * rB ≤ n`, `2 * rC ≤ n`, and `n ≤ rA + rB + rC`, the `1`-triangular tensor
`sunflowerTriTensor` restricted to `(↥ℱ)^3` has slice rank at most
`monomialCount n rA + layerDim n rB + layerDim n rC`. -/
theorem sunflowerTriTensor_sliceRank_le {n rA rB rC : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hrB : 2 * rB ≤ n) (hrC : 2 * rC ≤ n) (hsum : n ≤ rA + rB + rC) :
    Function.sliceRank
        (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) ≤
      monomialCount n rA + layerDim n rB + layerDim n rC := by
  classical
  let Ω : Finset (Fin n → Fin 4) := Finset.univ
  let Ω₁ := Ω.filter fun φ ↦ (ptSupp 1 φ).card ≤ rA
  let Ω₂ := Ω.filter fun φ ↦ ¬ ((ptSupp 1 φ).card ≤ rA) ∧ (ptSupp 2 φ).card ≤ rB
  let Ω₃ := Ω.filter fun φ ↦ ¬ ((ptSupp 1 φ).card ≤ rA) ∧ ¬ ((ptSupp 2 φ).card ≤ rB)
  have hΩ₃_deg : ∀ φ ∈ Ω₃, (ptSupp 3 φ).card ≤ rC := fun φ hφ ↦ by
    have hcond := (Finset.mem_filter.mp hφ).2
    have htot := ptSupp_card_sum_le φ
    omega
  have hΩ_union : Ω = Ω₁ ∪ (Ω₂ ∪ Ω₃) := by
    ext φ
    simp only [Ω₁, Ω₂, Ω₃, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : (ptSupp 1 φ).card ≤ rA <;>
      by_cases h2 : (ptSupp 2 φ).card ≤ rB <;> simp [h1, h2]
  have hdisj₁ : Disjoint Ω₁ (Ω₂ ∪ Ω₃) := Finset.disjoint_left.mpr fun φ h1 h23 ↦ by
    have hle := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · exact (Finset.mem_filter.mp h2).2.1 hle
    · exact (Finset.mem_filter.mp h3).2.1 hle
  have hdisj₂₃ : Disjoint Ω₂ Ω₃ := Finset.disjoint_left.mpr fun φ h2 h3 ↦
    (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2.2
  let u₁ : (Fin n → Fin 4) → Finset (Fin n) → ℚ :=
    fun φ ↦ Finset.subsetMonomial ℚ (ptSupp 1 φ)
  let v₁ : (Fin n → Fin 4) → ((j : {j : Fin 3 // j ≠ 0}) → ↥ℱ) → ℚ := fun φ xrest ↦
    ptCoeffProd φ *
      Finset.subsetMonomial ℚ (ptSupp 2 φ) (xrest ⟨1, by decide⟩).1 *
      Finset.subsetMonomial ℚ (ptSupp 3 φ) (xrest ⟨2, by decide⟩).1 *
      eqCardIndicator (xrest ⟨1, by decide⟩).1 (xrest ⟨2, by decide⟩).1
  let T₁ : (Fin 3 → ↥ℱ) → ℚ := fun x ↦
    ∑ φ ∈ Ω₁, u₁ φ (x 0).1 * v₁ φ (fun j ↦ x j.1)
  let u₂ : (Fin n → Fin 4) × ℕ → Finset (Fin n) → ℚ :=
    fun p ↦ layerMonomial ℚ n p.2 (ptSupp 2 p.1)
  let v₂ : (Fin n → Fin 4) × ℕ → ((j : {j : Fin 3 // j ≠ 1}) → ↥ℱ) → ℚ := fun p xrest ↦
    ptCoeffProd p.1 *
      Finset.subsetMonomial ℚ (ptSupp 1 p.1) (xrest ⟨0, by decide⟩).1 *
      Finset.subsetMonomial ℚ (ptSupp 3 p.1) (xrest ⟨2, by decide⟩).1 *
      (if (xrest ⟨2, by decide⟩).1.card = p.2 then (1 : ℚ) else 0)
  let T₂ : (Fin 3 → ↥ℱ) → ℚ := fun x ↦
    ∑ p ∈ Ω₂ ×ˢ Finset.range (n + 1), u₂ p (x 1).1 * v₂ p (fun j ↦ x j.1)
  let u₃ : (Fin n → Fin 4) × ℕ → Finset (Fin n) → ℚ :=
    fun p ↦ layerMonomial ℚ n p.2 (ptSupp 3 p.1)
  let v₃ : (Fin n → Fin 4) × ℕ → ((j : {j : Fin 3 // j ≠ 2}) → ↥ℱ) → ℚ := fun p xrest ↦
    ptCoeffProd p.1 *
      Finset.subsetMonomial ℚ (ptSupp 1 p.1) (xrest ⟨0, by decide⟩).1 *
      Finset.subsetMonomial ℚ (ptSupp 2 p.1) (xrest ⟨1, by decide⟩).1 *
      (if (xrest ⟨1, by decide⟩).1.card = p.2 then (1 : ℚ) else 0)
  let T₃ : (Fin 3 → ↥ℱ) → ℚ := fun x ↦
    ∑ p ∈ Ω₃ ×ˢ Finset.range (n + 1), u₃ p (x 2).1 * v₃ p (fun j ↦ x j.1)
  have hu₁ : ∀ φ ∈ Ω₁, u₁ φ ∈ monomialSubspace ℚ n rA := fun φ hφ ↦
    subsetMonomial_mem_monomialSubspace (Finset.mem_filter.mp hφ).2
  have hu₂ : ∀ p ∈ Ω₂ ×ˢ Finset.range (n + 1), u₂ p ∈ layerSubspace ℚ n rB := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact layerMonomial_mem_layerSubspace (Nat.le_of_lt_succ (Finset.mem_range.mp hp2))
      (Finset.mem_filter.mp hp1).2.2
  have hu₃ : ∀ p ∈ Ω₃ ×ˢ Finset.range (n + 1), u₃ p ∈ layerSubspace ℚ n rC := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact layerMonomial_mem_layerSubspace (Nat.le_of_lt_succ (Finset.mem_range.mp hp2))
      (hΩ₃_deg p.1 hp1)
  have hT₁_sr : Function.HasSliceRankLe T₁ (monomialCount n rA) := by
    rw [← lemma_monomial_count ℚ n rA]
    exact hasSliceRankLe_sum_mem_submodule Ω₁ (monomialSubspace ℚ n rA) u₁ hu₁ 0 v₁
  have hT₂_sr : Function.HasSliceRankLe T₂ (layerDim n rB) := by
    rw [← lemma_layer_function_spaces ℚ hrB]
    exact hasSliceRankLe_sum_mem_submodule (Ω₂ ×ˢ Finset.range (n + 1))
      (layerSubspace ℚ n rB) u₂ hu₂ 1 v₂
  have hT₃_sr : Function.HasSliceRankLe T₃ (layerDim n rC) := by
    rw [← lemma_layer_function_spaces ℚ hrC]
    exact hasSliceRankLe_sum_mem_submodule (Ω₃ ×ˢ Finset.range (n + 1))
      (layerSubspace ℚ n rC) u₃ hu₃ 2 v₃
  have hT_eq :
      (fun x : Fin 3 → ↥ℱ ↦ sunflowerTriTensor (x 0).1 (x 1).1 (x 2).1) =
        T₁ + T₂ + T₃ := by
    ext x
    let A := (x 0).1
    let B := (x 1).1
    let C := (x 2).1
    have hsplit :
        sunflowerP A B C * eqCardIndicator B C =
          (∑ φ ∈ Ω₁,
            ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
              Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
              Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) +
          (∑ φ ∈ Ω₂,
            ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
              Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
              Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) +
          (∑ φ ∈ Ω₃,
            ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
              Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
              Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) := by
      rw [sunflowerP_eq_sum_subsetMonomial, Finset.sum_mul]
      change (∑ φ ∈ Ω, _) = _
      rw [hΩ_union, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂₃, ← add_assoc]
    have hpart₁ :
        (∑ φ ∈ Ω₁,
          ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
            Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
            Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) = T₁ x := by
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp only [u₁, v₁, A, B, C]
      ring
    have hpart₂ :
        (∑ φ ∈ Ω₂,
          ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
            Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
            Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) = T₂ x := by
      simp only [T₂, Finset.sum_product]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [eqCardIndicator_eq_sum n B C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [u₂, v₂, A, B, C]
      rw [← indicator_mul_subsetMonomial_eq_layerMonomial]
      ring
    have hpart₃ :
        (∑ φ ∈ Ω₃,
          ptCoeffProd φ * Finset.subsetMonomial ℚ (ptSupp 1 φ) A *
            Finset.subsetMonomial ℚ (ptSupp 2 φ) B *
            Finset.subsetMonomial ℚ (ptSupp 3 φ) C * eqCardIndicator B C) = T₃ x := by
      simp only [T₃, Finset.sum_product]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [eqCardIndicator_eq_sum n B C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [u₃, v₃, A, B, C]
      rw [← indicator_mul_subsetMonomial_eq_layerMonomial]
      ring
    rw [sunflowerTriTensor_apply]
    change sunflowerP A B C * eqCardIndicator B C = T₁ x + T₂ x + T₃ x
    rw [hsplit, hpart₁, hpart₂, hpart₃]
  rw [hT_eq]
  exact ((hT₁_sr.add hT₂_sr).add hT₃_sr).sliceRank_le

/-! ### 4. Parameterized Bound and `n = 4` Check -/

/-- **Parameterized slice-rank bound**: every `3`-sunflower-free
family `ℱ ⊆ 2^[n]` satisfies `ℱ.card ≤ monomialCount n rA + layerDim n rB + layerDim n rC`
whenever `2 * rB ≤ n`, `2 * rC ≤ n`, and `n ≤ rA + rB + rC`.

In `\label{thm:parameterized}` of `arXiv:2606.30593`, `rA ≤ n / 2` is assumed symmetrically,
while `lemma_monomial_count` holds for all `rA : ℕ` without needing `2 * rA ≤ n` (and later
choices such as `rA = n - 2 * (n / 3 - t)` also satisfy `2 * rA ≤ n` for large `n`). -/
theorem thm_parameterized {n rA rB rC : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.IsThreeSunflowerFree) (hrB : 2 * rB ≤ n) (hrC : 2 * rC ≤ n)
    (hsum : n ≤ rA + rB + rC) :
    ℱ.card ≤ monomialCount n rA + layerDim n rB + layerDim n rC :=
  (cor_triangular_lower hℱ).trans (sunflowerTriTensor_sliceRank_le ℱ hrB hrC hsum)

/-- Concrete specialization of `thm_parameterized` at `n = 4`, `rA = 2`, `rB = 1`, `rC = 1`:
any `3`-sunflower-free family `ℱ` on `Fin 4` satisfies `ℱ.card ≤ 39` (with
`monomialCount 4 2 + layerDim 4 1 + layerDim 4 1 = 39`). -/
theorem thm_parameterized_fin_four {ℱ : Finset (Finset (Fin 4))}
    (hℱ : ℱ.IsThreeSunflowerFree) :
    ℱ.card ≤ 39 := by
  have h := thm_parameterized (rA := 2) (rB := 1) (rC := 1) hℱ
    (by decide) (by decide) (by decide)
  have hval : monomialCount 4 2 + layerDim 4 1 + layerDim 4 1 = 39 := by
    rw [monomialCount_def, layerDim_def]
    decide
  exact h.trans_eq hval

end

end Papers.arxiv_2606_30593
