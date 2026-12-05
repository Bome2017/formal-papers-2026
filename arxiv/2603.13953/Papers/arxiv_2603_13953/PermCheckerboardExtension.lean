module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.PermLevelPartitionCard
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Adjacent Corner Covariances and Variance of `\widehat{X}_k`

This module proves the adjacent grid-corner cross-moments and all six pairwise corner covariances
of `X_k` across a grid cell `[i/k, (i+1)/k] × [j/k, (j+1)/k]`, establishes the exact variance
formula of Theorem 5.1 for the bilinear extension `\widehat{X}_k(u, v)` for all `2 ≤ k` and all
`(u, v) ∈ [0, 1]²`, and exhibits a non-grid non-vacuity witness at `k = 2`, proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».covariance_randomPermCopula_swap`: transposition symmetry of corner
  covariances under `π ↦ π⁻¹`.
* `Papers.«arxiv-2603.13953».expected_mul_randomPermCopula_right`: adjacent horizontal corner
  second cross-moment `\mathbb{E}[X_k(i/k, j/k) X_k((i+1)/k, j/k)]`.
* `Papers.«arxiv-2603.13953».covariance_randomPermCopula_right`,
  `Papers.«arxiv-2603.13953».covariance_randomPermCopula_up`,
  `Papers.«arxiv-2603.13953».covariance_randomPermCopula_up_right`,
  `Papers.«arxiv-2603.13953».covariance_randomPermCopula_right_up`,
  `Papers.«arxiv-2603.13953».covariance_randomPermCopula_diag`,
  `Papers.«arxiv-2603.13953».covariance_randomPermCopula_antiDiag`: all six pairwise corner
  covariances on a grid cell.
* `Papers.«arxiv-2603.13953».variance_randomPermCheckerboard`,
  `Papers.«arxiv-2603.13953».variance_randomPermCheckerboard_lt_one`,
  `Papers.«arxiv-2603.13953».expected_and_variance_randomPermCheckerboard`: Theorem 5.1
  expectation and variance formulas for `\widehat{X}_k(u, v)`.
* `Papers.«arxiv-2603.13953».variance_randomPermCheckerboard_two_nonGrid`: non-grid non-vacuity
  witness at `k = 2`, `u = v = 1 / 4`.

## Source correspondence

* Section 5, Theorem 5.1 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  adjacent corner cross-moments, corner covariances, and variance formula of Theorem 5.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function MeasureTheory ProbabilityTheory

/-! ### 1. Shared `L²`, Transposition Symmetry, and Five-Part Summation Helpers -/

section Helpers

private lemma memLp_permCopulaMeasure {k : ℕ} [NeZero k] (f : DiscreteCopula k → ℝ) :
    MemLp f 2 (permCopulaMeasure k) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_permCopulaMeasure fun C ↦ f C ^ 2)

private lemma discreteCopulaPerm_symm {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k))
    (p q : Fin (k + 1)) :
    discreteCopulaPerm k π.symm p q = discreteCopulaPerm k π q p := by
  simp only [discreteCopulaPerm_apply]
  congr 2
  refine Finset.card_bij (fun a _ ↦ π.symm a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨ha.2, by simpa using ha.1⟩
  · intro a₁ _ a₂ _ h
    exact π.symm.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨π b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb.2, by simpa using hb.1⟩,
      by simp⟩

private lemma integral_mul_randomPermCopula_swap {k : ℕ} [NeZero k]
    (p₁ q₁ p₂ q₂ : Fin (k + 1)) :
    ∫ C, randomPermCopula k (copulaGridPoint k p₁) (copulaGridPoint k q₁) C *
        randomPermCopula k (copulaGridPoint k p₂) (copulaGridPoint k q₂) C
        ∂permCopulaMeasure k =
      ∫ C, randomPermCopula k (copulaGridPoint k q₁) (copulaGridPoint k p₁) C *
        randomPermCopula k (copulaGridPoint k q₂) (copulaGridPoint k p₂) C
        ∂permCopulaMeasure k := by
  simp only [integral_permCopulaMeasure, randomPermCopula_copulaGridPoint]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun π ↦ ?_
  simp only [Equiv.inv_apply]
  change discreteCopulaPerm k π p₁ q₁ * discreteCopulaPerm k π p₂ q₂ =
    discreteCopulaPerm k π.symm q₁ p₁ * discreteCopulaPerm k π.symm q₂ p₂
  rw [discreteCopulaPerm_symm π q₁ p₁, discreteCopulaPerm_symm π q₂ p₂]

/-- **Transposition symmetry of corner covariances**: swapping grid coordinates preserves the
covariance of `X_k` because `π ↦ π⁻¹` is an involution on `Equiv.Perm (Fin k)`. -/
theorem covariance_randomPermCopula_swap {k : ℕ} [NeZero k]
    (p₁ q₁ p₂ q₂ : Fin (k + 1)) :
    covariance (randomPermCopula k (copulaGridPoint k p₁) (copulaGridPoint k q₁))
        (randomPermCopula k (copulaGridPoint k p₂) (copulaGridPoint k q₂))
        (permCopulaMeasure k) =
      covariance (randomPermCopula k (copulaGridPoint k q₁) (copulaGridPoint k p₁))
        (randomPermCopula k (copulaGridPoint k q₂) (copulaGridPoint k p₂))
        (permCopulaMeasure k) := by
  rw [covariance_eq_sub (memLp_permCopulaMeasure _) (memLp_permCopulaMeasure _),
    covariance_eq_sub (memLp_permCopulaMeasure _) (memLp_permCopulaMeasure _)]
  simp only [Pi.mul_apply, integral_mul_randomPermCopula_swap p₁ q₁ p₂ q₂,
    expected_randomPermCopula_copulaGridPoint]
  ring

private lemma discreteCopulaPerm_of_mem_permLevelSet {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    discreteCopulaPerm k π i.castSucc j.castSucc = (ℓ : ℝ) / k := by
  rw [discreteCopulaPerm_apply, Fin.val_castSucc, Fin.val_castSucc, mem_permLevelSet_iff.mp hπ]

private lemma sum_perm_fiberwise_real {k : ℕ} (i j : Fin k) (f : Equiv.Perm (Fin k) → ℝ) :
    ∑ π : Equiv.Perm (Fin k), f π =
      ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1), ∑ π ∈ permLevelSet k i j ℓ, f π := by
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card ∈
        Finset.range (min (i : ℕ) j + 1) := fun π _ ↦
    Finset.mem_range.mpr (by
      have q := quadrant_cards_of_mem_permLevelSet (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt)
        (π := π) (mem_permLevelSet_iff.mpr rfl)
      omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [permLevelSet_def]

private lemma sum_perm_via_fivePart {k : ℕ} (i j : Fin k) (f : Equiv.Perm (Fin k) → ℝ)
    (c₁ c₂ c₃ c₄ c₅ : ℕ → ℝ)
    (h₁ : ∀ ℓ, ∀ π ∈ permLevelPart1 k i j ℓ, f π = c₁ ℓ)
    (h₂ : ∀ ℓ, ∀ π ∈ permLevelPart2 k i j ℓ, f π = c₂ ℓ)
    (h₃ : ∀ ℓ, ∀ π ∈ permLevelPart3 k i j ℓ, f π = c₃ ℓ)
    (h₄ : ∀ ℓ, ∀ π ∈ permLevelPart4 k i j ℓ, f π = c₄ ℓ)
    (h₅ : ∀ ℓ, ∀ π ∈ permLevelPart5 k i j ℓ, f π = c₅ ℓ) :
    ∑ π : Equiv.Perm (Fin k), f π =
      ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
        (c₁ ℓ * (permLevelPart1 k i j ℓ).card + c₂ ℓ * (permLevelPart2 k i j ℓ).card +
          c₃ ℓ * (permLevelPart3 k i j ℓ).card + c₄ ℓ * (permLevelPart4 k i j ℓ).card +
          c₅ ℓ * (permLevelPart5 k i j ℓ).card) := by
  rw [sum_perm_fiberwise_real i j f]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    pairwiseDisjoint_permLevelPart k i j ℓ
  rw [← union_permLevelPart_eq,
    Finset.sum_union (by simp [d15, d25, d35, d45]),
    Finset.sum_union (by simp [d14, d24, d34]),
    Finset.sum_union (by simp [d13, d23]),
    Finset.sum_union d12,
    Finset.sum_congr rfl (h₁ ℓ), Finset.sum_congr rfl (h₂ ℓ),
    Finset.sum_congr rfl (h₃ ℓ), Finset.sum_congr rfl (h₄ ℓ),
    Finset.sum_congr rfl (h₅ ℓ)]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private lemma cast_card_permLevelPart_eq {k : ℕ} (i j : Fin k) (ℓ : ℕ) :
    let D : ℝ := ((k : ℝ) - i) * ((k : ℝ) - j)
    let L : ℝ := (permLevelSet k i j ℓ).card
    ((permLevelPart1 k i j ℓ).card : ℝ) = L * (((i : ℝ) - ℓ) * ((j : ℝ) - ℓ)) / D ∧
      ((permLevelPart2 k i j ℓ).card : ℝ) =
        L * (((j : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j)) / D ∧
      ((permLevelPart3 k i j ℓ).card : ℝ) =
        L * (((i : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j)) / D ∧
      ((permLevelPart4 k i j ℓ).card : ℝ) =
        L * (((k : ℝ) + ℓ - i - j) * ((k : ℝ) + ℓ - i - j - 1)) / D ∧
      ((permLevelPart5 k i j ℓ).card : ℝ) = L * ((k : ℝ) + ℓ - i - j) / D := by
  dsimp only
  by_cases hb : ℓ ≤ (i : ℕ) ∧ ℓ ≤ (j : ℕ) ∧ (i : ℕ) + j ≤ k + ℓ
  · obtain ⟨hℓi, hℓj, hij⟩ := hb
    have hki : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast i.isLt.ne')
    have hkj : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
    have hD : ((k : ℝ) - i) * ((k : ℝ) - j) ≠ 0 := mul_ne_zero hki hkj
    have hcast_ki : ((k - (i : ℕ) : ℕ) : ℝ) = (k : ℝ) - i :=
      Nat.cast_sub (Nat.le_of_lt i.isLt)
    have hcast_kj : ((k - (j : ℕ) : ℕ) : ℝ) = (k : ℝ) - j :=
      Nat.cast_sub (Nat.le_of_lt j.isLt)
    have hcast_il : (((i : ℕ) - ℓ : ℕ) : ℝ) = (i : ℝ) - ℓ := Nat.cast_sub hℓi
    have hcast_jl : (((j : ℕ) - ℓ : ℕ) : ℝ) = (j : ℝ) - ℓ := Nat.cast_sub hℓj
    have hcast_klij : ((k + ℓ - (i : ℕ) - j : ℕ) : ℝ) = (k : ℝ) + ℓ - i - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
    have hmul_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      cases n <;> simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eq_div_iff hD]
      have h := congrArg (Nat.cast (R := ℝ)) (card_permLevelPart1_mul_sub i j hℓi hℓj hij)
      simpa [hcast_ki, hcast_kj, hcast_il, hcast_jl] using h
    · rw [eq_div_iff hD]
      have h := congrArg (Nat.cast (R := ℝ)) (card_permLevelPart2_mul_sub i j hℓi hℓj hij)
      simpa [hcast_ki, hcast_kj, hcast_jl, hcast_klij] using h
    · rw [eq_div_iff hD]
      have h := congrArg (Nat.cast (R := ℝ)) (card_permLevelPart3_mul_sub i j hℓi hℓj hij)
      simpa [hcast_ki, hcast_kj, hcast_il, hcast_klij] using h
    · rw [eq_div_iff hD]
      have h := congrArg (Nat.cast (R := ℝ)) (card_permLevelPart4_mul_sub i j hℓi hℓj hij)
      simpa [hcast_ki, hcast_kj, hmul_pred, hcast_klij] using h
    · rw [eq_div_iff hD]
      have h := congrArg (Nat.cast (R := ℝ)) (card_permLevelPart5_mul_sub i j hℓi hℓj hij)
      simpa [hcast_ki, hcast_kj, hcast_klij] using h
  · have hemp : permLevelSet k i j ℓ = ∅ :=
      permLevelSet_eq_empty_of_not_bounds (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt) hb
    simp [permLevelPart1_def, permLevelPart2_def, permLevelPart3_def, permLevelPart4_def,
      permLevelPart5_def, hemp]

private lemma avg_permLevelSet_poly {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k)
    (a b c : ℝ) :
    (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
        ((permLevelSet k i j ℓ).card : ℝ) * (a * (ℓ : ℝ) ^ 2 + b * (ℓ : ℝ) + c) =
      a * ((i : ℝ) * j / k +
        (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / (k * ((k : ℝ) - 1))) +
      b * ((i : ℝ) * j / k) + c := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hS0 : (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
      ((permLevelSet k i j ℓ).card : ℝ) = 1 := by
    have hsum := sum_perm_fiberwise_real i j (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    rw [← hsum, inv_mul_cancel₀ hkf]
  have hS1 : (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
      ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) = (i : ℝ) * j / k := by
    have hsum := sum_perm_fiberwise_real i j
      (fun π ↦ discreteCopulaPerm k π i.castSucc j.castSucc)
    have hrew : ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
        ∑ π ∈ permLevelSet k i j ℓ, discreteCopulaPerm k π i.castSucc j.castSucc =
        (∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
          ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ)) / k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_congr rfl fun π hπ ↦ discreteCopulaPerm_of_mem_permLevelSet i j hπ,
        Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hE := expected_randomPermCopula_copulaGridPoint (k := k) i.castSucc j.castSucc
    rw [integral_permCopulaMeasure] at hE
    simp only [randomPermCopula_copulaGridPoint, coe_copulaGridPoint, Fin.val_castSucc] at hE
    rw [hsum, hrew] at hE
    have hE' := congrArg (fun x : ℝ ↦ x * k) hE
    calc (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
            ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ)
        = (k.factorial : ℝ)⁻¹ *
            ((∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
              ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ)) / k) * k := by
            rw [mul_assoc, div_mul_cancel₀ _ hk0]
      _ = ((i : ℝ) / k) * ((j : ℝ) / k) * k := hE'
      _ = (i : ℝ) * j / k := by field_simp [hk0]
  have hS2 : (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
      ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2 =
      (i : ℝ) * j / k +
        (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / (k * ((k : ℝ) - 1)) := by
    have hsum := sum_perm_fiberwise_real i j
      (fun π ↦ (discreteCopulaPerm k π i.castSucc j.castSucc) ^ 2)
    have hrew : ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
        ∑ π ∈ permLevelSet k i j ℓ, (discreteCopulaPerm k π i.castSucc j.castSucc) ^ 2 =
        (∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
          ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2) / (k : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_congr rfl fun π hπ ↦ by
            rw [discreteCopulaPerm_of_mem_permLevelSet i j hπ, div_pow],
        Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hM2 := secondMoment_randomPermCopula hk i.castSucc j.castSucc
    rw [integral_permCopulaMeasure] at hM2
    simp only [randomPermCopula_copulaGridPoint, Fin.val_castSucc] at hM2
    rw [hsum, hrew] at hM2
    have hM2' := congrArg (fun x : ℝ ↦ x * (k : ℝ) ^ 2) hM2
    calc (k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
            ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2
        = (k.factorial : ℝ)⁻¹ *
            ((∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
              ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2) / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 := by
            rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hk0)]
      _ = ((i : ℝ) * j / (k : ℝ) ^ 3 +
            (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / ((k : ℝ) ^ 3 * ((k : ℝ) - 1))) *
            (k : ℝ) ^ 2 := hM2'
      _ = (i : ℝ) * j / k +
            (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / (k * ((k : ℝ) - 1)) := by
            field_simp [hk0, hk1]
  have hsplit : ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
      ((permLevelSet k i j ℓ).card : ℝ) * (a * (ℓ : ℝ) ^ 2 + b * (ℓ : ℝ) + c) =
      a * (∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
          ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2) +
        b * (∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
          ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ)) +
        c * (∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
          ((permLevelSet k i j ℓ).card : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hsplit]
  calc (k.factorial : ℝ)⁻¹ * _
      = a * ((k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
            ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ) ^ 2) +
          b * ((k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
            ((permLevelSet k i j ℓ).card : ℝ) * (ℓ : ℝ)) +
          c * ((k.factorial : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (min (i : ℕ) j + 1),
            ((permLevelSet k i j ℓ).card : ℝ)) := by ring
    _ = _ := by rw [hS2, hS1, hS0, mul_one]

private lemma integral_via_fivePart {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k)
    (f : DiscreteCopula k → ℝ) (c₁ c₂ c₃ c₄ c₅ : ℕ → ℝ) (a b c : ℝ)
    (h₁ : ∀ ℓ, ∀ π ∈ permLevelPart1 k i j ℓ, f (discreteCopulaPerm k π) = c₁ ℓ)
    (h₂ : ∀ ℓ, ∀ π ∈ permLevelPart2 k i j ℓ, f (discreteCopulaPerm k π) = c₂ ℓ)
    (h₃ : ∀ ℓ, ∀ π ∈ permLevelPart3 k i j ℓ, f (discreteCopulaPerm k π) = c₃ ℓ)
    (h₄ : ∀ ℓ, ∀ π ∈ permLevelPart4 k i j ℓ, f (discreteCopulaPerm k π) = c₄ ℓ)
    (h₅ : ∀ ℓ, ∀ π ∈ permLevelPart5 k i j ℓ, f (discreteCopulaPerm k π) = c₅ ℓ)
    (hpoly : ∀ ℓ : ℕ,
      (c₁ ℓ * (((i : ℝ) - ℓ) * ((j : ℝ) - ℓ)) +
        c₂ ℓ * (((j : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j)) +
        c₃ ℓ * (((i : ℝ) - ℓ) * ((k : ℝ) + ℓ - i - j)) +
        c₄ ℓ * (((k : ℝ) + ℓ - i - j) * ((k : ℝ) + ℓ - i - j - 1)) +
        c₅ ℓ * ((k : ℝ) + ℓ - i - j)) / (((k : ℝ) - i) * ((k : ℝ) - j)) =
          a * (ℓ : ℝ) ^ 2 + b * (ℓ : ℝ) + c) :
    ∫ C, f C ∂permCopulaMeasure k =
      a * ((i : ℝ) * j / k +
        (i : ℝ) * ((i : ℝ) - 1) * j * ((j : ℝ) - 1) / (k * ((k : ℝ) - 1))) +
      b * ((i : ℝ) * j / k) + c := by
  rw [integral_permCopulaMeasure,
    sum_perm_via_fivePart i j (fun π ↦ f (discreteCopulaPerm k π)) c₁ c₂ c₃ c₄ c₅
      h₁ h₂ h₃ h₄ h₅, ← avg_permLevelSet_poly hk i j a b c]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := cast_card_permLevelPart_eq i j ℓ
  rw [hc1, hc2, hc3, hc4, hc5, ← hpoly ℓ]
  ring

end Helpers

/-! ### 2. Adjacent Corner Cross-Moments and All Six Pairwise Corner Covariances -/

section CornerCovariances

/-- **Adjacent horizontal corner cross-moment**:
`\mathbb{E}[X_k(i/k, j/k) X_k((i+1)/k, j/k)] = i j (k - i - 1 + i j) / (k³ (k - 1))`. -/
theorem expected_mul_randomPermCopula_right {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    ∫ C, randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C *
        randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C
        ∂permCopulaMeasure k =
      (i : ℝ) * j * ((k : ℝ) - i - 1 + i * j) / ((k : ℝ) ^ 3 * ((k : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hki : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast i.isLt.ne')
  have hkj : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  rw [integral_via_fivePart hk i j _
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    (((k : ℝ) - i - 1) / ((k : ℝ) ^ 2 * ((k : ℝ) - i)))
    ((j : ℝ) / ((k : ℝ) ^ 2 * ((k : ℝ) - i))) 0]
  · field_simp [hk0, hk1, hki]; ring
  · intro ℓ π hπ
    have hL := (mem_permLevelPart1_iff.mp hπ).1
    have hc := (mem_permLevelPart1_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.1]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart2_iff.mp hπ).1
    have hc := (mem_permLevelPart2_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.1]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart3_iff.mp hπ).1
    have hc := (mem_permLevelPart3_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.1]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart4_iff.mp hπ).1
    have hc := (mem_permLevelPart4_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.1]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart5_iff.mp hπ).1
    have hc := (mem_permLevelPart5_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.1]
  · intro ℓ
    push_cast
    field_simp [hk0, hki, hkj]
    ring

/-- **Bottom-edge corner covariance**:
`\mathrm{Cov}[X_k(i/k, j/k), X_k((i+1)/k, j/k)] = i j (k - i - 1) (k - j) / (k⁴ (k - 1))`. -/
theorem covariance_randomPermCopula_right {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (permCopulaMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j) / ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  rw [covariance_eq_sub (memLp_permCopulaMeasure _) (memLp_permCopulaMeasure _)]
  simp only [Pi.mul_apply, expected_mul_randomPermCopula_right hk i j,
    expected_randomPermCopula_copulaGridPoint, coe_copulaGridPoint,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hk0, hk1]
  ring

/-- Horizontal adjacent corner covariance for any vertical grid index `j : Fin (k + 1)`. -/
theorem covariance_randomPermCopula_right_of_fin {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (i : Fin k) (j : Fin (k + 1)) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j))
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j))
        (permCopulaMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j) / ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  refine Fin.lastCases ?_ (fun j' ↦ covariance_randomPermCopula_right hk i j') j
  have hconst : randomPermCopula k (copulaGridPoint k i.castSucc)
      (copulaGridPoint k (Fin.last k)) = fun _ ↦ (copulaGridPoint k i.castSucc : ℝ) := by
    ext C
    rw [randomPermCopula_copulaGridPoint, DiscreteCopula.one_right]
  rw [hconst, covariance_const_left]
  simp

/-- **Top-edge corner covariance**:
`\mathrm{Cov}[X_k(i/k, (j+1)/k), X_k((i+1)/k, (j+1)/k)]`. -/
theorem covariance_randomPermCopula_up_right {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (permCopulaMeasure k) =
      (i : ℝ) * ((j : ℝ) + 1) * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomPermCopula_right_of_fin hk i j.succ]
  simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- **Left-edge corner covariance**:
`\mathrm{Cov}[X_k(i/k, j/k), X_k(i/k, (j+1)/k)] = i j (k - i) (k - j - 1) / (k⁴ (k - 1))`. -/
theorem covariance_randomPermCopula_up {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (permCopulaMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i) * ((k : ℝ) - j - 1) / ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomPermCopula_swap, covariance_randomPermCopula_right hk j i]
  ring

/-- **Right-edge corner covariance**:
`\mathrm{Cov}[X_k((i+1)/k, j/k), X_k((i+1)/k, (j+1)/k)]`. -/
theorem covariance_randomPermCopula_right_up {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (permCopulaMeasure k) =
      ((i : ℝ) + 1) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) /
        ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  rw [covariance_randomPermCopula_swap, covariance_randomPermCopula_up_right hk j i]
  ring

/-- **Main-diagonal corner covariance**:
`\mathrm{Cov}[X_k(i/k, j/k), X_k((i+1)/k, (j+1)/k)] =`
`i j (k - i - 1) (k - j - 1) / (k⁴ (k - 1))`. -/
theorem covariance_randomPermCopula_diag {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc))
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ))
        (permCopulaMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) / ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hki : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast i.isLt.ne')
  have hkj : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  rw [covariance_eq_sub (memLp_permCopulaMeasure _) (memLp_permCopulaMeasure _)]
  simp only [Pi.mul_apply, expected_randomPermCopula_copulaGridPoint, coe_copulaGridPoint,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [integral_via_fivePart hk i j _
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 2 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    ((((k : ℝ) - i - 1) * ((k : ℝ) - j - 1)) / ((k : ℝ) ^ 2 * ((k : ℝ) - i) * ((k : ℝ) - j)))
    (((j : ℝ) * ((k : ℝ) - j) + (i : ℝ) * ((k : ℝ) - i) + ((k : ℝ) - i - j)) /
      ((k : ℝ) ^ 2 * ((k : ℝ) - i) * ((k : ℝ) - j))) 0]
  · field_simp [hk0, hk1, hki, hkj]; ring
  · intro ℓ π hπ
    have hL := (mem_permLevelPart1_iff.mp hπ).1
    have hc := (mem_permLevelPart1_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.2.2]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart2_iff.mp hπ).1
    have hc := (mem_permLevelPart2_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.2.2]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart3_iff.mp hπ).1
    have hc := (mem_permLevelPart3_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.2.2]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart4_iff.mp hπ).1
    have hc := (mem_permLevelPart4_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.2.2]
  · intro ℓ π hπ
    have hL := (mem_permLevelPart5_iff.mp hπ).1
    have hc := (mem_permLevelPart5_iff_corners i j hL).mp hπ
    simp [discreteCopulaPerm_of_mem_permLevelSet i j hL, hc.2.2]
  · intro ℓ
    push_cast
    field_simp [hk0, hki, hkj]
    ring

/-- **Anti-diagonal corner covariance**:
`\mathrm{Cov}[X_k((i+1)/k, j/k), X_k(i/k, (j+1)/k)] =`
`i j (k - i - 1) (k - j - 1) / (k⁴ (k - 1))`. -/
theorem covariance_randomPermCopula_antiDiag {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i j : Fin k) :
    covariance
        (randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc))
        (randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ))
        (permCopulaMeasure k) =
      (i : ℝ) * j * ((k : ℝ) - i - 1) * ((k : ℝ) - j - 1) / ((k : ℝ) ^ 4 * ((k : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  have hki : (k : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast i.isLt.ne')
  have hkj : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  rw [covariance_eq_sub (memLp_permCopulaMeasure _) (memLp_permCopulaMeasure _)]
  simp only [Pi.mul_apply, expected_randomPermCopula_copulaGridPoint, coe_copulaGridPoint,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [integral_via_fivePart hk i j _
    (fun ℓ ↦ (((ℓ + 1 : ℕ) : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ (((ℓ + 1 : ℕ) : ℝ) / k) * ((ℓ : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * (((ℓ + 1 : ℕ) : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    (fun ℓ ↦ ((ℓ : ℝ) / k) * ((ℓ : ℝ) / k))
    ((((k : ℝ) - i - 1) * ((k : ℝ) - j - 1)) / ((k : ℝ) ^ 2 * ((k : ℝ) - i) * ((k : ℝ) - j)))
    (((j : ℝ) * ((k : ℝ) - j) + (i : ℝ) * ((k : ℝ) - i) - i - j) /
      ((k : ℝ) ^ 2 * ((k : ℝ) - i) * ((k : ℝ) - j)))
    (((i : ℝ) * j) / ((k : ℝ) ^ 2 * ((k : ℝ) - i) * ((k : ℝ) - j)))]
  · field_simp [hk0, hk1, hki, hkj]; ring
  · intro ℓ π hπ
    have hc := (mem_permLevelPart1_iff_corners i j (mem_permLevelPart1_iff.mp hπ).1).mp hπ
    simp [hc.1, hc.2.1]
  · intro ℓ π hπ
    have hc := (mem_permLevelPart2_iff_corners i j (mem_permLevelPart2_iff.mp hπ).1).mp hπ
    simp [hc.1, hc.2.1]
  · intro ℓ π hπ
    have hc := (mem_permLevelPart3_iff_corners i j (mem_permLevelPart3_iff.mp hπ).1).mp hπ
    simp [hc.1, hc.2.1]
  · intro ℓ π hπ
    have hc := (mem_permLevelPart4_iff_corners i j (mem_permLevelPart4_iff.mp hπ).1).mp hπ
    simp [hc.1, hc.2.1]
  · intro ℓ π hπ
    have hc := (mem_permLevelPart5_iff_corners i j (mem_permLevelPart5_iff.mp hπ).1).mp hπ
    simp [hc.1, hc.2.1]
  · intro ℓ
    push_cast
    field_simp [hk0, hki, hkj]
    ring

end CornerCovariances

/-! ### 3. Theorem 5.1: Variance of `\widehat{X}_k(u, v)` and Non-Vacuity Witness -/

section CheckerboardVariance

private lemma variance_four_linear_perm {k : ℕ} [NeZero k] (w₀ w₁ w₂ w₃ : ℝ)
    (X₀ X₁ X₂ X₃ : DiscreteCopula k → ℝ) :
    variance (fun C ↦ w₀ * X₀ C + w₁ * X₁ C + w₂ * X₂ C + w₃ * X₃ C) (permCopulaMeasure k) =
      w₀ ^ 2 * variance X₀ (permCopulaMeasure k) + w₁ ^ 2 * variance X₁ (permCopulaMeasure k) +
      w₂ ^ 2 * variance X₂ (permCopulaMeasure k) + w₃ ^ 2 * variance X₃ (permCopulaMeasure k) +
      2 * w₀ * w₁ * covariance X₀ X₁ (permCopulaMeasure k) +
      2 * w₂ * w₃ * covariance X₂ X₃ (permCopulaMeasure k) +
      2 * w₀ * w₂ * covariance X₀ X₂ (permCopulaMeasure k) +
      2 * w₁ * w₃ * covariance X₁ X₃ (permCopulaMeasure k) +
      2 * w₀ * w₃ * covariance X₀ X₃ (permCopulaMeasure k) +
      2 * w₁ * w₂ * covariance X₁ X₂ (permCopulaMeasure k) := by
  let Y : Fin 4 → DiscreteCopula k → ℝ :=
    ![fun C ↦ w₀ * X₀ C, fun C ↦ w₁ * X₁ C, fun C ↦ w₂ * X₂ C, fun C ↦ w₃ * X₃ C]
  have hfun : (fun C ↦ w₀ * X₀ C + w₁ * X₁ C + w₂ * X₂ C + w₃ * X₃ C) =
      fun C ↦ ∑ a : Fin 4, Y a C := by
    ext C
    simp [Y, Fin.sum_univ_four]
  rw [hfun, variance_fun_sum (fun a ↦ memLp_permCopulaMeasure (Y a))]
  simp only [Fin.sum_univ_four, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_self Measurable.of_discrete.aemeasurable, variance_const_mul]
  rw [covariance_comm X₁ X₀, covariance_comm X₂ X₀, covariance_comm X₃ X₀,
    covariance_comm X₂ X₁, covariance_comm X₃ X₁, covariance_comm X₃ X₂]
  ring

/-- **Variance of `\widehat{X}_k`**: for every `2 ≤ k` and every `(u, v)` in `[0, 1]²`,
`\mathbb{V}[\widehat{X}_k(u, v)] = (1 / (k - 1)) *`
`(u (1 - u) - t (1 - t) / k) * (v (1 - v) - s (1 - s) / k)`,
where `t = k u - ⌊k u⌋₊` and `s = k v - ⌊k v⌋₊`. -/
theorem variance_randomPermCheckerboard {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    variance (randomPermCheckerboard k u v) (permCopulaMeasure k) =
      (1 / ((k : ℝ) - 1)) *
        ((u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k) *
        ((v : ℝ) * (1 - v) - floorCellFrac k v * (1 - floorCellFrac k v) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hk1 : (k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show k ≠ 1 by omega))
  let i := finCellIndex k u
  let j := finCellIndex k v
  let t := finCellFrac k u
  let s := finCellFrac k v
  have hfun : randomPermCheckerboard k u v =
      fun C ↦
        ((1 - t) * (1 - s)) *
            randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C +
          (t * (1 - s)) *
            randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C +
          ((1 - t) * s) *
            randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C +
          (t * s) *
            randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C :=
    funext fun C ↦ randomPermCheckerboard_eq_bilinear u v C
  rw [hfun, variance_four_linear_perm,
    variance_randomPermCopula_copulaGridPoint hk i.castSucc j.castSucc,
    variance_randomPermCopula_copulaGridPoint hk i.succ j.castSucc,
    variance_randomPermCopula_copulaGridPoint hk i.castSucc j.succ,
    variance_randomPermCopula_copulaGridPoint hk i.succ j.succ,
    covariance_randomPermCopula_right hk i j,
    covariance_randomPermCopula_up_right hk i j,
    covariance_randomPermCopula_up hk i j,
    covariance_randomPermCopula_right_up hk i j,
    covariance_randomPermCopula_diag hk i j,
    covariance_randomPermCopula_antiDiag hk i j,
    ← finCellFrac_mul_one_sub_eq k u, ← finCellFrac_mul_one_sub_eq k v,
    coe_eq_finCellIndex_add_finCellFrac k u, coe_eq_finCellIndex_add_finCellFrac k v]
  simp only [coe_copulaGridPoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  change _ = (1 / ((k : ℝ) - 1)) *
      (((i : ℝ) / k + t / k) * (1 - ((i : ℝ) / k + t / k)) - t * (1 - t) / k) *
      (((j : ℝ) / k + s / k) * (1 - ((j : ℝ) / k + s / k)) - s * (1 - s) / k)
  field_simp [hk0, hk1]
  ring

/-- **Variance of `\widehat{X}_k(u, v)` on `[0, 1)²` in explicit floor coordinates**, matching the
parameterization `i = ⌊k u⌋₊`, `j = ⌊k v⌋₊`, `t = k u - i`, `s = k v - j`. -/
theorem variance_randomPermCheckerboard_lt_one {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {u v : unitInterval} (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) :
    let i : Fin k := ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩
    let j : Fin k := ⟨⌊(k : ℝ) * v⌋₊, floor_mul_lt_of_lt_one k hv⟩
    let t : ℝ := (k : ℝ) * u - (i : ℕ)
    let s : ℝ := (k : ℝ) * v - (j : ℕ)
    variance (randomPermCheckerboard k u v) (permCopulaMeasure k) =
      (1 / ((k : ℝ) - 1)) *
        ((u : ℝ) * (1 - u) - t * (1 - t) / k) *
        ((v : ℝ) * (1 - v) - s * (1 - s) / k) := by
  simpa only [floorCellFrac_def] using variance_randomPermCheckerboard hk u v

/-- **Combined mean and variance of `\widehat{X}_k(u, v)`** for all `2 ≤ k` and
`(u, v) ∈ [0, 1]²`. -/
theorem expected_and_variance_randomPermCheckerboard {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (u v : unitInterval) :
    (∫ C, randomPermCheckerboard k u v C ∂permCopulaMeasure k = (u : ℝ) * v) ∧
      variance (randomPermCheckerboard k u v) (permCopulaMeasure k) =
        (1 / ((k : ℝ) - 1)) *
          ((u : ℝ) * (1 - u) - floorCellFrac k u * (1 - floorCellFrac k u) / k) *
          ((v : ℝ) * (1 - v) - floorCellFrac k v * (1 - floorCellFrac k v) / k) :=
  ⟨expected_randomPermCheckerboard u v, variance_randomPermCheckerboard hk u v⟩

/-- Non-vacuity witness at `k = 2` on the non-grid point `(1/4, 1/4)`: the point does not lie in
`\Delta_2`, and `\mathbb{V}[\widehat{X}_2(1/4, 1/4)] = 1 / 256 > 0`. -/
theorem variance_randomPermCheckerboard_two_nonGrid :
    let u : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    u ∉ discreteGrid 2 ∧
      variance (randomPermCheckerboard 2 u u) (permCopulaMeasure 2) = 1 / 256 ∧
      0 < variance (randomPermCheckerboard 2 u u) (permCopulaMeasure 2) := by
  intro u
  have hnotmem : u ∉ discreteGrid 2 := by
    rw [mem_discreteGrid_iff]
    rintro ⟨i, hi⟩
    have hval := congrArg Subtype.val hi
    simp only [coe_copulaGridPoint, u] at hval
    fin_cases i <;> norm_num at hval
  have hfloor : ⌊((2 : ℕ) : ℝ) * u⌋₊ = 0 := by
    refine Nat.floor_eq_zero.mpr ?_
    simp [u]; norm_num
  have hvar : variance (randomPermCheckerboard 2 u u) (permCopulaMeasure 2) = 1 / 256 := by
    rw [variance_randomPermCheckerboard (show 2 ≤ 2 by omega) u u, floorCellFrac_def, hfloor]
    simp [u]
    norm_num
  exact ⟨hnotmem, hvar, by rw [hvar]; norm_num⟩

end CheckerboardVariance

end Papers.arxiv_2603_13953
