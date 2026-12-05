module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Arrepol, Mauricio Soto-Gomez,
   Christopher Thraves Caro, "Robinson spaces and their representation in low-dimensional metric
   spaces", arXiv:2602.21023 (v1), https://arxiv.org/abs/2602.21023. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_21023/README.md. -/

public import Papers.arxiv_2602_21023.RedundantColumns

/-!
# Sufficient Conditions for Caterpillar Valid Drawings

This module formalizes the sufficient-condition theorems in Section 8 of `arXiv:2602.21023v1`: the
midpoint sufficient condition (`Theorem 13`, `admitsCaterpillarValidDrawing_of_center_midpoint`)
with
a concrete positive witness on `Fin 4`, and the single-non-redundant-column sufficient condition
(`Theorem 14`, `admitsCaterpillarValidDrawing_of_atMostOne_nonRedundant`). Redundant columns of
`kernelConstraintMatrix` (`Y_S`) and support reduction are formalized in
`Papers.arxiv_2602_21023.RedundantColumns`, and the explicit counterexamples (`Theorems 13 and 15`)
are formalized in `Papers.arxiv_2602_21023.Counterexample`.

## Main declarations

- **Sufficient conditions for caterpillar valid drawings**:
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_center_midpoint`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_center_midpoint_witness_four`,
  `RobinsonSpace.admitsCaterpillarValidDrawing_of_atMostOne_nonRedundant`.

## Source correspondence

- `sn-article.tex` (`arXiv:2602.21023v1`), Section 8: `Theorem 13` and `Theorem 14`.
  See `README.md` (`Formalization Notes`) for notes on source discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2602_21023

namespace RobinsonSpace

open scoped Matrix

private lemma sum_le_single_of_nonpos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 0) (i₀ : ι) : ∑ i, f i ≤ f i₀ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum : ∑ x ∈ Finset.univ.erase i₀, f x ≤ 0 := Finset.sum_nonpos fun i _ ↦ hf i
  linarith

private lemma exists_max_finset {α : Type*} (S : Finset α)
    (hS : S.Nonempty) (f : α → ℕ) :
    ∃ x ∈ S, ∀ y ∈ S, f y ≤ f x :=
  Finset.exists_max_image S f hS

/-! ### Sufficient Conditions for Caterpillar Valid Drawings -/

section SufficientConditions

private lemma card_Ico_fin_eq {m a b : ℕ} (hbm : b ≤ m) :
    (Finset.univ.filter fun q : Fin m ↦ a ≤ q.val ∧ q.val < b).card = b - a := by
  have himg : (Finset.univ.filter fun q : Fin m ↦ a ≤ q.val ∧ q.val < b).image Fin.val =
      Finset.Ico a b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · rintro ⟨hak, hkb⟩
      exact ⟨⟨k, by omega⟩, ⟨hak, hkb⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma kernelCol_sum_lt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hij : col.1.1 < col.1.2) :
    (∑ r : VarIdx n, kernelConstraintMatrix ρ r col) =
      2 * (((leftCenter ρ col.1.1 col.1.2).val : ℝ) -
        ((col.1.1.val : ℝ) + (col.1.2.val : ℝ)) / 2) := by
  simp only [Fintype.sum_sum_type]
  have hq1 : ∀ q : Fin (n - 1), kernelConstraintMatrix ρ (.inl q) col =
      if (leftCenter ρ col.1.1 col.1.2).val ≤ q.val ∧ q.val < col.1.2.val then -1 else 0 :=
    fun q ↦ (kernelConstraintMatrix_apply_lt ρ col hij q).1
  have hq2 : ∀ q : Fin (n - 1), kernelConstraintMatrix ρ (.inr q) col =
      if col.1.1.val ≤ q.val ∧ q.val < (leftCenter ρ col.1.1 col.1.2).val then 1 else 0 :=
    fun q ↦ (kernelConstraintMatrix_apply_lt ρ col hij q).2
  simp_rw [hq1, hq2]
  set c := leftCenter ρ col.1.1 col.1.2
  have hic : col.1.1.val ≤ c.val := Fin.le_def.mp (le_leftCenter ρ col.1.1 col.1.2)
  have hcj : c.val ≤ col.1.2.val := Fin.le_def.mp (leftCenter_le ρ hij.le)
  have hjn : col.1.2.val ≤ n - 1 := by have := col.1.2.isLt; omega
  have hcn : c.val ≤ n - 1 := by omega
  have h1_pos : (∑ q : Fin (n - 1),
      if c.val ≤ q.val ∧ q.val < col.1.2.val then (1 : ℝ) else 0) =
      ((col.1.2.val - c.val : ℕ) : ℝ) := by
    rw [Finset.sum_boole, card_Ico_fin_eq hjn]
  have h1 : (∑ q : Fin (n - 1), if c.val ≤ q.val ∧ q.val < col.1.2.val then (-1 : ℝ) else 0) =
      -((col.1.2.val - c.val : ℕ) : ℝ) := by
    rw [← h1_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  have h2 : (∑ q : Fin (n - 1), if col.1.1.val ≤ q.val ∧ q.val < c.val then (1 : ℝ) else 0) =
      ((c.val - col.1.1.val : ℕ) : ℝ) := by
    rw [Finset.sum_boole, card_Ico_fin_eq hcn]
  rw [h1, h2, Nat.cast_sub hcj, Nat.cast_sub hic]
  ring

private lemma kernelCol_sum_gt {n : ℕ} (ρ : Fin n → Fin n → ℝ)
    (col : NonConsecPair n) (hji : col.1.2 < col.1.1) :
    (∑ r : VarIdx n, kernelConstraintMatrix ρ r col) =
      2 * (((col.1.2.val : ℝ) + (col.1.1.val : ℝ)) / 2 -
        ((rightCenter ρ col.1.1 col.1.2).val : ℝ)) := by
  simp only [Fintype.sum_sum_type]
  have hq1 : ∀ q : Fin (n - 1), kernelConstraintMatrix ρ (.inl q) col =
      if (rightCenter ρ col.1.1 col.1.2).val ≤ q.val ∧ q.val < col.1.1.val then 1 else 0 :=
    fun q ↦ (kernelConstraintMatrix_apply_gt ρ col hji q).1
  have hq2 : ∀ q : Fin (n - 1), kernelConstraintMatrix ρ (.inr q) col =
      if col.1.2.val ≤ q.val ∧ q.val < (rightCenter ρ col.1.1 col.1.2).val then -1 else 0 :=
    fun q ↦ (kernelConstraintMatrix_apply_gt ρ col hji q).2
  simp_rw [hq1, hq2]
  set r := rightCenter ρ col.1.1 col.1.2
  have hjr : col.1.2.val ≤ r.val := Fin.le_def.mp (le_rightCenter ρ hji.le)
  have hri : r.val ≤ col.1.1.val := Fin.le_def.mp (rightCenter_le ρ col.1.1 col.1.2)
  have hin : col.1.1.val ≤ n - 1 := by have := col.1.1.isLt; omega
  have hrn : r.val ≤ n - 1 := by omega
  have h1 : (∑ q : Fin (n - 1), if r.val ≤ q.val ∧ q.val < col.1.1.val then (1 : ℝ) else 0) =
      ((col.1.1.val - r.val : ℕ) : ℝ) := by
    rw [Finset.sum_boole, card_Ico_fin_eq hin]
  have h2_pos : (∑ q : Fin (n - 1),
      if col.1.2.val ≤ q.val ∧ q.val < r.val then (1 : ℝ) else 0) =
      ((r.val - col.1.2.val : ℕ) : ℝ) := by
    rw [Finset.sum_boole, card_Ico_fin_eq hrn]
  have h2 : (∑ q : Fin (n - 1), if col.1.2.val ≤ q.val ∧ q.val < r.val then (-1 : ℝ) else 0) =
      -((r.val - col.1.2.val : ℕ) : ℝ) := by
    rw [← h2_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
  rw [h1, h2, Nat.cast_sub hri, Nat.cast_sub hjr]
  ring

/-- **Midpoint Sufficient Condition**: if every pair `i < j` in a finite strict
Robinson space `(Fin n, ρ, <)` satisfies `leftCenter ρ i j ≤ (i + j) / 2 ≤ rightCenter ρ j i`, and
no nonzero nonnegative vector `yN` satisfies `kernelConstraintMatrix ρ *ᵥ yN = 0` (ruling out
zero-sum cancellation when equality holds), then `(Fin n, ρ)` admits a valid drawing in a
caterpillar. -/
theorem admitsCaterpillarValidDrawing_of_center_midpoint {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    (hmid : ∀ ⦃i j : Fin n⦄, i < j →
      ((leftCenter ρ i j).val : ℝ) ≤ ((i.val : ℝ) + (j.val : ℝ)) / 2 ∧
      ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤ ((rightCenter ρ j i).val : ℝ))
    (hno_kernel : ∀ yN : NonConsecPair n → ℝ,
      (∀ col, 0 ≤ yN col) → yN ≠ 0 → kernelConstraintMatrix ρ *ᵥ yN ≠ 0) :
    AdmitsCaterpillarValidDrawing ρ := by
  classical
  rw [admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible hS hR]
  rintro ⟨yN, hyN_nonneg, hyN_ne, hyN_pos⟩
  have hcol_nonpos : ∀ col : NonConsecPair n,
      (∑ r : VarIdx n, kernelConstraintMatrix ρ r col) ≤ 0 := by
    intro col
    by_cases hij : col.1.1 < col.1.2
    · rw [kernelCol_sum_lt ρ col hij]
      have hm := (hmid hij).1
      linarith
    · have hji : col.1.2 < col.1.1 := by
        have := col.2
        exact Fin.lt_def.mpr (by omega)
      rw [kernelCol_sum_gt ρ col hji]
      have hm := (hmid hji).2
      linarith
  have hsum_eq : (∑ r : VarIdx n, (kernelConstraintMatrix ρ *ᵥ yN) r) =
      ∑ col : NonConsecPair n, (∑ r : VarIdx n, kernelConstraintMatrix ρ r col) * yN col := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  have hsum_nonpos : (∑ r : VarIdx n, (kernelConstraintMatrix ρ *ᵥ yN) r) ≤ 0 := by
    rw [hsum_eq]
    exact Finset.sum_nonpos fun col _ ↦
      mul_nonpos_of_nonpos_of_nonneg (hcol_nonpos col) (hyN_nonneg col)
  have hsum_zero : (∑ r : VarIdx n, (kernelConstraintMatrix ρ *ᵥ yN) r) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun r _ ↦ hyN_pos r)
  have hall_zero : ∀ r : VarIdx n, (kernelConstraintMatrix ρ *ᵥ yN) r = 0 := fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hyN_pos r).mp hsum_zero r (Finset.mem_univ r)
  exact hno_kernel yN hyN_nonneg hyN_ne (funext hall_zero)

private def witnessFourTable : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 0 | 0, 1 => 3 | 0, 2 => 4 | 0, 3 => 6
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 5
  | 2, 0 => 4 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 6 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 0

private def witnessFourDissimilarity (i j : Fin 4) : ℝ :=
  (witnessFourTable i j : ℝ)

/-- **Non-vacuity witness for `admitsCaterpillarValidDrawing_of_center_midpoint`**: an explicit
4-element strict Robinson space on `Fin 4` satisfies both the midpoint inequality and the kernel
non-vanishing condition, yielding a caterpillar valid drawing. -/
theorem admitsCaterpillarValidDrawing_center_midpoint_witness_four :
    ∃ ρ : Fin 4 → Fin 4 → ℝ,
      IsStrictDissimilarity ρ ∧ IsRobinsonWithOrder ρ (· < ·) ∧
      (∀ ⦃i j : Fin 4⦄, i < j →
        ((leftCenter ρ i j).val : ℝ) ≤ ((i.val : ℝ) + (j.val : ℝ)) / 2 ∧
        ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤ ((rightCenter ρ j i).val : ℝ)) ∧
      (∀ yN : NonConsecPair 4 → ℝ,
        (∀ col, 0 ≤ yN col) → yN ≠ 0 → kernelConstraintMatrix ρ *ᵥ yN ≠ 0) ∧
      AdmitsCaterpillarValidDrawing ρ := by
  let ρ := witnessFourDissimilarity
  have hdis : IsDissimilarity ρ := by
    refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · exact congrArg Nat.cast
        ((by revert i j; decide :
          ∀ i j : Fin 4, witnessFourTable i j = witnessFourTable j i) i j)
    · simp only [ρ, witnessFourDissimilarity, Nat.cast_eq_zero]
      revert i j; decide
  have hS : IsStrictDissimilarity ρ := by
    refine isStrictDissimilarity_of_lt_pairwise_ne hdis fun a b c d hab hcd hne heq ↦ ?_
    simp only [ρ, witnessFourDissimilarity, Nat.cast_inj] at heq
    exact (by revert a b c d; decide : ∀ a b c d : Fin 4,
      a < b → c < d → (a, b) ≠ (c, d) → witnessFourTable a b ≠ witnessFourTable c d)
      a b c d hab hcd hne heq
  have hR : IsRobinsonWithOrder ρ (· < ·) := by
    refine ⟨inferInstance, fun x y z hxy hyz ↦ max_le_iff.mpr ⟨?_, ?_⟩⟩
    · simp only [ρ, witnessFourDissimilarity, Nat.cast_le]
      exact (by revert x y z; decide :
        ∀ x y z : Fin 4, x < y → y < z → witnessFourTable x y ≤ witnessFourTable x z)
        x y z hxy hyz
    · simp only [ρ, witnessFourDissimilarity, Nat.cast_le]
      exact (by revert x y z; decide :
        ∀ x y z : Fin 4, x < y → y < z → witnessFourTable y z ≤ witnessFourTable x z)
        x y z hxy hyz
  have hlc_01 : leftCenter ρ 0 1 = 0 :=
    Fin.ext (by
      have := Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (0 : Fin 4) < 1)); omega)
  have hlc_12 : leftCenter ρ 1 2 = 1 :=
    Fin.ext (by
      have := Fin.le_def.mp (le_leftCenter ρ 1 2)
      have := Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (1 : Fin 4) < 2)); omega)
  have hlc_23 : leftCenter ρ 2 3 = 2 :=
    Fin.ext (by
      have := Fin.le_def.mp (le_leftCenter ρ 2 3)
      have := Fin.lt_def.mp (leftCenter_lt hS.1 (by decide : (2 : Fin 4) < 3)); omega)
  have hlc_02 : leftCenter ρ 0 2 = 0 := by
    have hlt : ¬ (1 : Fin 4) ≤ leftCenter ρ 0 2 := by
      rw [le_leftCenter_iff (j := 1) hS.1 hR (by decide : (0 : Fin 4) < 2) (by decide) (by decide)]
      simp [ρ, witnessFourDissimilarity, witnessFourTable]; norm_num
    have h1 : ¬ 1 ≤ (leftCenter ρ 0 2).val := fun h ↦ hlt (Fin.le_def.mpr h)
    exact Fin.ext (by omega)
  have hlc_13 : leftCenter ρ 1 3 = 1 := by
    have hge := Fin.le_def.mp (le_leftCenter ρ 1 3)
    have hlt : ¬ (2 : Fin 4) ≤ leftCenter ρ 1 3 := by
      rw [le_leftCenter_iff (j := 2) hS.1 hR (by decide : (1 : Fin 4) < 3) (by decide) (by decide)]
      simp [ρ, witnessFourDissimilarity, witnessFourTable]
    have h1 : ¬ 2 ≤ (leftCenter ρ 1 3).val := fun h ↦ hlt (Fin.le_def.mpr h)
    exact Fin.ext (by omega)
  have hlc_03 : leftCenter ρ 0 3 = 1 := by
    have hge := Fin.le_def.mp ((le_leftCenter_iff (i := 0) (j := 1) (k := 3) hS.1 hR
      (by decide) (by decide) (by decide)).mpr
      (by simp [ρ, witnessFourDissimilarity, witnessFourTable]; norm_num))
    have hlt : ¬ (2 : Fin 4) ≤ leftCenter ρ 0 3 := by
      rw [le_leftCenter_iff (j := 2) hS.1 hR (by decide : (0 : Fin 4) < 3) (by decide) (by decide)]
      simp [ρ, witnessFourDissimilarity, witnessFourTable]
    have h1 : ¬ 2 ≤ (leftCenter ρ 0 3).val := fun h ↦ hlt (Fin.le_def.mpr h)
    exact Fin.ext (by omega)
  have hmid : ∀ ⦃i j : Fin 4⦄, i < j →
      ((leftCenter ρ i j).val : ℝ) ≤ ((i.val : ℝ) + (j.val : ℝ)) / 2 ∧
      ((i.val : ℝ) + (j.val : ℝ)) / 2 ≤ ((rightCenter ρ j i).val : ℝ) := by
    intro i j hij
    rw [← leftCenter_add_one_eq_rightCenter hS hR hij, Nat.cast_add, Nat.cast_one]
    fin_cases i <;> fin_cases j <;>
      simp [hlc_01, hlc_12, hlc_23, hlc_02, hlc_13, hlc_03] at hij ⊢ <;> norm_num
  have hrc_20 : rightCenter ρ 2 0 = 1 := Fin.ext <| by
    rw [← leftCenter_add_one_eq_rightCenter hS hR (by decide : (0 : Fin 4) < 2), hlc_02]; rfl
  have hrc_31 : rightCenter ρ 3 1 = 2 := Fin.ext <| by
    rw [← leftCenter_add_one_eq_rightCenter hS hR (by decide : (1 : Fin 4) < 3), hlc_13]; rfl
  have hrc_30 : rightCenter ρ 3 0 = 2 := Fin.ext <| by
    rw [← leftCenter_add_one_eq_rightCenter hS hR (by decide : (0 : Fin 4) < 3), hlc_03]; rfl
  have hno_kernel : ∀ yN : NonConsecPair 4 → ℝ,
      (∀ col, 0 ≤ yN col) → yN ≠ 0 → kernelConstraintMatrix ρ *ᵥ yN ≠ 0 := by
    intro yN hyN_nonneg hyN_ne hzero
    have hrow : ∀ r : VarIdx 4,
        (∑ col : NonConsecPair 4, kernelConstraintMatrix ρ r col * yN col) = 0 :=
      fun r ↦ congrFun hzero r
    have hr_inr0 := hrow (.inr 0); have hr_inr1 := hrow (.inr 1); have hr_inr2 := hrow (.inr 2)
    have hr_inl0 := hrow (.inl 0); have hr_inl1 := hrow (.inl 1); have hr_inl2 := hrow (.inl 2)
    have hsum6 : ∀ f : NonConsecPair 4 → ℝ,
        (∑ col : NonConsecPair 4, f col) =
          f ⟨(0, 2), by decide⟩ + f ⟨(2, 0), by decide⟩ +
          f ⟨(1, 3), by decide⟩ + f ⟨(3, 1), by decide⟩ +
          f ⟨(0, 3), by decide⟩ + f ⟨(3, 0), by decide⟩ := by
      intro f
      have huniv : (Finset.univ : Finset (NonConsecPair 4)) =
          {⟨(0, 2), by decide⟩, ⟨(2, 0), by decide⟩, ⟨(1, 3), by decide⟩,
           ⟨(3, 1), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(3, 0), by decide⟩} := by
        ext col
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.ext_iff, true_iff]
        rcases col with ⟨⟨a, b⟩, h⟩
        fin_cases a <;> fin_cases b <;> first | exact absurd h (by decide) | simp
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum6] at hr_inr0 hr_inr1 hr_inr2 hr_inl0 hr_inl1 hr_inl2
    have hlt02 := kernelConstraintMatrix_apply_lt ρ ⟨(0, 2), by decide⟩ (by decide)
    have hgt20 := kernelConstraintMatrix_apply_gt ρ ⟨(2, 0), by decide⟩ (by decide)
    have hlt13 := kernelConstraintMatrix_apply_lt ρ ⟨(1, 3), by decide⟩ (by decide)
    have hgt31 := kernelConstraintMatrix_apply_gt ρ ⟨(3, 1), by decide⟩ (by decide)
    have hlt03 := kernelConstraintMatrix_apply_lt ρ ⟨(0, 3), by decide⟩ (by decide)
    have hgt30 := kernelConstraintMatrix_apply_gt ρ ⟨(3, 0), by decide⟩ (by decide)
    simp only [hlt02, hgt20, hlt13, hgt31, hlt03, hgt30, hlc_02, hlc_13, hlc_03,
      hrc_20, hrc_31, hrc_30] at hr_inr0 hr_inr1 hr_inr2 hr_inl0 hr_inl1 hr_inl2
    norm_num at hr_inr0 hr_inr1 hr_inr2 hr_inl0 hr_inl1 hr_inl2
    have hnn02 : 0 ≤ yN ⟨(0, 2), by decide⟩ := hyN_nonneg _
    have hnn20 : 0 ≤ yN ⟨(2, 0), by decide⟩ := hyN_nonneg _
    have hnn13 : 0 ≤ yN ⟨(1, 3), by decide⟩ := hyN_nonneg _
    have hnn31 : 0 ≤ yN ⟨(3, 1), by decide⟩ := hyN_nonneg _
    have hnn03 : 0 ≤ yN ⟨(0, 3), by decide⟩ := hyN_nonneg _
    have hnn30 : 0 ≤ yN ⟨(3, 0), by decide⟩ := hyN_nonneg _
    have hy02 : yN ⟨(0, 2), by decide⟩ = 0 := hr_inl0
    have hy31 : yN ⟨(3, 1), by decide⟩ = 0 := by linarith
    have hy30 : yN ⟨(3, 0), by decide⟩ = 0 := by linarith
    have hy03 : yN ⟨(0, 3), by decide⟩ = 0 := by linarith
    have hy20 : yN ⟨(2, 0), by decide⟩ = 0 := by linarith
    have hy13 : yN ⟨(1, 3), by decide⟩ = 0 := by linarith
    apply hyN_ne
    ext col
    rcases col with ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b <;>
      first | exact absurd h (by decide) | exact hy02 | exact hy20 |
        exact hy13 | exact hy31 | exact hy03 | exact hy30
  exact ⟨ρ, hS, hR, hmid, hno_kernel,
    admitsCaterpillarValidDrawing_of_center_midpoint hS hR hmid hno_kernel⟩

/-- **Single Non-Redundant Column Sufficient Condition**: if the kernel matrix
`Y_S` of a finite strict Robinson space `(Fin n, ρ, <)` has at most one non-redundant column among
left-center pairs `(i, j)` (`i < j`) or at most one non-redundant column among right-center pairs
`(j, i)` (`i < j`), then `(Fin n, ρ)` admits a valid drawing in a caterpillar. -/
theorem admitsCaterpillarValidDrawing_of_atMostOne_nonRedundant {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hS : IsStrictDissimilarity ρ) (hR : IsRobinsonWithOrder ρ (· < ·))
    (hcard :
      {col : NonConsecPair n | col.1.1 < col.1.2 ∧ ¬ IsRedundantColumn ρ col}.Subsingleton ∨
      {col : NonConsecPair n | col.1.2 < col.1.1 ∧ ¬ IsRedundantColumn ρ col}.Subsingleton) :
    AdmitsCaterpillarValidDrawing ρ := by
  classical
  rw [admitsCaterpillarValidDrawing_iff_not_kernelLPFeasible hS hR]
  intro hLP
  obtain ⟨yN, hyN_nonneg, hyN_ne, hyN_pos, hyN_red⟩ :=
    exists_kernelLPFeasible_supported_on_nonRedundant ρ hLP
  rcases hcard with hsubL | hsubR
  · let L_set : Finset (NonConsecPair n) :=
      Finset.univ.filter fun col ↦ col.1.1 < col.1.2 ∧ ¬ IsRedundantColumn ρ col
    have hcardL : L_set.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      obtain ⟨_, ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
      exact hsubL ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hL_zero_of_notMem : ∀ col : NonConsecPair n, col.1.1 < col.1.2 →
        col ∉ L_set → yN col = 0 := by
      intro col hij hnot
      have hred : IsRedundantColumn ρ col := by
        by_contra hnr
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnr⟩)
      exact hyN_red col hred
    rcases Nat.eq_zero_or_pos L_set.card with h0 | hpos
    · have hemp : L_set = ∅ := Finset.card_eq_zero.mp h0
      have hallL0 : ∀ col : NonConsecPair n, col.1.1 < col.1.2 → yN col = 0 := fun col hij ↦
        hL_zero_of_notMem col hij (by simp [hemp])
      have hexR : ∃ col : NonConsecPair n, col.1.2 < col.1.1 ∧ 0 < yN col := by
        by_contra hnone
        push Not at hnone
        apply hyN_ne
        ext col
        by_cases hij : col.1.1 < col.1.2
        · exact hallL0 col hij
        · have hji : col.1.2 < col.1.1 := by
            have := col.2
            exact Fin.lt_def.mpr (by omega)
          exact le_antisymm (hnone col hji) (hyN_nonneg col)
      obtain ⟨c₁, hc₁_gt, hc₁_pos⟩ := hexR
      have hnc₁ : c₁.1.2.val + 1 < c₁.1.1.val := by
        rcases c₁.2 with h1 | h2
        · have := Fin.lt_def.mp hc₁_gt; omega
        · exact h2
      let q₀ : Fin (n - 1) := ⟨c₁.1.2.val, by omega⟩
      have hc₁_entry : kernelConstraintMatrix ρ (.inr q₀) c₁ = -1 := by
        rw [(kernelConstraintMatrix_apply_gt ρ c₁ hc₁_gt q₀).2]
        have hlt_r := Fin.lt_def.mp (lt_rightCenter hS.1 hc₁_gt)
        have hc : c₁.1.2.val ≤ q₀.val ∧ q₀.val < (rightCenter ρ c₁.1.1 c₁.1.2).val := by
          dsimp [q₀]; omega
        simp [hc]
      have hnonpos : ∀ c : NonConsecPair n, kernelConstraintMatrix ρ (.inr q₀) c * yN c ≤ 0 := by
        intro c
        by_cases hij : c.1.1 < c.1.2
        · rw [hallL0 c hij, mul_zero]
        · have hji : c.1.2 < c.1.1 := by
            have := c.2
            exact Fin.lt_def.mpr (by omega)
          refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
          rw [(kernelConstraintMatrix_apply_gt ρ c hji q₀).2]
          split_ifs <;> norm_num
      have hle_neg := sum_le_single_of_nonpos hnonpos c₁
      have hle_neg' : (kernelConstraintMatrix ρ *ᵥ yN) (.inr q₀) ≤ -1 * yN c₁ := by
        simpa only [Matrix.mulVec, dotProduct, hc₁_entry] using hle_neg
      linarith [hyN_pos (.inr q₀)]
    · have hcard1 : L_set.card = 1 := le_antisymm hcardL hpos
      obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hcard1
      have hc₀_mem : c₀ ∈ L_set := by simp [hc₀_eq]
      obtain ⟨_, hc₀_lt, hc₀_nr⟩ := Finset.mem_filter.mp hc₀_mem
      have hc₀_canon : CanonicalNonRedundant ρ c₀ :=
        not_not.mp ((isRedundantColumn_iff_not_canonical ρ c₀).not.mp hc₀_nr)
      have hc₀_lc_gt : c₀.1.1 < leftCenter ρ c₀.1.1 c₀.1.2 := by
        rcases hc₀_canon with ⟨_, hlt, _⟩ | ⟨hji, _, _⟩
        · exact hlt
        · exact absurd hji hc₀_lt.asymm
      have hc₀_lc_lt : leftCenter ρ c₀.1.1 c₀.1.2 < c₀.1.2 := leftCenter_lt hS.1 hc₀_lt
      have hallL0 : ∀ col : NonConsecPair n, col.1.1 < col.1.2 → col ≠ c₀ → yN col = 0 := by
        intro col hij hne
        refine hL_zero_of_notMem col hij ?_
        simp [hc₀_eq, hne]
      have hnc₀ : c₀.1.1.val + 1 < c₀.1.2.val := by
        rcases c₀.2 with h1 | h2
        · exact h1
        · have := Fin.lt_def.mp hc₀_lt; omega
      let q_end : Fin (n - 1) := ⟨c₀.1.2.val - 1, by omega⟩
      have hc₀_inl : kernelConstraintMatrix ρ (.inl q_end) c₀ = -1 := by
        rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt q_end).1]
        have h1 := Fin.le_def.mp (le_of_lt hc₀_lc_lt)
        have hc : (leftCenter ρ c₀.1.1 c₀.1.2).val ≤ q_end.val ∧ q_end.val < c₀.1.2.val := by
          dsimp [q_end]; omega
        simp [hc]
      by_cases hexR : ∃ c₁ : NonConsecPair n, c₁.1.2 < c₁.1.1 ∧ 0 < yN c₁
      · obtain ⟨c₁, hc₁_gt, hc₁_pos⟩ := hexR
        have hnc₁ : c₁.1.2.val + 1 < c₁.1.1.val := by
          rcases c₁.2 with h1 | h2
          · have := Fin.lt_def.mp hc₁_gt; omega
          · exact h2
        let qi : Fin (n - 1) := ⟨c₁.1.2.val, by omega⟩
        have hc₁_inr_i : kernelConstraintMatrix ρ (.inr qi) c₁ = -1 := by
          rw [(kernelConstraintMatrix_apply_gt ρ c₁ hc₁_gt qi).2]
          have h1 := Fin.lt_def.mp (lt_rightCenter hS.1 hc₁_gt)
          have hc : c₁.1.2.val ≤ qi.val ∧ qi.val < (rightCenter ρ c₁.1.1 c₁.1.2).val := by
            dsimp [qi]; omega
          simp [hc]
        have hrow_i := hyN_pos (.inr qi)
        simp only [Matrix.mulVec, dotProduct] at hrow_i
        have hsum_i : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ (.inr qi) c * yN c) ≤
            kernelConstraintMatrix ρ (.inr qi) c₀ * yN c₀ +
              kernelConstraintMatrix ρ (.inr qi) c₁ * yN c₁ := by
          have hc_ne : c₀ ≠ c₁ := fun h ↦ hc₀_lt.asymm (h ▸ hc₁_gt)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ c₁⟩)]
          have hrest : (∑ c ∈ (Finset.univ.erase c₀).erase c₁,
              kernelConstraintMatrix ρ (.inr qi) c * yN c) ≤ 0 := by
            refine Finset.sum_nonpos fun c hc ↦ ?_
            have hne0 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            by_cases hij : c.1.1 < c.1.2
            · rw [hallL0 c hij hne0, mul_zero]
            · have hji : c.1.2 < c.1.1 := by
                have := c.2
                exact Fin.lt_def.mpr (by omega)
              refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
              rw [(kernelConstraintMatrix_apply_gt ρ c hji qi).2]
              split_ifs <;> norm_num
          linarith
        have hc₀_pos : 0 < yN c₀ := by
          by_contra hle
          have h0 : yN c₀ = 0 := le_antisymm (not_lt.mp hle) (hyN_nonneg c₀)
          rw [h0, mul_zero, zero_add, hc₁_inr_i] at hsum_i
          linarith
        have hc₀_inr_i_pos : 0 < kernelConstraintMatrix ρ (.inr qi) c₀ := by
          by_contra hle
          have h0 : kernelConstraintMatrix ρ (.inr qi) c₀ ≤ 0 := not_lt.mp hle
          have hmul : kernelConstraintMatrix ρ (.inr qi) c₀ * yN c₀ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h0 hc₀_pos.le
          rw [hc₁_inr_i] at hsum_i
          linarith
        rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt qi).2] at hc₀_inr_i_pos
        have hc₀_cond_i : c₀.1.1.val ≤ qi.val ∧ qi.val < (leftCenter ρ c₀.1.1 c₀.1.2).val := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hc₀_inr_i_pos
          exact lt_irrefl _ hc₀_inr_i_pos
        set r₁ := rightCenter ρ c₁.1.1 c₁.1.2
        have hr₁_gt : c₁.1.2.val < r₁.val := Fin.lt_def.mp (lt_rightCenter hS.1 hc₁_gt)
        have hr₁_le : r₁.val ≤ c₁.1.1.val := Fin.le_def.mp (rightCenter_le ρ c₁.1.1 c₁.1.2)
        let qr : Fin (n - 1) := ⟨r₁.val - 1, by omega⟩
        have hc₁_inr_r : kernelConstraintMatrix ρ (.inr qr) c₁ = -1 := by
          rw [(kernelConstraintMatrix_apply_gt ρ c₁ hc₁_gt qr).2]
          have hc : c₁.1.2.val ≤ qr.val ∧ qr.val < (rightCenter ρ c₁.1.1 c₁.1.2).val := by
            dsimp only [qr, r₁]; omega
          simp [hc]
        have hrow_r := hyN_pos (.inr qr)
        simp only [Matrix.mulVec, dotProduct] at hrow_r
        have hsum_r : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ (.inr qr) c * yN c) ≤
            kernelConstraintMatrix ρ (.inr qr) c₀ * yN c₀ +
              kernelConstraintMatrix ρ (.inr qr) c₁ * yN c₁ := by
          have hc_ne : c₀ ≠ c₁ := fun h ↦ hc₀_lt.asymm (h ▸ hc₁_gt)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ c₁⟩)]
          have hrest : (∑ c ∈ (Finset.univ.erase c₀).erase c₁,
              kernelConstraintMatrix ρ (.inr qr) c * yN c) ≤ 0 := by
            refine Finset.sum_nonpos fun c hc ↦ ?_
            have hne0 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            by_cases hij : c.1.1 < c.1.2
            · rw [hallL0 c hij hne0, mul_zero]
            · have hji : c.1.2 < c.1.1 := by
                have := c.2
                exact Fin.lt_def.mpr (by omega)
              refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
              rw [(kernelConstraintMatrix_apply_gt ρ c hji qr).2]
              split_ifs <;> norm_num
          linarith
        have hc₀_inr_r_pos : 0 < kernelConstraintMatrix ρ (.inr qr) c₀ := by
          by_contra hle
          have h0 : kernelConstraintMatrix ρ (.inr qr) c₀ ≤ 0 := not_lt.mp hle
          have hmul : kernelConstraintMatrix ρ (.inr qr) c₀ * yN c₀ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg h0 hc₀_pos.le
          rw [hc₁_inr_r] at hsum_r
          linarith
        rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt qr).2] at hc₀_inr_r_pos
        have hc₀_cond_r : c₀.1.1.val ≤ qr.val ∧ qr.val < (leftCenter ρ c₀.1.1 c₀.1.2).val := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hc₀_inr_r_pos
          exact lt_irrefl _ hc₀_inr_r_pos
        dsimp only [qi, qr] at hc₀_cond_i hc₀_cond_r
        have hi_le : c₀.1.1 ≤ c₁.1.2 := Fin.le_def.mpr hc₀_cond_i.1
        have hr_le_lc : r₁ ≤ leftCenter ρ c₀.1.1 c₀.1.2 := Fin.le_def.mpr (by omega)
        have hlc_le_j : (leftCenter ρ c₀.1.1 c₀.1.2).val ≤ c₀.1.2.val :=
          Fin.le_def.mp (leftCenter_le ρ hc₀_lt.le)
        have hlt_j : ∀ c : NonConsecPair n, c.1.2 < c.1.1 → 0 < yN c →
            c.1.1.val < c₀.1.2.val := by
          intro c hc_gt hc_pos
          by_contra hge
          have hj_le : c₀.1.2 ≤ c.1.1 := Fin.le_def.mpr (by omega)
          by_cases hbetween : c₀.1.1 ≤ c.1.2 ∧ c.1.2 ≤ c₀.1.2
          · obtain ⟨hci_le, hcj_le⟩ := hbetween
            set rc := rightCenter ρ c.1.1 c.1.2
            have hrc_gt : c.1.2.val < rc.val := Fin.lt_def.mp (lt_rightCenter hS.1 hc_gt)
            have hrc_le : rc.val ≤ c.1.1.val := Fin.le_def.mp (rightCenter_le ρ c.1.1 c.1.2)
            let qrc : Fin (n - 1) := ⟨rc.val - 1, by omega⟩
            have hc_inr_rc : kernelConstraintMatrix ρ (.inr qrc) c = -1 := by
              rw [(kernelConstraintMatrix_apply_gt ρ c hc_gt qrc).2]
              have hc' : c.1.2.val ≤ qrc.val ∧ qrc.val < (rightCenter ρ c.1.1 c.1.2).val := by
                dsimp only [qrc, rc]; omega
              simp [hc']
            have hrow_rc := hyN_pos (.inr qrc)
            simp only [Matrix.mulVec, dotProduct] at hrow_rc
            have hsum_rc : (∑ d : NonConsecPair n, kernelConstraintMatrix ρ (.inr qrc) d * yN d) ≤
                kernelConstraintMatrix ρ (.inr qrc) c₀ * yN c₀ +
                  kernelConstraintMatrix ρ (.inr qrc) c * yN c := by
              have hc_ne : c₀ ≠ c := fun h ↦ hc₀_lt.asymm (h ▸ hc_gt)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ c⟩)]
              have hrest : (∑ d ∈ (Finset.univ.erase c₀).erase c,
                  kernelConstraintMatrix ρ (.inr qrc) d * yN d) ≤ 0 := by
                refine Finset.sum_nonpos fun d hd ↦ ?_
                have hne0 : d ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
                by_cases hij : d.1.1 < d.1.2
                · rw [hallL0 d hij hne0, mul_zero]
                · have hji : d.1.2 < d.1.1 := by
                    have := d.2
                    exact Fin.lt_def.mpr (by omega)
                  refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg d)
                  rw [(kernelConstraintMatrix_apply_gt ρ d hji qrc).2]
                  split_ifs <;> norm_num
              linarith
            have hc₀_rc_pos : 0 < kernelConstraintMatrix ρ (.inr qrc) c₀ := by
              by_contra hle
              have h0 : kernelConstraintMatrix ρ (.inr qrc) c₀ ≤ 0 := not_lt.mp hle
              have hmul : kernelConstraintMatrix ρ (.inr qrc) c₀ * yN c₀ ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg h0 hc₀_pos.le
              rw [hc_inr_rc] at hsum_rc
              linarith
            rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt qrc).2] at hc₀_rc_pos
            have hc₀_cond_rc :
                c₀.1.1.val ≤ qrc.val ∧ qrc.val < (leftCenter ρ c₀.1.1 c₀.1.2).val := by
              by_contra hnot
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hc₀_rc_pos
              exact lt_irrefl _ hc₀_rc_pos
            dsimp only [qrc] at hc₀_cond_rc
            have hrc_le_lc : rc ≤ leftCenter ρ c₀.1.1 c₀.1.2 := Fin.le_def.mpr (by omega)
            have h1 := leftCenter_mono_left hS.1 hR hci_le hcj_le
            have h2 := leftCenter_mono_right hS.1 hR hcj_le hj_le
            have h3 := leftCenter_lt_rightCenter hS.1 hR hc_gt
            exact ((h1.trans h2).trans_lt h3).not_ge hrc_le_lc
          · have hnc : c.1.2.val + 1 < c.1.1.val := by
              rcases c.2 with h1 | h2
              · have := Fin.lt_def.mp hc_gt; omega
              · exact h2
            let qci : Fin (n - 1) := ⟨c.1.2.val, by omega⟩
            have hc_inr : kernelConstraintMatrix ρ (.inr qci) c = -1 := by
              rw [(kernelConstraintMatrix_apply_gt ρ c hc_gt qci).2]
              have h1 := Fin.lt_def.mp (lt_rightCenter hS.1 hc_gt)
              have hc' : c.1.2.val ≤ qci.val ∧ qci.val < (rightCenter ρ c.1.1 c.1.2).val := by
                dsimp [qci]; omega
              simp [hc']
            have hrow_ci := hyN_pos (.inr qci)
            simp only [Matrix.mulVec, dotProduct] at hrow_ci
            have hsum_ci : (∑ d : NonConsecPair n, kernelConstraintMatrix ρ (.inr qci) d * yN d) ≤
                kernelConstraintMatrix ρ (.inr qci) c₀ * yN c₀ +
                  kernelConstraintMatrix ρ (.inr qci) c * yN c := by
              have hc_ne : c₀ ≠ c := fun h ↦ hc₀_lt.asymm (h ▸ hc_gt)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ c⟩)]
              have hrest : (∑ d ∈ (Finset.univ.erase c₀).erase c,
                  kernelConstraintMatrix ρ (.inr qci) d * yN d) ≤ 0 := by
                refine Finset.sum_nonpos fun d hd ↦ ?_
                have hne0 : d ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
                by_cases hij : d.1.1 < d.1.2
                · rw [hallL0 d hij hne0, mul_zero]
                · have hji : d.1.2 < d.1.1 := by
                    have := d.2
                    exact Fin.lt_def.mpr (by omega)
                  refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg d)
                  rw [(kernelConstraintMatrix_apply_gt ρ d hji qci).2]
                  split_ifs <;> norm_num
              linarith
            have hc₀_ci_pos : 0 < kernelConstraintMatrix ρ (.inr qci) c₀ := by
              by_contra hle
              have h0 : kernelConstraintMatrix ρ (.inr qci) c₀ ≤ 0 := not_lt.mp hle
              have hmul : kernelConstraintMatrix ρ (.inr qci) c₀ * yN c₀ ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg h0 hc₀_pos.le
              rw [hc_inr] at hsum_ci
              linarith
            rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt qci).2] at hc₀_ci_pos
            have hc₀_cond_ci :
                c₀.1.1.val ≤ qci.val ∧ qci.val < (leftCenter ρ c₀.1.1 c₀.1.2).val := by
              by_contra hnot
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hc₀_ci_pos
              exact lt_irrefl _ hc₀_ci_pos
            dsimp only [qci] at hc₀_cond_ci
            exact hbetween ⟨Fin.le_def.mpr hc₀_cond_ci.1, Fin.le_def.mpr (by omega)⟩
        have hrow_end := hyN_pos (.inl q_end)
        simp only [Matrix.mulVec, dotProduct] at hrow_end
        have hsum_end : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ (.inl q_end) c * yN c) ≤
            kernelConstraintMatrix ρ (.inl q_end) c₀ * yN c₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
          have hrest : (∑ c ∈ Finset.univ.erase c₀,
              kernelConstraintMatrix ρ (.inl q_end) c * yN c) ≤ 0 := by
            refine Finset.sum_nonpos fun c hc ↦ ?_
            have hne0 : c ≠ c₀ := (Finset.mem_erase.mp hc).1
            by_cases hij : c.1.1 < c.1.2
            · rw [hallL0 c hij hne0, mul_zero]
            · have hji : c.1.2 < c.1.1 := by
                have := c.2
                exact Fin.lt_def.mpr (by omega)
              by_cases hpos_c : 0 < yN c
              · have hlt := hlt_j c hji hpos_c
                rw [(kernelConstraintMatrix_apply_gt ρ c hji q_end).1]
                have hfalse : ¬ ((rightCenter ρ c.1.1 c.1.2).val ≤ q_end.val ∧
                    q_end.val < c.1.1.val) := by
                  dsimp [q_end]; omega
                simp [hfalse]
              · have h0 : yN c = 0 := le_antisymm (not_lt.mp hpos_c) (hyN_nonneg c)
                rw [h0, mul_zero]
          linarith
        rw [hc₀_inl] at hsum_end
        linarith
      · -- No right-center column has positive weight; `c₀` is the unique positive column
        push Not at hexR
        have hallR0 : ∀ c : NonConsecPair n, c.1.2 < c.1.1 → yN c = 0 := fun c hji ↦
          le_antisymm (hexR c hji) (hyN_nonneg c)
        have hc₀_pos : 0 < yN c₀ := by
          by_contra hle
          have h0 : yN c₀ = 0 := le_antisymm (not_lt.mp hle) (hyN_nonneg c₀)
          apply hyN_ne
          ext c
          by_cases hij : c.1.1 < c.1.2
          · by_cases heq : c = c₀
            · subst heq; exact h0
            · exact hallL0 c hij heq
          · have hji : c.1.2 < c.1.1 := by
              have := c.2
              exact Fin.lt_def.mpr (by omega)
            exact hallR0 c hji
        have hrow_end := hyN_pos (.inl q_end)
        simp only [Matrix.mulVec, dotProduct] at hrow_end
        have hsum_end : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ (.inl q_end) c * yN c) =
            kernelConstraintMatrix ρ (.inl q_end) c₀ * yN c₀ := by
          refine Finset.sum_eq_single c₀ (fun c _ hne0 ↦ ?_) (fun h ↦ absurd (Finset.mem_univ c₀) h)
          by_cases hij : c.1.1 < c.1.2
          · rw [hallL0 c hij hne0, mul_zero]
          · have hji : c.1.2 < c.1.1 := by
              have := c.2
              exact Fin.lt_def.mpr (by omega)
            rw [hallR0 c hji, mul_zero]
        rw [hsum_end, hc₀_inl] at hrow_end
        linarith
  · -- Symmetric branch: at most one non-redundant right-center column `(j, i)` (`i < j`)
    let R_set : Finset (NonConsecPair n) :=
      Finset.univ.filter fun col ↦ col.1.2 < col.1.1 ∧ ¬ IsRedundantColumn ρ col
    have hcardR : R_set.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      obtain ⟨_, ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
      exact hsubR ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    have hR_zero_of_notMem : ∀ col : NonConsecPair n, col.1.2 < col.1.1 →
        col ∉ R_set → yN col = 0 := by
      intro col hji hnot
      have hred : IsRedundantColumn ρ col := by
        by_contra hnr
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hnr⟩)
      exact hyN_red col hred
    rcases Nat.eq_zero_or_pos R_set.card with h0 | hpos
    · have hemp : R_set = ∅ := Finset.card_eq_zero.mp h0
      have hallR0 : ∀ col : NonConsecPair n, col.1.2 < col.1.1 → yN col = 0 := fun col hji ↦
        hR_zero_of_notMem col hji (by simp [hemp])
      have hexL : ∃ col : NonConsecPair n, col.1.1 < col.1.2 ∧ 0 < yN col := by
        by_contra hnone
        push Not at hnone
        apply hyN_ne
        ext col
        by_cases hji : col.1.2 < col.1.1
        · exact hallR0 col hji
        · have hij : col.1.1 < col.1.2 := by
            have := col.2
            exact Fin.lt_def.mpr (by omega)
          exact le_antisymm (hnone col hij) (hyN_nonneg col)
      obtain ⟨c₀, hc₀_lt, hc₀_pos⟩ := hexL
      have hnc₀ : c₀.1.1.val + 1 < c₀.1.2.val := by
        rcases c₀.2 with h1 | h2
        · exact h1
        · have := Fin.lt_def.mp hc₀_lt; omega
      let q_end : Fin (n - 1) := ⟨c₀.1.2.val - 1, by omega⟩
      have hc₀_entry : kernelConstraintMatrix ρ (.inl q_end) c₀ = -1 := by
        rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt q_end).1]
        have hlt_l := Fin.lt_def.mp (leftCenter_lt hS.1 hc₀_lt)
        have hc : (leftCenter ρ c₀.1.1 c₀.1.2).val ≤ q_end.val ∧ q_end.val < c₀.1.2.val := by
          dsimp [q_end]; omega
        simp [hc]
      have hnonpos : ∀ c : NonConsecPair n, kernelConstraintMatrix ρ (.inl q_end) c * yN c ≤ 0 := by
        intro c
        by_cases hji : c.1.2 < c.1.1
        · rw [hallR0 c hji, mul_zero]
        · have hij : c.1.1 < c.1.2 := by
            have := c.2
            exact Fin.lt_def.mpr (by omega)
          refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
          rw [(kernelConstraintMatrix_apply_lt ρ c hij q_end).1]
          split_ifs <;> norm_num
      have hle_neg := sum_le_single_of_nonpos hnonpos c₀
      have hle_neg' : (kernelConstraintMatrix ρ *ᵥ yN) (.inl q_end) ≤ -1 * yN c₀ := by
        simpa only [Matrix.mulVec, dotProduct, hc₀_entry] using hle_neg
      linarith [hyN_pos (.inl q_end)]
    · have hcard1 : R_set.card = 1 := le_antisymm hcardR hpos
      obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp hcard1
      have hc₁_mem : c₁ ∈ R_set := by simp [hc₁_eq]
      obtain ⟨_, hc₁_gt, hc₁_nr⟩ := Finset.mem_filter.mp hc₁_mem
      have hc₁_canon : CanonicalNonRedundant ρ c₁ :=
        not_not.mp ((isRedundantColumn_iff_not_canonical ρ c₁).not.mp hc₁_nr)
      have hc₁_rc_le : rightCenter ρ c₁.1.1 c₁.1.2 ≤ c₁.1.1 :=
        rightCenter_le ρ c₁.1.1 c₁.1.2
      have hc₁_rc_gt : c₁.1.2 < rightCenter ρ c₁.1.1 c₁.1.2 := lt_rightCenter hS.1 hc₁_gt
      have hallR0 : ∀ col : NonConsecPair n, col.1.2 < col.1.1 → col ≠ c₁ → yN col = 0 := by
        intro col hji hne
        refine hR_zero_of_notMem col hji ?_
        simp [hc₁_eq, hne]
      have hnc₁ : c₁.1.2.val + 1 < c₁.1.1.val := by
        rcases c₁.2 with h1 | h2
        · have := Fin.lt_def.mp hc₁_gt; omega
        · exact h2
      let qi : Fin (n - 1) := ⟨c₁.1.2.val, by omega⟩
      have hc₁_inr : kernelConstraintMatrix ρ (.inr qi) c₁ = -1 := by
        rw [(kernelConstraintMatrix_apply_gt ρ c₁ hc₁_gt qi).2]
        have h1 := Fin.lt_def.mp hc₁_rc_gt
        have hc : c₁.1.2.val ≤ qi.val ∧ qi.val < (rightCenter ρ c₁.1.1 c₁.1.2).val := by
          dsimp [qi]; omega
        simp [hc]
      by_cases hexL : ∃ c₀ : NonConsecPair n, c₀.1.1 < c₀.1.2 ∧ 0 < yN c₀
      · obtain ⟨c₀, hc₀_lt, hc₀_pos⟩ := hexL
        set r₁ := rightCenter ρ c₁.1.1 c₁.1.2
        have hr₁_gt : c₁.1.2.val < r₁.val := Fin.lt_def.mp hc₁_rc_gt
        have hr₁_le : r₁.val ≤ c₁.1.1.val := Fin.le_def.mp hc₁_rc_le
        have hc₁_pos : 0 < yN c₁ := by
          by_contra hle
          have h0 : yN c₁ = 0 := le_antisymm (not_lt.mp hle) (hyN_nonneg c₁)
          have hnc₀ : c₀.1.1.val + 1 < c₀.1.2.val := by
            rcases c₀.2 with h1 | h2
            · exact h1
            · have := Fin.lt_def.mp hc₀_lt; omega
          let q₀_end : Fin (n - 1) := ⟨c₀.1.2.val - 1, by omega⟩
          have hc₀_inl : kernelConstraintMatrix ρ (.inl q₀_end) c₀ = -1 := by
            rw [(kernelConstraintMatrix_apply_lt ρ c₀ hc₀_lt q₀_end).1]
            have h1 := Fin.lt_def.mp (leftCenter_lt hS.1 hc₀_lt)
            have hc : (leftCenter ρ c₀.1.1 c₀.1.2).val ≤ q₀_end.val ∧
                q₀_end.val < c₀.1.2.val := by dsimp [q₀_end]; omega
            simp [hc]
          have hnonpos0 : ∀ c : NonConsecPair n,
              kernelConstraintMatrix ρ (.inl q₀_end) c * yN c ≤ 0 := by
            intro c
            by_cases hji : c.1.2 < c.1.1
            · by_cases heq1 : c = c₁
              · subst heq1; rw [h0, mul_zero]
              · rw [hallR0 c hji heq1, mul_zero]
            · have hij : c.1.1 < c.1.2 := by
                have := c.2
                exact Fin.lt_def.mpr (by omega)
              refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
              rw [(kernelConstraintMatrix_apply_lt ρ c hij q₀_end).1]
              split_ifs <;> norm_num
          have hle0 := sum_le_single_of_nonpos hnonpos0 c₀
          have hle0' : (kernelConstraintMatrix ρ *ᵥ yN) (.inl q₀_end) ≤ -1 * yN c₀ := by
            simpa only [Matrix.mulVec, dotProduct, hc₀_inl] using hle0
          linarith [hyN_pos (.inl q₀_end)]
        let SL_pos : Finset (NonConsecPair n) :=
          Finset.univ.filter fun c ↦ c.1.1 < c.1.2 ∧ 0 < yN c
        have hSL_ne : SL_pos.Nonempty :=
          ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_lt, hc₀_pos⟩⟩
        obtain ⟨c_max, hc_max_mem, hc_max_spec⟩ :=
          exists_max_finset SL_pos hSL_ne (fun c ↦ c.1.2.val)
        obtain ⟨_, hc_max_lt, hc_max_pos⟩ := Finset.mem_filter.mp hc_max_mem
        have hj_lt : c₁.1.1.val < c_max.1.2.val := by
          by_contra hle_j
          have hex_c' : ∃ c' : NonConsecPair n, c'.1.1 < c'.1.2 ∧ 0 < yN c' ∧ c'.1.1 ≤ c₁.1.2 := by
            by_contra hnone'
            push Not at hnone'
            have hnonpos' : ∀ c : NonConsecPair n,
                kernelConstraintMatrix ρ (.inr qi) c * yN c ≤ 0 := by
              intro c
              by_cases hij : c.1.1 < c.1.2
              · by_cases hpos_c : 0 < yN c
                · have hgt_i := hnone' c hij hpos_c
                  rw [(kernelConstraintMatrix_apply_lt ρ c hij qi).2]
                  have hf : ¬ (c.1.1.val ≤ qi.val ∧
                      qi.val < (leftCenter ρ c.1.1 c.1.2).val) := by
                    dsimp [qi]; omega
                  simp [hf]
                · have h0 : yN c = 0 := le_antisymm (not_lt.mp hpos_c) (hyN_nonneg c)
                  rw [h0, mul_zero]
              · have hji : c.1.2 < c.1.1 := by
                  have := c.2
                  exact Fin.lt_def.mpr (by omega)
                by_cases heq1 : c = c₁
                · subst heq1; rw [hc₁_inr]; linarith [hyN_nonneg c]
                · rw [hallR0 c hji heq1, mul_zero]
            have hle_neg' := sum_le_single_of_nonpos hnonpos' c₁
            have hle_neg'' : (kernelConstraintMatrix ρ *ᵥ yN) (.inr qi) ≤ -1 * yN c₁ := by
              simpa only [Matrix.mulVec, dotProduct, hc₁_inr] using hle_neg'
            linarith [hyN_pos (.inr qi)]
          obtain ⟨c', hc'_lt, hc'_pos, hc'_i_le⟩ := hex_c'
          have hc'_j_le_max : c'.1.2.val ≤ c_max.1.2.val :=
            hc_max_spec c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_lt, hc'_pos⟩)
          have hc'_j_le : c'.1.2 ≤ c₁.1.1 := Fin.le_def.mpr (by omega)
          have hl'_lt_j : leftCenter ρ c'.1.1 c'.1.2 < c'.1.2 := leftCenter_lt hS.1 hc'_lt
          have hl'_lt_r₁ : leftCenter ρ c'.1.1 c'.1.2 < r₁ := by
            by_cases hci'_j : c₁.1.2 ≤ c'.1.2
            · have h1 := leftCenter_mono_left hS.1 hR hc'_i_le hci'_j
              have h2 := leftCenter_mono_right hS.1 hR hci'_j hc'_j_le
              have h3 := leftCenter_lt_rightCenter hS.1 hR hc₁_gt
              exact (h1.trans h2).trans_lt h3
            · exact hl'_lt_j.trans ((not_le.mp hci'_j).trans hc₁_rc_gt)
          let ql' : Fin (n - 1) := ⟨(leftCenter ρ c'.1.1 c'.1.2).val, by
            have := Fin.lt_def.mp hl'_lt_j; omega⟩
          have hc'_inl_l' : kernelConstraintMatrix ρ (.inl ql') c' = -1 := by
            rw [(kernelConstraintMatrix_apply_lt ρ c' hc'_lt ql').1]
            have := Fin.lt_def.mp hl'_lt_j
            have hc : (leftCenter ρ c'.1.1 c'.1.2).val ≤ ql'.val ∧
                ql'.val < c'.1.2.val := by dsimp [ql']; omega
            simp [hc]
          have hnonpos_l' : ∀ c : NonConsecPair n,
              kernelConstraintMatrix ρ (.inl ql') c * yN c ≤ 0 := by
            intro c
            by_cases hij : c.1.1 < c.1.2
            · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
              rw [(kernelConstraintMatrix_apply_lt ρ c hij ql').1]
              split_ifs <;> norm_num
            · have hji : c.1.2 < c.1.1 := by
                have := c.2
                exact Fin.lt_def.mpr (by omega)
              by_cases heq1 : c = c₁
              · subst heq1
                rw [(kernelConstraintMatrix_apply_gt ρ c hc₁_gt ql').1]
                have hf : ¬ ((rightCenter ρ c.1.1 c.1.2).val ≤ ql'.val ∧ ql'.val < c.1.1.val) := by
                  have := Fin.lt_def.mp hl'_lt_r₁; dsimp [ql']; omega
                simp only [hf, ↓reduceIte, zero_mul, le_rfl]
              · rw [hallR0 c hji heq1, mul_zero]
          have hle_l' := sum_le_single_of_nonpos hnonpos_l' c'
          have hle_l'' : (kernelConstraintMatrix ρ *ᵥ yN) (.inl ql') ≤ -1 * yN c' := by
            simpa only [Matrix.mulVec, dotProduct, hc'_inl_l'] using hle_l'
          linarith [hyN_pos (.inl ql')]
        have hnc_max : c_max.1.1.val + 1 < c_max.1.2.val := by
          rcases c_max.2 with h1 | h2
          · exact h1
          · have := Fin.lt_def.mp hc_max_lt; omega
        let qm_end : Fin (n - 1) := ⟨c_max.1.2.val - 1, by omega⟩
        have hc_max_inl : kernelConstraintMatrix ρ (.inl qm_end) c_max = -1 := by
          rw [(kernelConstraintMatrix_apply_lt ρ c_max hc_max_lt qm_end).1]
          have h1 := Fin.lt_def.mp (leftCenter_lt hS.1 hc_max_lt)
          have hc : (leftCenter ρ c_max.1.1 c_max.1.2).val ≤ qm_end.val ∧
              qm_end.val < c_max.1.2.val := by dsimp [qm_end]; omega
          simp [hc]
        have hnonpos_m : ∀ c : NonConsecPair n,
            kernelConstraintMatrix ρ (.inl qm_end) c * yN c ≤ 0 := by
          intro c
          by_cases hij : c.1.1 < c.1.2
          · refine mul_nonpos_of_nonpos_of_nonneg ?_ (hyN_nonneg c)
            rw [(kernelConstraintMatrix_apply_lt ρ c hij qm_end).1]
            split_ifs <;> norm_num
          · have hji : c.1.2 < c.1.1 := by
              have := c.2
              exact Fin.lt_def.mpr (by omega)
            by_cases heq1 : c = c₁
            · subst heq1
              rw [(kernelConstraintMatrix_apply_gt ρ c hc₁_gt qm_end).1]
              have hf : ¬ ((rightCenter ρ c.1.1 c.1.2).val ≤ qm_end.val ∧
                  qm_end.val < c.1.1.val) := by
                dsimp [qm_end]; omega
              simp only [hf, ↓reduceIte, zero_mul, le_rfl]
            · rw [hallR0 c hji heq1, mul_zero]
        have hle_m := sum_le_single_of_nonpos hnonpos_m c_max
        have hle_m' : (kernelConstraintMatrix ρ *ᵥ yN) (.inl qm_end) ≤ -1 * yN c_max := by
          simpa only [Matrix.mulVec, dotProduct, hc_max_inl] using hle_m
        linarith [hyN_pos (.inl qm_end)]
      · -- No left-center column has positive weight; `c₁` is the unique positive column
        push Not at hexL
        have hallL0 : ∀ c : NonConsecPair n, c.1.1 < c.1.2 → yN c = 0 := fun c hij ↦
          le_antisymm (hexL c hij) (hyN_nonneg c)
        have hc₁_pos : 0 < yN c₁ := by
          by_contra hle
          have h0 : yN c₁ = 0 := le_antisymm (not_lt.mp hle) (hyN_nonneg c₁)
          apply hyN_ne
          ext c
          by_cases hji : c.1.2 < c.1.1
          · by_cases heq : c = c₁
            · subst heq; exact h0
            · exact hallR0 c hji heq
          · have hij : c.1.1 < c.1.2 := by
              have := c.2
              exact Fin.lt_def.mpr (by omega)
            exact hallL0 c hij
        have hrow_i := hyN_pos (.inr qi)
        simp only [Matrix.mulVec, dotProduct] at hrow_i
        have hsum_i : (∑ c : NonConsecPair n, kernelConstraintMatrix ρ (.inr qi) c * yN c) =
            kernelConstraintMatrix ρ (.inr qi) c₁ * yN c₁ := by
          refine Finset.sum_eq_single c₁ (fun c _ hne0 ↦ ?_) (fun h ↦ absurd (Finset.mem_univ c₁) h)
          by_cases hji : c.1.2 < c.1.1
          · rw [hallR0 c hji hne0, mul_zero]
          · have hij : c.1.1 < c.1.2 := by
              have := c.2
              exact Fin.lt_def.mpr (by omega)
            rw [hallL0 c hij, mul_zero]
        rw [hsum_i, hc₁_inr] at hrow_i
        linarith

end SufficientConditions

end RobinsonSpace

end Papers.arxiv_2602_21023
