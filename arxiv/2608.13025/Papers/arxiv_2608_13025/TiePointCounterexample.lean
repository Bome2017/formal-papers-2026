module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yair Lavi,
"A counterexample to the Foregger-Sinkhorn tie-point conjecture",
arXiv:2608.13025 (v1), https://arxiv.org/abs/2608.13025v1.
Original paper copyright (c) 2026 Yair Lavi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_13025.CounterexampleMatrix

import Papers.arxiv_2608_13025.AugmentedSupport
import Papers.arxiv_2608_13025.SupportIndecomposable

/-!
# Refutation of the Foregger--Sinkhorn Tie-Point Conjecture in Dimension Eight

This module formalizes the Foregger--Sinkhorn tie-point conjecture, transfers full
indecomposability, near decomposability, and the non-tie-point property at `(0, 4)` from the
zero-one support `Papers.arxiv_2608_13025.supportD8` to the explicit doubly stochastic
counterexample matrix `Papers.arxiv_2608_13025.counterexampleMatrix8`, and synthesizes the
complete order-eight counterexample theorem from Sections 1 and 5 of Yair Lavi, *A counterexample
to the Foregger--Sinkhorn tie-point conjecture* (`arXiv:2608.13025v1`).

## Main declarations

* `Papers.arxiv_2608_13025.isFullyIndecomposable_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.isNearlyDecomposable_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentEraseEntry_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.not_isTiePoint_counterexampleMatrix8_zero_four`: zero-pattern
  transfers establishing that `counterexampleMatrix8` is fully indecomposable and nearly
  decomposable, that augmenting `counterexampleMatrix8` at `(0, 4)` and erasing `(3, 4)` preserves
  full indecomposability, and that `(0, 4)` is not a tie point of `counterexampleMatrix8`.
* `Papers.arxiv_2608_13025.counterexampleMatrix8_lt_permanent_of_mem_face_of_ne`: strict global
  permanent minimization of `counterexampleMatrix8` against every distinct matrix in
  `doublyStochasticFace ℝ (Fin 8) prescribedZeros8`.
* `Papers.arxiv_2608_13025.ForeggerSinkhornConjectureAt`,
  `Papers.arxiv_2608_13025.foreggerSinkhornConjectureAt_def`,
  `Papers.arxiv_2608_13025.ForeggerSinkhornConjecture`,
  `Papers.arxiv_2608_13025.foreggerSinkhornConjecture_def`: the Foregger--Sinkhorn tie-point
  conjecture in fixed order `n + 1` and across all positive matrix orders.
* `Papers.arxiv_2608_13025.foreggerSinkhornConjectureAt_zero`,
  `Papers.arxiv_2608_13025.not_foreggerSinkhornConjectureAt_seven`,
  `Papers.arxiv_2608_13025.not_foreggerSinkhornConjecture`,
  `Papers.arxiv_2608_13025.exists_strict_minimizer_counterexample_foreggerSinkhorn`: vacuous
  truth in order `1`, refutation in order `8` (`n = 7`) and unconditionally, and existence on
  `Fin 8` of a strict unique global face minimizer violating the tie-point conclusion.
* `Papers.arxiv_2608_13025.foreggerSinkhorn_counterexample_fin8`: self-contained synthesis of
  all assertions of Theorem 1 of `arXiv:2608.13025v1`.

## Source correspondence

* Section 1, Tie-point conjecture (`c41-counterexample.tex`, lines 73--78):
  `Papers.arxiv_2608_13025.ForeggerSinkhornConjectureAt`,
  `Papers.arxiv_2608_13025.ForeggerSinkhornConjecture`,
  `Papers.arxiv_2608_13025.foreggerSinkhornConjectureAt_zero`.
* Section 1.1, Theorem 1 (`c41-counterexample.tex`, lines 122--162):
  `Papers.arxiv_2608_13025.counterexampleMatrix8_lt_permanent_of_mem_face_of_ne`,
  `Papers.arxiv_2608_13025.foreggerSinkhorn_counterexample_fin8`.
* Section 5, concluding synthesis (`c41-counterexample.tex`, lines 708--711):
  `Papers.arxiv_2608_13025.isFullyIndecomposable_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.isNearlyDecomposable_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.isFullyIndecomposable_augmentEraseEntry_counterexampleMatrix8`,
  `Papers.arxiv_2608_13025.not_isTiePoint_counterexampleMatrix8_zero_four`,
  `Papers.arxiv_2608_13025.not_foreggerSinkhornConjectureAt_seven`,
  `Papers.arxiv_2608_13025.not_foreggerSinkhornConjecture`,
  `Papers.arxiv_2608_13025.exists_strict_minimizer_counterexample_foreggerSinkhorn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13025

open Matrix

/-! ### 1. Support-invariance transfers and strict global minimization -/

/-- The $8 \times 8$ counterexample matrix `counterexampleMatrix8` is fully indecomposable. -/
theorem isFullyIndecomposable_counterexampleMatrix8 :
    counterexampleMatrix8.IsFullyIndecomposable :=
  (isFullyIndecomposable_congr counterexampleMatrix8_eq_zero_iff).mpr
    isFullyIndecomposable_supportD8

/-- The $8 \times 8$ counterexample matrix `counterexampleMatrix8` is nearly decomposable. -/
theorem isNearlyDecomposable_counterexampleMatrix8 :
    counterexampleMatrix8.IsNearlyDecomposable :=
  (isNearlyDecomposable_congr counterexampleMatrix8_eq_zero_iff).mpr
    isNearlyDecomposable_supportD8

/-- Augmenting `counterexampleMatrix8` at `(0, 4)` and erasing `(3, 4)` yields a fully
indecomposable matrix. -/
theorem isFullyIndecomposable_augmentEraseEntry_counterexampleMatrix8 :
    (counterexampleMatrix8.augmentEraseEntry (0, 4) (3, 4)).IsFullyIndecomposable := by
  have haug : ∀ r c,
      counterexampleMatrix8.augmentEraseEntry (0, 4) (3, 4) r c = 0 ↔
        supportD8.augmentEraseEntry (0, 4) (3, 4) r c = 0 := fun r c ↦ by
    by_cases hre : (r, c) = (3, 4)
    · simp [hre]
    · by_cases hrg : (r, c) = (0, 4)
      · simp [hrg]
      · simp [hre, hrg, counterexampleMatrix8_eq_zero_iff r c]
  exact (isFullyIndecomposable_congr haug).mpr isFullyIndecomposable_augmentEraseEntry_supportD8

/-- The prescribed zero position `(0, 4)` (row $1$, column $5$ in $1$-based indexing) is not a tie
point of `counterexampleMatrix8`. -/
theorem not_isTiePoint_counterexampleMatrix8_zero_four :
    ¬ counterexampleMatrix8.IsTiePoint (0, 4) :=
  mt (isTiePoint_congr counterexampleMatrix8_eq_zero_iff).mp not_isTiePoint_supportD8_zero_four

/-- Every matrix in `doublyStochasticFace ℝ (Fin 8) prescribedZeros8` distinct from
`counterexampleMatrix8` has permanent strictly greater than `counterexampleMatrix8.permanent`. -/
theorem counterexampleMatrix8_lt_permanent_of_mem_face_of_ne {M : Matrix (Fin 8) (Fin 8) ℝ}
    (hM : M ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8)
    (hne : M ≠ counterexampleMatrix8) :
    counterexampleMatrix8.permanent < M.permanent := by
  refine lt_of_le_of_ne (counterexampleMatrix8_le_permanent_of_mem_face hM) fun heq ↦ hne ?_
  exact (permanent_eq_counterexampleMatrix8_iff_of_mem_face hM).mp heq.symm

/-! ### 2. The Foregger--Sinkhorn tie-point conjecture and its refutation -/

/-- The Foregger--Sinkhorn tie-point conjecture in matrix order `n + 1`: for every prescribed zero
set `Z`, every nearly decomposable matrix `A` minimizing the permanent on
`doublyStochasticFace ℝ (Fin (n + 1)) Z`, and every prescribed zero `(i, j) ∈ Z` whose `(i, j)`
permanental minor strictly exceeds `A.permanent`, the position `(i, j)` is a tie point of `A`. -/
def ForeggerSinkhornConjectureAt (n : ℕ) : Prop :=
  ∀ (Z : Set (Fin (n + 1) × Fin (n + 1))) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)),
    A ∈ doublyStochasticFace ℝ (Fin (n + 1)) Z →
    A.IsNearlyDecomposable →
    (∀ B ∈ doublyStochasticFace ℝ (Fin (n + 1)) Z, A.permanent ≤ B.permanent) →
    (i, j) ∈ Z →
    A.permanent < (A.submatrixSuccAbove i j).permanent →
    A.IsTiePoint (i, j)

theorem foreggerSinkhornConjectureAt_def (n : ℕ) :
    ForeggerSinkhornConjectureAt n ↔
      ∀ (Z : Set (Fin (n + 1) × Fin (n + 1))) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (i j : Fin (n + 1)),
        A ∈ doublyStochasticFace ℝ (Fin (n + 1)) Z →
        A.IsNearlyDecomposable →
        (∀ B ∈ doublyStochasticFace ℝ (Fin (n + 1)) Z, A.permanent ≤ B.permanent) →
        (i, j) ∈ Z →
        A.permanent < (A.submatrixSuccAbove i j).permanent →
        A.IsTiePoint (i, j) := by
  rfl

/-- The Foregger--Sinkhorn tie-point conjecture across all positive matrix orders `n + 1`. -/
def ForeggerSinkhornConjecture : Prop :=
  ∀ n : ℕ, ForeggerSinkhornConjectureAt n

theorem foreggerSinkhornConjecture_def :
    ForeggerSinkhornConjecture ↔ ∀ n : ℕ, ForeggerSinkhornConjectureAt n := by
  rfl

/-- In matrix order `1` (`n = 0`), `ForeggerSinkhornConjectureAt 0` holds vacuously because no
`1 × 1` doubly stochastic matrix can vanish at a prescribed zero position. -/
theorem foreggerSinkhornConjectureAt_zero : ForeggerSinkhornConjectureAt 0 := by
  rw [foreggerSinkhornConjectureAt_def]
  intro Z A i j hA _ _ hij _
  have hcard := two_le_card_of_mem_doublyStochasticFace hA hij
  rw [Fintype.card_fin] at hcard
  omega

/-- The Foregger--Sinkhorn tie-point conjecture fails in matrix order `8` (`n = 7`), refuted by
`prescribedZeros8`, `counterexampleMatrix8`, and the prescribed zero `(0, 4)`. -/
theorem not_foreggerSinkhornConjectureAt_seven : ¬ ForeggerSinkhornConjectureAt 7 := by
  rw [foreggerSinkhornConjectureAt_def]
  intro h
  exact not_isTiePoint_counterexampleMatrix8_zero_four
    (h prescribedZeros8 counterexampleMatrix8 0 4
      counterexampleMatrix8_mem_face
      isNearlyDecomposable_counterexampleMatrix8
      (fun _ hB ↦ counterexampleMatrix8_le_permanent_of_mem_face hB)
      zero_four_mem_prescribedZeros8
      permanent_counterexampleMatrix8_lt_submatrixSuccAbove)

/-- The Foregger--Sinkhorn tie-point conjecture is false. -/
theorem not_foreggerSinkhornConjecture : ¬ ForeggerSinkhornConjecture := by
  rw [foreggerSinkhornConjecture_def]
  exact fun h ↦ not_foreggerSinkhornConjectureAt_seven (h 7)

/-- On `Fin 8`, there exist a prescribed zero set `Z`, a nearly decomposable matrix
`A ∈ doublyStochasticFace ℝ (Fin 8) Z` that is the strict unique global minimizer of the permanent
on `doublyStochasticFace ℝ (Fin 8) Z`, and a prescribed zero `(i, j) ∈ Z` whose `(i, j)`
permanental minor strictly exceeds `A.permanent` while `(i, j)` is not a tie point of `A`. -/
theorem exists_strict_minimizer_counterexample_foreggerSinkhorn :
    ∃ (Z : Set (Fin 8 × Fin 8)) (A : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8),
      A ∈ doublyStochasticFace ℝ (Fin 8) Z ∧
      A.IsNearlyDecomposable ∧
      (∀ B ∈ doublyStochasticFace ℝ (Fin 8) Z, B ≠ A → A.permanent < B.permanent) ∧
      (i, j) ∈ Z ∧
      A.permanent < (A.submatrixSuccAbove i j).permanent ∧
      ¬ A.IsTiePoint (i, j) :=
  ⟨prescribedZeros8, counterexampleMatrix8, 0, 4,
    counterexampleMatrix8_mem_face,
    isNearlyDecomposable_counterexampleMatrix8,
    fun _ hB hne ↦ counterexampleMatrix8_lt_permanent_of_mem_face_of_ne hB hne,
    zero_four_mem_prescribedZeros8,
    permanent_counterexampleMatrix8_lt_submatrixSuccAbove,
    not_isTiePoint_counterexampleMatrix8_zero_four⟩

/-! ### 3. Complete synthesis of the order-eight counterexample -/

/-- Complete order-eight counterexample synthesis:
1. the cubic $7\beta^3 - 13\beta^2 + 12\beta - 4 = 0$ has a unique root in $(59 / 100, 3 / 5)$;
2. `betaRoot` belongs to $(59 / 100, 3 / 5)$ and satisfies
   $7\beta^3 - 13\beta^2 + 12\beta - 4 = 0$;
3. both `supportD8` and `counterexampleMatrix8` are nearly decomposable;
4. `counterexampleMatrix8` has entry support equal to that of `supportD8`;
5. `counterexampleMatrix8` belongs to `doublyStochasticFace ℝ (Fin 8) prescribedZeros8` and is the
   unique global minimizer of the permanent on that closed face;
6. `counterexampleMatrix8.permanent = (13233 * betaRoot ^ 2 - 10268 * betaRoot + 2536) / 67228`;
7. `(0, 4) ∈ prescribedZeros8`, and the permanental cofactor excess at `(0, 4)` equals
   `(286 + 1599 * betaRoot - 3232 * betaRoot ^ 2) / 9604`, which strictly exceeds `2047 / 240100`;
8. `(0, 4)` is neither a tie point of `supportD8` nor a tie point of `counterexampleMatrix8`;
9. `ForeggerSinkhornConjecture` is false. -/
theorem foreggerSinkhorn_counterexample_fin8 :
    (∃! β : ℝ, β ∈ Set.Ioo (59 / 100) (3 / 5) ∧
      7 * β ^ 3 - 13 * β ^ 2 + 12 * β - 4 = 0) ∧
    (betaRoot ∈ Set.Ioo (59 / 100) (3 / 5) ∧
      7 * betaRoot ^ 3 - 13 * betaRoot ^ 2 + 12 * betaRoot - 4 = 0) ∧
    (supportD8.IsNearlyDecomposable ∧ counterexampleMatrix8.IsNearlyDecomposable) ∧
    counterexampleMatrix8.entrySupport = supportD8.entrySupport ∧
    (counterexampleMatrix8 ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8 ∧
      ∀ M ∈ doublyStochasticFace ℝ (Fin 8) prescribedZeros8,
        counterexampleMatrix8.permanent ≤ M.permanent ∧
          (M.permanent = counterexampleMatrix8.permanent ↔ M = counterexampleMatrix8)) ∧
    counterexampleMatrix8.permanent =
      (13233 * betaRoot ^ 2 - 10268 * betaRoot + 2536) / 67228 ∧
    (((0 : Fin 8), (4 : Fin 8)) ∈ prescribedZeros8 ∧
      (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent -
        counterexampleMatrix8.permanent =
          (286 + 1599 * betaRoot - 3232 * betaRoot ^ 2) / 9604 ∧
      (2047 : ℝ) / 240100 <
        (counterexampleMatrix8.submatrixSuccAbove 0 4).permanent -
          counterexampleMatrix8.permanent) ∧
    (¬ supportD8.IsTiePoint (0, 4) ∧ ¬ counterexampleMatrix8.IsTiePoint (0, 4)) ∧
    ¬ ForeggerSinkhornConjecture :=
  ⟨by simpa only [cubicG_def] using existsUnique_cubicG_eq_zero_mem_Ioo,
   ⟨betaRoot_mem_Ioo, by simpa only [cubicG_def] using cubicG_betaRoot⟩,
   ⟨isNearlyDecomposable_supportD8, isNearlyDecomposable_counterexampleMatrix8⟩,
   entrySupport_counterexampleMatrix8,
   ⟨counterexampleMatrix8_mem_face, fun _ hM ↦
     ⟨counterexampleMatrix8_le_permanent_of_mem_face hM,
       permanent_eq_counterexampleMatrix8_iff_of_mem_face hM⟩⟩,
   permanent_counterexampleMatrix8,
   ⟨zero_four_mem_prescribedZeros8,
     permanent_submatrixSuccAbove_sub_permanent_counterexampleMatrix8,
     two_thousand_forty_seven_lt_permanent_diff_counterexampleMatrix8⟩,
   ⟨not_isTiePoint_supportD8_zero_four, not_isTiePoint_counterexampleMatrix8_zero_four⟩,
   not_foreggerSinkhornConjecture⟩

end Papers.arxiv_2608_13025
