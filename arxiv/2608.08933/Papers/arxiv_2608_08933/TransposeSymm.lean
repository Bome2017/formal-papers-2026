/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Lavi, "The Maximum of
   $\mathrm{per}(I-A)$ in Odd Order", arXiv:2608.08933 (v1),
   https://arxiv.org/abs/2608.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08933.ThreeTwoPerms
public import Papers.arxiv_2608_08933.TopLayer

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Charge and Transpose Symmetrization

This module formalizes the local triangle charge, the symmetric cubic polynomial `\Phi`, the local
transpose identity, the transpose-symmetrization theorem, and the `Fin 5` counterexample to the
unaveraged local comparison in Section 4 of Yair Lavi, "The Maximum of $\mathrm{per}(I-A)$ in Odd
Order" (`arXiv:2608.08933v1`).

## Main declarations

* `localCharge`, `localCharge_def`, `localCharge_eq_sub_triangleOrientWeight`, `localCharge_triple`:
  local triangle charge `K_T(A)` on `3`-element subsets `T`.
* `evenCycleMass_sub_threeCycleMass_eq_sum`: local expansion of the global triangle charge
  `m_k(A) - Q_3(A)` over `3`-element subsets `T`.
* `phiFunc`, `phiFunc_eq_mul_sub`, `phiFunc_eq_sum_sq`, `phiFunc_nonneg`, `localCharge_of_isSymm`:
  the symmetric cubic polynomial `\Phi(x, y, z)`, its algebraic factorizations, nonnegativity, and
  agreement with `localCharge` on symmetric matrices.
* `localTransposeLoss`, `localTransposeLoss_nonneg`, `entry_symm_skew_decomp`,
  `local_transpose_identity`: symmetric-skew decomposition and the local transpose identity for
  `(K_T(A) + K_T(Aᵀ)) / 2`.
* `symmetrize`, `symmetrize_apply`, `symmetrize_isSymm`, `symmetrize_mem_doublyStochastic`,
  `symmProd_apply_eq_sub_sq`, `symmProd_nonneg_and_le_symmetrize_sq`, `matching_charge_term_le`,
  `mutualPairHafnian_le_symmetrize`, `transpose_symmetrization`: monotonicity of the triangle
  charge under `A ↦ (A + Aᵀ) / 2` on doubly stochastic matrices of odd order.
* `remarkWitnessMatrix`, `remarkWitnessMatrix_mem_doublyStochastic`,
  `remark_unaveraged_local_charge_false`: explicit `5 × 5` doubly stochastic matrix witnessing the
  `1 / 8` failure of the unaveraged local charge inequality.

## Source correspondence

Corresponds to `kim-roush-odd-order-maximum.tex`
(`arXiv:2608.08933v1`), Section 4:
* Equation `(4.4)`: `localCharge`, `localCharge_def`, `localCharge_eq_sub_triangleOrientWeight`,
  `localCharge_triple`.
* Equation `(4.5)`: `evenCycleMass_sub_threeCycleMass_eq_sum`.
* Equation `(4.6)`: `phiFunc`, `phiFunc_def`, `phiFunc_eq_mul_sub`, `phiFunc_eq_sum_sq`,
  `phiFunc_nonneg`, `localCharge_of_isSymm`.
* Lemma 4.1 (`(4.7)`--`(4.9)`): `entry_symm_skew_decomp`, `localTransposeLoss`,
  `localTransposeLoss_def`, `localTransposeLoss_nonneg`, `local_transpose_identity`.
* Theorem 4.2 (`(4.10)`--`(4.12)`): `symmetrize`, `symmetrize_isSymm`,
  `symmetrize_mem_doublyStochastic`, `symmProd_apply_eq_sub_sq`,
  `symmProd_nonneg_and_le_symmetrize_sq`, `matching_charge_term_le`,
  `mutualPairHafnian_le_symmetrize`, `transpose_symmetrization`.
* Remark 4.3 (`(4.13)`): `remarkWitnessMatrix`, `remarkWitnessMatrix_mem_doublyStochastic`,
  `localCharge_remarkWitnessMatrix`, `remark_unaveraged_local_charge_false`.
-/

public section

namespace Papers.arxiv_2608_08933

open Matrix

/-! ### 1. Local triangle charge and triple-subset expansion -/

section LocalCharge

/-- Local triangle charge `K_T(A)` attached to a finite subset `T : Finset α`, subtracting one
third of the six directed `3`-cycle weights on `T` from the six tail-and-pair weights on `T`. -/
noncomputable def localCharge {α : Type*} [DecidableEq α] (A : Matrix α α ℝ) (T : Finset α) : ℝ :=
  (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1) -
    (1 / 3 : ℝ) * (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1)

/-- Definitional expansion of `localCharge`. -/
theorem localCharge_def {α : Type*} [DecidableEq α] (A : Matrix α α ℝ) (T : Finset α) :
    localCharge A T =
      (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1) -
        (1 / 3 : ℝ) * (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1) := by
  rfl

/-- `localCharge A T` equals the sum of tail-and-pair weights on `T` minus
`triangleOrientWeight A T`. -/
theorem localCharge_eq_sub_triangleOrientWeight {α : Type*} [DecidableEq α]
    (A : Matrix α α ℝ) (T : Finset α) :
    localCharge A T =
      (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1) -
        triangleOrientWeight A T := by
  rw [localCharge_def, triangleOrientWeight_def]

/-- Explicit six-term minus two-term formula for `localCharge A {i, j, l}` on pairwise distinct
vertices `i, j, l`. -/
theorem localCharge_triple {α : Type*} [DecidableEq α] (A : Matrix α α ℝ)
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    localCharge A {i, j, l} =
      (A i j * A j l * A l j + A j l * A l i * A i l + A l i * A i j * A j i +
        A i l * A l j * A j l + A l j * A j i * A i j + A j i * A i l * A l i) -
        (A i j * A j l * A l i + A i l * A l j * A j i) := by
  rw [localCharge_eq_sub_triangleOrientWeight, sum_distinctTriplesIn_triple hij hil hjl,
    triangleOrientWeight_triple A hij hil hjl]

/-- On a finite type of odd cardinality `2 * k + 1`, the global triangle charge
`evenCycleMass A k - threeCycleMass A` decomposes over `3`-element subsets `T` as the sum of
`localCharge A T * mutualPairHafnian A T`. -/
theorem evenCycleMass_sub_threeCycleMass_eq_sum {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) (A : Matrix α α ℝ) :
    evenCycleMass A k - threeCycleMass A =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        localCharge A T * mutualPairHafnian A T := by
  rw [evenCycleMass_top_eq_sum_triple hcard A, sum_distinctTriples_eq_sum_powersetCard,
    threeCycleMass_eq_sum_powersetCard hcard A, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have htop :
      (∑ p ∈ distinctTriplesIn T,
          A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1 *
            mutualPairHafnian A {p.1, p.2.1, p.2.2}) =
        (∑ p ∈ distinctTriplesIn T, A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.2.1) *
          mutualPairHafnian A T := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [pairSet_eq_of_mem_distinctTriplesIn hT hp]
  rw [htop, ← sub_mul, ← localCharge_eq_sub_triangleOrientWeight]

end LocalCharge

/-! ### 2. The cubic polynomial `\Phi` and the local transpose identity -/

section LocalTransposeIdentity

/-- Symmetric cubic polynomial
`\Phi(x, y, z) = x * y * (x + y) + y * z * (y + z) + z * x * (z + x) - 2 * x * y * z`
representing the local triangle charge of a symmetric matrix. -/
def phiFunc (x y z : ℝ) : ℝ :=
  x * y * (x + y) + y * z * (y + z) + z * x * (z + x) - 2 * x * y * z

/-- Definitional expansion of `phiFunc`. -/
theorem phiFunc_def (x y z : ℝ) :
    phiFunc x y z = x * y * (x + y) + y * z * (y + z) + z * x * (z + x) - 2 * x * y * z := by
  rfl

/-- Product-minus-monomial factorization
`phiFunc x y z = (x + y) * (y + z) * (z + x) - 4 * x * y * z`. -/
theorem phiFunc_eq_mul_sub (x y z : ℝ) :
    phiFunc x y z = (x + y) * (y + z) * (z + x) - 4 * x * y * z := by
  rw [phiFunc_def]
  ring

/-- Sum-of-squares decomposition
`phiFunc x y z = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 + 4 * x * y * z`. -/
theorem phiFunc_eq_sum_sq (x y z : ℝ) :
    phiFunc x y z = x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 + 4 * x * y * z := by
  rw [phiFunc_def]
  ring

/-- `phiFunc x y z` is nonnegative whenever `x, y, z ≥ 0`. -/
theorem phiFunc_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ phiFunc x y z := by
  rw [phiFunc_eq_sum_sq]
  positivity

/-- For a symmetric matrix `X` and pairwise distinct vertices `i, j, l`, the local triangle charge
`localCharge X {i, j, l}` equals `phiFunc (X i j) (X j l) (X l i)`. -/
theorem localCharge_of_isSymm {α : Type*} [DecidableEq α] {X : Matrix α α ℝ} (hX : X.IsSymm)
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    localCharge X {i, j, l} = phiFunc (X i j) (X j l) (X l i) := by
  rw [localCharge_triple X hij hil hjl, phiFunc_def, hX.apply i j, hX.apply j l, hX.apply l i]
  ring

/-- Additive transpose symmetrization `(1 / 2) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmetrize {α : Type*} (A : Matrix α α ℝ) : Matrix α α ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional expansion of `symmetrize`. -/
theorem symmetrize_def {α : Type*} (A : Matrix α α ℝ) :
    symmetrize A = (1 / 2 : ℝ) • (A + Aᵀ) := by
  rfl

/-- Entrywise evaluation of `symmetrize`. -/
@[simp]
theorem symmetrize_apply {α : Type*} (A : Matrix α α ℝ) (i j : α) :
    symmetrize A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symmetrize_def]

/-- `symmetrize A` is symmetric for every matrix `A`. -/
theorem symmetrize_isSymm {α : Type*} (A : Matrix α α ℝ) : (symmetrize A).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [add_comm]

/-- `symmetrize A` belongs to `doublyStochastic ℝ α` whenever `A ∈ doublyStochastic ℝ α`. -/
theorem symmetrize_mem_doublyStochastic {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α) :
    symmetrize A ∈ doublyStochastic ℝ α := by
  have hAT : Aᵀ ∈ doublyStochastic ℝ α := transpose_mem_doublyStochastic_iff.mpr hA
  have hconv := convex_doublyStochastic hA hAT
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rwa [← smul_add, ← symmetrize_def] at hconv

/-- Decomposition of an off-diagonal matrix pair `(A u v, A v u)` into its symmetric average
`symmetrize A u v` and skew half-difference `(A u v - A v u) / 2`. -/
theorem entry_symm_skew_decomp {α : Type*} (A : Matrix α α ℝ) (u v : α) :
    A u v = symmetrize A u v + (A u v - A v u) / 2 ∧
      A v u = symmetrize A u v - (A u v - A v u) / 2 := by
  simp only [symmetrize_apply]
  constructor <;> ring

/-- Quadratic skew-part loss
`D_T = y * (p + r) ^ 2 + z * (p + q) ^ 2 + x * (q + r) ^ 2` arising in the transpose average of
`localCharge`. -/
def localTransposeLoss (x y z p q r : ℝ) : ℝ :=
  y * (p + r) ^ 2 + z * (p + q) ^ 2 + x * (q + r) ^ 2

/-- Definitional expansion of `localTransposeLoss`. -/
theorem localTransposeLoss_def (x y z p q r : ℝ) :
    localTransposeLoss x y z p q r = y * (p + r) ^ 2 + z * (p + q) ^ 2 + x * (q + r) ^ 2 := by
  rfl

/-- `localTransposeLoss x y z p q r` is nonnegative whenever `x, y, z ≥ 0`. -/
theorem localTransposeLoss_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (p q r : ℝ) : 0 ≤ localTransposeLoss x y z p q r := by
  rw [localTransposeLoss_def]
  positivity

/-- Local transpose identity: for any real square matrix `A` and pairwise distinct vertices
`i, j, l`, averaging `localCharge A {i, j, l}` and `localCharge Aᵀ {i, j, l}` yields
`phiFunc x y z - localTransposeLoss x y z p q r` in terms of the symmetric averages `x, y, z` and
skew half-differences `p, q, r` along the cyclic orientation `i → j → l → i`. -/
theorem local_transpose_identity {α : Type*} [DecidableEq α] (A : Matrix α α ℝ)
    {i j l : α} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    let x := (A i j + A j i) / 2
    let y := (A j l + A l j) / 2
    let z := (A l i + A i l) / 2
    let p := (A i j - A j i) / 2
    let q := (A j l - A l j) / 2
    let r := (A l i - A i l) / 2
    (localCharge A {i, j, l} + localCharge Aᵀ {i, j, l}) / 2 =
      phiFunc x y z - localTransposeLoss x y z p q r := by
  dsimp only
  rw [localCharge_triple A hij hil hjl, localCharge_triple Aᵀ hij hil hjl, phiFunc_def,
    localTransposeLoss_def]
  simp only [Matrix.transpose_apply]
  ring

end LocalTransposeIdentity

/-! ### 3. Transpose symmetrization of the triangle charge -/

section TransposeSymmetrization

/-- Entrywise Hadamard-transpose product `symmProd A r s` expressed as the difference of squares
`(symmetrize A r s) ^ 2 - ((A r s - A s r) / 2) ^ 2`. -/
theorem symmProd_apply_eq_sub_sq {α : Type*} (A : Matrix α α ℝ) (r s : α) :
    symmProd A r s = (symmetrize A r s) ^ 2 - ((A r s - A s r) / 2) ^ 2 := by
  simp only [symmProd_apply, symmetrize_apply]
  ring

/-- For `symmetrize A`, `symmProd (symmetrize A) r s` equals `(symmetrize A r s) ^ 2`. -/
theorem symmProd_symmetrize_apply {α : Type*} (A : Matrix α α ℝ) (r s : α) :
    symmProd (symmetrize A) r s = (symmetrize A r s) ^ 2 := by
  rw [symmProd_apply, (symmetrize_isSymm A).apply r s, sq]

/-- For nonnegative off-diagonal entries `A r s, A s r ≥ 0`, the mutual-pair weight
`symmProd A r s = x_{rs}^2 - κ_{rs}^2` satisfies
`0 ≤ symmProd A r s ≤ (symmetrize A r s) ^ 2`. -/
theorem symmProd_nonneg_and_le_symmetrize_sq {α : Type*} {A : Matrix α α ℝ} {r s : α}
    (hr : 0 ≤ A r s) (hs : 0 ≤ A s r) :
    0 ≤ symmProd A r s ∧ symmProd A r s ≤ (symmetrize A r s) ^ 2 := by
  refine ⟨by rw [symmProd_apply]; exact mul_nonneg hr hs, ?_⟩
  rw [symmProd_apply_eq_sub_sq]
  linarith [sq_nonneg ((A r s - A s r) / 2)]

/-- Matching-by-matching upper bound for the symmetrized local charge expansion: for `0 ≤ phiVal`,
`0 ≤ lossVal`, and nonnegative matrix entries, the product of `(phiVal - lossVal)` with any outside
perfect-matching weight of `symmProd A` is at most `phiVal` times the corresponding matching weight
of `symmProd (symmetrize A)`. -/
theorem matching_charge_term_le {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (T : Finset α) {phiVal lossVal : ℝ}
    (hphi : 0 ≤ phiVal) (hloss : 0 ≤ lossVal)
    (ν : TauCeti.PerfectMatching {x : α // x ∉ T}) :
    (phiVal - lossVal) *
        (∏ e ∈ Matrix.matchingPairs ν,
          Matrix.hafnianPairWeight
            ((symmProd A).submatrix (Subtype.val : {x : α // x ∉ T} → α) Subtype.val) e) ≤
      phiVal *
        (∏ e ∈ Matrix.matchingPairs ν,
          Matrix.hafnianPairWeight
            ((symmProd (symmetrize A)).submatrix
              (Subtype.val : {x : α // x ∉ T} → α) Subtype.val) e) := by
  let WA : Matrix {x : α // x ∉ T} {x : α // x ∉ T} ℝ :=
    (symmProd A).submatrix Subtype.val Subtype.val
  let WX : Matrix {x : α // x ∉ T} {x : α // x ∉ T} ℝ :=
    (symmProd (symmetrize A)).submatrix Subtype.val Subtype.val
  have hWA_nonneg : ∀ u v : {x : α // x ∉ T}, 0 ≤ WA u v := fun u v ↦
    (symmProd_nonneg_and_le_symmetrize_sq (hA u.1 v.1) (hA v.1 u.1)).1
  have hWX_nonneg : ∀ u v : {x : α // x ∉ T}, 0 ≤ WX u v := fun u v ↦ by
    dsimp [WX]
    rw [symmProd_symmetrize_apply]
    exact sq_nonneg _
  have hWA_le_WX : ∀ u v : {x : α // x ∉ T}, WA u v ≤ WX u v := fun u v ↦ by
    dsimp [WA, WX]
    rw [symmProd_symmetrize_apply]
    exact (symmProd_nonneg_and_le_symmetrize_sq (hA u.1 v.1) (hA v.1 u.1)).2
  have hprodA_nonneg : 0 ≤ ∏ e ∈ Matrix.matchingPairs ν, Matrix.hafnianPairWeight WA e :=
    Finset.prod_nonneg fun e _ ↦ Matrix.hafnianPairWeight_nonneg hWA_nonneg e
  have hprodX_nonneg : 0 ≤ ∏ e ∈ Matrix.matchingPairs ν, Matrix.hafnianPairWeight WX e :=
    Finset.prod_nonneg fun e _ ↦ Matrix.hafnianPairWeight_nonneg hWX_nonneg e
  rcases le_or_gt (phiVal - lossVal) 0 with hsign | hsign
  · exact (mul_nonpos_of_nonpos_of_nonneg hsign hprodA_nonneg).trans
      (mul_nonneg hphi hprodX_nonneg)
  · have hprod_le :
        (∏ e ∈ Matrix.matchingPairs ν, Matrix.hafnianPairWeight WA e) ≤
          ∏ e ∈ Matrix.matchingPairs ν, Matrix.hafnianPairWeight WX e :=
      Finset.prod_le_prod₀ (fun e _ ↦ Matrix.hafnianPairWeight_nonneg hWA_nonneg e)
        fun e _ ↦ Matrix.hafnianPairWeight_le_hafnianPairWeight hWA_le_WX e
    exact (mul_le_mul_of_nonneg_right (by linarith) hprodA_nonneg).trans
      (mul_le_mul_of_nonneg_left hprod_le hphi)

/-- Outside mutual-pair hafnians are nondecreasing under `symmetrize` for nonnegative matrices. -/
theorem mutualPairHafnian_le_symmetrize {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (T : Finset α) :
    mutualPairHafnian A T ≤ mutualPairHafnian (symmetrize A) T := by
  rw [mutualPairHafnian_def, mutualPairHafnian_def]
  refine Matrix.hafnian_mono (fun u v ↦ ?_) (fun u v ↦ ?_)
  · exact (symmProd_nonneg_and_le_symmetrize_sq (hA u.1 v.1) (hA v.1 u.1)).1
  · dsimp
    rw [symmProd_symmetrize_apply]
    exact (symmProd_nonneg_and_le_symmetrize_sq (hA u.1 v.1) (hA v.1 u.1)).2

/-- Transpose symmetrization inequality: for every doubly stochastic matrix `A` on a finite type of
odd cardinality `2 * k + 1`, replacing `A` by `symmetrize A = (1 / 2) • (A + Aᵀ)` does not decrease
the triangle charge `evenCycleMass · k - threeCycleMass ·`. -/
theorem transpose_symmetrization {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k + 1) {A : Matrix α α ℝ} (hA : A ∈ doublyStochastic ℝ α) :
    evenCycleMass A k - threeCycleMass A ≤
      evenCycleMass (symmetrize A) k - threeCycleMass (symmetrize A) := by
  have hnonneg : ∀ i j : α, 0 ≤ A i j := fun i j ↦ nonneg_of_mem_doublyStochastic hA
  have havg : evenCycleMass A k - threeCycleMass A =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
        ((localCharge A T + localCharge Aᵀ T) / 2) * mutualPairHafnian A T := by
    have h1 := evenCycleMass_sub_threeCycleMass_eq_sum hcard A
    have h2 := evenCycleMass_sub_threeCycleMass_eq_sum hcard Aᵀ
    rw [evenCycleMass_top_transpose hcard hA, threeCycleMass_transpose A] at h2
    have hsum : (evenCycleMass A k - threeCycleMass A) + (evenCycleMass A k - threeCycleMass A) =
        ∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
          (localCharge A T * mutualPairHafnian A T +
            localCharge Aᵀ T * mutualPairHafnian Aᵀ T) := by
      rw [Finset.sum_add_distrib, ← h1, ← h2]
    calc
      evenCycleMass A k - threeCycleMass A
          = ((evenCycleMass A k - threeCycleMass A) +
              (evenCycleMass A k - threeCycleMass A)) / 2 := by ring
      _ = (∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
            (localCharge A T * mutualPairHafnian A T +
              localCharge Aᵀ T * mutualPairHafnian Aᵀ T)) / 2 := by rw [hsum]
      _ = ∑ T ∈ (Finset.univ : Finset α).powersetCard 3,
            ((localCharge A T + localCharge Aᵀ T) / 2) * mutualPairHafnian A T := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [mutualPairHafnian_transpose]
          ring
  rw [havg, evenCycleMass_sub_threeCycleMass_eq_sum hcard (symmetrize A)]
  refine Finset.sum_le_sum fun T hT ↦ ?_
  have hcard3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
  obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := Finset.card_eq_three.mp hcard3
  have hid := local_transpose_identity A hij hil hjl
  dsimp only at hid
  rw [hid, localCharge_of_isSymm (symmetrize_isSymm A) hij hil hjl]
  have hx : symmetrize A i j = (A i j + A j i) / 2 := by
    rw [symmetrize_apply]
    ring
  have hy : symmetrize A j l = (A j l + A l j) / 2 := by
    rw [symmetrize_apply]
    ring
  have hz : symmetrize A l i = (A l i + A i l) / 2 := by
    rw [symmetrize_apply]
    ring
  rw [hx, hy, hz]
  have hx0 : 0 ≤ (A i j + A j i) / 2 := by linarith [hnonneg i j, hnonneg j i]
  have hy0 : 0 ≤ (A j l + A l j) / 2 := by linarith [hnonneg j l, hnonneg l j]
  have hz0 : 0 ≤ (A l i + A i l) / 2 := by linarith [hnonneg l i, hnonneg i l]
  have hphi0 := phiFunc_nonneg hx0 hy0 hz0
  have hloss0 := localTransposeLoss_nonneg hx0 hy0 hz0
    ((A i j - A j i) / 2) ((A j l - A l j) / 2) ((A l i - A i l) / 2)
  rw [mutualPairHafnian_def, mutualPairHafnian_def, Matrix.hafnian_def, Matrix.hafnian_def,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun ν _ ↦
    matching_charge_term_le hnonneg {i, j, l} hphi0 hloss0 ν

end TransposeSymmetrization

/-! ### 4. Counterexample to the unaveraged local inequality -/

section UnaveragedCounterexample

/-- Explicit `5 × 5` doubly stochastic matrix realizing the six off-diagonal entries
`(0, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0)` on the triple `{0, 1, 2}` and witnessing the necessity of
transpose averaging. -/
noncomputable def remarkWitnessMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 1 / 2, 1 / 2, 0],
    ![1 / 2, 0, 1 / 2, 0, 0],
    ![1 / 2, 0, 0, 0, 1 / 2],
    ![0, 1 / 2, 0, 0, 1 / 2],
    ![0, 1 / 2, 0, 1 / 2, 0]]

/-- `remarkWitnessMatrix` is a doubly stochastic `5 × 5` matrix. -/
theorem remarkWitnessMatrix_mem_doublyStochastic :
    remarkWitnessMatrix ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [remarkWitnessMatrix]
  · intro i
    rw [Fin.sum_univ_five]
    fin_cases i <;> norm_num [remarkWitnessMatrix]
  · intro j
    rw [Fin.sum_univ_five]
    fin_cases j <;> norm_num [remarkWitnessMatrix]

/-- Exact local triangle charges of `remarkWitnessMatrix` (`1 / 4`) and its transpose
symmetrization (`5 / 32`) on `{0, 1, 2}`. -/
theorem localCharge_remarkWitnessMatrix :
    localCharge remarkWitnessMatrix {0, 1, 2} = 1 / 4 ∧
      localCharge (symmetrize remarkWitnessMatrix) {0, 1, 2} = 5 / 32 := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  constructor
  · rw [localCharge_triple remarkWitnessMatrix h01 h02 h12]
    norm_num [remarkWitnessMatrix]
  · rw [localCharge_of_isSymm (symmetrize_isSymm remarkWitnessMatrix) h01 h02 h12, phiFunc_def]
    norm_num [symmetrize_apply, remarkWitnessMatrix]

/-- There exists an odd-order doubly stochastic matrix `A ∈ doublyStochastic ℝ (Fin 5)` with
off-diagonal entries `(0, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0)` on `{0, 1, 2}` for which the unaveraged
local comparison `localCharge A {0, 1, 2} ≤ phiFunc x y z - localTransposeLoss x y z p q r` fails
by `1 / 8`, and `localCharge (symmetrize A) {0, 1, 2} < localCharge A {0, 1, 2}`. -/
theorem remark_unaveraged_local_charge_false :
    ∃ A ∈ doublyStochastic ℝ (Fin 5),
      (A 0 1, A 1 0, A 0 2, A 2 0, A 1 2, A 2 1) = (0, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0) ∧
      localCharge A {0, 1, 2} -
        (phiFunc ((A 0 1 + A 1 0) / 2) ((A 1 2 + A 2 1) / 2) ((A 2 0 + A 0 2) / 2) -
          localTransposeLoss ((A 0 1 + A 1 0) / 2) ((A 1 2 + A 2 1) / 2) ((A 2 0 + A 0 2) / 2)
            ((A 0 1 - A 1 0) / 2) ((A 1 2 - A 2 1) / 2) ((A 2 0 - A 0 2) / 2)) = 1 / 8 ∧
      localCharge (symmetrize A) {0, 1, 2} < localCharge A {0, 1, 2} := by
  refine ⟨remarkWitnessMatrix, remarkWitnessMatrix_mem_doublyStochastic, ?_, ?_, ?_⟩
  · norm_num [remarkWitnessMatrix]
  · rw [localCharge_remarkWitnessMatrix.1, phiFunc_def, localTransposeLoss_def]
    norm_num [remarkWitnessMatrix]
  · rw [localCharge_remarkWitnessMatrix.1, localCharge_remarkWitnessMatrix.2]
    norm_num

end UnaveragedCounterexample

end Papers.arxiv_2608_08933
