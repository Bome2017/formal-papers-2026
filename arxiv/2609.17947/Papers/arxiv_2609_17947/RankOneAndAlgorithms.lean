module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Loe, Longxiu Huang, Deanna Needell,
   "A Geometric View of Adaptive Cross Approximation via Exterior Algebra", arXiv:2609.17947,
   https://arxiv.org/abs/2609.17947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_17947.WeightedExterior

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Rank-One Exterior Residual Bounds and Weighted-Mass Diagonal ACA

This module develops the rank-one specialization of the exterior-algebraic CUR residual
formula, angle- and cosine-based entrywise and Frobenius residual bounds, insertion-based
nearest-neighbor preprocessing, and the weighted-mass diagonal adaptive cross approximation (ACA)
algorithm.

## Main declarations

- `rankOneResidual`: rank-one CUR skeleton residual
  `A - A(:, j_hat) * (A i_hat j_hat)⁻¹ * A(i_hat, :)`.
- `weightedBladeNormSq_pair_eq_sin_sq`: bivector squared norm identity
  `‖x ∧ y‖_σ^2 = 1 - ⟨x, y⟩_σ^2` for weighted-unit vectors.
- `abs_rankOneResidual_le`, `abs_rankOneResidual_le'`: entrywise rank-one residual bound in terms
  of weighted norms and weighted angles.
- `abs_rankOneResidual_le_of_cos_ge`, `abs_rankOneResidual_le_of_cos_ge_sym`: entrywise rank-one
  residual bounds under near-parallel cosine thresholds.
- `leftUnalignedMass`, `rightUnalignedMass`, `frobeniusNormSq_rankOneResidual_le`: Frobenius-norm
  rank-one residual factorization bound.
- `insertNeighbor`, `nearestNeighbors`, `nearestNeighborSet`: insertion-based search for the `ℓ`
  nearest centers and its length, sorting, deduplication, distance, and optimality proofs.
- `weightedMassScore`, `weightedMassStep`, `weightedMassACA`: weighted-mass diagonal ACA and its
  cardinality, positive-semidefiniteness, and diagonal monotonicity invariants.

## Source correspondence

Formalizes Section 2.6 (`sec:single_bound`), Section 3 (`sec:weighted_mass_pivot`,
`alg:weight_mass_piv`), and Appendix B (`apx:nearest-neighbor`, `alg:l_closest_gpu`) of
`arXiv:2609.17947` under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_17947

open scoped BigOperators ExteriorAlgebra Matrix

public section

section RankOneResidual

/-- Rank-one CUR skeleton residual `A - A(:, j_hat) * (A i_hat j_hat)⁻¹ * A(i_hat, :)`
after selecting a single pivot `(i_hat, j_hat)`. -/
@[expose] noncomputable def rankOneResidual {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i_hat : Fin n) (j_hat : Fin m) : Matrix (Fin n) (Fin m) ℝ :=
  curResidual A (fun _ : Fin 1 ↦ i_hat) (fun _ : Fin 1 ↦ j_hat)

theorem rankOneResidual_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i_hat : Fin n) (j_hat : Fin m) :
    rankOneResidual A i_hat j_hat =
      curResidual A (fun _ : Fin 1 ↦ i_hat) (fun _ : Fin 1 ↦ j_hat) := rfl

@[simp]
theorem rankOneResidual_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i_hat : Fin n) (j_hat : Fin m) (ℓ : Fin n) (p : Fin m) :
    rankOneResidual A i_hat j_hat ℓ p = A ℓ p - A ℓ j_hat * (A i_hat j_hat)⁻¹ * A i_hat p := by
  let I : Fin 1 → Fin n := fun _ ↦ i_hat
  let J : Fin 1 → Fin m := fun _ ↦ j_hat
  let S : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix I J
  have hSdet : S.det = A i_hat j_hat := by
    rw [Matrix.det_unique]
    rfl
  have hSadj : S.adjugate 0 0 = 1 := by
    rw [Matrix.adjugate_apply, Matrix.det_unique]
    simp
  have hSinv : (S⁻¹) 0 0 = (A i_hat j_hat)⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, hSdet, hSadj, smul_eq_mul, mul_one,
      Ring.inverse_eq_inv]
  rw [rankOneResidual_def, curResidual_apply]
  change A ℓ p - (A.submatrix id J * S⁻¹ * A.submatrix I id) ℓ p =
    A ℓ p - A ℓ j_hat * (A i_hat j_hat)⁻¹ * A i_hat p
  have hmul : (A.submatrix id J * S⁻¹ * A.submatrix I id) ℓ p =
      A ℓ j_hat * (A i_hat j_hat)⁻¹ * A i_hat p := by
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Matrix.submatrix_apply, id_eq, I, J]
    rw [hSinv]
  rw [hmul]

theorem rankOneResidual_row {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {i_hat : Fin n} {j_hat : Fin m} (hAij : A i_hat j_hat ≠ 0) (p : Fin m) :
    rankOneResidual A i_hat j_hat i_hat p = 0 := by
  rw [rankOneResidual_apply, mul_inv_cancel₀ hAij, one_mul, sub_self]

theorem rankOneResidual_col {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {i_hat : Fin n} {j_hat : Fin m} (hAij : A i_hat j_hat ≠ 0) (ℓ : Fin n) :
    rankOneResidual A i_hat j_hat ℓ j_hat = 0 := by
  rw [rankOneResidual_apply, mul_assoc, inv_mul_cancel₀ hAij, mul_one, sub_self]

theorem rankOneResidual_zero_pivot {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {i_hat : Fin n} {j_hat : Fin m} (hAij : A i_hat j_hat = 0) :
    rankOneResidual A i_hat j_hat = A := by
  ext ℓ p
  rw [rankOneResidual_apply, hAij, inv_zero, mul_zero, zero_mul, sub_zero]

end RankOneResidual

section RankOneAngleBound

theorem weightedAngle_comm {r : ℕ} (σ x y : Fin r → ℝ) :
    weightedAngle σ x y = weightedAngle σ y x := by
  rw [weightedAngle_def, weightedAngle_def, weightedCos_comm]

private lemma weightedNormSq_eq_one_of_weightedNorm_eq_one {r : ℕ} {σ x : Fin r → ℝ}
    (hx : weightedNorm σ x = 1) : weightedNormSq σ x = 1 := by
  rw [weightedNorm_def] at hx
  have hpos : 0 < weightedNormSq σ x := Real.sqrt_pos.mp (by rw [hx]; norm_num)
  calc
    weightedNormSq σ x = Real.sqrt (weightedNormSq σ x) ^ 2 := (Real.sq_sqrt hpos.le).symm
    _ = 1 := by rw [hx, one_pow]

/-- Squared weighted norm of a simple bivector of weighted-unit vectors equals
`1 - ⟨x, y⟩_σ^2`. -/
theorem weightedBladeNormSq_pair_eq_sin_sq {r : ℕ} (σ : Fin r → ℝ) {x y : Fin r → ℝ}
    (hx : weightedNorm σ x = 1) (hy : weightedNorm σ y = 1) :
    weightedBladeNormSq σ 2 (_root_.exteriorPower.ιMulti ℝ 2 ![x, y]) =
      1 - weightedInner σ x y ^ 2 := by
  rw [weightedBladeNormSq_ιMulti_eq_det, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← weightedNormSq_def]
  rw [weightedNormSq_eq_one_of_weightedNorm_eq_one hx,
    weightedNormSq_eq_one_of_weightedNorm_eq_one hy, weightedInner_comm σ y x]
  ring

theorem weightedBladeNormSq_normalized_pair_eq_sin_sq {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {x y : Fin r → ℝ}
    (hx : weightedNorm σ x ≠ 0) (hy : weightedNorm σ y ≠ 0) :
    weightedBladeNormSq σ 2
        (_root_.exteriorPower.ιMulti ℝ 2 ![normalizedVec σ x, normalizedVec σ y]) =
      Real.sin (weightedAngle σ x y) ^ 2 := by
  rw [weightedBladeNormSq_pair_eq_sin_sq σ
    (weightedNorm_normalizedVec σ hx) (weightedNorm_normalizedVec σ hy),
    weightedInner_normalizedVec, sin_weightedAngle_sq hσ]

theorem weightedBladeNorm_normalized_pair_eq_abs_sin {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {x y : Fin r → ℝ}
    (hx : weightedNorm σ x ≠ 0) (hy : weightedNorm σ y ≠ 0) :
    weightedBladeNorm σ 2
        (_root_.exteriorPower.ιMulti ℝ 2 ![normalizedVec σ x, normalizedVec σ y]) =
      |Real.sin (weightedAngle σ x y)| := by
  rw [weightedBladeNorm_def, weightedBladeNormSq_normalized_pair_eq_sin_sq hσ hx hy,
    Real.sqrt_sq_eq_abs]

private lemma snoc_fin_one_eq_pair {α : Type*} (x y : α) :
    Fin.snoc (fun _ : Fin 1 ↦ x) y = ![x, y] := by
  ext a
  fin_cases a <;> rfl

private lemma weightedNorm_ne_zero_of_weightedInner_ne_zero {r : ℕ} {σ : Fin r → ℝ}
    (hσ : ∀ q, 0 ≤ σ q) {x y : Fin r → ℝ} (hxy : weightedInner σ x y ≠ 0) :
    weightedNorm σ x ≠ 0 ∧ weightedNorm σ y ≠ 0 := by
  have hcs := abs_weightedInner_le hσ x y
  refine ⟨fun hx ↦ hxy ?_, fun hy ↦ hxy ?_⟩
  · rw [hx, zero_mul] at hcs
    exact abs_nonpos_iff.mp hcs
  · rw [hy, mul_zero] at hcs
    exact abs_nonpos_iff.mp hcs

/-- Entrywise rank-one CUR residual bound in terms of singular-vector weighted norms and
weighted angles when the queried row and column have nonzero weighted norm. -/
theorem abs_rankOneResidual_le {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0)
    (ℓ : Fin n) (p : Fin m)
    (huℓ : weightedNorm σ (u ℓ) ≠ 0) (hvp : weightedNorm σ (v p) ≠ 0) :
    |rankOneResidual A i_hat j_hat ℓ p| ≤
      (weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
        |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
          Real.sin (weightedAngle σ (v p) (v j_hat))|) /
        |Real.cos (weightedAngle σ (u i_hat) (v j_hat))| := by
  have hinner_ij : weightedInner σ (u i_hat) (v j_hat) ≠ 0 := by
    rw [← hA i_hat j_hat]
    exact hAij
  obtain ⟨hui, hvj⟩ := weightedNorm_ne_zero_of_weightedInner_ne_zero hσ hinner_ij
  let I : Fin 1 → Fin n := fun _ ↦ i_hat
  let J : Fin 1 → Fin m := fun _ ↦ j_hat
  have hSdet : (A.submatrix I J).det = A i_hat j_hat := by
    rw [Matrix.det_unique]
    rfl
  have hS : IsUnit (A.submatrix I J).det := by
    rw [hSdet]
    exact Ne.isUnit hAij
  have hres := curResidual_eq_normalized_weightedBladeInner_div_det σ u v A hA I J hS
    (fun _ ↦ hui) (fun _ ↦ hvj) ℓ p huℓ hvp
  have hnorm_det : (normalizedPivotBlock σ u v I J).det =
      Real.cos (weightedAngle σ (u i_hat) (v j_hat)) := by
    rw [Matrix.det_unique, normalizedPivotBlock_apply, cos_weightedAngle hσ]
  have hu_snoc : Fin.snoc (normalizedVec σ ∘ u ∘ I) (normalizedVec σ (u ℓ)) =
      ![normalizedVec σ (u i_hat), normalizedVec σ (u ℓ)] :=
    snoc_fin_one_eq_pair (normalizedVec σ (u i_hat)) (normalizedVec σ (u ℓ))
  have hv_snoc : Fin.snoc (normalizedVec σ ∘ v ∘ J) (normalizedVec σ (v p)) =
      ![normalizedVec σ (v j_hat), normalizedVec σ (v p)] :=
    snoc_fin_one_eq_pair (normalizedVec σ (v j_hat)) (normalizedVec σ (v p))
  let α : ⋀[ℝ]^2 (Fin r → ℝ) :=
    _root_.exteriorPower.ιMulti ℝ 2 ![normalizedVec σ (u i_hat), normalizedVec σ (u ℓ)]
  let β : ⋀[ℝ]^2 (Fin r → ℝ) :=
    _root_.exteriorPower.ιMulti ℝ 2 ![normalizedVec σ (v j_hat), normalizedVec σ (v p)]
  have hres' : rankOneResidual A i_hat j_hat ℓ p =
      (weightedNorm σ (u ℓ) * weightedNorm σ (v p) * weightedBladeInner σ 2 α β) /
        Real.cos (weightedAngle σ (u i_hat) (v j_hat)) := by
    rw [rankOneResidual_def]
    change curResidual A I J ℓ p = _
    rw [hres, hnorm_det, hu_snoc, hv_snoc]
  have hcs : |weightedBladeInner σ 2 α β| ≤
      |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
        Real.sin (weightedAngle σ (v p) (v j_hat))| := by
    calc
      |weightedBladeInner σ 2 α β|
          ≤ weightedBladeNorm σ 2 α * weightedBladeNorm σ 2 β :=
            abs_weightedBladeInner_le hσ 2 α β
      _ = |Real.sin (weightedAngle σ (u i_hat) (u ℓ))| *
            |Real.sin (weightedAngle σ (v j_hat) (v p))| := by
            rw [weightedBladeNorm_normalized_pair_eq_abs_sin hσ hui huℓ,
              weightedBladeNorm_normalized_pair_eq_abs_sin hσ hvj hvp]
      _ = |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
            Real.sin (weightedAngle σ (v p) (v j_hat))| := by
            rw [weightedAngle_comm σ (u i_hat) (u ℓ), weightedAngle_comm σ (v j_hat) (v p),
              ← abs_mul]
  rw [hres', abs_div, abs_mul, abs_mul,
    abs_of_nonneg (weightedNorm_nonneg σ (u ℓ)), abs_of_nonneg (weightedNorm_nonneg σ (v p))]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left hcs
    (mul_nonneg (weightedNorm_nonneg σ (u ℓ)) (weightedNorm_nonneg σ (v p)))

/-- Unconditional entrywise rank-one CUR residual bound without nonzero-norm assumptions on the
queried row and column. -/
theorem abs_rankOneResidual_le' {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0)
    (ℓ : Fin n) (p : Fin m) :
    |rankOneResidual A i_hat j_hat ℓ p| ≤
      (weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
        |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
          Real.sin (weightedAngle σ (v p) (v j_hat))|) /
        |Real.cos (weightedAngle σ (u i_hat) (v j_hat))| := by
  by_cases huℓ : weightedNorm σ (u ℓ) = 0
  · have hAℓp : A ℓ p = 0 := by
      have hcs := abs_weightedInner_le hσ (u ℓ) (v p)
      rw [← hA ℓ p, huℓ, zero_mul] at hcs
      exact abs_nonpos_iff.mp hcs
    have hAℓj : A ℓ j_hat = 0 := by
      have hcs := abs_weightedInner_le hσ (u ℓ) (v j_hat)
      rw [← hA ℓ j_hat, huℓ, zero_mul] at hcs
      exact abs_nonpos_iff.mp hcs
    simp [rankOneResidual_apply, huℓ, hAℓp, hAℓj]
  · by_cases hvp : weightedNorm σ (v p) = 0
    · have hAℓp : A ℓ p = 0 := by
        have hcs := abs_weightedInner_le hσ (u ℓ) (v p)
        rw [← hA ℓ p, hvp, mul_zero] at hcs
        exact abs_nonpos_iff.mp hcs
      have hAip : A i_hat p = 0 := by
        have hcs := abs_weightedInner_le hσ (u i_hat) (v p)
        rw [← hA i_hat p, hvp, mul_zero] at hcs
        exact abs_nonpos_iff.mp hcs
      simp [rankOneResidual_apply, hvp, hAℓp, hAip]
    · exact abs_rankOneResidual_le σ hσ u v A hA i_hat j_hat hAij ℓ p huℓ hvp

end RankOneAngleBound

section RankOneFrobenius

private lemma sin_sq_le_two_mul_sub_sq {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ q, 0 ≤ σ q)
    (x y : Fin r → ℝ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hcos : 1 - ε ≤ Real.cos (weightedAngle σ x y)) :
    Real.sin (weightedAngle σ x y) ^ 2 ≤ 2 * ε - ε ^ 2 := by
  have h1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hsq : (1 - ε) ^ 2 ≤ Real.cos (weightedAngle σ x y) ^ 2 :=
    sq_le_sq' (by linarith) hcos
  rw [sin_weightedAngle_sq hσ, ← cos_weightedAngle hσ]
  linarith

/-- Entrywise rank-one CUR residual bound when both row and column angles satisfy
near-parallel cosine lower bounds `1 - ε_u` and `1 - ε_v`. -/
theorem abs_rankOneResidual_le_of_cos_ge {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0)
    (ℓ : Fin n) (p : Fin m) {ε_u ε_v : ℝ}
    (hεu : ε_u ∈ Set.Icc (0 : ℝ) 1) (hεv : ε_v ∈ Set.Icc (0 : ℝ) 1)
    (hcosu : 1 - ε_u ≤ Real.cos (weightedAngle σ (u ℓ) (u i_hat)))
    (hcosv : 1 - ε_v ≤ Real.cos (weightedAngle σ (v p) (v j_hat))) :
    |rankOneResidual A i_hat j_hat ℓ p| ≤
      (weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
        Real.sqrt ((2 * ε_u - ε_u ^ 2) * (2 * ε_v - ε_v ^ 2))) /
        |Real.cos (weightedAngle σ (u i_hat) (v j_hat))| := by
  have hsu : Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2 ≤ 2 * ε_u - ε_u ^ 2 :=
    sin_sq_le_two_mul_sub_sq hσ (u ℓ) (u i_hat) hεu hcosu
  have hsv : Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2 ≤ 2 * ε_v - ε_v ^ 2 :=
    sin_sq_le_two_mul_sub_sq hσ (v p) (v j_hat) hεv hcosv
  have hprod :
      |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
        Real.sin (weightedAngle σ (v p) (v j_hat))| ≤
      Real.sqrt ((2 * ε_u - ε_u ^ 2) * (2 * ε_v - ε_v ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs, mul_pow]
    exact Real.sqrt_le_sqrt (mul_le_mul hsu hsv (sq_nonneg _)
      (le_trans (sq_nonneg _) hsu))
  refine (abs_rankOneResidual_le' σ hσ u v A hA i_hat j_hat hAij ℓ p).trans ?_
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left hprod
    (mul_nonneg (weightedNorm_nonneg σ (u ℓ)) (weightedNorm_nonneg σ (v p)))

/-- Symmetric near-parallel entrywise rank-one CUR residual bound with common cosine defect `ε`. -/
theorem abs_rankOneResidual_le_of_cos_ge_sym {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0)
    (ℓ : Fin n) (p : Fin m) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hcosu : 1 - ε ≤ Real.cos (weightedAngle σ (u ℓ) (u i_hat)))
    (hcosv : 1 - ε ≤ Real.cos (weightedAngle σ (v p) (v j_hat))) :
    |rankOneResidual A i_hat j_hat ℓ p| ≤
      ((2 * ε - ε ^ 2) * weightedNorm σ (u ℓ) * weightedNorm σ (v p)) /
        |Real.cos (weightedAngle σ (u i_hat) (v j_hat))| := by
  have h := abs_rankOneResidual_le_of_cos_ge σ hσ u v A hA i_hat j_hat hAij ℓ p
    hε hε hcosu hcosv
  have hq : 0 ≤ 2 * ε - ε ^ 2 := by nlinarith [hε.1, hε.2]
  rw [Real.sqrt_mul_self hq] at h
  have hmul :
      weightedNorm σ (u ℓ) * weightedNorm σ (v p) * (2 * ε - ε ^ 2) =
        (2 * ε - ε ^ 2) * weightedNorm σ (u ℓ) * weightedNorm σ (v p) := by ring
  rwa [hmul] at h

/-- Linearized symmetric near-parallel entrywise rank-one CUR residual bound. -/
theorem abs_rankOneResidual_le_of_cos_ge_sym_linear {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0)
    (ℓ : Fin n) (p : Fin m) {ε : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hcosu : 1 - ε ≤ Real.cos (weightedAngle σ (u ℓ) (u i_hat)))
    (hcosv : 1 - ε ≤ Real.cos (weightedAngle σ (v p) (v j_hat))) :
    |rankOneResidual A i_hat j_hat ℓ p| ≤
      (2 * ε * weightedNorm σ (u ℓ) * weightedNorm σ (v p)) /
        |Real.cos (weightedAngle σ (u i_hat) (v j_hat))| := by
  refine (abs_rankOneResidual_le_of_cos_ge_sym σ hσ u v A hA i_hat j_hat hAij ℓ p
    hε hcosu hcosv).trans ?_
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hle : 2 * ε - ε ^ 2 ≤ 2 * ε := sub_le_self _ (sq_nonneg ε)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (weightedNorm_nonneg σ (u ℓ)))
    (weightedNorm_nonneg σ (v p))

/-- Weighted left singular-vector mass not aligned with pivot row `i_hat`. -/
@[expose] noncomputable def leftUnalignedMass {n r : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (i_hat : Fin n) : ℝ :=
  ∑ ℓ : Fin n, weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2

theorem leftUnalignedMass_def {n r : ℕ} (σ : Fin r → ℝ)
    (u : Fin n → Fin r → ℝ) (i_hat : Fin n) :
    leftUnalignedMass σ u i_hat =
      ∑ ℓ : Fin n, weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2 :=
  rfl

/-- Weighted right singular-vector mass not aligned with pivot column `j_hat`. -/
@[expose] noncomputable def rightUnalignedMass {m r : ℕ} (σ : Fin r → ℝ)
    (v : Fin m → Fin r → ℝ) (j_hat : Fin m) : ℝ :=
  ∑ p : Fin m, weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2

theorem rightUnalignedMass_def {m r : ℕ} (σ : Fin r → ℝ)
    (v : Fin m → Fin r → ℝ) (j_hat : Fin m) :
    rightUnalignedMass σ v j_hat =
      ∑ p : Fin m, weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2 :=
  rfl

/-- Rank-one Frobenius residual factorization bound: the squared Frobenius norm of the rank-one
residual is bounded by the product of left and right unaligned masses divided by the squared
weighted cosine of the pivot rows. -/
theorem frobeniusNormSq_rankOneResidual_le {n m r : ℕ}
    (σ : Fin r → ℝ) (hσ : ∀ q, 0 ≤ σ q)
    (u : Fin n → Fin r → ℝ) (v : Fin m → Fin r → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, A i j = weightedInner σ (u i) (v j))
    (i_hat : Fin n) (j_hat : Fin m) (hAij : A i_hat j_hat ≠ 0) :
    (∑ ℓ : Fin n, ∑ p : Fin m, rankOneResidual A i_hat j_hat ℓ p ^ 2) ≤
      (leftUnalignedMass σ u i_hat * rightUnalignedMass σ v j_hat) /
        Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
  have hterm : ∀ (ℓ : Fin n) (p : Fin m),
      rankOneResidual A i_hat j_hat ℓ p ^ 2 ≤
        ((weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2) *
          (weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2)) /
          Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
    intro ℓ p
    have habs := abs_rankOneResidual_le' σ hσ u v A hA i_hat j_hat hAij ℓ p
    have hsq := sq_le_sq' (by linarith [abs_nonneg (rankOneResidual A i_hat j_hat ℓ p)]) habs
    rw [sq_abs] at hsq
    have halg :
        ((weightedNorm σ (u ℓ) * weightedNorm σ (v p) *
          |Real.sin (weightedAngle σ (u ℓ) (u i_hat)) *
            Real.sin (weightedAngle σ (v p) (v j_hat))|) /
          |Real.cos (weightedAngle σ (u i_hat) (v j_hat))|) ^ 2 =
        ((weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2) *
          (weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2)) /
          Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_abs, sq_abs, mul_pow]
      ring
    rwa [halg] at hsq
  calc
    (∑ ℓ : Fin n, ∑ p : Fin m, rankOneResidual A i_hat j_hat ℓ p ^ 2)
        ≤ ∑ ℓ : Fin n, ∑ p : Fin m,
            ((weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2) *
              (weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2)) /
              Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
          refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun p _ ↦ hterm ℓ p
    _ = (∑ ℓ : Fin n, ∑ p : Fin m,
            (weightedNorm σ (u ℓ) ^ 2 * Real.sin (weightedAngle σ (u ℓ) (u i_hat)) ^ 2) *
              (weightedNorm σ (v p) ^ 2 * Real.sin (weightedAngle σ (v p) (v j_hat)) ^ 2)) /
            Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
          simp only [← Finset.sum_div]
    _ = (leftUnalignedMass σ u i_hat * rightUnalignedMass σ v j_hat) /
            Real.cos (weightedAngle σ (u i_hat) (v j_hat)) ^ 2 := by
          rw [leftUnalignedMass_def, rightUnalignedMass_def, Finset.sum_mul_sum]

end RankOneFrobenius

section NearestNeighborSearch

/-- Insert a candidate `(index, distance)` pair into an ascending-distance list of length at most
`ℓ`, keeping at most the `ℓ` closest entries and preserving earlier entries on distance ties. -/
@[expose] noncomputable def insertNeighbor {n : ℕ} :
    ℕ → Fin n × ℝ → List (Fin n × ℝ) → List (Fin n × ℝ)
  | 0, _, _ => []
  | _ + 1, cand, [] => [cand]
  | k + 1, cand, x :: xs =>
      if cand.2 < x.2 then cand :: List.take k (x :: xs)
      else x :: insertNeighbor k cand xs

@[simp]
theorem insertNeighbor_zero {n : ℕ} (cand : Fin n × ℝ) (acc : List (Fin n × ℝ)) :
    insertNeighbor 0 cand acc = [] := rfl

@[simp]
theorem insertNeighbor_succ_nil {n : ℕ} (k : ℕ) (cand : Fin n × ℝ) :
    insertNeighbor (k + 1) cand [] = [cand] := rfl

theorem insertNeighbor_succ_cons {n : ℕ} (k : ℕ) (cand x : Fin n × ℝ)
    (xs : List (Fin n × ℝ)) :
    insertNeighbor (k + 1) cand (x :: xs) =
      if cand.2 < x.2 then cand :: List.take k (x :: xs)
      else x :: insertNeighbor k cand xs := rfl

/-- Ordered list of the `ℓ` nearest centers (as `(index, distance)` pairs) to query point `i`
computed by sequential insertion search. -/
@[expose] noncomputable def nearestNeighbors {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) : List (Fin n × ℝ) :=
  (List.finRange n).foldl (fun acc j ↦ insertNeighbor ℓ (j, ‖X i - X j‖) acc) []

theorem nearestNeighbors_def {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    nearestNeighbors X i ℓ =
      (List.finRange n).foldl (fun acc j ↦ insertNeighbor ℓ (j, ‖X i - X j‖) acc) [] := rfl

/-- Finset of the `ℓ` nearest center indices to query point `i`. -/
@[expose] noncomputable def nearestNeighborSet {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) : Finset (Fin n) :=
  ((nearestNeighbors X i ℓ).map Prod.fst).toFinset

theorem nearestNeighborSet_def {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    nearestNeighborSet X i ℓ = ((nearestNeighbors X i ℓ).map Prod.fst).toFinset := rfl

@[simp]
theorem mem_nearestNeighborSet {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) (j : Fin n) :
    j ∈ nearestNeighborSet X i ℓ ↔ j ∈ (nearestNeighbors X i ℓ).map Prod.fst :=
  List.mem_toFinset

private noncomputable def insertSorted {n : ℕ} (cand : Fin n × ℝ) :
    List (Fin n × ℝ) → List (Fin n × ℝ)
  | [] => [cand]
  | x :: xs => if cand.2 < x.2 then cand :: x :: xs else x :: insertSorted cand xs

private lemma insertNeighbor_eq_take_insertSorted {n : ℕ} (ℓ : ℕ) (cand : Fin n × ℝ)
    (acc : List (Fin n × ℝ)) :
    insertNeighbor ℓ cand acc = List.take ℓ (insertSorted cand acc) := by
  induction ℓ generalizing acc with
  | zero => simp
  | succ k ih =>
    cases acc with
    | nil => simp [insertSorted]
    | cons x xs =>
      rw [insertNeighbor_succ_cons, insertSorted]
      split_ifs
      · rfl
      · simp [List.take_succ_cons, ih xs]

private lemma insertSorted_perm {n : ℕ} (cand : Fin n × ℝ) (acc : List (Fin n × ℝ)) :
    (insertSorted cand acc).Perm (cand :: acc) := by
  induction acc with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap cand x xs)

private lemma insertSorted_pairwise {n : ℕ} (cand : Fin n × ℝ) {acc : List (Fin n × ℝ)}
    (hacc : acc.Pairwise (fun a b ↦ a.2 ≤ b.2)) :
    (insertSorted cand acc).Pairwise (fun a b ↦ a.2 ≤ b.2) := by
  induction acc with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hacc
    rw [insertSorted]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr hacc⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_of_lt hlt
      · exact le_trans (le_of_lt hlt) (hacc.1 b hb)
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih hacc.2⟩
      have hmem : b ∈ cand :: xs := (insertSorted_perm cand xs).mem_iff.mp hb
      rcases List.mem_cons.mp hmem with rfl | hb
      · exact le_of_not_gt hlt
      · exact hacc.1 b hb

private structure NNInv {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ)
    (seen : Finset (Fin n)) (acc : List (Fin n × ℝ)) : Prop where
  length_eq : acc.length = min ℓ seen.card
  pairwise : acc.Pairwise (fun a b ↦ a.2 ≤ b.2)
  nodup : (acc.map Prod.fst).Nodup
  snd_eq : ∀ pair ∈ acc, pair.2 = ‖X i - X pair.1‖
  mem_seen : ∀ pair ∈ acc, pair.1 ∈ seen
  lt_imp_mem : acc.length < ℓ → ∀ j ∈ seen, j ∈ acc.map Prod.fst
  optimal : ∀ pair ∈ acc, ∀ j ∈ seen, j ∉ acc.map Prod.fst → pair.2 ≤ ‖X i - X j‖

private lemma nnInv_empty {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    NNInv X i ℓ ∅ [] where
  length_eq := by simp
  pairwise := List.Pairwise.nil
  nodup := List.nodup_nil
  snd_eq := fun _ h ↦ (List.not_mem_nil h).elim
  mem_seen := fun _ h ↦ (List.not_mem_nil h).elim
  lt_imp_mem := fun _ _ h ↦ (Finset.notMem_empty _ h).elim
  optimal := fun _ h ↦ (List.not_mem_nil h).elim

private lemma nnInv_step {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ)
    {seen : Finset (Fin n)} {acc : List (Fin n × ℝ)}
    (h : NNInv X i ℓ seen acc) {k : Fin n} (hk : k ∉ seen) :
    NNInv X i ℓ (insert k seen) (insertNeighbor ℓ (k, ‖X i - X k‖) acc) := by
  let cand : Fin n × ℝ := (k, ‖X i - X k‖)
  let L : List (Fin n × ℝ) := insertSorted cand acc
  have hperm : L.Perm (cand :: acc) := insertSorted_perm cand acc
  have hLlen : L.length = acc.length + 1 := by
    rw [hperm.length_eq, List.length_cons]
  have hacc' : insertNeighbor ℓ cand acc = List.take ℓ L :=
    insertNeighbor_eq_take_insertSorted ℓ cand acc
  change NNInv X i ℓ (insert k seen) (insertNeighbor ℓ cand acc)
  rw [hacc']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take, hLlen, h.length_eq, Finset.card_insert_of_notMem hk]
    omega
  · exact (insertSorted_pairwise cand h.pairwise).sublist (List.take_prefix ℓ L).sublist
  · have hk_not_map : k ∉ acc.map Prod.fst := by
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact hk (h.mem_seen p hp)
    have hLnodup : (L.map Prod.fst).Nodup :=
      (hperm.map Prod.fst).nodup_iff.mpr (List.nodup_cons.mpr ⟨hk_not_map, h.nodup⟩)
    rw [List.map_take]
    exact hLnodup.sublist (List.take_prefix ℓ (L.map Prod.fst)).sublist
  · intro pair hpair
    have hmem : pair ∈ cand :: acc := hperm.mem_iff.mp (List.mem_of_mem_take hpair)
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · exact h.snd_eq pair hmem
  · intro pair hpair
    have hmem : pair ∈ cand :: acc := hperm.mem_iff.mp (List.mem_of_mem_take hpair)
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact Finset.mem_insert_self k seen
    · exact Finset.mem_insert_of_mem (h.mem_seen pair hmem)
  · intro hlt j hj
    have hLlt : L.length < ℓ := by
      rw [List.length_take] at hlt
      omega
    have htake : List.take ℓ L = L := List.take_of_length_le (le_of_lt hLlt)
    have hacclt : acc.length < ℓ := by omega
    rw [htake]
    have hj_perm : j ∈ L.map Prod.fst ↔ j ∈ k :: acc.map Prod.fst :=
      (hperm.map Prod.fst).mem_iff
    rw [hj_perm]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem k (h.lt_imp_mem hacclt j hj)
  · intro pair hpair j hj hj_not
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      simp at hpair
    have hacclt_false : ¬ (acc.length < ℓ) := by
      intro hacclt
      have hLle : L.length ≤ ℓ := by omega
      have htake : List.take ℓ L = L := List.take_of_length_le hLle
      rw [htake] at hj_not
      have hj_in : j ∈ k :: acc.map Prod.fst := by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem k (h.lt_imp_mem hacclt j hj)
      exact hj_not ((hperm.map Prod.fst).mem_iff.mpr hj_in)
    have hacc_eq : acc.length = ℓ := by
      have hle : acc.length ≤ ℓ := by
        rw [h.length_eq]
        exact min_le_left _ _
      omega
    have hL_eq : L.length = ℓ + 1 := by omega
    have hdrop_len : (List.drop ℓ L).length = 1 := by
      rw [List.length_drop, hL_eq]
      omega
    obtain ⟨rem, hdrop⟩ := List.length_eq_one_iff.mp hdrop_len
    have hLsplit : L = List.take ℓ L ++ [rem] := by
      rw [← hdrop, List.take_append_drop]
    have hpw : (List.take ℓ L ++ [rem]).Pairwise (fun a b ↦ a.2 ≤ b.2) := by
      rw [← hLsplit]
      exact insertSorted_pairwise cand h.pairwise
    have hpair_le : pair.2 ≤ rem.2 :=
      (List.pairwise_append.mp hpw).2.2 pair hpair rem (List.mem_singleton.mpr rfl)
    have hrem_mem : rem ∈ cand :: acc := by
      refine hperm.mem_iff.mp ?_
      rw [hLsplit]
      simp
    have hrem_snd : rem.2 = ‖X i - X rem.1‖ := by
      rcases List.mem_cons.mp hrem_mem with rfl | hrem_acc
      · rfl
      · exact h.snd_eq rem hrem_acc
    by_cases hjrem : j = rem.1
    · rw [hjrem, ← hrem_snd]
      exact hpair_le
    · have hperm_fst : ((List.take ℓ L).map Prod.fst ++ [rem.1]).Perm (k :: acc.map Prod.fst) := by
        have h1 : (L.map Prod.fst).Perm (k :: acc.map Prod.fst) := hperm.map Prod.fst
        rw [hLsplit, List.map_append] at h1
        simpa using h1
      have hj_not_k_acc : j ∉ k :: acc.map Prod.fst := by
        intro hmem
        have hmem' := hperm_fst.mem_iff.mpr hmem
        simp only [List.mem_append, List.mem_singleton] at hmem'
        rcases hmem' with hmem' | hmem'
        · exact hj_not hmem'
        · exact hjrem hmem'
      have hjk : j ≠ k := fun hjk ↦ hj_not_k_acc (hjk ▸ List.mem_cons_self)
      have hj_seen : j ∈ seen := (Finset.mem_insert.mp hj).resolve_left hjk
      have hj_not_acc : j ∉ acc.map Prod.fst :=
        fun hmem ↦ hj_not_k_acc (List.mem_cons_of_mem k hmem)
      rcases List.mem_cons.mp hrem_mem with rfl | hrem_acc
      · have hperm_acc : (List.take ℓ L).Perm acc := by
          have h1 : (List.take ℓ L ++ [cand]).Perm (acc ++ [cand]) := by
            rw [← hLsplit]
            exact hperm.trans (List.perm_append_singleton cand acc).symm
          exact (List.perm_append_right_iff [cand]).mp h1
        exact h.optimal pair (hperm_acc.mem_iff.mp hpair) j hj_seen hj_not_acc
      · exact le_trans hpair_le (h.optimal rem hrem_acc j hj_seen hj_not_acc)

private lemma nnInv_foldl {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) (js : List (Fin n)) (hjs : js.Nodup)
    (seen : Finset (Fin n)) (acc : List (Fin n × ℝ))
    (h : NNInv X i ℓ seen acc) (hdisj : ∀ j ∈ js, j ∉ seen) :
    NNInv X i ℓ (seen ∪ js.toFinset)
      (js.foldl (fun a j ↦ insertNeighbor ℓ (j, ‖X i - X j‖) a) acc) := by
  induction js generalizing seen acc with
  | nil => simpa using h
  | cons k ks ih =>
    rw [List.nodup_cons] at hjs
    have hk : k ∉ seen := hdisj k List.mem_cons_self
    have hstep := nnInv_step X i ℓ h hk
    have hdisj' : ∀ j ∈ ks, j ∉ insert k seen := by
      intro j hj hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact hjs.1 hj
      · exact hdisj j (List.mem_cons_of_mem k hj) hmem
    have hrec := ih hjs.2 (insert k seen) _ hstep hdisj'
    have hunion : insert k seen ∪ ks.toFinset = seen ∪ (k :: ks).toFinset := by
      ext x
      simp
    rwa [hunion] at hrec

private lemma nnInv_nearestNeighbors {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    NNInv X i ℓ Finset.univ (nearestNeighbors X i ℓ) := by
  have h := nnInv_foldl X i ℓ (List.finRange n) (List.nodup_finRange n) ∅ []
    (nnInv_empty X i ℓ) (fun j _ ↦ Finset.notMem_empty j)
  have huniv : (∅ : Finset (Fin n)) ∪ (List.finRange n).toFinset = Finset.univ := by
    ext j
    simp
  rwa [huniv] at h

/-- `nearestNeighbors X i ℓ` returns `min ℓ n` entries. -/
theorem nearestNeighbors_length {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    (nearestNeighbors X i ℓ).length = min ℓ n := by
  have h := (nnInv_nearestNeighbors X i ℓ).length_eq
  simpa using h

/-- `nearestNeighbors X i ℓ` is sorted in nondecreasing order of distance to `X i`. -/
theorem nearestNeighbors_pairwise_le {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    (nearestNeighbors X i ℓ).Pairwise (fun a b ↦ a.2 ≤ b.2) :=
  (nnInv_nearestNeighbors X i ℓ).pairwise

/-- The center indices in `nearestNeighbors X i ℓ` are pairwise distinct. -/
theorem nearestNeighbors_nodup_fst {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    ((nearestNeighbors X i ℓ).map Prod.fst).Nodup :=
  (nnInv_nearestNeighbors X i ℓ).nodup

/-- Every stored distance in `nearestNeighbors X i ℓ` equals `‖X i - X pair.1‖`. -/
theorem nearestNeighbors_snd_eq {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    ∀ pair ∈ nearestNeighbors X i ℓ, pair.2 = ‖X i - X pair.1‖ :=
  (nnInv_nearestNeighbors X i ℓ).snd_eq

/-- Every selected center in `nearestNeighbors X i ℓ` is at least as close to `X i` as any
unselected center `j`. -/
theorem nearestNeighbors_optimal {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    ∀ pair ∈ nearestNeighbors X i ℓ,
      ∀ j : Fin n, j ∉ (nearestNeighbors X i ℓ).map Prod.fst → pair.2 ≤ ‖X i - X j‖ :=
  fun pair hp j hj ↦ (nnInv_nearestNeighbors X i ℓ).optimal pair hp j (Finset.mem_univ j) hj

theorem nearestNeighborSet_card {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    (nearestNeighborSet X i ℓ).card = min ℓ n := by
  rw [nearestNeighborSet_def, List.toFinset_card_of_nodup (nearestNeighbors_nodup_fst X i ℓ),
    List.length_map, nearestNeighbors_length]

theorem nearestNeighborSet_optimal {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) (i : Fin n) (ℓ : ℕ) :
    ∀ u ∈ nearestNeighborSet X i ℓ,
      ∀ j ∉ nearestNeighborSet X i ℓ, ‖X i - X u‖ ≤ ‖X i - X j‖ := by
  intro u hu j hj
  rw [mem_nearestNeighborSet, List.mem_map] at hu
  rw [mem_nearestNeighborSet] at hj
  obtain ⟨pair, hp, rfl⟩ := hu
  rw [← nearestNeighbors_snd_eq X i ℓ pair hp]
  exact nearestNeighbors_optimal X i ℓ pair hp j hj

end NearestNeighborSearch

section WeightedMassACA

/-- Weighted-mass diagonal pivoting score `∑ j ∈ N i, (B j j * A j i) ^ 2` for candidate
index `i`. -/
@[expose] def weightedMassScore {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ j ∈ N i, (B j j * A j i) ^ 2

theorem weightedMassScore_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (i : Fin n) :
    weightedMassScore A B N i = ∑ j ∈ N i, (B j j * A j i) ^ 2 := rfl

theorem weightedMassScore_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (i : Fin n) :
    0 ≤ weightedMassScore A B N i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Single iteration of weighted-mass diagonal ACA on `(I, B)`, selecting the remaining index
`p` maximizing `weightedMassScore A B N` and updating `B` unless `B p p ≤ τ`. -/
@[expose] noncomputable def weightedMassStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (τ : ℝ)
    (state : Finset (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  let I := state.1
  let B := state.2
  let cand := Finset.univ \ I
  if hC : cand.Nonempty then
    let p := Classical.choose (Finset.exists_max_image cand (weightedMassScore A B N) hC)
    if B p p ≤ τ then (I, B) else (insert p I, rankOneResidual B p p)
  else (I, B)

theorem weightedMassStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (τ : ℝ)
    (state : Finset (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    weightedMassStep A N τ state =
      let I := state.1
      let B := state.2
      let cand := Finset.univ \ I
      if hC : cand.Nonempty then
        let p := Classical.choose (Finset.exists_max_image cand (weightedMassScore A B N) hC)
        if B p p ≤ τ then (I, B) else (insert p I, rankOneResidual B p p)
      else (I, B) := rfl

/-- Weighted-mass diagonal ACA algorithm returning the selected pivot set `I` and final
residual matrix `B` after up to `k_max` iterations. -/
@[expose] noncomputable def weightedMassACA {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) :
    Finset (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec (∅, A) (fun _ st ↦ weightedMassStep A N τ st) k_max

@[simp]
theorem weightedMassACA_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (τ : ℝ) :
    weightedMassACA A N 0 τ = (∅, A) := rfl

theorem weightedMassACA_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (k : ℕ) (τ : ℝ) :
    weightedMassACA A N (k + 1) τ = weightedMassStep A N τ (weightedMassACA A N k τ) := rfl

private lemma weightedMassStep_card_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (τ : ℝ)
    (state : Finset (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    (weightedMassStep A N τ state).1.card ≤ state.1.card + 1 := by
  rw [weightedMassStep_def]
  dsimp only
  split_ifs
  · exact Nat.le_succ _
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

/-- Weighted-mass diagonal ACA selects at most `k_max` pivots. -/
theorem weightedMassACA_card_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) :
    (weightedMassACA A N k_max τ).1.card ≤ k_max := by
  induction k_max with
  | zero => simp
  | succ k ih =>
    rw [weightedMassACA_succ]
    exact (weightedMassStep_card_le A N τ _).trans (Nat.succ_le_succ ih)

theorem weightedMassACA_card_le_min {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) :
    (weightedMassACA A N k_max τ).1.card ≤ min k_max n :=
  le_min (weightedMassACA_card_le A N k_max τ)
    (by simpa using (weightedMassACA A N k_max τ).1.card_le_univ)

/-- A rank-one diagonal Schur complement update preserves positive semidefiniteness. -/
theorem rankOneResidual_diag_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (p : Fin n) (hpp : 0 ≤ B p p) :
    (rankOneResidual B p p).PosSemidef := by
  rcases eq_or_lt_of_le hpp with h0 | hpos
  · rw [rankOneResidual_zero_pivot B h0.symm]
    exact hB
  · have hBsym : ∀ i j : Fin n, B i j = B j i := fun i j ↦ by
      simpa using (hB.isHermitian.apply i j).symm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, rankOneResidual_apply]
      rw [hBsym j i, hBsym j p, hBsym p i]
      ring
    · let s : ℝ := ∑ i : Fin n, x i * B i p
      let c : ℝ := s * (B p p)⁻¹
      let y : Fin n → ℝ := x - c • Pi.single p (1 : ℝ)
      have hy : 0 ≤ star y ⬝ᵥ (B *ᵥ y) := hB.dotProduct_mulVec_nonneg y
      have hquad_y : star y ⬝ᵥ (B *ᵥ y) =
          (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) - s ^ 2 * (B p p)⁻¹ := by
        have hy_apply : ∀ i : Fin n, y i = x i - if i = p then c else 0 := by
          intro i
          simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> ring
        have hexpand : star y ⬝ᵥ (B *ᵥ y) =
            ∑ i : Fin n, ∑ j : Fin n,
              (x i * B i j * x j - (if i = p then c else 0) * B i j * x j -
                x i * B i j * (if j = p then c else 0) +
                (if i = p then c else 0) * B i j * (if j = p then c else 0)) := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hy_apply i, hy_apply j]
          ring
        rw [hexpand]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have ht2 : (∑ i : Fin n, ∑ j : Fin n, (if i = p then c else 0) * B i j * x j) =
            c * s := by
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin n,
              (∑ i : Fin n, (if i = p then c else 0) * B i j * x j) = c * B p j * x j := by
            intro j
            simp [ite_mul]
          simp only [hinner, s, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hBsym p j]
          ring
        have ht3 : (∑ i : Fin n, ∑ j : Fin n, x i * B i j * (if j = p then c else 0)) =
            s * c := by
          simp [s, ← Finset.sum_mul]
        have ht4 : (∑ i : Fin n, ∑ j : Fin n,
            (if i = p then c else 0) * B i j * (if j = p then c else 0)) =
            c * B p p * c := by
          simp
        rw [ht2, ht3, ht4]
        have hinv : B p p * (B p p)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        calc
          (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) - c * s - s * c + c * B p p * c
              = (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) -
                  s ^ 2 * (B p p)⁻¹ * (2 - B p p * (B p p)⁻¹) := by
                simp only [c]
                ring
          _ = (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) - s ^ 2 * (B p p)⁻¹ := by
                rw [hinv]
                ring
      have hquad_res : star x ⬝ᵥ ((rankOneResidual B p p) *ᵥ x) =
          (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) - s ^ 2 * (B p p)⁻¹ := by
        have hexpand : star x ⬝ᵥ ((rankOneResidual B p p) *ᵥ x) =
            ∑ i : Fin n, ∑ j : Fin n,
              (x i * B i j * x j - (x i * B i p) * (B p p)⁻¹ * (x j * B j p)) := by
          simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [rankOneResidual_apply, hBsym p j]
          ring
        rw [hexpand]
        simp only [Finset.sum_sub_distrib]
        congr 1
        have hfact : (∑ i : Fin n, ∑ j : Fin n, (x i * B i p) * (B p p)⁻¹ * (x j * B j p)) =
            (∑ i : Fin n, x i * B i p) * (B p p)⁻¹ * (∑ j : Fin n, x j * B j p) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hfact]
        simp only [s]
        ring
      rwa [hquad_res, ← hquad_y]

/-- Weighted-mass diagonal ACA preserves positive semidefiniteness of the residual matrix. -/
theorem weightedMassACA_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) :
    (weightedMassACA A N k_max τ).2.PosSemidef := by
  induction k_max with
  | zero => simpa using hA
  | succ k ih =>
    rw [weightedMassACA_succ, weightedMassStep_def]
    dsimp only
    split_ifs
    · exact ih
    · exact rankOneResidual_diag_posSemidef ih _ ih.diag_nonneg
    · exact ih

theorem weightedMassACA_diag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) (i : Fin n) :
    0 ≤ (weightedMassACA A N k_max τ).2 i i :=
  (weightedMassACA_posSemidef hA N k_max τ).diag_nonneg

theorem weightedMassACA_diag_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (N : Fin n → Finset (Fin n)) (k_max : ℕ) (τ : ℝ) (i : Fin n) :
    (weightedMassACA A N k_max τ).2 i i ≤ A i i := by
  induction k_max with
  | zero => simp
  | succ k ih =>
    have hB : (weightedMassACA A N k τ).2.PosSemidef :=
      weightedMassACA_posSemidef hA N k τ
    rw [weightedMassACA_succ, weightedMassStep_def]
    dsimp only
    split_ifs
    · exact ih
    · refine le_trans ?_ ih
      set B := (weightedMassACA A N k τ).2
      set cand := Finset.univ \ (weightedMassACA A N k τ).1
      have hC : cand.Nonempty := ‹_›
      set p := Classical.choose (Finset.exists_max_image cand (weightedMassScore A B N) hC)
      dsimp only
      rw [rankOneResidual_apply]
      have hBsym : B p i = B i p := by simpa using (hB.isHermitian.apply p i).symm
      have hsub : 0 ≤ B i p * (B p p)⁻¹ * B p i := by
        rw [hBsym, mul_right_comm]
        exact mul_nonneg (mul_self_nonneg (B i p)) (inv_nonneg.mpr hB.diag_nonneg)
      linarith
    · exact ih

end WeightedMassACA

end

end Papers.arxiv_2609_17947
