module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Sroka, "Empirical Evaluation of No
   Free Lunch Violations in Permutation-Based Optimization", arXiv:2603.03613 (v1),
   https://arxiv.org/abs/2603.03613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03613.TransformationsAnova
public import PaperLib.Statistics.Multivariate.PCA

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal Component Spectra and Three-Fold Spectral Degeneracy of `Data1`

Formalization of the Section 8.1 Principal Component Analysis (Figure 10) of Grzegorz Sroka,
*Empirical Evaluation of No Free Lunch Violations in Permutation-Based Optimization*
(`arXiv:2603.03613v1`):

- **Unbiased sample covariance traces (`pca_total_variances`)**: exact rational traces
  `218 / 207 ≈ 1.0531` (`Data1`), `91 / 72 ≈ 1.2639` (`Data2`), and `1649 / 828 ≈ 1.9915`
  (`Data3`) across the transposed $24 \times 14$ matrices `data1T`, `data2T`, `data3T`,
  establishing monotonic variance inflation under algebraic recombination.
- **$S_4$-equivariance and commutation (`S₁_comm_permMatrix`)**: joint action of
  `Equiv.Perm (Fin 4)` via `data1AlgoPerm` and `data1FunPerm`, proving
  `(data1FunPerm π).permMatrix ℝ * S₁ = S₁ * (data1FunPerm π).permMatrix ℝ` via
  `ProbabilityTheory.unbiasedCovMatrix_comm_permMatrix_of_equivariant`.
- **Exact 3-fold PC1–PC3 spectral degeneracy (`data1_pca_threefold_degeneracy`)**: isotypic
  reduction of `S₁` on the three copies of `ProbabilityTheory.zeroSumSubspace (Fin 4)` to the
  $3 \times 3$ symmetric operator `data1ReducedMatrix`, Rayleigh-quotient certification that
  `data1TopEigenval` is the global top eigenvalue of `S₁` with multiplicity at least 3 (`lam 0 =
  lam 1 = lam 2 = data1TopEigenval`, `¬ StrictAnti lam`), and tight explained variance ratio bounds
  `30.22%` per component (`60.45%` for PC1+PC2, `90.67%` for PC1–PC3).

## Main declarations

- `Papers.arxiv_2603_03613.data1T`, `Papers.arxiv_2603_03613.data2T`,
  `Papers.arxiv_2603_03613.data3T`, `Papers.arxiv_2603_03613.S₁`,
  `Papers.arxiv_2603_03613.S₂`, `Papers.arxiv_2603_03613.S₃`,
  `Papers.arxiv_2603_03613.pca_total_variances`
- `Papers.arxiv_2603_03613.data1FunPerm`, `Papers.arxiv_2603_03613.prepFun_data1FunPerm`,
  `Papers.arxiv_2603_03613.data1AlgoPerm`, `Papers.arxiv_2603_03613.S₁_comm_permMatrix`
- `Papers.arxiv_2603_03613.data1ReducedMatrix`,
  `Papers.arxiv_2603_03613.isSymm_data1ReducedMatrix`,
  `Papers.arxiv_2603_03613.data1TopEigenval`, `Papers.arxiv_2603_03613.data1TopEigenspace`,
  `Papers.arxiv_2603_03613.data1TopEigenspace_spec`,
  `Papers.arxiv_2603_03613.data1_pca_threefold_degeneracy`

## Source correspondence

Anchored to `NFLTG.Sroka_03.03.2026r..tex`: Section 8.1 (`fig:10`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2603_03613

section PrincipalComponents

/-- Transposed `24 × 14` observation matrix for `Data1` (algorithms as rows, functions as columns).
-/
noncomputable def data1T (i : Fin 24) (r : Fin 14) : ℝ := data1Matrix r i

/-- Unapplied unfolding of `data1T`. -/
theorem data1T_def : data1T = fun i r ↦ data1Matrix r i := by
  unfold data1T; rfl

/-- Entrywise unfolding of `data1T`. -/
@[simp]
theorem data1T_apply (i : Fin 24) (r : Fin 14) : data1T i r = data1Matrix r i := by
  unfold data1T; rfl

/-- Transposed `24 × 14` observation matrix for `Data2`. -/
noncomputable def data2T (i : Fin 24) (r : Fin 14) : ℝ := data2Matrix r i

/-- Unapplied unfolding of `data2T`. -/
theorem data2T_def : data2T = fun i r ↦ data2Matrix r i := by
  unfold data2T; rfl

/-- Entrywise unfolding of `data2T`. -/
@[simp]
theorem data2T_apply (i : Fin 24) (r : Fin 14) : data2T i r = data2Matrix r i := by
  unfold data2T; rfl

/-- Transposed `24 × 14` observation matrix for `Data3`. -/
noncomputable def data3T (i : Fin 24) (r : Fin 14) : ℝ := data3Matrix r i

/-- Unapplied unfolding of `data3T`. -/
theorem data3T_def : data3T = fun i r ↦ data3Matrix r i := by
  unfold data3T; rfl

/-- Entrywise unfolding of `data3T`. -/
@[simp]
theorem data3T_apply (i : Fin 24) (r : Fin 14) : data3T i r = data3Matrix r i := by
  unfold data3T; rfl

/-- Unbiased `14 × 14` sample covariance matrix `S₁` of `Data1`. -/
noncomputable def S₁ : Matrix (Fin 14) (Fin 14) ℝ :=
  ProbabilityTheory.unbiasedCovMatrix data1T

/-- Unfolding of `S₁`. -/
theorem S₁_def : S₁ = ProbabilityTheory.unbiasedCovMatrix data1T := by
  unfold S₁; rfl

/-- Unbiased `14 × 14` sample covariance matrix `S₂` of `Data2`. -/
noncomputable def S₂ : Matrix (Fin 14) (Fin 14) ℝ :=
  ProbabilityTheory.unbiasedCovMatrix data2T

/-- Unfolding of `S₂`. -/
theorem S₂_def : S₂ = ProbabilityTheory.unbiasedCovMatrix data2T := by
  unfold S₂; rfl

/-- Unbiased `14 × 14` sample covariance matrix `S₃` of `Data3`. -/
noncomputable def S₃ : Matrix (Fin 14) (Fin 14) ℝ :=
  ProbabilityTheory.unbiasedCovMatrix data3T

/-- Unfolding of `S₃`. -/
theorem S₃_def : S₃ = ProbabilityTheory.unbiasedCovMatrix data3T := by
  unfold S₃; rfl

private def covNumEntry (g : Fin 3) (r₁ r₂ : Fin 14) : ℤ :=
  24 * (∑ i : Fin 24, dataMatrixNum g r₁ i * dataMatrixNum g r₂ i) -
    (∑ i : Fin 24, dataMatrixNum g r₁ i) * (∑ i : Fin 24, dataMatrixNum g r₂ i)

private lemma unbiasedCovMatrix_entry_eq (g : Fin 3)
    (X : Fin 24 → Fin 14 → ℝ)
    (hX : ∀ i r, X i r = (dataMatrixNum g r i : ℝ) / 3) (r₁ r₂ : Fin 14) :
    ProbabilityTheory.unbiasedCovMatrix X r₁ r₂ = (covNumEntry g r₁ r₂ : ℝ) / 4968 := by
  rw [ProbabilityTheory.unbiasedCovMatrix_apply_eq (by decide : 1 < Fintype.card (Fin 24))]
  have hcard : (Fintype.card (Fin 24) : ℝ) = 24 := by norm_num
  have hm : ∀ r : Fin 14,
      ProbabilityTheory.sampleMean (fun i : Fin 24 ↦ X i r) =
        ((∑ i : Fin 24, dataMatrixNum g r i : ℤ) : ℝ) / 72 := fun r ↦ by
    rw [ProbabilityTheory.sampleMean_apply, hcard]
    simp_rw [hX, ← Finset.sum_div]
    push_cast
    ring
  have hterm : ∀ i : Fin 24,
      ProbabilityTheory.centerVec (fun k ↦ X k r₁) i *
        ProbabilityTheory.centerVec (fun k ↦ X k r₂) i =
      X i r₁ * X i r₂ - X i r₁ * ProbabilityTheory.sampleMean (fun k ↦ X k r₂) -
        ProbabilityTheory.sampleMean (fun k ↦ X k r₁) * X i r₂ +
        ProbabilityTheory.sampleMean (fun k ↦ X k r₁) *
          ProbabilityTheory.sampleMean (fun k ↦ X k r₂) := fun i ↦ by
    rw [ProbabilityTheory.centerVec_apply, ProbabilityTheory.centerVec_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hprod : ∑ i : Fin 24, X i r₁ * X i r₂ =
      ((∑ i : Fin 24, dataMatrixNum g r₁ i * dataMatrixNum g r₂ i : ℤ) : ℝ) / 9 := by
    have hp : ∀ i : Fin 24,
        X i r₁ * X i r₂ = ((dataMatrixNum g r₁ i * dataMatrixNum g r₂ i : ℤ) : ℝ) / 9 :=
      fun i ↦ by rw [hX, hX]; push_cast; ring
    simp_rw [hp, ← Finset.sum_div]
    push_cast
    rfl
  have hs1 : ∑ i : Fin 24, X i r₁ =
      ((∑ i : Fin 24, dataMatrixNum g r₁ i : ℤ) : ℝ) / 3 := by
    simp_rw [hX, ← Finset.sum_div]; push_cast; rfl
  have hs2 : ∑ i : Fin 24, X i r₂ =
      ((∑ i : Fin 24, dataMatrixNum g r₂ i : ℤ) : ℝ) / 3 := by
    simp_rw [hX, ← Finset.sum_div]; push_cast; rfl
  rw [hprod, hs1, hs2, hm r₁, hm r₂, covNumEntry]
  push_cast
  ring

private lemma S₁_entry_eq (r₁ r₂ : Fin 14) :
    S₁ r₁ r₂ = (covNumEntry 0 r₁ r₂ : ℝ) / 4968 :=
  unbiasedCovMatrix_entry_eq 0 data1T (fun i r ↦ dataMatrixNum_spec.2.1 r i) r₁ r₂

private lemma trace_cov_eq_sum_covNum (g : Fin 3)
    (X : Fin 24 → Fin 14 → ℝ)
    (hX : ∀ i r, X i r = (dataMatrixNum g r i : ℝ) / 3) :
    (ProbabilityTheory.unbiasedCovMatrix X).trace =
      ((∑ r : Fin 14, covNumEntry g r r : ℤ) : ℝ) / 4968 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, unbiasedCovMatrix_entry_eq g X hX, ← Finset.sum_div]
  push_cast
  rfl

/-- Exact unbiased covariance traces across the 14 benchmark functions (`218 / 207 ≈ 1.0531` for
`Data1`, `91 / 72 ≈ 1.2639` for `Data2`, and `1649 / 828 ≈ 1.9915` for `Data3`), showing that
algebraic recombination inflates overall inter-algorithm variability. -/
theorem pca_total_variances :
    (S₁.trace = 218 / 207 ∧ 10531 / 10000 < S₁.trace ∧ S₁.trace < 10532 / 10000) ∧
    (S₂.trace = 91 / 72 ∧ 12638 / 10000 < S₂.trace ∧ S₂.trace < 12639 / 10000) ∧
    (S₃.trace = 1649 / 828 ∧ 19915 / 10000 < S₃.trace ∧ S₃.trace < 19916 / 10000) := by
  have htr :
      (∑ r : Fin 14, covNumEntry 0 r r) = 5232 ∧
      (∑ r : Fin 14, covNumEntry 1 r r) = 6279 ∧
      (∑ r : Fin 14, covNumEntry 2 r r) = 9894 := ⟨by decide, by decide, by decide⟩
  have ht1 : S₁.trace = 218 / 207 := by
    rw [S₁, trace_cov_eq_sum_covNum 0 data1T (fun i r ↦ dataMatrixNum_spec.2.1 r i), htr.1]
    norm_num
  have ht2 : S₂.trace = 91 / 72 := by
    rw [S₂, trace_cov_eq_sum_covNum 1 data2T (fun i r ↦ dataMatrixNum_spec.2.2.1 r i), htr.2.1]
    norm_num
  have ht3 : S₃.trace = 1649 / 828 := by
    rw [S₃, trace_cov_eq_sum_covNum 2 data3T (fun i r ↦ dataMatrixNum_spec.2.2.2 r i), htr.2.2]
    norm_num
  refine ⟨⟨ht1, by linarith, by linarith⟩, ⟨ht2, by linarith, by linarith⟩,
    ⟨ht3, by linarith, by linarith⟩⟩

private noncomputable def permFunFin16 (π : Equiv.Perm (Fin 4)) (j : Fin 16) : Fin 16 :=
  prepFunEquiv.symm (Optimization.domainPermAct π (prepFun j))

private lemma permFunFin16_symm_apply (π : Equiv.Perm (Fin 4)) (j : Fin 16) :
    permFunFin16 π⁻¹ (permFunFin16 π j) = j := by
  apply prepFunEquiv.injective
  rw [permFunFin16, prepFunEquiv.apply_symm_apply, ← prepFunEquiv_apply (permFunFin16 π j),
    permFunFin16, prepFunEquiv.apply_symm_apply, prepFunEquiv_apply]
  funext x
  simp [Optimization.domainPermAct_apply]

private lemma permFunFin16_zero (π : Equiv.Perm (Fin 4)) : permFunFin16 π 0 = 0 := by
  have h0 : ∀ y : Fin 4, prepFun 0 y = 0 := by decide
  apply prepFunEquiv.injective
  rw [permFunFin16, prepFunEquiv.apply_symm_apply, prepFunEquiv_apply]
  funext x
  rw [Optimization.domainPermAct_apply, h0, h0]

private lemma permFunFin16_fifteen (π : Equiv.Perm (Fin 4)) : permFunFin16 π 15 = 15 := by
  have h15 : ∀ y : Fin 4, prepFun 15 y = 1 := by decide
  apply prepFunEquiv.injective
  rw [permFunFin16, prepFunEquiv.apply_symm_apply, prepFunEquiv_apply]
  funext x
  rw [Optimization.domainPermAct_apply, h15, h15]

private lemma permFunFin16_ne_zero {π : Equiv.Perm (Fin 4)} {j : Fin 16} (hj : j ≠ 0) :
    permFunFin16 π j ≠ 0 := by
  intro h
  apply hj
  calc
    j = permFunFin16 π⁻¹ (permFunFin16 π j) := (permFunFin16_symm_apply π j).symm
    _ = permFunFin16 π⁻¹ 0 := by rw [h]
    _ = 0 := permFunFin16_zero π⁻¹

private lemma permFunFin16_ne_fifteen {π : Equiv.Perm (Fin 4)} {j : Fin 16} (hj : j ≠ 15) :
    permFunFin16 π j ≠ 15 := by
  intro h
  apply hj
  calc
    j = permFunFin16 π⁻¹ (permFunFin16 π j) := (permFunFin16_symm_apply π j).symm
    _ = permFunFin16 π⁻¹ 15 := by rw [h]
    _ = 15 := permFunFin16_fifteen π⁻¹

private noncomputable def data1FunPermFun (π : Equiv.Perm (Fin 4)) (r : Fin 14) : Fin 14 :=
  let j := permFunFin16 π r.succ.castSucc
  have hj0 : j ≠ 0 := permFunFin16_ne_zero (Fin.ext_iff.not.mpr (by simp))
  have hj15 : j ≠ 15 := permFunFin16_ne_fifteen (Fin.ext_iff.not.mpr (by simp; omega))
  ⟨j.1 - 1, by omega⟩

private lemma data1FunPermFun_succ_castSucc (π : Equiv.Perm (Fin 4)) (r : Fin 14) :
    (data1FunPermFun π r).succ.castSucc = permFunFin16 π r.succ.castSucc := by
  set j := permFunFin16 π r.succ.castSucc
  have hj0 : j ≠ 0 := permFunFin16_ne_zero (Fin.ext_iff.not.mpr (by simp))
  have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (Fin.ext_iff.not.mp hj0)
  ext
  simp only [data1FunPermFun, Fin.val_castSucc, Fin.val_succ]
  change (j.1 - 1) + 1 = j.1
  omega

private lemma data1FunPermFun_inv (π : Equiv.Perm (Fin 4)) (r : Fin 14) :
    data1FunPermFun π⁻¹ (data1FunPermFun π r) = r := by
  have h := data1FunPermFun_succ_castSucc π r
  conv_lhs => rw [data1FunPermFun]
  ext
  simp only []
  rw [h, permFunFin16_symm_apply]
  simp

/-- Induced permutation of `Fin 14` (the 14 non-constant test functions $f_2, \dots, f_{15}$) under
a coordinate permutation `π : Equiv.Perm (Fin 4)`. -/
noncomputable def data1FunPerm (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 14) where
  toFun := data1FunPermFun π
  invFun := data1FunPermFun π⁻¹
  left_inv := data1FunPermFun_inv π
  right_inv r := by simpa using data1FunPermFun_inv π⁻¹ r

/-- Action of `data1FunPerm π` on the preparation functions $f_2, \dots, f_{15}$. -/
theorem prepFun_data1FunPerm (π : Equiv.Perm (Fin 4)) (r : Fin 14) :
    prepFun (data1FunPerm π r).succ.castSucc =
      Optimization.domainPermAct π (prepFun r.succ.castSucc) := by
  change prepFun (data1FunPermFun π r).succ.castSucc = _
  rw [data1FunPermFun_succ_castSucc, ← prepFunEquiv_apply, permFunFin16,
    prepFunEquiv.apply_symm_apply]

/-- Induced permutation of the 24 sampling algorithms `Fin 24` under left-multiplication by `π⁻¹`.
-/
noncomputable def data1AlgoPerm (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 24) :=
  permAlgoEquiv.trans ((Equiv.mulLeft π⁻¹).trans permAlgoEquiv.symm)

/-- Unfolding of `data1AlgoPerm`. -/
theorem data1AlgoPerm_def (π : Equiv.Perm (Fin 4)) :
    data1AlgoPerm π = permAlgoEquiv.trans ((Equiv.mulLeft π⁻¹).trans permAlgoEquiv.symm) := by
  unfold data1AlgoPerm; rfl

private lemma permAlgo_data1AlgoPerm (π : Equiv.Perm (Fin 4)) (i : Fin 24) :
    permAlgo (data1AlgoPerm π i) = π⁻¹ * permAlgo i := by
  rw [← permAlgoEquiv_apply, data1AlgoPerm, Equiv.trans_apply, Equiv.trans_apply,
    permAlgoEquiv.apply_symm_apply, permAlgoEquiv_apply]
  rfl

/-- Equivariance of `Data1` under the joint action of `Equiv.Perm (Fin 4)` on algorithms and
test functions, yielding commutation `(data1FunPerm π).permMatrix ℝ * S₁ = S₁ *
(data1FunPerm π).permMatrix ℝ` for every `π : Equiv.Perm (Fin 4)`. -/
theorem S₁_comm_permMatrix (π : Equiv.Perm (Fin 4)) :
    (data1FunPerm π).permMatrix ℝ * S₁ = S₁ * (data1FunPerm π).permMatrix ℝ := by
  refine ProbabilityTheory.unbiasedCovMatrix_comm_permMatrix_of_equivariant data1T
    (data1AlgoPerm π) (data1FunPerm π) fun i r ↦ ?_
  rw [data1T_apply, data1T_apply, data1Matrix_apply, data1Matrix_apply, efficiencyScore_eq,
    efficiencyScore_eq, stepCount_eq_firstHitStep, stepCount_eq_firstHitStep]
  have hcomp : prepFun (data1FunPerm π r).succ.castSucc ∘ permAlgo (data1AlgoPerm π i) =
      prepFun r.succ.castSucc ∘ permAlgo i := by
    funext t
    rw [Function.comp_apply, Function.comp_apply, prepFun_data1FunPerm, permAlgo_data1AlgoPerm]
    simp [Optimization.domainPermAct_apply]
  rw [hcomp]

/-- Reduced `3 × 3` symmetric covariance operator `B` on the three $S_4$-isotypic copies of
`zeroSumSubspace (Fin 4)` inside `Fin 14 → ℝ`. -/
noncomputable def data1ReducedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 207 : ℝ) • Matrix.of
    ![![6, 8 * Real.sqrt 2, 12],
      ![8 * Real.sqrt 2, 24, 20 * Real.sqrt 2],
      ![12, 20 * Real.sqrt 2, 40]]

/-- Unfolding of `data1ReducedMatrix`. -/
theorem data1ReducedMatrix_def :
    data1ReducedMatrix =
      (1 / 207 : ℝ) • Matrix.of
        ![![6, 8 * Real.sqrt 2, 12],
          ![8 * Real.sqrt 2, 24, 20 * Real.sqrt 2],
          ![12, 20 * Real.sqrt 2, 40]] := by
  unfold data1ReducedMatrix; rfl

/-- Symmetry of `data1ReducedMatrix`. -/
theorem isSymm_data1ReducedMatrix : data1ReducedMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [data1ReducedMatrix, mul_comm]

/-- Top eigenvalue `μ₁` of `data1ReducedMatrix` (shared with multiplicity 3 across PC1–PC3 of
`Data1`). -/
noncomputable def data1TopEigenval : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix).eigenvalues₀ 0

/-- Unfolding of `data1TopEigenval`. -/
theorem data1TopEigenval_def :
    data1TopEigenval =
      (Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix).eigenvalues₀ 0 := by
  unfold data1TopEigenval; rfl

private lemma data1ReducedMatrix_rayleigh_le (x : Fin 3 → ℝ) :
    dotProduct x (data1ReducedMatrix *ᵥ x) ≤ data1TopEigenval * dotProduct x x := by
  set hB := Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix
  let b := hB.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  have hnorm : dotProduct x x = ∑ j : Fin 3, (b.repr xE j) ^ 2 := by
    have h1 : ‖xE‖ ^ 2 = ∑ j : Fin 3, ‖b.repr xE j‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right xE]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [b.repr_apply_apply]
    have h2 : ‖xE‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, xE, sq]
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm.trans h1
  have hquad : dotProduct x (data1ReducedMatrix *ᵥ x) =
      ∑ j : Fin 3, hB.eigenvalues j * (b.repr xE j) ^ 2 := by
    have hxrep : xE = ∑ j : Fin 3, b.repr xE j • b j := (b.sum_repr xE).symm
    have hBx : data1ReducedMatrix *ᵥ x =
        ∑ j : Fin 3, (b.repr xE j * hB.eigenvalues j) • ⇑(b j) := by
      have hlin : data1ReducedMatrix.toEuclideanLin xE =
          ∑ j : Fin 3, (b.repr xE j * hB.eigenvalues j) • b j := by
        conv_lhs => rw [hxrep, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hMb : data1ReducedMatrix.toEuclideanLin (b j) = hB.eigenvalues j • b j := by
          ext i
          simpa [Matrix.toLpLin_apply] using congrFun (hB.mulVec_eigenvectorBasis j) i
        rw [map_smul, hMb, smul_smul]
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hlin
      simpa [Matrix.toLpLin_apply, xE] using hi
    rw [hBx, dotProduct_sum]
    have hxi : x = ∑ j : Fin 3, b.repr xE j • ⇑(b j) := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hxrep
      simpa [xE] using hi
    conv_lhs =>
      arg 2; ext j
      rw [dotProduct_smul, smul_eq_mul, hxi, sum_dotProduct]
    have horth : ∀ j₁ j₂ : Fin 3,
        dotProduct (⇑(b j₁)) (⇑(b j₂)) = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
      have h12 := (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h12
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_dotProduct, smul_eq_mul, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have heig_le : hB.eigenvalues j ≤ data1TopEigenval := by
    rw [Matrix.IsHermitian.eigenvalues, data1TopEigenval]
    exact hB.eigenvalues₀_antitone (Fin.zero_le _)
  exact mul_le_mul_of_nonneg_right heig_le (sq_nonneg _)

private lemma data1TopEigenval_bounds :
    6588 / 20700 < data1TopEigenval ∧ data1TopEigenval < 6589 / 20700 := by
  set hB := Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : 6588 / 20700 < data1TopEigenval := by
    let x : Fin 3 → ℝ := ![131, 206 * Real.sqrt 2, 379]
    have hx_norm : dotProduct x x = 245674 := by
      simp only [dotProduct, Fin.sum_univ_three, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination 206 ^ 2 * hsq2
    have hx_quad : dotProduct x (data1ReducedMatrix *ᵥ x) = 16186582 / 207 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, data1ReducedMatrix,
        Matrix.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply]
      linear_combination (2 * 8 * 131 * 206 + 24 * 206 ^ 2 + 2 * 20 * 206 * 379) *
        (1 / 207 : ℝ) * hsq2
    have hle := data1ReducedMatrix_rayleigh_le x
    rw [hx_norm, hx_quad] at hle
    linarith
  have hhi : data1TopEigenval < 6589 / 20700 := by
    let k₀ : Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) 0
    let w : Fin 3 → ℝ := ⇑(hB.eigenvectorBasis k₀)
    have hwnorm : dotProduct w w = 1 := by
      have h1 : ‖hB.eigenvectorBasis k₀‖ ^ 2 = 1 := by
        rw [hB.eigenvectorBasis.orthonormal.1 k₀]
        norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [w, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
    have hweig : data1ReducedMatrix *ᵥ w = data1TopEigenval • w := by
      have h1 := hB.mulVec_eigenvectorBasis k₀
      have hk0 : hB.eigenvalues k₀ = data1TopEigenval := by
        simp [Matrix.IsHermitian.eigenvalues, k₀, data1TopEigenval]
      rwa [hk0] at h1
    have hwquad : dotProduct w (data1ReducedMatrix *ᵥ w) = data1TopEigenval := by
      rw [hweig, dotProduct_smul, hwnorm, smul_eq_mul, mul_one]
    let y0 : ℝ := w 0 / 131
    let y1 : ℝ := w 1 / (206 * Real.sqrt 2)
    let y2 : ℝ := w 2 / 379
    have hy0 : w 0 = 131 * y0 := by dsimp [y0]; ring
    have hy1 : w 1 = 206 * Real.sqrt 2 * y1 := by
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      dsimp [y1]
      field_simp
    have hy2 : w 2 = 379 * y2 := by dsimp [y2]; ring
    have hdiff : (6589 / 20700 : ℝ) * dotProduct w w -
        dotProduct w (data1ReducedMatrix *ᵥ w) =
        ((20829 / 100 : ℝ) * y0 ^ 2 + (55208 / 100 : ℝ) * y1 ^ 2 +
          (11749 / 100 : ℝ) * y2 ^ 2 + 431776 * (y0 - y1) ^ 2 +
          595788 * (y0 - y2) ^ 2 + 3122960 * (y1 - y2) ^ 2) / 207 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, data1ReducedMatrix,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hy0, hy1, hy2]
      linear_combination
        ((6589 / 100 : ℝ) * 206 ^ 2 * y1 ^ 2 - 24 * 206 ^ 2 * y1 ^ 2 -
          16 * 131 * 206 * y0 * y1 - 40 * 206 * 379 * y1 * y2) / 207 * hsq2
    have hpos_y : 0 < y0 ^ 2 + y1 ^ 2 + y2 ^ 2 := by
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hwnorm
      have hy_sq : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 =
          w 0 ^ 2 / 17161 + w 1 ^ 2 / 84872 + w 2 ^ 2 / 143641 := by
        dsimp [y0, y1, y2]
        rw [div_pow, div_pow, div_pow, mul_pow, hsq2_pow]
        ring
      rw [hy_sq]
      nlinarith
    have hdiff_pos : 0 < (6589 / 20700 : ℝ) * dotProduct w w -
        dotProduct w (data1ReducedMatrix *ᵥ w) := by
      rw [hdiff]
      nlinarith [sq_nonneg (y0 - y1), sq_nonneg (y0 - y2), sq_nonneg (y1 - y2)]
    rw [hwnorm, hwquad, mul_one] at hdiff_pos
    linarith
  exact ⟨hlo, hhi⟩

private lemma sum_fin14 {M : Type*} [AddCommMonoid M] (f : Fin 14 → M) :
    ∑ r : Fin 14, f r =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  repeat rw [Fin.sum_univ_castSucc]
  simp [add_assoc]

private def data1Embed1Fun (z : Fin 4 → ℝ) (r : Fin 14) : ℝ :=
  match r.1 with
  | 0 => z 0
  | 1 => z 1
  | 3 => z 2
  | 7 => z 3
  | _ => 0

private noncomputable def data1Embed2Fun (z : Fin 4 → ℝ) (r : Fin 14) : ℝ :=
  let s := (1 / Real.sqrt 2 : ℝ)
  match r.1 with
  | 2 => s * (z 0 + z 1)
  | 4 => s * (z 0 + z 2)
  | 5 => s * (z 1 + z 2)
  | 8 => s * (z 0 + z 3)
  | 9 => s * (z 1 + z 3)
  | 11 => s * (z 2 + z 3)
  | _ => 0

private def data1Embed3Fun (z : Fin 4 → ℝ) (r : Fin 14) : ℝ :=
  match r.1 with
  | 13 => -z 0
  | 12 => -z 1
  | 10 => -z 2
  | 6 => -z 3
  | _ => 0

private def data1Embed1 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun := data1Embed1Fun
  map_add' z₁ z₂ := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed1Fun]
  map_smul' c z := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed1Fun]

private noncomputable def data1Embed2 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun := data1Embed2Fun
  map_add' z₁ z₂ := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed2Fun] <;> ring
  map_smul' c z := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed2Fun] <;> ring

private def data1Embed3 : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) where
  toFun := data1Embed3Fun
  map_add' z₁ z₂ := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed3Fun] <;> ring
  map_smul' c z := by
    ext r
    rcases r with ⟨rval, hr⟩
    interval_cases rval <;> simp [data1Embed3Fun]

private lemma S₁_mulVec_zeroSum_decomp (E : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ))
    (z : Fin 4 → ℝ) (hz : z ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) (r : Fin 14) :
    (S₁ *ᵥ E z) r =
      z 0 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * E ![1, 0, 0, -1] c) / 4968 +
      z 1 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * E ![0, 1, 0, -1] c) / 4968 +
      z 2 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * E ![0, 0, 1, -1] c) / 4968 := by
  rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four] at hz
  have hz_eq : z = z 0 • ![1, 0, 0, -1] + z 1 • ![0, 1, 0, -1] + z 2 • ![0, 0, 1, -1] := by
    ext x
    (fin_cases x <;> simp); linarith
  conv_lhs => rw [hz_eq, map_add, map_add, map_smul, map_smul, map_smul]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp_rw [S₁_entry_eq, div_mul_eq_mul_div, ← Finset.sum_div]
  ring

private def blockPat (a b c : ℤ) (k : Fin 3) (r : Fin 14) : ℤ :=
  match k.1, r.1 with
  | 0, 0 => a | 0, 2 => b | 0, 4 => b | 0, 6 => c
  | 0, 7 => -a | 0, 9 => -b | 0, 11 => -b | 0, 13 => -c
  | 1, 1 => a | 1, 2 => b | 1, 5 => b | 1, 6 => c
  | 1, 7 => -a | 1, 8 => -b | 1, 11 => -b | 1, 12 => -c
  | 2, 3 => a | 2, 4 => b | 2, 5 => b | 2, 6 => c
  | 2, 7 => -a | 2, 8 => -b | 2, 9 => -b | 2, 10 => -c
  | _, _ => 0

private lemma blockPat_linComb (a b c : ℤ) (z : Fin 4 → ℝ)
    (hz : z ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) (r : Fin 14) :
    (blockPat a b c 0 r : ℝ) * z 0 + (blockPat a b c 1 r : ℝ) * z 1 +
      (blockPat a b c 2 r : ℝ) * z 2 =
      (a : ℝ) * data1Embed1 z r + (b : ℝ) * Real.sqrt 2 * data1Embed2 z r +
        (c : ℝ) * data1Embed3 z r := by
  have hz0 : z 0 + z 1 + z 2 + z 3 = 0 := by
    simpa [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four] using hz
  have hz3 : z 3 = -(z 0 + z 1 + z 2) := by linarith
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  rcases r with ⟨rval, hr⟩
  interval_cases rval <;>
    (dsimp [blockPat, data1Embed1, data1Embed2, data1Embed3,
       data1Embed1Fun, data1Embed2Fun, data1Embed3Fun]
     simp only [one_div, mul_assoc, mul_inv_cancel_left₀ hne2, hz3]
     push_cast
     ring)

private lemma data1Embed1_mulVec (z : Fin 4 → ℝ)
    (hz : z ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) :
    S₁ *ᵥ data1Embed1 z =
      data1ReducedMatrix 0 0 • data1Embed1 z +
      data1ReducedMatrix 1 0 • data1Embed2 z +
      data1ReducedMatrix 2 0 • data1Embed3 z := by
  have hid : ∀ r : Fin 14,
      covNumEntry 0 r 0 - covNumEntry 0 r 7 = blockPat 144 192 288 0 r ∧
      covNumEntry 0 r 1 - covNumEntry 0 r 7 = blockPat 144 192 288 1 r ∧
      covNumEntry 0 r 3 - covNumEntry 0 r 7 = blockPat 144 192 288 2 r := by decide
  ext r
  rw [S₁_mulVec_zeroSum_decomp data1Embed1 z hz r]
  have hL :
      z 0 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed1 ![1, 0, 0, -1] c) / 4968 +
      z 1 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed1 ![0, 1, 0, -1] c) / 4968 +
      z 2 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed1 ![0, 0, 1, -1] c) / 4968 =
      ((blockPat 144 192 288 0 r : ℝ) * z 0 + (blockPat 144 192 288 1 r : ℝ) * z 1 +
        (blockPat 144 192 288 2 r : ℝ) * z 2) / 4968 := by
    simp only [sum_fin14]
    dsimp [data1Embed1, data1Embed1Fun]
    rw [← (hid r).1, ← (hid r).2.1, ← (hid r).2.2]
    push_cast
    ring
  rw [hL, blockPat_linComb 144 192 288 z hz r]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, data1ReducedMatrix,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private lemma data1Embed2_mulVec (z : Fin 4 → ℝ)
    (hz : z ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) :
    S₁ *ᵥ data1Embed2 z =
      data1ReducedMatrix 0 1 • data1Embed1 z +
      data1ReducedMatrix 1 1 • data1Embed2 z +
      data1ReducedMatrix 2 1 • data1Embed3 z := by
  have hsq2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hid : ∀ r : Fin 14,
      covNumEntry 0 r 2 + covNumEntry 0 r 4 - covNumEntry 0 r 9 - covNumEntry 0 r 11 =
        blockPat 384 576 960 0 r ∧
      covNumEntry 0 r 2 + covNumEntry 0 r 5 - covNumEntry 0 r 8 - covNumEntry 0 r 11 =
        blockPat 384 576 960 1 r ∧
      covNumEntry 0 r 4 + covNumEntry 0 r 5 - covNumEntry 0 r 8 - covNumEntry 0 r 9 =
        blockPat 384 576 960 2 r := by decide
  ext r
  rw [S₁_mulVec_zeroSum_decomp data1Embed2 z hz r]
  have hL :
      z 0 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed2 ![1, 0, 0, -1] c) / 4968 +
      z 1 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed2 ![0, 1, 0, -1] c) / 4968 +
      z 2 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed2 ![0, 0, 1, -1] c) / 4968 =
      (1 / Real.sqrt 2 : ℝ) *
        (((blockPat 384 576 960 0 r : ℝ) * z 0 + (blockPat 384 576 960 1 r : ℝ) * z 1 +
          (blockPat 384 576 960 2 r : ℝ) * z 2) / 4968) := by
    simp only [sum_fin14]
    dsimp [data1Embed2, data1Embed2Fun]
    rw [← (hid r).1, ← (hid r).2.1, ← (hid r).2.2]
    push_cast
    ring
  rw [hL, blockPat_linComb 384 576 960 z hz r]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, data1ReducedMatrix,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_div]
  push_cast
  linear_combination
    ((8 / 207 : ℝ) * Real.sqrt 2 * data1Embed1 z r +
      (24 / 207 : ℝ) * data1Embed2 z r +
      (20 / 207 : ℝ) * Real.sqrt 2 * data1Embed3 z r) * hsq2_inv -
      (8 / 207 : ℝ) * (Real.sqrt 2)⁻¹ * data1Embed1 z r * hsq2_pow -
      (20 / 207 : ℝ) * (Real.sqrt 2)⁻¹ * data1Embed3 z r * hsq2_pow

private lemma data1Embed3_mulVec (z : Fin 4 → ℝ)
    (hz : z ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) :
    S₁ *ᵥ data1Embed3 z =
      data1ReducedMatrix 0 2 • data1Embed1 z +
      data1ReducedMatrix 1 2 • data1Embed2 z +
      data1ReducedMatrix 2 2 • data1Embed3 z := by
  have hid : ∀ r : Fin 14,
      covNumEntry 0 r 6 - covNumEntry 0 r 13 = blockPat 288 480 960 0 r ∧
      covNumEntry 0 r 6 - covNumEntry 0 r 12 = blockPat 288 480 960 1 r ∧
      covNumEntry 0 r 6 - covNumEntry 0 r 10 = blockPat 288 480 960 2 r := by decide
  ext r
  rw [S₁_mulVec_zeroSum_decomp data1Embed3 z hz r]
  have hL :
      z 0 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed3 ![1, 0, 0, -1] c) / 4968 +
      z 1 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed3 ![0, 1, 0, -1] c) / 4968 +
      z 2 * (∑ c : Fin 14, (covNumEntry 0 r c : ℝ) * data1Embed3 ![0, 0, 1, -1] c) / 4968 =
      ((blockPat 288 480 960 0 r : ℝ) * z 0 + (blockPat 288 480 960 1 r : ℝ) * z 1 +
        (blockPat 288 480 960 2 r : ℝ) * z 2) / 4968 := by
    simp only [sum_fin14]
    dsimp [data1Embed3, data1Embed3Fun]
    rw [← (hid r).1, ← (hid r).2.1, ← (hid r).2.2]
    push_cast
    ring
  rw [hL, blockPat_linComb 288 480 960 z hz r]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, data1ReducedMatrix,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  ring

private noncomputable def data1TopVecLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 14 → ℝ) :=
  let hB := Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix
  let k₀ : Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) 0
  let w : Fin 3 → ℝ := ⇑(hB.eigenvectorBasis k₀)
  w 0 • data1Embed1 + w 1 • data1Embed2 + w 2 • data1Embed3

/-- Three-dimensional $S_4$-equivariant top eigenspace of `S₁` (corresponding to PC1–PC3 of
`Data1`), obtained by lifting the top eigenvector of `data1ReducedMatrix` across the three
`zeroSumSubspace (Fin 4)` blocks. -/
noncomputable def data1TopEigenspace : Submodule ℝ (Fin 14 → ℝ) :=
  Submodule.map data1TopVecLin (ProbabilityTheory.zeroSumSubspace (Fin 4))

private lemma data1TopVecLin_dot (z₁ z₂ : Fin 4 → ℝ)
    (hz₁ : z₁ ∈ ProbabilityTheory.zeroSumSubspace (Fin 4)) :
    dotProduct (data1TopVecLin z₁) (data1TopVecLin z₂) = dotProduct z₁ z₂ := by
  rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four] at hz₁
  set hB := Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix
  set k₀ : Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) 0
  set w : Fin 3 → ℝ := ⇑(hB.eigenvectorBasis k₀)
  have hwnorm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h1 : ‖hB.eigenvectorBasis k₀‖ ^ 2 = 1 := by
      rw [hB.eigenvectorBasis.orthonormal.1 k₀]
      norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [w, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have hsq2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    ring
  have d11 : dotProduct (data1Embed1 z₁) (data1Embed1 z₂) = dotProduct z₁ z₂ := by
    simp [dotProduct, sum_fin14, Fin.sum_univ_four, data1Embed1, data1Embed1Fun]
  have d33 : dotProduct (data1Embed3 z₁) (data1Embed3 z₂) = dotProduct z₁ z₂ := by
    simp [dotProduct, sum_fin14, Fin.sum_univ_four, data1Embed3, data1Embed3Fun]
    ring
  have d22 : dotProduct (data1Embed2 z₁) (data1Embed2 z₂) = dotProduct z₁ z₂ := by
    simp only [dotProduct, sum_fin14, Fin.sum_univ_four]
    dsimp [data1Embed2, data1Embed2Fun]
    simp only [one_div]
    have hsum : (z₁ 0 + z₁ 1) * (z₂ 0 + z₂ 1) + (z₁ 0 + z₁ 2) * (z₂ 0 + z₂ 2) +
        (z₁ 1 + z₁ 2) * (z₂ 1 + z₂ 2) + (z₁ 0 + z₁ 3) * (z₂ 0 + z₂ 3) +
        (z₁ 1 + z₁ 3) * (z₂ 1 + z₂ 3) + (z₁ 2 + z₁ 3) * (z₂ 2 + z₂ 3) =
        2 * (z₁ 0 * z₂ 0 + z₁ 1 * z₂ 1 + z₁ 2 * z₂ 2 + z₁ 3 * z₂ 3) +
        (z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3) * (z₂ 0 + z₂ 1 + z₂ 2 + z₂ 3) := by ring
    rw [hz₁, zero_mul, add_zero] at hsum
    linear_combination
      ((z₁ 0 + z₁ 1) * (z₂ 0 + z₂ 1) + (z₁ 0 + z₁ 2) * (z₂ 0 + z₂ 2) +
        (z₁ 1 + z₁ 2) * (z₂ 1 + z₂ 2) + (z₁ 0 + z₁ 3) * (z₂ 0 + z₂ 3) +
        (z₁ 1 + z₁ 3) * (z₂ 1 + z₂ 3) + (z₁ 2 + z₁ 3) * (z₂ 2 + z₂ 3)) * hsq2 +
      (1 / 2 : ℝ) * hsum
  have d12 : ∀ u₁ u₂, dotProduct (data1Embed1 u₁) (data1Embed2 u₂) = 0 := fun u₁ u₂ ↦ by
    simp [dotProduct, sum_fin14, data1Embed1, data1Embed2, data1Embed1Fun, data1Embed2Fun]
  have d13 : ∀ u₁ u₂, dotProduct (data1Embed1 u₁) (data1Embed3 u₂) = 0 := fun u₁ u₂ ↦ by
    simp [dotProduct, sum_fin14, data1Embed1, data1Embed3, data1Embed1Fun, data1Embed3Fun]
  have d23 : ∀ u₁ u₂, dotProduct (data1Embed2 u₁) (data1Embed3 u₂) = 0 := fun u₁ u₂ ↦ by
    simp [dotProduct, sum_fin14, data1Embed2, data1Embed3, data1Embed2Fun, data1Embed3Fun]
  have d21 : dotProduct (data1Embed2 z₁) (data1Embed1 z₂) = 0 := by
    rw [dotProduct_comm, d12]
  have d31 : dotProduct (data1Embed3 z₁) (data1Embed1 z₂) = 0 := by
    rw [dotProduct_comm, d13]
  have d32 : dotProduct (data1Embed3 z₁) (data1Embed2 z₂) = 0 := by
    rw [dotProduct_comm, d23]
  change dotProduct (w 0 • data1Embed1 z₁ + w 1 • data1Embed2 z₁ + w 2 • data1Embed3 z₁)
    (w 0 • data1Embed1 z₂ + w 1 • data1Embed2 z₂ + w 2 • data1Embed3 z₂) = dotProduct z₁ z₂
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    d11, d12, d13, d21, d22, d23, d31, d32, d33]
  linear_combination dotProduct z₁ z₂ * hwnorm

private lemma finrank_zeroSumSubspace_four :
    Module.finrank ℝ (ProbabilityTheory.zeroSumSubspace (Fin 4)) = 3 := by
  let q : Fin 3 → ProbabilityTheory.zeroSumSubspace (Fin 4) := fun m ↦ match m.1 with
    | 0 => ⟨![1, -1, 0, 0], by
        rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]; simp⟩
    | 1 => ⟨![1, 1, -2, 0], by
        rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]; simp; norm_num⟩
    | _ => ⟨![1, 1, 1, -3], by
        rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]; simp; norm_num⟩
  have hli : LinearIndependent ℝ q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have hdot : dotProduct (∑ k : Fin 3, c k • (q k : Fin 4 → ℝ)) (q m : Fin 4 → ℝ) = 0 := by
      have h0 : (∑ k : Fin 3, c k • (q k : Fin 4 → ℝ)) = 0 := by
        simpa using congrArg Subtype.val hc
      rw [h0, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    fin_cases m <;>
      simp [Fin.sum_univ_three, q, dotProduct, Fin.sum_univ_four] at hdot ⊢ <;>
      linarith
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range q) := by
    intro ⟨z, hz⟩ _
    have hz0 : z 0 + z 1 + z 2 + z 3 = 0 := by
      simpa [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four] using hz
    have hcomb : (⟨z, hz⟩ : ProbabilityTheory.zeroSumSubspace (Fin 4)) =
        ((z 0 - z 1) / 2) • q 0 + ((z 0 + z 1 - 2 * z 2) / 6) • q 1 +
          ((z 0 + z 1 + z 2 - 3 * z 3) / 12) • q 2 := by
      ext x
      fin_cases x <;> simp [q] <;> linarith
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans (Fintype.card_fin 3)

/-- `data1TopEigenspace` has dimension 3, lies in the `data1TopEigenval`-eigenspace of `S₁`, and is
invariant under `data1FunPerm π` for every `π : Equiv.Perm (Fin 4)`. -/
theorem data1TopEigenspace_spec :
    Module.finrank ℝ data1TopEigenspace = 3 ∧
    (∀ v ∈ data1TopEigenspace, S₁ *ᵥ v = data1TopEigenval • v) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (v : Fin 14 → ℝ),
      v ∈ data1TopEigenspace → (data1FunPerm π).permMatrix ℝ *ᵥ v ∈ data1TopEigenspace) := by
  have hinj : Function.Injective
      (data1TopVecLin.domRestrict (ProbabilityTheory.zeroSumSubspace (Fin 4))) := by
    intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ h
    have hdiff : z₁ - z₂ ∈ ProbabilityTheory.zeroSumSubspace (Fin 4) :=
      Submodule.sub_mem _ hz₁ hz₂
    have h0 : data1TopVecLin (z₁ - z₂) = 0 := by
      simpa [map_sub, sub_eq_zero] using h
    have hd := data1TopVecLin_dot (z₁ - z₂) (z₁ - z₂) hdiff
    rw [h0, zero_dotProduct] at hd
    have hz : z₁ - z₂ = 0 := by
      ext x
      have hsq : (z₁ - z₂) 0 ^ 2 + (z₁ - z₂) 1 ^ 2 + (z₁ - z₂) 2 ^ 2 + (z₁ - z₂) 3 ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_four, sq] using hd.symm
      fin_cases x <;>
        simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg ((z₁ - z₂) 0), sq_nonneg ((z₁ - z₂) 1),
          sq_nonneg ((z₁ - z₂) 2), sq_nonneg ((z₁ - z₂) 3)]
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hfin : Module.finrank ℝ data1TopEigenspace = 3 := by
    rw [data1TopEigenspace, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
      finrank_zeroSumSubspace_four]
  have heig : ∀ v ∈ data1TopEigenspace, S₁ *ᵥ v = data1TopEigenval • v := by
    rintro v ⟨z, hz, rfl⟩
    set hB := Matrix.isHermitian_iff_isSymm.mpr isSymm_data1ReducedMatrix
    set k₀ : Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))) 0
    set w : Fin 3 → ℝ := ⇑(hB.eigenvectorBasis k₀)
    have hBw : data1ReducedMatrix *ᵥ w = data1TopEigenval • w := by
      have h1 := hB.mulVec_eigenvectorBasis k₀
      have hk0 : hB.eigenvalues k₀ = data1TopEigenval := by
        simp [Matrix.IsHermitian.eigenvalues, k₀, data1TopEigenval]
      rwa [hk0] at h1
    have hw0 : data1ReducedMatrix 0 0 * w 0 + data1ReducedMatrix 0 1 * w 1 +
        data1ReducedMatrix 0 2 * w 2 = data1TopEigenval * w 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 0
    have hw1 : data1ReducedMatrix 1 0 * w 0 + data1ReducedMatrix 1 1 * w 1 +
        data1ReducedMatrix 1 2 * w 2 = data1TopEigenval * w 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 1
    have hw2 : data1ReducedMatrix 2 0 * w 0 + data1ReducedMatrix 2 1 * w 1 +
        data1ReducedMatrix 2 2 * w 2 = data1TopEigenval * w 2 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hBw 2
    change S₁ *ᵥ (w 0 • data1Embed1 z + w 1 • data1Embed2 z + w 2 • data1Embed3 z) =
      data1TopEigenval • (w 0 • data1Embed1 z + w 1 • data1Embed2 z + w 2 • data1Embed3 z)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, data1Embed1_mulVec z hz, data1Embed2_mulVec z hz,
      data1Embed3_mulVec z hz]
    ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination data1Embed1 z r * hw0 + data1Embed2 z r * hw1 + data1Embed3 z r * hw2
  have hinv : ∀ (π : Equiv.Perm (Fin 4)) (v : Fin 14 → ℝ),
      v ∈ data1TopEigenspace → (data1FunPerm π).permMatrix ℝ *ᵥ v ∈ data1TopEigenspace := by
    rintro π v ⟨z, hz, rfl⟩
    let z' : Fin 4 → ℝ := fun x ↦ z (π⁻¹ x)
    have hz' : z' ∈ ProbabilityTheory.zeroSumSubspace (Fin 4) := by
      simp only [SetLike.mem_coe, ProbabilityTheory.mem_zeroSumSubspace_iff] at hz ⊢
      exact (Equiv.sum_comp π⁻¹ z).trans hz
    refine ⟨z', hz', ?_⟩
    have hwt : ∀ r : Fin 14,
        Optimization.hammingWeight (prepFun (data1FunPerm π r).succ.castSucc) =
          Optimization.hammingWeight (prepFun r.succ.castSucc) := fun r ↦ by
      rw [prepFun_data1FunPerm, Optimization.hammingWeight_permAct]
    have hwt_vals : ∀ q : Fin 14,
        Optimization.hammingWeight (prepFun q.succ.castSucc) =
          match q.1 with
          | 0 | 1 | 3 | 7 => 1
          | 2 | 4 | 5 | 8 | 9 | 11 => 2
          | _ => 3 := by decide
    have hE1 : (data1FunPerm π).permMatrix ℝ *ᵥ data1Embed1 z = data1Embed1 z' := by
      ext r
      have hchar : ∀ (u : Fin 4 → ℝ) (q : Fin 14), data1Embed1 u q =
          if Optimization.hammingWeight (prepFun q.succ.castSucc) = 1 then
            ∑ x : Fin 4, if prepFun q.succ.castSucc x = 1 then u x else 0
          else 0 := fun u q ↦ by
        rw [hwt_vals q]
        rcases q with ⟨qval, hq⟩
        interval_cases qval <;>
          simp [data1Embed1, data1Embed1Fun, prepFun_apply, Fin.sum_univ_four]
      rw [Matrix.permMatrix_mulVec, Function.comp_apply, hchar, hchar, hwt, prepFun_data1FunPerm]
      split_ifs
      · refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (Equiv.sum_comp π (fun y ↦ if prepFun r.succ.castSucc y = 1 then z' y else 0))
        simp [Optimization.domainPermAct_apply, z']
      · rfl
    have hE2 : (data1FunPerm π).permMatrix ℝ *ᵥ data1Embed2 z = data1Embed2 z' := by
      ext r
      have hchar : ∀ (u : Fin 4 → ℝ) (q : Fin 14), data1Embed2 u q =
          if Optimization.hammingWeight (prepFun q.succ.castSucc) = 2 then
            (1 / Real.sqrt 2 : ℝ) *
              ∑ x : Fin 4, if prepFun q.succ.castSucc x = 1 then u x else 0
          else 0 := fun u q ↦ by
        rw [hwt_vals q]
        rcases q with ⟨qval, hq⟩
        interval_cases qval <;>
          simp [data1Embed2, data1Embed2Fun, prepFun_apply, Fin.sum_univ_four]
      rw [Matrix.permMatrix_mulVec, Function.comp_apply, hchar, hchar, hwt, prepFun_data1FunPerm]
      split_ifs
      · congr 1
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (Equiv.sum_comp π (fun y ↦ if prepFun r.succ.castSucc y = 1 then z' y else 0))
        simp [Optimization.domainPermAct_apply, z']
      · rfl
    have hE3 : (data1FunPerm π).permMatrix ℝ *ᵥ data1Embed3 z = data1Embed3 z' := by
      ext r
      have hchar : ∀ (u : Fin 4 → ℝ) (q : Fin 14), data1Embed3 u q =
          if Optimization.hammingWeight (prepFun q.succ.castSucc) = 3 then
            -(∑ x : Fin 4, if prepFun q.succ.castSucc x = 0 then u x else 0)
          else 0 := fun u q ↦ by
        rw [hwt_vals q]
        rcases q with ⟨qval, hq⟩
        interval_cases qval <;>
          simp [data1Embed3, data1Embed3Fun, prepFun_apply, Fin.sum_univ_four]
      rw [Matrix.permMatrix_mulVec, Function.comp_apply, hchar, hchar, hwt, prepFun_data1FunPerm]
      split_ifs
      · congr 1
        refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
          (Equiv.sum_comp π (fun y ↦ if prepFun r.succ.castSucc y = 0 then z' y else 0))
        simp [Optimization.domainPermAct_apply, z']
      · rfl
    change data1TopVecLin z' = (data1FunPerm π).permMatrix ℝ *ᵥ data1TopVecLin z
    simp only [data1TopVecLin, LinearMap.add_apply, LinearMap.smul_apply, Matrix.mulVec_add,
      Matrix.mulVec_smul, hE1, hE2, hE3]
  exact ⟨hfin, heig, hinv⟩

private def evalLinForm (L : Fin 14 → ℤ) (v : Fin 14 → ℝ) : ℝ :=
  ∑ r : Fin 14, (L r : ℝ) * v r

private def evalQuadTerms (terms : List (ℤ × (Fin 14 → ℤ) × (Fin 14 → ℤ)))
    (v : Fin 14 → ℝ) : ℝ :=
  (terms.map fun t ↦ (t.1 : ℝ) * evalLinForm t.2.1 v * evalLinForm t.2.2 v).sum

private def quadTermsMatrix (terms : List (ℤ × (Fin 14 → ℤ) × (Fin 14 → ℤ)))
    (r c : Fin 14) : ℤ :=
  (terms.map fun t ↦ t.1 * t.2.1 r * t.2.2 c).sum

private lemma evalQuadTerms_eq_bilinear
    (terms : List (ℤ × (Fin 14 → ℤ) × (Fin 14 → ℤ))) (v : Fin 14 → ℝ) :
    evalQuadTerms terms v =
      ∑ r : Fin 14, ∑ c : Fin 14, ((quadTermsMatrix terms r c : ℤ) : ℝ) * v r * v c := by
  induction terms with
  | nil => simp [evalQuadTerms, quadTermsMatrix]
  | cons t ts ih =>
    have hcons : evalQuadTerms (t :: ts) v =
        (t.1 : ℝ) * evalLinForm t.2.1 v * evalLinForm t.2.2 v + evalQuadTerms ts v := rfl
    rw [hcons, ih]
    have hsingle : (t.1 : ℝ) * evalLinForm t.2.1 v * evalLinForm t.2.2 v =
        ∑ r : Fin 14, ∑ c : Fin 14,
          ((t.1 * t.2.1 r * t.2.2 c : ℤ) : ℝ) * v r * v c := by
      rw [mul_assoc, evalLinForm, evalLinForm, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      push_cast
      ring
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change ((t.1 * t.2.1 r * t.2.2 c : ℤ) : ℝ) * v r * v c +
        ((quadTermsMatrix ts r c : ℤ) : ℝ) * v r * v c =
      ((t.1 * t.2.1 r * t.2.2 c + quadTermsMatrix ts r c : ℤ) : ℝ) * v r * v c
    push_cast
    ring

private def linFromList (xs : List ℤ) (r : Fin 14) : ℤ := xs.getD r.1 0

private def lfM1 : Fin 14 → ℤ := linFromList [1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def lfM3 : Fin 14 → ℤ := linFromList [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1]
private def lfPS : Fin 14 → ℤ := linFromList [0, 0, 4, 0, 4, 4, 0, 0, 4, 4, 0, 4, 0, 0]
private def lfWA : Fin 14 → ℤ := linFromList [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
private def lfWB : Fin 14 → ℤ := linFromList [0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def lfWC : Fin 14 → ℤ := linFromList [0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0]

private def lfZ1 (x : Fin 4) : Fin 14 → ℤ := match x.1 with
  | 0 => linFromList [3, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
  | 1 => linFromList [-1, 3, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
  | 2 => linFromList [-1, -1, 0, 3, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]
  | _ => linFromList [-1, -1, 0, -1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0]

private def lfS2 (x : Fin 4) : Fin 14 → ℤ := match x.1 with
  | 0 => linFromList [0, 0, 2, 0, 2, -2, 0, 0, 2, -2, 0, -2, 0, 0]
  | 1 => linFromList [0, 0, 2, 0, -2, 2, 0, 0, -2, 2, 0, -2, 0, 0]
  | 2 => linFromList [0, 0, -2, 0, 2, 2, 0, 0, -2, -2, 0, 2, 0, 0]
  | _ => linFromList [0, 0, -2, 0, -2, -2, 0, 0, 2, 2, 0, 2, 0, 0]

private def lfZ3 (x : Fin 4) : Fin 14 → ℤ := match x.1 with
  | 0 => linFromList [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, -3]
  | 1 => linFromList [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, -3, 1]
  | 2 => linFromList [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -3, 0, 1, 1]
  | _ => linFromList [0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 1, 0, 1, 1]

private def normQuadTerms : List (ℤ × (Fin 14 → ℤ) × (Fin 14 → ℤ)) :=
  [(8, lfM1, lfM1), (8, lfM3, lfM3), (4, lfWA, lfWA), (4, lfWB, lfWB), (4, lfWC, lfWC)] ++
  (([0, 1, 2, 3] : List (Fin 4)).flatMap fun x ↦
    [(2, lfZ1 x, lfZ1 x), (1, lfS2 x, lfS2 x), (2, lfZ3 x, lfZ3 x)])

private def s1QuadTerms : List (ℤ × (Fin 14 → ℤ) × (Fin 14 → ℤ)) :=
  [(24, lfWA, lfWA), (24, lfWB, lfWB), (24, lfWC, lfWC), (-2, lfPS, lfPS)] ++
  (([0, 1, 2, 3] : List (Fin 4)).flatMap fun x ↦
    [(18, lfZ1 x, lfZ1 x), (36, lfS2 x, lfS2 x), (120, lfZ3 x, lfZ3 x),
     (24, lfZ1 x, lfS2 x), (24, lfS2 x, lfZ1 x),
     (36, lfZ1 x, lfZ3 x), (36, lfZ3 x, lfZ1 x),
     (60, lfS2 x, lfZ3 x), (60, lfZ3 x, lfS2 x)])

private lemma S₁_rayleigh_le_top (v : Fin 14 → ℝ) :
    dotProduct v (S₁ *ᵥ v) ≤ data1TopEigenval * dotProduct v v := by
  have hnorm_mat : ∀ r c : Fin 14,
      quadTermsMatrix normQuadTerms r c = if r = c then 32 else 0 := by decide
  have hs1_mat : ∀ r c : Fin 14,
      quadTermsMatrix s1QuadTerms r c = 2 * covNumEntry 0 r c := by decide
  have hnorm_eq : 32 * dotProduct v v = evalQuadTerms normQuadTerms v := by
    rw [evalQuadTerms_eq_bilinear, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [hnorm_mat, apply_ite, Int.cast_ofNat, Int.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hs1_eq : 9936 * dotProduct v (S₁ *ᵥ v) = evalQuadTerms s1QuadTerms v := by
    rw [evalQuadTerms_eq_bilinear, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change 9936 * (v r * dotProduct (S₁ r) v) = _
    rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [S₁_entry_eq, hs1_mat]
    push_cast
    ring
  have hsq2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 :=
    mul_one_div_cancel (by positivity)
  have hinv2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hblock : ∀ x : Fin 4,
      let z1 := evalLinForm (lfZ1 x) v
      let s2 := evalLinForm (lfS2 x) v
      let z3 := evalLinForm (lfZ3 x) v
      2 * (18 * z1 ^ 2 + 36 * s2 ^ 2 + 120 * z3 ^ 2 + 48 * z1 * s2 +
          72 * z1 * z3 + 120 * s2 * z3) ≤
        (621 * data1TopEigenval) * (2 * z1 ^ 2 + s2 ^ 2 + 2 * z3 ^ 2) := by
    intro x z1 s2 z3
    let y : Fin 3 → ℝ := ![z1, s2 * (1 / Real.sqrt 2), z3]
    have hyn : 2 * dotProduct y y = 2 * z1 ^ 2 + s2 ^ 2 + 2 * z3 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination 2 * s2 ^ 2 * hinv2
    have hyq : 621 * dotProduct y (data1ReducedMatrix *ᵥ y) =
        18 * z1 ^ 2 + 36 * s2 ^ 2 + 120 * z3 ^ 2 + 48 * z1 * s2 + 72 * z1 * z3 + 120 * s2 * z3 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, data1ReducedMatrix,
        Matrix.smul_apply, smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply]
      linear_combination 3 * (2 * 8 * z1 * s2 + 2 * 20 * s2 * z3) * hsq2 +
        72 * s2 ^ 2 * hinv2
    have hby := data1ReducedMatrix_rayleigh_le y
    have hby1242 : 2 * (621 * dotProduct y (data1ReducedMatrix *ᵥ y)) ≤
        (621 * data1TopEigenval) * (2 * dotProduct y y) := by linarith
    rw [hyn, hyq] at hby1242
    exact hby1242
  have hb0 := hblock 0
  have hb1 := hblock 1
  have hb2 := hblock 2
  have hb3 := hblock 3
  have hmu_bounds := data1TopEigenval_bounds
  have hmu_ge12 : (12 : ℝ) ≤ 621 * data1TopEigenval := by linarith
  have hmu_pos : 0 ≤ 621 * data1TopEigenval := by linarith
  have hnorm_exp : evalQuadTerms normQuadTerms v =
      8 * evalLinForm lfM1 v ^ 2 + 8 * evalLinForm lfM3 v ^ 2 +
      4 * (evalLinForm lfWA v ^ 2 + evalLinForm lfWB v ^ 2 + evalLinForm lfWC v ^ 2) +
      ((2 * evalLinForm (lfZ1 0) v ^ 2 + evalLinForm (lfS2 0) v ^ 2 +
          2 * evalLinForm (lfZ3 0) v ^ 2) +
       (2 * evalLinForm (lfZ1 1) v ^ 2 + evalLinForm (lfS2 1) v ^ 2 +
          2 * evalLinForm (lfZ3 1) v ^ 2) +
       (2 * evalLinForm (lfZ1 2) v ^ 2 + evalLinForm (lfS2 2) v ^ 2 +
          2 * evalLinForm (lfZ3 2) v ^ 2) +
       (2 * evalLinForm (lfZ1 3) v ^ 2 + evalLinForm (lfS2 3) v ^ 2 +
          2 * evalLinForm (lfZ3 3) v ^ 2)) := by
    simp [evalQuadTerms, normQuadTerms]
    ring
  have hs1_exp : evalQuadTerms s1QuadTerms v =
      24 * (evalLinForm lfWA v ^ 2 + evalLinForm lfWB v ^ 2 + evalLinForm lfWC v ^ 2) -
      2 * evalLinForm lfPS v ^ 2 +
      ((18 * evalLinForm (lfZ1 0) v ^ 2 + 36 * evalLinForm (lfS2 0) v ^ 2 +
          120 * evalLinForm (lfZ3 0) v ^ 2 + 48 * evalLinForm (lfZ1 0) v * evalLinForm (lfS2 0) v +
          72 * evalLinForm (lfZ1 0) v * evalLinForm (lfZ3 0) v +
          120 * evalLinForm (lfS2 0) v * evalLinForm (lfZ3 0) v) +
       (18 * evalLinForm (lfZ1 1) v ^ 2 + 36 * evalLinForm (lfS2 1) v ^ 2 +
          120 * evalLinForm (lfZ3 1) v ^ 2 + 48 * evalLinForm (lfZ1 1) v * evalLinForm (lfS2 1) v +
          72 * evalLinForm (lfZ1 1) v * evalLinForm (lfZ3 1) v +
          120 * evalLinForm (lfS2 1) v * evalLinForm (lfZ3 1) v) +
       (18 * evalLinForm (lfZ1 2) v ^ 2 + 36 * evalLinForm (lfS2 2) v ^ 2 +
          120 * evalLinForm (lfZ3 2) v ^ 2 + 48 * evalLinForm (lfZ1 2) v * evalLinForm (lfS2 2) v +
          72 * evalLinForm (lfZ1 2) v * evalLinForm (lfZ3 2) v +
          120 * evalLinForm (lfS2 2) v * evalLinForm (lfZ3 2) v) +
       (18 * evalLinForm (lfZ1 3) v ^ 2 + 36 * evalLinForm (lfS2 3) v ^ 2 +
          120 * evalLinForm (lfZ3 3) v ^ 2 + 48 * evalLinForm (lfZ1 3) v * evalLinForm (lfS2 3) v +
          72 * evalLinForm (lfZ1 3) v * evalLinForm (lfZ3 3) v +
          120 * evalLinForm (lfS2 3) v * evalLinForm (lfZ3 3) v)) := by
    simp [evalQuadTerms, s1QuadTerms]
    ring
  have hw_sq_nn : 0 ≤ evalLinForm lfWA v ^ 2 + evalLinForm lfWB v ^ 2 + evalLinForm lfWC v ^ 2 := by
    positivity
  have hm_sq_nn : 0 ≤ 8 * evalLinForm lfM1 v ^ 2 + 8 * evalLinForm lfM3 v ^ 2 := by
    positivity
  have hps_sq_nn : 0 ≤ 2 * evalLinForm lfPS v ^ 2 := by
    positivity
  have h19872 : 2 * (9936 * dotProduct v (S₁ *ᵥ v)) ≤
      (621 * data1TopEigenval) * (32 * dotProduct v v) := by
    rw [hs1_eq, hnorm_eq, hs1_exp, hnorm_exp]
    nlinarith
  linarith

/-- Exact 3-fold PC1–PC3 spectral degeneracy of `Data1`:
- `data1TopEigenspace` is 3-dimensional and every vector in it is an eigenvector of `S₁` with
  eigenvalue `data1TopEigenval`;
- For every sorted orthogonal eigendecomposition `Matrix.IsSortedEigenDecomp S₁ lam U`,
  `data1TopEigenval` is the top eigenvalue of multiplicity at least 3 (`lam 0 = lam 1 = lam 2 =
  data1TopEigenval`), so `¬ StrictAnti lam`;
- Each of PC1, PC2, PC3 explains `(6588 / 21800, 6589 / 21800)` ($\approx 30.22\%$) of total
  variance, PC1+PC2 explain `(13176 / 21800, 13178 / 21800)` ($\approx 60.45\%$), and PC1–PC3
  explain `(19764 / 21800, 19767 / 21800)` ($\approx 90.67\%$). -/
theorem data1_pca_threefold_degeneracy :
    Module.finrank ℝ data1TopEigenspace = 3 ∧
    (∀ v ∈ data1TopEigenspace, S₁ *ᵥ v = data1TopEigenval • v) ∧
    (∀ (lam : Fin 14 → ℝ) (U : Matrix (Fin 14) (Fin 14) ℝ),
      Matrix.IsSortedEigenDecomp S₁ lam U →
      3 ≤ (Finset.univ.filter fun k : Fin 14 ↦ lam k = data1TopEigenval).card ∧
      lam 0 = data1TopEigenval ∧
      lam 1 = data1TopEigenval ∧
      lam 2 = data1TopEigenval ∧
      lam 0 = lam 1 ∧ lam 1 = lam 2 ∧ ¬ StrictAnti lam ∧
      (6588 / 21800 < ProbabilityTheory.pcaExplainedVarianceRatio lam 0 ∧
       ProbabilityTheory.pcaExplainedVarianceRatio lam 0 < 6589 / 21800) ∧
      (13176 / 21800 < ProbabilityTheory.pcaCumulativeVarianceRatio lam 2 ∧
       ProbabilityTheory.pcaCumulativeVarianceRatio lam 2 < 13178 / 21800) ∧
      (19764 / 21800 < ProbabilityTheory.pcaCumulativeVarianceRatio lam 3 ∧
       ProbabilityTheory.pcaCumulativeVarianceRatio lam 3 < 19767 / 21800)) := by
  refine ⟨data1TopEigenspace_spec.1, data1TopEigenspace_spec.2.1, fun lam U heig ↦ ?_⟩
  rcases heig with ⟨hU, hanti, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hUUt : U * Uᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hU
  let uCol : Fin 14 → Fin 14 → ℝ := fun k i ↦ U i k
  have huCol_norm : ∀ k : Fin 14, dotProduct (uCol k) (uCol k) = 1 := fun k ↦ by
    simpa [uCol, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun M : Matrix (Fin 14) (Fin 14) ℝ ↦ M k k) hUtU
  have huCol_eig : ∀ k : Fin 14, S₁ *ᵥ uCol k = lam k • uCol k := fun k ↦ by
    ext i
    have h1 : (S₁ * U) i k = (U * Matrix.diagonal lam) i k := by
      rw [hdecomp, Matrix.mul_assoc, hUtU, mul_one]
    simp only [uCol, Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
      at h1 ⊢
    rw [h1, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.diagonal_apply_eq, mul_comm]
  have hlam_le : ∀ k : Fin 14, lam k ≤ data1TopEigenval := fun k ↦ by
    have hray := S₁_rayleigh_le_top (uCol k)
    rw [huCol_eig k, dotProduct_smul, huCol_norm k, smul_eq_mul, mul_one, mul_one] at hray
    exact hray
  have hparseval : ∀ w : Fin 14 → ℝ,
      dotProduct w w = ∑ k : Fin 14, (dotProduct w (uCol k)) ^ 2 ∧
      dotProduct w (S₁ *ᵥ w) = ∑ k : Fin 14, lam k * (dotProduct w (uCol k)) ^ 2 := fun w ↦ by
    have hw_exp : w = U *ᵥ (Uᵀ *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hUtw : ∀ k : Fin 14, (Uᵀ *ᵥ w) k = dotProduct w (uCol k) := fun k ↦ by
      simp [uCol, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    refine ⟨?_, ?_⟩
    · conv_lhs => arg 2; rw [hw_exp]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
      simp_rw [hUtw, sq]
    · rw [hdecomp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct]
      simp_rw [Matrix.mulVec_diagonal, hUtw]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
  let z₀ : Fin 4 → ℝ := (1 / Real.sqrt 2 : ℝ) • ![1, -1, 0, 0]
  let z₁ : Fin 4 → ℝ := (1 / Real.sqrt 6 : ℝ) • ![1, 1, -2, 0]
  let z₂ : Fin 4 → ℝ := (1 / Real.sqrt 12 : ℝ) • ![1, 1, 1, -3]
  have hz₀_mem : z₀ ∈ ProbabilityTheory.zeroSumSubspace (Fin 4) := by
    rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]
    simp [z₀]
  have hz₁_mem : z₁ ∈ ProbabilityTheory.zeroSumSubspace (Fin 4) := by
    rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]
    simp [z₁]; ring
  have hz₂_mem : z₂ ∈ ProbabilityTheory.zeroSumSubspace (Fin 4) := by
    rw [ProbabilityTheory.mem_zeroSumSubspace_iff, Fin.sum_univ_four]
    simp [z₂]; ring
  let e : Fin 3 → Fin 14 → ℝ := fun m ↦ match m.1 with
    | 0 => data1TopVecLin z₀
    | 1 => data1TopVecLin z₁
    | _ => data1TopVecLin z₂
  have he_mem : ∀ m : Fin 3, e m ∈ data1TopEigenspace := fun m ↦ by
    fin_cases m
    · exact ⟨z₀, hz₀_mem, rfl⟩
    · exact ⟨z₁, hz₁_mem, rfl⟩
    · exact ⟨z₂, hz₂_mem, rfl⟩
  have hz_orth : ∀ a b : Fin 3,
      dotProduct (match a.1 with | 0 => z₀ | 1 => z₁ | _ => z₂)
        (match b.1 with | 0 => z₀ | 1 => z₁ | _ => z₂) = if a = b then 1 else 0 := by
    have h2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    have h6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    have h12 : (Real.sqrt 12)⁻¹ ^ 2 = 1 / 12 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [z₀, z₁, z₂, dotProduct, Fin.sum_univ_four] <;>
      ring_nf
    · linear_combination 2 * h2
    · linear_combination 6 * h6
    · linear_combination 12 * h12
  have he_orth : ∀ a b : Fin 3, dotProduct (e a) (e b) = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [e] <;>
      first
      | exact (data1TopVecLin_dot z₀ z₀ hz₀_mem).trans (hz_orth 0 0)
      | exact (data1TopVecLin_dot z₀ z₁ hz₀_mem).trans (hz_orth 0 1)
      | exact (data1TopVecLin_dot z₀ z₂ hz₀_mem).trans (hz_orth 0 2)
      | exact (data1TopVecLin_dot z₁ z₀ hz₁_mem).trans (hz_orth 1 0)
      | exact (data1TopVecLin_dot z₁ z₁ hz₁_mem).trans (hz_orth 1 1)
      | exact (data1TopVecLin_dot z₁ z₂ hz₁_mem).trans (hz_orth 1 2)
      | exact (data1TopVecLin_dot z₂ z₀ hz₂_mem).trans (hz_orth 2 0)
      | exact (data1TopVecLin_dot z₂ z₁ hz₂_mem).trans (hz_orth 2 1)
      | exact (data1TopVecLin_dot z₂ z₂ hz₂_mem).trans (hz_orth 2 2)
  have he_perp_nonTop : ∀ (m : Fin 3) (k : Fin 14),
      lam k ≠ data1TopEigenval → dotProduct (e m) (uCol k) = 0 := by
    intro m k hk_ne
    have hk_lt : lam k < data1TopEigenval := lt_of_le_of_ne (hlam_le k) hk_ne
    have hp := hparseval (e m)
    have heig_m : S₁ *ᵥ e m = data1TopEigenval • e m :=
      data1TopEigenspace_spec.2.1 (e m) (he_mem m)
    have hdiff_zero : ∑ j : Fin 14,
        (data1TopEigenval - lam j) * (dotProduct (e m) (uCol j)) ^ 2 = 0 := by
      have h1 : data1TopEigenval * dotProduct (e m) (e m) -
          dotProduct (e m) (S₁ *ᵥ e m) = 0 := by
        rw [heig_m, dotProduct_smul, smul_eq_mul, sub_self]
      rw [hp.1, hp.2, Finset.mul_sum, ← Finset.sum_sub_distrib] at h1
      exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h1
    have hterm_zero :
        (data1TopEigenval - lam k) * (dotProduct (e m) (uCol k)) ^ 2 = 0 := by
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 14)),
          0 ≤ (data1TopEigenval - lam j) * (dotProduct (e m) (uCol j)) ^ 2 := fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (hlam_le j)) (sq_nonneg _)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero k (Finset.mem_univ k)
    have hsq_zero : (dotProduct (e m) (uCol k)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm_zero).resolve_left (sub_ne_zero.mpr hk_lt.ne')
    exact sq_eq_zero_iff.mp hsq_zero
  let Ftop : Finset (Fin 14) := Finset.univ.filter fun k : Fin 14 ↦ lam k = data1TopEigenval
  have hcard3 : 3 ≤ Ftop.card := by
    by_contra hlt
    push Not at hlt
    let T : (Fin 3 → ℝ) →ₗ[ℝ] (Ftop → ℝ) :=
      { toFun := fun c k ↦ dotProduct (c 0 • e 0 + c 1 • e 1 + c 2 • e 2) (uCol k.1)
        map_add' := fun c₁ c₂ ↦ by
          ext k
          simp only [Pi.add_apply, add_smul, add_dotProduct]
          ring
        map_smul' := fun a c ↦ by
          ext k
          simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct, add_dotProduct, RingHom.id_apply]
          ring }
    have hfin_lt : Module.finrank ℝ (Ftop → ℝ) < Module.finrank ℝ (Fin 3 → ℝ) := by
      simpa using hlt
    have hker_ne : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    rw [LinearMap.mem_ker] at hc_mem
    let w : Fin 14 → ℝ := c 0 • e 0 + c 1 • e 1 + c 2 • e 2
    have hw_all_zero : ∀ k : Fin 14, dotProduct w (uCol k) = 0 := by
      intro k
      by_cases hk : k ∈ Ftop
      · exact congrFun hc_mem ⟨k, hk⟩
      · have hk_ne : lam k ≠ data1TopEigenval :=
          fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        simp only [w, add_dotProduct, smul_dotProduct, smul_eq_mul,
          he_perp_nonTop 0 k hk_ne, he_perp_nonTop 1 k hk_ne, he_perp_nonTop 2 k hk_ne,
          mul_zero, add_zero]
    have hw_dot_zero : dotProduct w w = 0 := by
      rw [(hparseval w).1]
      simp [hw_all_zero]
    have hw_dot_pos : dotProduct w w = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
      simp [w, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, he_orth]
      ring
    have hc_zero : c = 0 := by
      ext m
      have hsq : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 0 := hw_dot_pos.symm.trans hw_dot_zero
      fin_cases m <;>
        simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
    exact hc_ne hc_zero
  have hlam012 : lam 0 = data1TopEigenval ∧ lam 1 = data1TopEigenval ∧
      lam 2 = data1TopEigenval := by
    have hcard_le : (Finset.univ.filter fun k : Fin 14 ↦ k.1 < 2).card = 2 := by decide
    have hex_ge2 : ∃ k ∈ Ftop, 2 ≤ k.1 := by
      by_contra hnone
      push Not at hnone
      have hsub : Ftop ⊆ Finset.univ.filter fun k : Fin 14 ↦ k.1 < 2 :=
        fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnone k hk⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨k₂, hk₂_mem, hk₂_ge⟩ := hex_ge2
    have hk₂_val : lam k₂ = data1TopEigenval := (Finset.mem_filter.mp hk₂_mem).2
    have h0le : (0 : Fin 14) ≤ 1 := by decide
    have h1le : (1 : Fin 14) ≤ 2 := by decide
    have h2le : (2 : Fin 14) ≤ k₂ := Fin.mk_le_mk.mpr hk₂_ge
    have hle0 := hlam_le 0
    have hle1 := hlam_le 1
    have hle2 := hlam_le 2
    have hge0 := hanti h0le
    have hge1 := hanti h1le
    have hge2 := hanti h2le
    rw [hk₂_val] at hge2
    exact ⟨by linarith, by linarith, by linarith⟩
  have htr_sum : ∑ j : Fin 14, lam j = 218 / 207 := by
    rw [← ProbabilityTheory.trace_eq_sum_eigenvalues_of_isSortedEigenDecomp ⟨hU, hanti, hdecomp⟩,
      pca_total_variances.1.1]
  have hmu := data1TopEigenval_bounds
  have hpc0 : 6588 / 21800 < ProbabilityTheory.pcaExplainedVarianceRatio lam 0 ∧
      ProbabilityTheory.pcaExplainedVarianceRatio lam 0 < 6589 / 21800 := by
    rw [ProbabilityTheory.pcaExplainedVarianceRatio_apply, htr_sum, hlam012.1]
    exact ⟨by linarith, by linarith⟩
  have hf2 : Finset.univ.filter (fun i : Fin 14 ↦ i.1 < 2) = {0, 1} := by decide
  have hf3 : Finset.univ.filter (fun i : Fin 14 ↦ i.1 < 3) = {0, 1, 2} := by decide
  have hpc2 : 13176 / 21800 < ProbabilityTheory.pcaCumulativeVarianceRatio lam 2 ∧
      ProbabilityTheory.pcaCumulativeVarianceRatio lam 2 < 13178 / 21800 := by
    rw [ProbabilityTheory.pcaCumulativeVarianceRatio_apply, hf2, htr_sum]
    have hsum2 : ∑ i ∈ ({0, 1} : Finset (Fin 14)), lam i = 2 * data1TopEigenval := by
      rw [Finset.sum_pair (by decide), hlam012.1, hlam012.2.1]
      ring
    rw [hsum2]
    exact ⟨by linarith, by linarith⟩
  have hpc3 : 19764 / 21800 < ProbabilityTheory.pcaCumulativeVarianceRatio lam 3 ∧
      ProbabilityTheory.pcaCumulativeVarianceRatio lam 3 < 19767 / 21800 := by
    rw [ProbabilityTheory.pcaCumulativeVarianceRatio_apply, hf3, htr_sum]
    have hsum3 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 14)), lam i = 3 * data1TopEigenval := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hlam012.1, hlam012.2.1, hlam012.2.2]
      ring
    rw [hsum3]
    exact ⟨by linarith, by linarith⟩
  have hnot_sa : ¬ StrictAnti lam := by
    intro hsa
    have hlt := hsa (by decide : (0 : Fin 14) < 1)
    linarith [hlam012.1, hlam012.2.1]
  exact ⟨hcard3, hlam012.1, hlam012.2.1, hlam012.2.2,
    hlam012.1.trans hlam012.2.1.symm, hlam012.2.1.trans hlam012.2.2.symm,
    hnot_sa, hpc0, hpc2, hpc3⟩

end PrincipalComponents

end Papers.arxiv_2603_03613
