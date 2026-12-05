module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2603_17785.ReLUDualRegions

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Independence of ReLU Measurements and Uniqueness of Sparse Minimizers

Formalizes Section 3.3 of *A Dual Certificate Approach to Sparsity in Infinite-Width Shallow
Neural Networks* (`arXiv:2603.17785`): the Hadamard factorization `K(w₀) = Π ⊙ (Wᵀ X)` (`Kmat`),
transversals (`Transversal`), permanents (`permanent`), the permanent–determinant sign-parity
characterization for `0-1` matrices, the linear independence criterion (`lem:lin_ind_meas`) and
its permutation-matrix remark, and uniqueness of sparse hard and soft minimizers under `(LC)`
(`thm:uniqueness_hard_sol`, `thm:uniqueness_soft`). Also provides the explicit 2D counterexample
(`cor_exactreconstruction_unprojected_counterexample`) to the unprojected atom formula in Theorem
`cor:exactreconstruction` (`main.tex`, lines 1117 and 1122).

## Main declarations

- **Matrices, transversals, permanents**: `evalMatrix`, `patternMatrix`, `dataMatrix`,
  `weightMatrix`, `evalMatrix_eq_hadamard`, `matrixTransversal`, `IsOneTransversal`,
  `permanent_eq_abs_det_iff_same_sign`.
- **Linear independence**: `det_submatrix_evalMatrix_ne_zero`, `linearIndependent_reluNetOp_dirac`,
  `det_ne_zero_and_permanent_eq_abs_det_of_permMatrix`,
  `linearIndependent_reluNetOp_dirac_of_permMatrix`.
- **Uniqueness**: `SatisfiesLC`, `mem_tvSubdiff_sum_dirac_iff`, `uniqueness_hard_minimizer`,
  `uniqueness_soft_minimizer`.
- **Erratum counterexample**: `counterexampleX`, `counterexampleW`, `counterexampleMu`,
  `counterexampleY`, `counterexampleP`, `cor_exactreconstruction_unprojected_counterexample`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Section 3.3 & Section 3.2):
- `Hadamard`, `Transversal`, `permanent` — `Matrix.hadamard`, `matrixTransversal`,
  `IsOneTransversal`, `Matrix.permanent`.
- `Kmat` — `evalMatrix`, `patternMatrix`, `dataMatrix`, `weightMatrix`,
  `evalMatrix_eq_hadamard`.
- `lem:lin_ind_meas` & remark — `permanent_eq_abs_det_iff_same_sign`,
  `det_submatrix_evalMatrix_ne_zero`, `linearIndependent_reluNetOp_dirac`,
  `linearIndependent_reluNetOp_dirac_of_permMatrix`.
- `thm:uniqueness_hard_sol`, `thm:uniqueness_soft` — `SatisfiesLC`, `uniqueness_hard_minimizer`,
  `uniqueness_soft_minimizer`.

## Formalization Notes

Theorem `cor:exactreconstruction` (`main.tex`, lines 1117 and 1122) omits the orthogonal
projection `P_{L^{J^k}}` from Lemmas `unique_c.p.` and `unique_c.p.soft`. The theorem
`cor_exactreconstruction_unprojected_counterexample` refutes the unprojected formula for both
`P_0(y₀)` and `P_λ(y₀ + λ p₀)` on a non-degenerate 2D instance.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section MatrixAPI

variable {d n N : ℕ}

/-- Evaluation matrix `K(w₀) ∈ ℝ^{N × n}` (`Kmat`): `K(w₀)_{i,j} = ReLU(⟨w₀^i, x^j⟩)`. -/
def evalMatrix (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.relu ⟪(w i).1, x j⟫

@[simp]
theorem evalMatrix_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin N) (j : Fin n) :
    evalMatrix x w i j = Real.relu ⟪(w i).1, x j⟫ := by rw [evalMatrix]; rfl

/-- Binary activation-pattern matrix `Π ∈ {0, 1}^{N × n}`: `Π_{i,j} = 1_{⟨w₀^i, x^j⟩ > 0}`. -/
def patternMatrix (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if 0 < ⟪(w i).1, x j⟫ then 1 else 0

@[simp]
theorem patternMatrix_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin N) (j : Fin n) :
    patternMatrix x w i j = if 0 < ⟪(w i).1, x j⟫ then 1 else 0 := by rw [patternMatrix]; rfl

/-- Data matrix `X ∈ ℝ^{d × n}` whose `j`-th column is `x^j`. -/
def dataMatrix (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun k j ↦ (x j).ofLp k

@[simp]
theorem dataMatrix_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) (j : Fin n) :
    dataMatrix x k j = (x j).ofLp k := by rw [dataMatrix]; rfl

/-- Weight matrix `W ∈ ℝ^{d × N}` whose `i`-th column is `w₀^i`. -/
def weightMatrix (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun k i ↦ (w i).1.ofLp k

@[simp]
theorem weightMatrix_apply (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (k : Fin d) (i : Fin N) : weightMatrix w k i = (w i).1.ofLp k := by rw [weightMatrix]; rfl

/-- Entrywise formula `(Wᵀ X)_{i,j} = ⟨w₀^i, x^j⟩`. -/
theorem transpose_weightMatrix_mul_dataMatrix_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin N) (j : Fin n) :
    ((weightMatrix w)ᵀ * dataMatrix x) i j = ⟪(w i).1, x j⟫ := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, weightMatrix_apply, dataMatrix_apply, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Hadamard factorization `K(w₀) = Π ⊙ (Wᵀ X)` (`Kmat`, Definition `Hadamard`). -/
theorem evalMatrix_eq_hadamard (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    evalMatrix x w = Matrix.hadamard (patternMatrix x w) ((weightMatrix w)ᵀ * dataMatrix x) := by
  ext i j
  rw [evalMatrix_apply, Matrix.hadamard_apply, patternMatrix_apply,
    transpose_weightMatrix_mul_dataMatrix_apply]
  split_ifs with h
  · rw [one_mul, Real.relu_of_nonneg h.le]
  · rw [zero_mul, Real.relu_of_nonpos (not_lt.mp h)]

/-- The `i`-th row of `evalMatrix x w` is the measurement vector `K δ_{w^i}`. -/
theorem evalMatrix_eq_reluNetOp_dirac (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (i : Fin N) (j : Fin n) :
    evalMatrix x w i j = (reluNetOp x (RadonSignedMeasure.dirac (w i))).ofLp j := by
  rw [evalMatrix_apply, reluNetOp_dirac_apply]

/-- **Definition `Transversal`**: a transversal of an `m × n` matrix, encoded by a column
injection `f : Fin m ↪ Fin n`, is the set `{(i, f i) | i : Fin m}`. -/
def matrixTransversal {m n : ℕ} (f : Fin m ↪ Fin n) : Set (Fin m × Fin n) :=
  Set.range fun i ↦ (i, f i)

theorem matrixTransversal_def {m n : ℕ} (f : Fin m ↪ Fin n) :
    matrixTransversal f = Set.range fun i ↦ (i, f i) := by rw [matrixTransversal]

/-- A transversal picks a unique entry in each row and at most one entry in each column. -/
theorem matrixTransversal_row_col {m n : ℕ} (f : Fin m ↪ Fin n) :
    (∀ i : Fin m, ∃! j : Fin n, (i, j) ∈ matrixTransversal f) ∧
      ∀ (j : Fin n) (i₁ i₂ : Fin m),
        (i₁, j) ∈ matrixTransversal f → (i₂, j) ∈ matrixTransversal f → i₁ = i₂ := by
  rw [matrixTransversal_def]
  refine ⟨fun i ↦ ⟨f i, ⟨i, rfl⟩, fun j ⟨k, hk⟩ ↦ ?_⟩, fun j i₁ i₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ?_⟩
  · rcases Prod.mk.inj hk with ⟨rfl, rfl⟩; rfl
  · rcases Prod.mk.inj hk₁ with ⟨rfl, h₁⟩; rcases Prod.mk.inj hk₂ with ⟨rfl, h₂⟩
    exact f.injective (h₁.trans h₂.symm)

/-- Predicate that a permutation `σ` selects a transversal of ones in a square matrix `A`. -/
def IsOneTransversal (A : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, A i (σ i) = 1

theorem isOneTransversal_def (A : Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    IsOneTransversal A σ = (∀ i : Fin N, A i (σ i) = 1) := by rw [IsOneTransversal]

/-- For a `0-1` matrix `A`, every permutation product `∏ i, A i (σ i)` is either `0` or `1`. -/
theorem prod_zero_or_one_of_zero_one {A : Matrix (Fin N) (Fin N) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (σ : Equiv.Perm (Fin N)) :
    (∏ i : Fin N, A i (σ i) = 0) ∨ (∏ i : Fin N, A i (σ i) = 1) := by
  by_cases h : ∀ i : Fin N, A i (σ i) = 1
  · exact Or.inr (Finset.prod_eq_one fun i _ ↦ h i)
  · push Not at h; obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (f := fun j ↦ A j (σ j)) (Finset.mem_univ i)
      ((h01 i (σ i)).resolve_right hi))

/-- For a `0-1` matrix `A`, `∏ i, A i (σ i) = 1` holds iff `σ` is a transversal of ones. -/
theorem prod_eq_one_iff_isOneTransversal {A : Matrix (Fin N) (Fin N) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) (σ : Equiv.Perm (Fin N)) :
    (∏ i : Fin N, A i (σ i) = 1) ↔ IsOneTransversal A σ := by
  rw [isOneTransversal_def]
  refine ⟨fun hprod i ↦ ?_, fun h ↦ Finset.prod_eq_one fun i _ ↦ h i⟩
  by_contra hne
  have h0 := Finset.prod_eq_zero (f := fun j ↦ A j (σ j)) (Finset.mem_univ i)
    ((h01 i (σ i)).resolve_right hne)
  linarith

private lemma permanent_eq_sum_row (A : Matrix (Fin N) (Fin N) ℝ) :
    A.permanent = ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, A i (σ i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]; rfl

private lemma det_eq_sum_row (A : Matrix (Fin N) (Fin N) ℝ) :
    A.det = ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, A i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; rfl

/-- **Remark following Lemma `lem:lin_ind_meas`**: for a `0-1` square matrix `A`,
`perm(A) = |det(A)|` iff all permutations `σ` with `∏ i, A i (σ i) = 1` have the same sign. -/
theorem permanent_eq_abs_det_iff_same_sign {A : Matrix (Fin N) (Fin N) ℝ}
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    A.permanent = |A.det| ↔
      ∃ s : ℤˣ, ∀ σ : Equiv.Perm (Fin N), (∏ i, A i (σ i) = 1) → Equiv.Perm.sign σ = s := by
  let f : Equiv.Perm (Fin N) → ℝ := fun σ ↦ ∏ i, A i (σ i)
  have hf_nn : ∀ σ, 0 ≤ f σ := fun σ ↦ by
    rcases prod_zero_or_one_of_zero_one h01 σ with h | h <;> simp [f, h]
  have hperm_eq : A.permanent = ∑ σ, f σ := permanent_eq_sum_row A
  have hdet_eq : A.det = ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℝ) * f σ := det_eq_sum_row A
  constructor
  · intro hEq
    let s : ℤˣ := if 0 ≤ A.det then 1 else -1
    have habs : |A.det| = ((s : ℤ) : ℝ) * A.det := by
      dsimp only [s]; split_ifs with h
      · rw [abs_of_nonneg h]; simp
      · rw [abs_of_neg (lt_of_not_ge h)]; simp
    refine ⟨s, fun σ hσ ↦ ?_⟩
    rw [habs, hperm_eq, hdet_eq, Finset.mul_sum] at hEq
    have hsub : ∑ τ : Equiv.Perm (Fin N),
        (f τ - ((s : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * f τ)) = 0 := by
      rw [Finset.sum_sub_distrib, hEq, sub_self]
    have hnn : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))),
        0 ≤ f τ - ((s : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * f τ) := fun τ _ ↦ by
      rcases Int.units_eq_one_or s with hs | hs <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
        simp [hs, hτ] <;> linarith [hf_nn τ]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsub σ (Finset.mem_univ σ)
    have hf1 : f σ = 1 := hσ
    rw [hf1, mul_one] at hzero
    rcases Int.units_eq_one_or s with hs | hs <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hτ | hτ <;>
      simp [hs, hτ] at hzero ⊢
  · rintro ⟨s, hs⟩
    have hdet_s : A.det = ((s : ℤ) : ℝ) * A.permanent := by
      rw [hdet_eq, hperm_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rcases prod_zero_or_one_of_zero_one h01 σ with h0 | h1
      · have : f σ = 0 := h0; simp [this]
      · rw [hs σ h1]
    have hperm_nn : 0 ≤ A.permanent := hperm_eq ▸ Finset.sum_nonneg fun σ _ ↦ hf_nn σ
    rw [hdet_s, abs_mul, abs_of_nonneg hperm_nn]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp

end MatrixAPI

section LinearIndependence

variable {d n N : ℕ}

/-- Core nonsingularity step of **Lemma `lem:lin_ind_meas`**: if an `N × N` submatrix
`Π_N = (patternMatrix x w).submatrix id col` is nonsingular and satisfies
`perm(Π_N) = |det(Π_N)|`, then the corresponding `N × N` minor of `evalMatrix x w` is
nonsingular. -/
theorem det_submatrix_evalMatrix_ne_zero {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (col : Fin N ↪ Fin n)
    (hdet : ((patternMatrix x w).submatrix id col).det ≠ 0)
    (hperm : ((patternMatrix x w).submatrix id col).permanent =
      |((patternMatrix x w).submatrix id col).det|) :
    ((evalMatrix x w).submatrix id col).det ≠ 0 := by
  let A : Matrix (Fin N) (Fin N) ℝ := (patternMatrix x w).submatrix id col
  let B : Matrix (Fin N) (Fin N) ℝ := ((weightMatrix w)ᵀ * dataMatrix x).submatrix id col
  have hAB_eq : (evalMatrix x w).submatrix id col = A ⊙ B := by
    rw [evalMatrix_eq_hadamard, Matrix.submatrix_hadamard]
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by
    simp only [A, Matrix.submatrix_apply, id, patternMatrix_apply]; split_ifs <;> simp
  obtain ⟨s, hs⟩ := (permanent_eq_abs_det_iff_same_sign h01).mp hperm
  have hex : ∃ σ₀ : Equiv.Perm (Fin N), ∏ i, A i (σ₀ i) = 1 := by
    by_contra hnone; push Not at hnone; apply hdet; rw [det_eq_sum_row]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [(prod_zero_or_one_of_zero_one h01 σ).resolve_right (hnone σ), mul_zero]
  obtain ⟨σ₀, hσ₀⟩ := hex
  have hpos_of_one : ∀ σ : Equiv.Perm (Fin N),
      (∏ i, A i (σ i) = 1) → 0 < ∏ i, (A ⊙ B) i (σ i) := fun σ hσ ↦ by
    have hall := (isOneTransversal_def A σ) ▸ (prod_eq_one_iff_isOneTransversal h01 σ).mp hσ
    refine Finset.prod_pos fun i _ ↦ ?_
    have hAi : A i (σ i) = 1 := hall i
    rw [Matrix.hadamard_apply, hAi, one_mul]
    simp only [A, Matrix.submatrix_apply, id, patternMatrix_apply] at hAi
    have hgt : 0 < ⟪(w i).1, x (col (σ i))⟫ := by by_contra hle; simp [hle] at hAi
    simpa only [B, Matrix.submatrix_apply, id,
      transpose_weightMatrix_mul_dataMatrix_apply] using hgt
  have hzero_of_zero : ∀ σ : Equiv.Perm (Fin N),
      (∏ i, A i (σ i) = 0) → ∏ i, (A ⊙ B) i (σ i) = 0 := fun σ hσ ↦ by
    have hprod : ∏ i, (A ⊙ B) i (σ i) = (∏ i, A i (σ i)) * (∏ i, B i (σ i)) :=
      Finset.prod_mul_distrib
    rw [hprod, hσ, zero_mul]
  have hsum_pos : 0 < ∑ σ : Equiv.Perm (Fin N), ∏ i, (A ⊙ B) i (σ i) := by
    refine lt_of_lt_of_le (hpos_of_one σ₀ hσ₀)
      (Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin N) ↦ ∏ i, (A ⊙ B) i (σ i))
        (fun σ _ ↦ ?_) (Finset.mem_univ σ₀))
    rcases prod_zero_or_one_of_zero_one h01 σ with h0 | h1
    · rw [hzero_of_zero σ h0]
    · exact (hpos_of_one σ h1).le
  have hs_mul : ((s : ℤ) : ℝ) * (A ⊙ B).det =
      ∑ σ : Equiv.Perm (Fin N), ∏ i, (A ⊙ B) i (σ i) := by
    rw [det_eq_sum_row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases prod_zero_or_one_of_zero_one h01 σ with h0 | h1
    · rw [hzero_of_zero σ h0]; ring
    · rw [hs σ h1, ← mul_assoc]; rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [hAB_eq]; intro hdet0; rw [hdet0, mul_zero] at hs_mul; linarith

/-- **Lemma `lem:lin_ind_meas`**: if the binary activation-pattern matrix `Π = patternMatrix x w`
admits a nonsingular `N × N` submatrix `Π_N` satisfying `perm(Π_N) = |det(Π_N)|`, then the ReLU
measurement vectors `{K δ_{w^i}}_{i=1}^N` are linearly independent in `ℝⁿ`. -/
theorem linearIndependent_reluNetOp_dirac {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (col : Fin N ↪ Fin n)
    (hdet : ((patternMatrix x w).submatrix id col).det ≠ 0)
    (hperm : ((patternMatrix x w).submatrix id col).permanent =
      |((patternMatrix x w).submatrix id col).det|) :
    LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w i))) := by
  have hunit : IsUnit ((evalMatrix x w).submatrix id col) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (det_submatrix_evalMatrix_ne_zero col hdet hperm))
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr hunit
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hvec : ((evalMatrix x w).submatrix id col).vecMul g = 0 := by
    ext j
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp (col j)) hg
    change (∑ i : Fin N, g i * evalMatrix x w i (col j)) = 0
    rw [WithLp.ofLp_sum] at hcoord
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
      Pi.zero_apply] at hcoord
    simpa only [evalMatrix_eq_reluNetOp_dirac] using hcoord
  have hg0 : g = 0 := hinj (by simpa [Matrix.vecMul_zero] using hvec)
  intro i; exact congrFun hg0 i

/-- **Remark following Lemma `lem:lin_ind_meas` (matrix part)**: every permutation matrix is
nonsingular and satisfies `perm(A) = |det(A)|`. -/
theorem det_ne_zero_and_permanent_eq_abs_det_of_permMatrix {A : Matrix (Fin N) (Fin N) ℝ}
    (hperm : ∃ σ : Equiv.Perm (Fin N), ∀ i j, A i j = if σ i = j then 1 else 0) :
    A.det ≠ 0 ∧ A.permanent = |A.det| := by
  obtain ⟨σ, hσ⟩ := hperm
  have hEq : A = (1 : Matrix (Fin N) (Fin N) ℝ).submatrix σ id := by
    ext i j; rw [hσ i j, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [hEq, Matrix.det_permute, Matrix.det_one, mul_one, Matrix.permanent_permute_cols,
    Matrix.permanent_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **Remark following Lemma `lem:lin_ind_meas`**: if some `N × N` minor of `patternMatrix x w`
is a permutation matrix, then `{K δ_{w^i}}_{i=1}^N` are linearly independent. -/
theorem linearIndependent_reluNetOp_dirac_of_permMatrix {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (col : Fin N ↪ Fin n)
    (hperm : ∃ σ : Equiv.Perm (Fin N),
      ∀ i j, (patternMatrix x w).submatrix id col i j = if σ i = j then 1 else 0) :
    LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w i))) := by
  obtain ⟨hdet, hpeq⟩ := det_ne_zero_and_permanent_eq_abs_det_of_permMatrix hperm
  exact linearIndependent_reluNetOp_dirac col hdet hpeq

end LinearIndependence

section Uniqueness

variable {d n N : ℕ}

/-- Localization condition `(LC)` / `(tilde LC)`: `|K_* p(u)| < 1` for every
`u ∈ 𝕊^{d-1} \ {w^1, …, w^N}`. -/
def SatisfiesLC (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop :=
  ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    u ∉ Set.range w → |reluNetPreAdjoint x p u| < 1

theorem satisfiesLC_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin n))
    (w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    SatisfiesLC x p w =
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        u ∉ Set.range w → |reluNetPreAdjoint x p u| < 1 := by rw [SatisfiesLC]

/-- Characterization of `∂‖μ‖_TV` for `μ = ∑ i, (c i * σ i) • δ_{w i}` at distinct points `w`
with `c i > 0` and `σ i ∈ {-1, 1}`: `φ ∈ ∂‖μ‖_TV` iff `‖φ‖_∞ ≤ 1` and `φ (w i) = σ i`. -/
theorem mem_tvSubdiff_sum_dirac_iff {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {w : Fin N → K} (hinj : Function.Injective w)
    {c σ : Fin N → ℝ} (hc : ∀ i, 0 < c i) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {φ : C(K, ℝ)} :
    φ ∈ tvSubdiff (∑ i : Fin N, (c i * σ i) • RadonSignedMeasure.dirac (w i)) ↔
      ‖φ‖ ≤ 1 ∧ ∀ i : Fin N, φ (w i) = σ i := by
  constructor
  · intro hφ
    refine ⟨(mem_tvSubdiff_iff.mp hφ).1, fun i ↦ ?_⟩
    have hcomp := apply_eq_sign_of_singleton_ne_zero hφ (x := w i)
    rw [sum_dirac_apply_singleton Finset.univ (fun j ↦ c j * σ j) w hinj.injOn
      (Finset.mem_univ i)] at hcomp
    rcases hσ i with h | h
    · rw [h, mul_one] at hcomp; rw [h]; exact hcomp.1 (hc i)
    · rw [h, mul_neg_one] at hcomp; rw [h]; exact hcomp.2 (by linarith [hc i])
  · rintro ⟨hnorm, hval⟩
    rw [mem_tvSubdiff_iff]
    refine ⟨hnorm, ?_⟩
    rw [toContinuousMapDual_sum_dirac, norm_sum_dirac_of_injOn Finset.univ _ w hinj.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hval i, abs_mul, abs_of_pos (hc i)]
    rcases hσ i with h | h <;> simp [h]

private lemma eq_of_support_subset_of_reluNetOp_eq {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin n)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {c : Fin N → ℝ}
    {μ₀ μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, c i • RadonSignedMeasure.dirac (w i))
    (hsub : reluNetPreAdjoint x p ∈ tvSubdiff μ) (hK : reluNetOp x μ = reluNetOp x μ₀)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w i))))
    (hlc : SatisfiesLC x p w) : μ = μ₀ := by
  classical
  have hinj : Function.Injective w := fun i j hij ↦
    hind.injective (congrArg (fun u ↦ reluNetOp x (RadonSignedMeasure.dirac u)) hij)
  have hsupp : radonSupport μ ⊆ ((Finset.univ.image w) : Set _) := fun u hu ↦ by
    have habs : |reluNetPreAdjoint x p u| = 1 := radonSupport_subset_of_mem_tvSubdiff hsub hu
    by_contra hnot
    linarith [hlc u (by simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hnot)]
  have hμ_repr : μ = ∑ i : Fin N, μ {w i} • RadonSignedMeasure.dirac (w i) := by
    conv_lhs =>
      rw [eq_sum_dirac_of_radonSupport_subset μ (Finset.univ.image w) hsupp,
        Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
  have hdiff : ∑ i : Fin N, (μ {w i} - c i) • reluNetOp x (RadonSignedMeasure.dirac (w i)) = 0 := by
    have h1 : reluNetOp x (μ - μ₀) = 0 := by rw [map_sub, hK, sub_self]
    rw [hμ_repr, hμ₀, ← Finset.sum_sub_distrib] at h1
    simpa only [← sub_smul, map_sum, map_smul] using h1
  have hcoeff := Fintype.linearIndependent_iff.mp hind (fun i ↦ μ {w i} - c i) hdiff
  rw [hμ_repr, hμ₀]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_eq_zero.mp (hcoeff i)]

/-- **Theorem `thm:uniqueness_hard_sol`**: if `μ₀ = ∑ i, c i • δ_{w i}` admits a hard dual
certificate `η₀ = K_* p₀`, the measurements `{K δ_{w i}}` are linearly independent, and `η₀`
satisfies `(LC)`, then `μ₀` is the unique minimizer of `P_0(y₀)`. -/
theorem uniqueness_hard_minimizer {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {y₀ p₀ : EuclideanSpace ℝ (Fin n)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {c : Fin N → ℝ}
    {μ₀ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ₀ : μ₀ = ∑ i : Fin N, c i • RadonSignedMeasure.dirac (w i))
    (hcert : IsHardDualCertificate (reluNetOp x) (reluNetPreAdjoint x) y₀ μ₀ p₀)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w i))))
    (hlc : SatisfiesLC x p₀ w) :
    ∀ μ, IsHardMinimizer (reluNetOp x) y₀ μ ↔ μ = μ₀ := by
  have hboth := (isHardMinimizer_and_dual_iff_oc
    (isWeakStarToStrongContinuous_reluNetOp x) (isPreAdjoint_reluNetOp x) y₀ μ₀ p₀).mpr hcert
  have hcert' := (isHardDualCertificate_def ..).mp hcert
  intro μ; refine ⟨fun hμ ↦ ?_, fun h ↦ h ▸ hboth.1⟩
  have hoc := (isHardDualCertificate_def ..).mp
    ((isHardMinimizer_and_dual_iff_oc
      (isWeakStarToStrongContinuous_reluNetOp x) (isPreAdjoint_reluNetOp x) y₀ μ p₀).mp
      ⟨hμ, hboth.2⟩)
  exact eq_of_support_subset_of_reluNetOp_eq hμ₀ hoc.2 (hoc.1.trans hcert'.1.symm) hind hlc

/-- **Theorem `thm:uniqueness_soft`**: if `μ = ∑ i, c i • δ_{w i}` admits a soft dual certificate
`η = K_* p` for `P_λ(y)` (`λ > 0`), the measurements `{K δ_{w i}}` are linearly independent, and
`η` satisfies `(tilde LC)`, then `μ` is the unique minimizer of `P_λ(y)`. -/
theorem uniqueness_soft_minimizer {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hlam : 0 < lam) {y p : EuclideanSpace ℝ (Fin n)}
    {w : Fin N → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {c : Fin N → ℝ}
    {μ : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hμ : μ = ∑ i : Fin N, c i • RadonSignedMeasure.dirac (w i))
    (hcert : IsSoftDualCertificate (reluNetOp x) (reluNetPreAdjoint x) lam y μ p)
    (hind : LinearIndependent ℝ (fun i : Fin N ↦ reluNetOp x (RadonSignedMeasure.dirac (w i))))
    (hlc : SatisfiesLC x p w) :
    ∀ ν, IsSoftMinimizer (reluNetOp x) lam y ν ↔ ν = μ := by
  have hboth := (isSoftMinimizer_and_dual_iff_oc (isPreAdjoint_reluNetOp x) hlam y μ p).mpr hcert
  have hcert' := (isSoftDualCertificate_def ..).mp hcert
  intro ν; refine ⟨fun hν ↦ ?_, fun h ↦ h ▸ hboth.1⟩
  have hoc := (isSoftDualCertificate_def ..).mp
    ((isSoftMinimizer_and_dual_iff_oc (isPreAdjoint_reluNetOp x) hlam y ν p).mp ⟨hν, hboth.2⟩)
  have hsub : reluNetOp x ν - y = reluNetOp x μ - y := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ lam • v) (hoc.1.symm.trans hcert'.1)
    simpa [smul_smul, mul_inv_cancel₀ hlam.ne'] using h
  exact eq_of_support_subset_of_reluNetOp_eq hμ hoc.2 (sub_left_inj.mp hsub) hind hlc

end Uniqueness

section UnprojectedCounterexample

/-- Data vectors `x⁰ = (1, 0)` and `x¹ = (1, 1)` in `ℝ²` for the erratum counterexample. -/
def counterexampleX : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 1]

private lemma norm_toLp_fin2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_counterexampleX_zero (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, counterexampleX 0⟫ = v.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [counterexampleX, RCLike.inner_apply]

private lemma inner_counterexampleX_one (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, counterexampleX 1⟫ = v.ofLp 0 + v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [counterexampleX, RCLike.inner_apply]

/-- Unit atoms `w⁰ = (0, 1) ∈ H₀` and `w¹ = (1/√2, -1/√2) ∈ H₁` on `𝕊¹`. -/
def counterexampleW : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  | 0 => ⟨WithLp.toLp 2 ![0, 1], by
      rw [Metric.mem_sphere, dist_zero_right]
      nlinarith [norm_toLp_fin2 0 1,
        norm_nonneg (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))]⟩
  | 1 => ⟨WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)], by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [norm_toLp_fin2]; have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] :
        EuclideanSpace ℝ (Fin 2))]⟩

/-- Signed 2-sparse Radon measure `μ₀ = δ_{w⁰} - δ_{w¹}` on `𝕊¹`. -/
def counterexampleMu : RadonSignedMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  RadonSignedMeasure.dirac (counterexampleW 0) - RadonSignedMeasure.dirac (counterexampleW 1)

/-- Exact noiseless label vector `y₀ = K μ₀ = (-1/√2, 1)`. -/
def counterexampleY : EuclideanSpace ℝ (Fin 2) := reluNetOp counterexampleX counterexampleMu

/-- Unique dual maximizer `p₀ = (-√2, 1)`. -/
def counterexampleP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt 2, 1]

theorem counterexampleX_zero : counterexampleX 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rw [counterexampleX]

theorem counterexampleX_one : counterexampleX 1 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  rw [counterexampleX]

theorem counterexampleW_zero_coe :
    (counterexampleW 0).1 = WithLp.toLp 2 ![(0 : ℝ), 1] := by
  rw [counterexampleW]

theorem counterexampleW_one_coe :
    (counterexampleW 1).1 = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
  rw [counterexampleW]

theorem counterexampleMu_def :
    counterexampleMu =
      RadonSignedMeasure.dirac (counterexampleW 0) -
        RadonSignedMeasure.dirac (counterexampleW 1) := by
  rw [counterexampleMu]

theorem counterexampleY_def :
    counterexampleY = reluNetOp counterexampleX counterexampleMu := by
  rw [counterexampleY]

theorem counterexampleP_def :
    counterexampleP = WithLp.toLp 2 ![-Real.sqrt 2, 1] := by
  rw [counterexampleP]

private lemma counterexampleMu_eq_sum :
    counterexampleMu = ∑ i : Fin 2, ((1 : ℝ) * (if i = 0 then 1 else -1)) •
      RadonSignedMeasure.dirac (counterexampleW i) := by
  rw [counterexampleMu, Fin.sum_univ_two]; simp [sub_eq_add_neg]

private lemma counterexampleP_eval (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    reluNetPreAdjoint counterexampleX counterexampleP w =
      Real.relu (w.1.ofLp 0 + w.1.ofLp 1) - Real.sqrt 2 * Real.relu (w.1.ofLp 0) := by
  rw [reluNetPreAdjoint_apply, Fin.sum_univ_two, inner_counterexampleX_zero,
    inner_counterexampleX_one]; simp [counterexampleP]; ring

private lemma counterexampleP_at_atoms :
    reluNetPreAdjoint counterexampleX counterexampleP (counterexampleW 0) = 1 ∧
      reluNetPreAdjoint counterexampleX counterexampleP (counterexampleW 1) = -1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩ <;> rw [counterexampleP_eval]
  · change Real.relu ((0 : ℝ) + 1) - Real.sqrt 2 * Real.relu 0 = 1
    rw [zero_add, Real.relu_zero, Real.relu_of_nonneg (by norm_num)]; ring
  · change Real.relu (1 / Real.sqrt 2 + -(1 / Real.sqrt 2)) -
      Real.sqrt 2 * Real.relu (1 / Real.sqrt 2) = -1
    rw [add_neg_cancel, Real.relu_zero, Real.relu_of_nonneg (by positivity)]
    field_simp [hs2.ne']; norm_num

private lemma counterexampleP_strict_lt_one (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw0 : w ≠ counterexampleW 0) (hw1 : w ≠ counterexampleW 1) :
    |reluNetPreAdjoint counterexampleX counterexampleP w| < 1 := by
  rw [counterexampleP_eval]
  set a := w.1.ofLp 0; set b := w.1.ofLp 1; set s2 := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by nlinarith
  have hs2_lt2 : s2 < 2 := by nlinarith
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h1 : ‖w.1‖ ^ 2 = 1 := by simp
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h1
  have hb_le1 : b ≤ 1 := by nlinarith
  by_cases ha : 0 < a <;> by_cases hsum : 0 < a + b
  · rw [Real.relu_of_nonneg ha.le, Real.relu_of_nonneg hsum.le, abs_lt]
    have hdiff_lt : a - b < s2 := by nlinarith
    have hid : a + b - s2 * a = (1 - s2 / 2) * (a + b) - (s2 / 2) * (a - b) := by ring
    refine ⟨?_, by nlinarith⟩
    rw [hid]
    have ht1 : 0 < (1 - s2 / 2) * (a + b) := mul_pos (by linarith) hsum
    have ht2 : (s2 / 2) * (a - b) < 1 := by nlinarith
    linarith
  · rw [Real.relu_of_nonneg ha.le, Real.relu_of_nonpos (not_lt.mp hsum), zero_sub, abs_neg,
      abs_of_pos (mul_pos hs2_pos ha)]
    refine lt_of_le_of_ne (by nlinarith [not_lt.mp hsum]) fun heq ↦ hw1 ?_
    have ha_eq : a = 1 / s2 := by field_simp [hs2_pos.ne']; linarith
    have hb_sq : b ^ 2 = (1 / s2) ^ 2 := by
      have : a ^ 2 = 1 / 2 := by rw [ha_eq, div_pow, one_pow, hs2_sq]
      rw [div_pow, one_pow, hs2_sq]; linarith
    apply Subtype.ext; ext i; fin_cases i
    · exact ha_eq
    · change b = -(1 / s2); nlinarith [not_lt.mp hsum, div_pos zero_lt_one hs2_pos]
  · rw [Real.relu_of_nonpos (not_lt.mp ha), Real.relu_of_nonneg hsum.le, mul_zero, sub_zero,
      abs_of_pos hsum]
    refine lt_of_le_of_ne (by linarith [not_lt.mp ha]) fun heq ↦ hw0 ?_
    apply Subtype.ext; ext i; fin_cases i
    · change a = 0; linarith [not_lt.mp ha]
    · change b = 1; linarith [not_lt.mp ha]
  · rw [Real.relu_of_nonpos (not_lt.mp ha), Real.relu_of_nonpos (not_lt.mp hsum)]; norm_num

private lemma counterexample_not_smul_gatedVector (i : Fin 2) (J : Finset (Fin 2))
    (π : Fin 2 → Bool) (c : ℝ) :
    (counterexampleW i).1 ≠ c • gatedVector counterexampleX counterexampleP J π := by
  let b0 : Bool := decide ((0 : Fin 2) ∈ J) && π 0
  let b1 : Bool := decide ((1 : Fin 2) ∈ J) && π 1
  have hcoord : ∀ k : Fin 2, (gatedVector counterexampleX counterexampleP J π).ofLp k =
      (if b0 then -Real.sqrt 2 * (counterexampleX 0).ofLp k else 0) +
        (if b1 then (counterexampleX 1).ofLp k else 0) := fun k ↦ by
    rw [gatedVector_def, WithLp.ofLp_sum, Finset.sum_apply,
      show J = Finset.univ.filter (· ∈ J) by ext; simp, Finset.sum_filter, Fin.sum_univ_two]
    dsimp only [b0, b1]
    by_cases h0J : (0 : Fin 2) ∈ J <;> by_cases h1J : (1 : Fin 2) ∈ J <;>
      rcases Bool.eq_false_or_eq_true (π 0) with h0π | h0π <;>
      rcases Bool.eq_false_or_eq_true (π 1) with h1π | h1π <;>
      simp [h0J, h1J, h0π, h1π, counterexampleP]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hs2_pos
  have hmul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hs2_pos.ne'
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoord 0] at h0
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hcoord 1] at h1
  simp only [counterexampleX, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, ite_self, zero_add] at h0 h1
  fin_cases i
  · change (0 : ℝ) = _ at h0; change (1 : ℝ) = _ at h1
    rcases Bool.eq_false_or_eq_true b0 with hb0 | hb0 <;>
      rcases Bool.eq_false_or_eq_true b1 with hb1 | hb1 <;>
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, mul_zero,
        mul_one] at h0 h1 <;> nlinarith
  · change 1 / Real.sqrt 2 = _ at h0; change -(1 / Real.sqrt 2) = _ at h1
    rcases Bool.eq_false_or_eq_true b0 with hb0 | hb0 <;>
      rcases Bool.eq_false_or_eq_true b1 with hb1 | hb1 <;>
      simp only [hb0, hb1, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, mul_zero,
        mul_one, one_div] at h0 h1 <;> nlinarith

/-- **Compiling erratum counterexample to unprojected Theorem `cor:exactreconstruction`
(`main.tex`, lines 1117 and 1122)**: for `x⁰ = (1, 0)`, `x¹ = (1, 1)`, `w⁰ = (0, 1) ∈ H₀`,
`w¹ = (1/√2, -1/√2) ∈ H₁`, `μ₀ = δ_{w⁰} - δ_{w¹}`, `y₀ = K μ₀`, and `p₀ = (-√2, 1)`:
`x` is linearly independent, `η₀ = K_* p₀` is a hard dual certificate satisfying `(LC)` and
linear independence of `{K δ_{w⁰}, K δ_{w¹}}`, `μ₀` and `p₀` are the unique primal and dual
solutions of both `P_0(y₀)`/`D_0(y₀)` and `P_λ(y₀ + λ p₀)`/`D_λ(y₀ + λ p₀)` for all `λ > 0`,
yet neither atom is proportional to any unprojected `gatedVector x p₀ J π`, so `μ₀` admits no
finite Dirac representation on unprojected normalized gated vectors. -/
theorem cor_exactreconstruction_unprojected_counterexample :
    LinearIndependent ℝ counterexampleX ∧
      IsHardDualCertificate (reluNetOp counterexampleX) (reluNetPreAdjoint counterexampleX)
        counterexampleY counterexampleMu counterexampleP ∧
      SatisfiesLC counterexampleX counterexampleP counterexampleW ∧
      LinearIndependent ℝ
        (fun i : Fin 2 ↦ reluNetOp counterexampleX (RadonSignedMeasure.dirac (counterexampleW i))) ∧
      (∀ μ, IsHardMinimizer (reluNetOp counterexampleX) counterexampleY μ ↔
        μ = counterexampleMu) ∧
      (∀ q, IsDualHardMaximizer (reluNetPreAdjoint counterexampleX) counterexampleY q ↔
        q = counterexampleP) ∧
      (∀ lam : ℝ, 0 < lam →
        (∀ ν, IsSoftMinimizer (reluNetOp counterexampleX) lam
          (counterexampleY + lam • counterexampleP) ν ↔ ν = counterexampleMu) ∧
        (∀ q, IsDualSoftMaximizer (reluNetPreAdjoint counterexampleX) lam
          (counterexampleY + lam • counterexampleP) q ↔ q = counterexampleP)) ∧
      (∀ (i : Fin 2) (J : Finset (Fin 2)) (π : Fin 2 → Bool) (c : ℝ),
        (counterexampleW i).1 ≠ c • gatedVector counterexampleX counterexampleP J π) ∧
      ¬ ∃ (M : ℕ) (w : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (c : Fin M → ℝ),
        (∀ i : Fin M, ∃ (J : Finset (Fin 2)) (π : Fin 2 → Bool),
          (w i).1 = Real.sign (reluNetPreAdjoint counterexampleX counterexampleP (w i)) •
            (‖gatedVector counterexampleX counterexampleP J π‖⁻¹ •
              gatedVector counterexampleX counterexampleP J π)) ∧
        counterexampleMu = ∑ i : Fin M, c i • RadonSignedMeasure.dirac (w i) := by
  have hx_ind : LinearIndependent ℝ counterexampleX := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    rw [Fin.sum_univ_two] at h0 h1; simp [counterexampleX] at h0 h1
    intro i; fin_cases i <;> dsimp <;> linarith
  have hnorm : ‖reluNetPreAdjoint counterexampleX counterexampleP‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]; intro w; rw [Real.norm_eq_abs]
    by_cases hw0 : w = counterexampleW 0
    · rw [hw0, counterexampleP_at_atoms.1]; norm_num
    · by_cases hw1 : w = counterexampleW 1
      · rw [hw1, counterexampleP_at_atoms.2]; norm_num
      · exact (counterexampleP_strict_lt_one w hw0 hw1).le
  have hlc : SatisfiesLC counterexampleX counterexampleP counterexampleW := by
    rw [satisfiesLC_def]; intro u hu
    exact counterexampleP_strict_lt_one u (fun h ↦ hu ⟨0, h.symm⟩) (fun h ↦ hu ⟨1, h.symm⟩)
  have hind : LinearIndependent ℝ (fun i : Fin 2 ↦
      reluNetOp counterexampleX (RadonSignedMeasure.dirac (counterexampleW i))) := by
    refine linearIndependent_reluNetOp_dirac_of_permMatrix (Function.Embedding.refl (Fin 2))
      ⟨Equiv.swap 0 1, fun i j ↦ ?_⟩
    rw [Matrix.submatrix_apply, id, Function.Embedding.refl_apply, patternMatrix_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · simp only [inner_counterexampleX_zero]; change (if 0 < (0 : ℝ) then (1 : ℝ) else 0) = _; simp
    · simp only [inner_counterexampleX_one]
      change (if 0 < (0 : ℝ) + 1 then (1 : ℝ) else 0) = _; simp
    · simp only [inner_counterexampleX_zero]
      change (if 0 < (1 : ℝ) / Real.sqrt 2 then (1 : ℝ) else 0) = _; simp
    · simp only [inner_counterexampleX_one]
      change (if 0 < (1 : ℝ) / Real.sqrt 2 + -(1 / Real.sqrt 2) then (1 : ℝ) else 0) = _; simp
  have hinjW : Function.Injective counterexampleW := fun i j hij ↦
    hind.injective (congrArg (fun u ↦ reluNetOp counterexampleX (RadonSignedMeasure.dirac u)) hij)
  have hsub : reluNetPreAdjoint counterexampleX counterexampleP ∈ tvSubdiff counterexampleMu := by
    rw [counterexampleMu_eq_sum]
    refine (mem_tvSubdiff_sum_dirac_iff hinjW (fun _ ↦ zero_lt_one)
      (fun i ↦ by fin_cases i <;> simp)).mpr ⟨hnorm, fun i ↦ ?_⟩
    fin_cases i
    · simpa using counterexampleP_at_atoms.1
    · simpa using counterexampleP_at_atoms.2
  have hcert : IsHardDualCertificate (reluNetOp counterexampleX)
      (reluNetPreAdjoint counterexampleX) counterexampleY counterexampleMu counterexampleP :=
    (isHardDualCertificate_def ..).mpr ⟨rfl, hsub⟩
  have hhard_uniq := uniqueness_hard_minimizer counterexampleMu_eq_sum hcert hind hlc
  have hdual_uniq : ∀ q, IsDualHardMaximizer (reluNetPreAdjoint counterexampleX) counterexampleY q ↔
      q = counterexampleP := by
    have hboth := (isHardMinimizer_and_dual_iff_oc
      (isWeakStarToStrongContinuous_reluNetOp counterexampleX)
      (isPreAdjoint_reluNetOp counterexampleX) counterexampleY counterexampleMu counterexampleP).mpr
      hcert
    intro q; refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ hboth.2⟩
    have hsubq := ((isHardDualCertificate_def ..).mp
      ((isHardMinimizer_and_dual_iff_oc
        (isWeakStarToStrongContinuous_reluNetOp counterexampleX)
        (isPreAdjoint_reluNetOp counterexampleX) counterexampleY counterexampleMu q).mp
        ⟨hboth.1, hq⟩)).2
    rw [counterexampleMu_eq_sum] at hsubq
    have hval := ((mem_tvSubdiff_sum_dirac_iff hinjW (fun _ ↦ zero_lt_one)
      (fun i ↦ by fin_cases i <;> simp)).mp hsubq).2
    have hq0 := hval 0; have hq1 := hval 1
    rw [reluNetPreAdjoint_apply, Fin.sum_univ_two, inner_counterexampleX_zero,
      inner_counterexampleX_one] at hq0 hq1
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    change q.ofLp 0 * Real.relu 0 + q.ofLp 1 * Real.relu (0 + 1) = _ at hq0
    change q.ofLp 0 * Real.relu (1 / Real.sqrt 2) +
      q.ofLp 1 * Real.relu (1 / Real.sqrt 2 + -(1 / Real.sqrt 2)) = _ at hq1
    rw [zero_add, Real.relu_zero, Real.relu_of_nonneg (by norm_num)] at hq0
    rw [add_neg_cancel, Real.relu_zero, Real.relu_of_nonneg (by positivity)] at hq1
    ext i; fin_cases i
    · change q.ofLp 0 = -Real.sqrt 2
      have hq1' : q.ofLp 0 * (1 / Real.sqrt 2) = -1 := by simpa using hq1
      field_simp [hs2.ne'] at hq1'; linarith
    · change q.ofLp 1 = 1; simpa using hq0
  have hsoft : ∀ lam : ℝ, 0 < lam →
      (∀ ν, IsSoftMinimizer (reluNetOp counterexampleX) lam
        (counterexampleY + lam • counterexampleP) ν ↔ ν = counterexampleMu) ∧
      (∀ q, IsDualSoftMaximizer (reluNetPreAdjoint counterexampleX) lam
        (counterexampleY + lam • counterexampleP) q ↔ q = counterexampleP) := fun lam hlam ↦ by
    have hres : -counterexampleP = lam⁻¹ • (reluNetOp counterexampleX counterexampleMu -
        (counterexampleY + lam • counterexampleP)) := by
      change -counterexampleP =
        lam⁻¹ • (counterexampleY - (counterexampleY + lam • counterexampleP))
      rw [sub_add_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    have hscert : IsSoftDualCertificate (reluNetOp counterexampleX)
        (reluNetPreAdjoint counterexampleX) lam (counterexampleY + lam • counterexampleP)
        counterexampleMu counterexampleP := (isSoftDualCertificate_def ..).mpr ⟨hres, hsub⟩
    have hsboth := (isSoftMinimizer_and_dual_iff_oc
      (isPreAdjoint_reluNetOp counterexampleX) hlam _ _ _).mpr hscert
    refine ⟨uniqueness_soft_minimizer hlam counterexampleMu_eq_sum hscert hind hlc,
      fun q ↦ ⟨fun hq ↦ ?_, fun h ↦ h ▸ hsboth.2⟩⟩
    rw [eq_dualSoftMaximizer (isPreAdjoint_reluNetOp counterexampleX) hlam hq,
      ← eq_dualSoftMaximizer (isPreAdjoint_reluNetOp counterexampleX) hlam hsboth.2]
  have hno_repr : ¬ ∃ (M : ℕ) (w : Fin M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (c : Fin M → ℝ),
      (∀ i : Fin M, ∃ (J : Finset (Fin 2)) (π : Fin 2 → Bool),
        (w i).1 = Real.sign (reluNetPreAdjoint counterexampleX counterexampleP (w i)) •
          (‖gatedVector counterexampleX counterexampleP J π‖⁻¹ •
            gatedVector counterexampleX counterexampleP J π)) ∧
      counterexampleMu = ∑ i : Fin M, c i • RadonSignedMeasure.dirac (w i) := by
    rintro ⟨M, w, c, hform, hrepr⟩
    have hlhs : counterexampleMu {counterexampleW 0} = 1 := by
      rw [counterexampleMu_eq_sum,
        sum_dirac_apply_singleton Finset.univ _ counterexampleW hinjW.injOn (Finset.mem_univ 0)]
      norm_num
    have hne : ∀ i : Fin M, w i ≠ counterexampleW 0 := fun i heq ↦ by
      obtain ⟨J, π, hwi⟩ := hform i; rw [heq, smul_smul] at hwi
      exact counterexample_not_smul_gatedVector 0 J π _ hwi
    have hsum : ∀ s : Finset (Fin M),
        (∑ i ∈ s, c i • RadonSignedMeasure.dirac (w i)) {counterexampleW 0} =
          ∑ i ∈ s, (c i • RadonSignedMeasure.dirac (w i)) {counterexampleW 0} := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, RadonSignedMeasure.add_apply, ih]
    have hrhs : (∑ i : Fin M, c i • RadonSignedMeasure.dirac (w i)) {counterexampleW 0} = 0 := by
      rw [hsum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [RadonSignedMeasure.smul_apply,
        RadonSignedMeasure.dirac_apply (w i) (measurableSet_singleton _)]
      simp [hne i]
    rw [hrepr, hrhs] at hlhs; norm_num at hlhs
  exact ⟨hx_ind, hcert, hlc, hind, hhard_uniq, hdual_uniq, hsoft,
    counterexample_not_smul_gatedVector, hno_repr⟩

end UnprojectedCounterexample

end Papers.arxiv_2603_17785
