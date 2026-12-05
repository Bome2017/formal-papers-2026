module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15679.HenonHeilesCommutation
public import Papers.arxiv_2605_15679.Separation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Two-Dimensional Sawada--Kotera System

This module formalizes Section 4.1 of Mattia Scomparin, *Spectral separation of variables from
equivalent Lagrangian systems* (`arXiv:2605.15679v1`): the two-dimensional Sawada--Kotera cubic
potential, its constant-matrix Hessian commutation family `a I₂ + b J₂`, orthogonal diagonalization,
the exact repaired separated potentials `f(s) = (1/2)s² + (√2/3)s³` and `g(s) = (1/2)s² - (√2/3)s³`,
the decoupled Euler--Lagrange equations, conserved first integrals `I₁, I₂`, and a joint
non-vacuity witness for `full_spectral_separation` at `a = 2, b = 1`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

private noncomputable def skCoordCLM (k : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj k

private lemma skCoordCLM_single_self (k : Fin 2) :
    skCoordCLM k (EuclideanSpace.single k (1 : ℝ)) = 1 := by simp [skCoordCLM]

private lemma skCoordCLM_single_ne {k r : Fin 2} (h : k ≠ r) :
    skCoordCLM k (EuclideanSpace.single r (1 : ℝ)) = 0 := by simp [skCoordCLM, h]

/-! ### Sawada--Kotera potential, partial derivatives, and Hessian -/

section PotentialAndHessian

/-- The two-dimensional Sawada--Kotera potential
`U(q) = (1/2)(q₁² + q₂²) + q₁² q₂ + (1/3) q₂³`. -/
noncomputable def sawadaKoteraPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) +
    q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3
theorem sawadaKoteraPotential_def :
    sawadaKoteraPotential = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) +
        q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3 := by rfl
@[simp] theorem sawadaKoteraPotential_apply (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraPotential q = (1 / 2 : ℝ) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) +
      q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3 := by rfl

/-- `sawadaKoteraPotential` equals `henonHeilesPotential (m := 0) 1 1 1 (1 / 3)`. -/
theorem sawadaKoteraPotential_eq_henonHeilesPotential (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraPotential q = henonHeilesPotential (m := 0) 1 1 1 (1 / 3) q := by
  simp only [sawadaKoteraPotential_apply, henonHeilesPotential_apply]
  have hsum : (∑ i : Fin (0 + 1), (q.ofLp i.castSucc) ^ 2) = q.ofLp 0 ^ 2 := by
    change (∑ i : Fin 1, (q.ofLp i.castSucc) ^ 2) = q.ofLp 0 ^ 2
    rw [Fin.sum_univ_one]; rfl
  rw [hsum]
  change _ = (1 / 2) * q.ofLp 0 ^ 2 + (1 / 2) * q.ofLp 1 ^ 2 +
    1 * q.ofLp 1 * q.ofLp 0 ^ 2 + (1 / 3) * q.ofLp 1 ^ 3
  ring

private lemma sawadaKoteraPotential_eq_fun_hh :
    sawadaKoteraPotential = henonHeilesPotential (m := 0) 1 1 1 (1 / 3) :=
  funext sawadaKoteraPotential_eq_henonHeilesPotential

/-- The Sawada--Kotera potential is `C²` on `ℝ²`. -/
theorem contDiff_sawadaKoteraPotential : ContDiff ℝ 2 sawadaKoteraPotential := by
  rw [sawadaKoteraPotential_eq_fun_hh]; exact contDiff_henonHeilesPotential 1 1 1 (1 / 3)

/-- The Sawada--Kotera potential is differentiable on `ℝ²`. -/
theorem differentiable_sawadaKoteraPotential : Differentiable ℝ sawadaKoteraPotential :=
  contDiff_sawadaKoteraPotential.differentiable (by norm_num)

/-- First partial derivative `∂_{q₁} U(q) = (1 + 2 q₂) q₁`. -/
theorem partialDeriv_sawadaKoteraPotential_zero (q : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv sawadaKoteraPotential 0 q = (1 + 2 * q.ofLp 1) * q.ofLp 0 := by
  rw [sawadaKoteraPotential_eq_fun_hh]
  simpa using partialDeriv_henonHeilesPotential_castSucc (m := 0) 1 1 1 (1 / 3) 0 q

/-- Second partial derivative `∂_{q₂} U(q) = q₂ + q₁² + q₂²`. -/
theorem partialDeriv_sawadaKoteraPotential_one (q : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv sawadaKoteraPotential 1 q = q.ofLp 1 + q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 := by
  rw [sawadaKoteraPotential_eq_fun_hh]
  have h := partialDeriv_henonHeilesPotential_last (m := 0) 1 1 1 (1 / 3) q
  have hsum : (∑ i : Fin (0 + 1), (q.ofLp i.castSucc) ^ 2) = q.ofLp 0 ^ 2 := by
    change (∑ i : Fin 1, (q.ofLp i.castSucc) ^ 2) = q.ofLp 0 ^ 2
    rw [Fin.sum_univ_one]; rfl
  rw [hsum] at h
  change partialDeriv (henonHeilesPotential (m := 0) 1 1 1 (1 / 3)) 1 q =
    1 * q.ofLp 1 + 1 * q.ofLp 0 ^ 2 + 3 * (1 / 3) * q.ofLp 1 ^ 2 at h
  linarith

/-- Explicit `2 × 2` Hessian matrix `[[1 + 2 q₂, 2 q₁], [2 q₁, 1 + 2 q₂]]` of `U`. -/
def sawadaKoteraHessianMatrix (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + 2 * q.ofLp 1, 2 * q.ofLp 0], ![2 * q.ofLp 0, 1 + 2 * q.ofLp 1]]
theorem sawadaKoteraHessianMatrix_def (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraHessianMatrix q =
      Matrix.of ![![1 + 2 * q.ofLp 1, 2 * q.ofLp 0], ![2 * q.ofLp 0, 1 + 2 * q.ofLp 1]] := by
  rfl
@[simp] theorem sawadaKoteraHessianMatrix_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    sawadaKoteraHessianMatrix q i j =
      ![![1 + 2 * q.ofLp 1, 2 * q.ofLp 0], ![2 * q.ofLp 0, 1 + 2 * q.ofLp 1]] i j := by rfl

/-- Identification of `Optimization.hessianMatrix sawadaKoteraPotential q` with
`sawadaKoteraHessianMatrix q`. -/
theorem hessianMatrix_sawadaKoteraPotential (q : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix sawadaKoteraPotential q = sawadaKoteraHessianMatrix q := by
  rw [sawadaKoteraPotential_eq_fun_hh, hessianMatrix_henonHeilesPotential]
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · simpa using henonHeilesHessianMatrix_castSucc_castSucc (m := 0) 1 1 1 (1 / 3) q 0 0
  · simpa using henonHeilesHessianMatrix_castSucc_last (m := 0) 1 1 1 (1 / 3) q 0
  · simpa using henonHeilesHessianMatrix_last_castSucc (m := 0) 1 1 1 (1 / 3) q 0
  · have h := henonHeilesHessianMatrix_last_last (m := 0) 1 1 1 (1 / 3) q
    change henonHeilesHessianMatrix (m := 0) 1 1 1 (1 / 3) q 1 1 =
      1 + 6 * (1 / 3) * q.ofLp 1 at h
    simp only [sawadaKoteraHessianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

end PotentialAndHessian

/-! ### Compatible matrix family and Hessian commutation -/

section CompatibleMatrices

/-- General symmetric `2 × 2` real matrix `[[a, b], [b, d]]`. -/
def symm2x2 (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, d]]
theorem symm2x2_def (a b d : ℝ) : symm2x2 a b d = Matrix.of ![![a, b], ![b, d]] := by rfl
@[simp] theorem symm2x2_apply (a b d : ℝ) (i j : Fin 2) :
    symm2x2 a b d i j = ![![a, b], ![b, d]] i j := by rfl

/-- Every `symm2x2 a b d` is symmetric. -/
theorem symm2x2_isSymm (a b d : ℝ) : (symm2x2 a b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The two-parameter Sawada--Kotera compatible matrix `a I₂ + b J₂ = [[a, b], [b, a]]`. -/
def sawadaKoteraMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a, b], ![b, a]]
theorem sawadaKoteraMatrix_def (a b : ℝ) :
    sawadaKoteraMatrix a b = Matrix.of ![![a, b], ![b, a]] := by rfl
@[simp] theorem sawadaKoteraMatrix_apply (a b : ℝ) (i j : Fin 2) :
    sawadaKoteraMatrix a b i j = ![![a, b], ![b, a]] i j := by rfl

/-- `sawadaKoteraMatrix a b` equals `symm2x2 a b a`. -/
theorem sawadaKoteraMatrix_eq_symm2x2 (a b : ℝ) :
    sawadaKoteraMatrix a b = symm2x2 a b a := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Decomposition `sawadaKoteraMatrix a b = a • I₂ + b • J₂`. -/
theorem sawadaKoteraMatrix_eq_add_smul (a b : ℝ) :
    sawadaKoteraMatrix a b =
      a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • Matrix.of ![![0, 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `sawadaKoteraMatrix a b` is symmetric. -/
theorem sawadaKoteraMatrix_isSymm (a b : ℝ) : (sawadaKoteraMatrix a b).IsSymm := by
  rw [sawadaKoteraMatrix_eq_symm2x2]; exact symm2x2_isSymm a b a

/-- `sawadaKoteraMatrix a b ≠ 1` whenever `a ≠ 1 ∨ b ≠ 0`. -/
theorem sawadaKoteraMatrix_ne_one_of_ne (a b : ℝ) (h : a ≠ 1 ∨ b ≠ 0) :
    sawadaKoteraMatrix a b ≠ 1 := by
  intro heq; rcases h with ha | hb
  · have h00 := congrFun (congrFun heq 0) 0
    simp only [sawadaKoteraMatrix_apply, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    exact ha h00
  · have h01 := congrFun (congrFun heq 0) 1
    simp only [sawadaKoteraMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact hb h01

/-- Explicit commutator `[D²U(q), symm2x2 a b d] = [[0, 2(d - a)q₁], [2(a - d)q₁, 0]]`. -/
theorem sawadaKoteraHessianMatrix_commutator_symm2x2 (a b d : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix sawadaKoteraPotential q * symm2x2 a b d -
        symm2x2 a b d * Optimization.hessianMatrix sawadaKoteraPotential q =
      Matrix.of ![![0, 2 * (d - a) * q.ofLp 0], ![2 * (a - d) * q.ofLp 0, 0]] := by
  rw [hessianMatrix_sawadaKoteraPotential]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A general `2 × 2` symmetric matrix `symm2x2 a b d` commutes with `D²U(q)` at every
configuration `q` if and only if `a = d`. -/
theorem sawadaKotera_comm_symm_iff (a b d : ℝ) :
    (∀ q : EuclideanSpace ℝ (Fin 2),
        Optimization.hessianMatrix sawadaKoteraPotential q * symm2x2 a b d =
          symm2x2 a b d * Optimization.hessianMatrix sawadaKoteraPotential q) ↔
      a = d := by
  constructor
  · intro hcomm
    have hsub := sub_eq_zero.mpr (hcomm (EuclideanSpace.single 0 (1 : ℝ)))
    rw [sawadaKoteraHessianMatrix_commutator_symm2x2] at hsub
    have h10 := congrFun (congrFun hsub 1) 0
    simp at h10; linarith
  · rintro rfl q; apply sub_eq_zero.mp; rw [sawadaKoteraHessianMatrix_commutator_symm2x2]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every constant symmetric `2 × 2` matrix commuting with `D²U(q)` everywhere has the form
`sawadaKoteraMatrix a b`. -/
theorem sawadaKotera_comm_isSymm_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    (∀ q : EuclideanSpace ℝ (Fin 2),
        Optimization.hessianMatrix sawadaKoteraPotential q * A =
          A * Optimization.hessianMatrix sawadaKoteraPotential q) ↔
      ∃ a b : ℝ, A = sawadaKoteraMatrix a b := by
  have hAsymm : A = symm2x2 (A 0 0) (A 0 1) (A 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> try rfl
    simpa [symm2x2_apply] using hA.apply 0 1
  constructor
  · intro hcomm; rw [hAsymm, sawadaKotera_comm_symm_iff] at hcomm
    refine ⟨A 0 0, A 0 1, ?_⟩
    calc A = symm2x2 (A 0 0) (A 0 1) (A 1 1) := hAsymm
      _ = symm2x2 (A 0 0) (A 0 1) (A 0 0) := by rw [hcomm]
      _ = sawadaKoteraMatrix (A 0 0) (A 0 1) := (sawadaKoteraMatrix_eq_symm2x2 _ _).symm
  · rintro ⟨a, b, rfl⟩; rw [sawadaKoteraMatrix_eq_symm2x2]
    exact (sawadaKotera_comm_symm_iff a b a).mpr rfl

/-- `sawadaKoteraMatrix a b` commutes with the Sawada--Kotera Hessian at every `q`. -/
theorem sawadaKotera_comm_matrix (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix sawadaKoteraPotential q * sawadaKoteraMatrix a b =
      sawadaKoteraMatrix a b * Optimization.hessianMatrix sawadaKoteraPotential q := by
  rw [sawadaKoteraMatrix_eq_symm2x2]; exact (sawadaKotera_comm_symm_iff a b a).mpr rfl q

/-- Determinant formula `det(sawadaKoteraMatrix a b) = a² - b²`. -/
theorem det_sawadaKoteraMatrix (a b : ℝ) : (sawadaKoteraMatrix a b).det = a ^ 2 - b ^ 2 := by
  rw [Matrix.det_fin_two]; simp [sawadaKoteraMatrix_apply]; ring

/-- Invertibility criterion for `sawadaKoteraMatrix a b`: `det ≠ 0` iff `a + b ≠ 0` and
`a - b ≠ 0`. -/
theorem isUnit_det_sawadaKoteraMatrix_iff (a b : ℝ) :
    IsUnit (sawadaKoteraMatrix a b).det ↔ a + b ≠ 0 ∧ a - b ≠ 0 := by
  rw [isUnit_iff_ne_zero, det_sawadaKoteraMatrix,
    show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, mul_ne_zero_iff]

end CompatibleMatrices

/-! ### Orthogonal diagonalization and spectral framework -/

section SpectralDecomposition

/-- The orthogonal eigenvector matrix `Q = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def sawadaKoteraQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • Matrix.of ![![1, 1], ![1, -1]]
theorem sawadaKoteraQ_def :
    sawadaKoteraQ = (1 / Real.sqrt 2) • Matrix.of ![![1, 1], ![1, -1]] := by rfl
theorem sawadaKoteraQ_apply (i j : Fin 2) :
    sawadaKoteraQ i j = (1 / Real.sqrt 2) * ![![(1 : ℝ), 1], ![1, -1]] i j := by rfl

/-- `sawadaKoteraQ` is symmetric: `Qᵀ = Q`. -/
theorem sawadaKoteraQ_transpose : sawadaKoteraQᵀ = sawadaKoteraQ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sawadaKoteraQ_apply]

/-- Orthogonality of `sawadaKoteraQ`: `Q ∈ O(2)`. -/
theorem sawadaKoteraQ_mem_orthogonalGroup :
    sawadaKoteraQ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [Matrix.mem_orthogonalGroup_iff, sawadaKoteraQ_transpose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sawadaKoteraQ_apply]
  · field_simp [hs0]; rw [hs]; norm_num
  · field_simp [hs0]; rw [hs]; norm_num

/-- Orthogonal diagonalization `Qᵀ A Q = diag(a + b, a - b)` of `sawadaKoteraMatrix a b`. -/
theorem sawadaKoteraQ_diagonalizes (a b : ℝ) :
    sawadaKoteraQᵀ * sawadaKoteraMatrix a b * sawadaKoteraQ =
      Matrix.diagonal ![a + b, a - b] := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [sawadaKoteraQ_transpose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sawadaKoteraQ_apply, sawadaKoteraMatrix_apply] <;>
    field_simp [hs0]
  · ring_nf; rw [hs]
  · ring
  · ring
  · ring_nf; rw [hs]

/-- `SpectralFramework` for `sawadaKoteraMatrix a b` with simple eigenvalues `a + b` and `a - b`
when `b ≠ 0`. -/
noncomputable def sawadaKoteraSpectralFramework (a b : ℝ) (hb : b ≠ 0) :
    SpectralFramework (sawadaKoteraMatrix a b) where
  Q := sawadaKoteraQ
  Q_mem_orthogonal := sawadaKoteraQ_mem_orthogonalGroup
  numBlocks := 2
  eigval := ![a + b, a - b]
  eigval_injective := by
    intro i j hij
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hij
      exact absurd (by linarith : b = 0) hb
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hij
      exact absurd (by linarith : b = 0) hb
    · rfl
  block := id
  diag_eq := by simpa [Function.comp_def] using sawadaKoteraQ_diagonalizes a b

@[simp] theorem sawadaKoteraSpectralFramework_Q (a b : ℝ) (hb : b ≠ 0) :
    (sawadaKoteraSpectralFramework a b hb).Q = sawadaKoteraQ := by rfl
@[simp] theorem sawadaKoteraSpectralFramework_numBlocks (a b : ℝ) (hb : b ≠ 0) :
    (sawadaKoteraSpectralFramework a b hb).numBlocks = 2 := by rfl
theorem sawadaKoteraSpectralFramework_eigenvalue_zero (a b : ℝ) (hb : b ≠ 0) :
    (sawadaKoteraSpectralFramework a b hb).eigenvalue 0 = a + b := by
  rw [SpectralFramework.eigenvalue_apply]; rfl
theorem sawadaKoteraSpectralFramework_eigenvalue_one (a b : ℝ) (hb : b ≠ 0) :
    (sawadaKoteraSpectralFramework a b hb).eigenvalue 1 = a - b := by
  rw [SpectralFramework.eigenvalue_apply]; rfl

/-- Every eigenspace of `sawadaKoteraSpectralFramework a b hb` is one-dimensional when `b ≠ 0`. -/
theorem forall_finrank_eigenspace_sawadaKotera (a b : ℝ) (hb : b ≠ 0) :
    ∀ k, Module.finrank ℝ ((sawadaKoteraSpectralFramework a b hb).eigenspace k) = 1 := by
  rw [SpectralFramework.forall_finrank_eigenspace_eq_one_iff_card,
    SpectralFramework.forall_card_blockIdx_eq_one_iff_bijective]
  change Function.Bijective (id : Fin 2 → Fin 2)
  exact Function.bijective_id

end SpectralDecomposition

/-! ### Spectral coordinates, separated potentials, and compatible potential -/

section SpectralSeparation

/-- First spectral coordinate `x₁ = (q₁ + q₂) / √2`. -/
theorem spectralCoord_sawadaKoteraQ_zero (q : EuclideanSpace ℝ (Fin 2)) :
    (spectralCoord sawadaKoteraQ q).ofLp 0 = (q.ofLp 0 + q.ofLp 1) / Real.sqrt 2 := by
  rw [spectralCoord_apply_coord, Fin.sum_univ_two, sawadaKoteraQ_apply, sawadaKoteraQ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Second spectral coordinate `x₂ = (q₁ - q₂) / √2`. -/
theorem spectralCoord_sawadaKoteraQ_one (q : EuclideanSpace ℝ (Fin 2)) :
    (spectralCoord sawadaKoteraQ q).ofLp 1 = (q.ofLp 0 - q.ofLp 1) / Real.sqrt 2 := by
  rw [spectralCoord_apply_coord, Fin.sum_univ_two, sawadaKoteraQ_apply, sawadaKoteraQ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- First original coordinate `q₁ = (x₁ + x₂) / √2` in terms of spectral coordinates `x`. -/
theorem mulVecCLM_sawadaKoteraQ_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (mulVecCLM sawadaKoteraQ x).ofLp 0 = (x.ofLp 0 + x.ofLp 1) / Real.sqrt 2 := by
  rw [mulVecCLM_apply_coord, Fin.sum_univ_two, sawadaKoteraQ_apply, sawadaKoteraQ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Second original coordinate `q₂ = (x₁ - x₂) / √2` in terms of spectral coordinates `x`. -/
theorem mulVecCLM_sawadaKoteraQ_one (x : EuclideanSpace ℝ (Fin 2)) :
    (mulVecCLM sawadaKoteraQ x).ofLp 1 = (x.ofLp 0 - x.ofLp 1) / Real.sqrt 2 := by
  rw [mulVecCLM_apply_coord, Fin.sum_univ_two, sawadaKoteraQ_apply, sawadaKoteraQ_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Repaired first separated 1D potential `f(s) = (1/2)s² + (√2/3)s³`. -/
noncomputable def sawadaKoteraF (s : ℝ) : ℝ := (1 / 2 : ℝ) * s ^ 2 + (Real.sqrt 2 / 3) * s ^ 3
theorem sawadaKoteraF_def :
    sawadaKoteraF = fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (Real.sqrt 2 / 3) * s ^ 3 := by rfl
@[simp] theorem sawadaKoteraF_apply (s : ℝ) :
    sawadaKoteraF s = (1 / 2 : ℝ) * s ^ 2 + (Real.sqrt 2 / 3) * s ^ 3 := by rfl

/-- Repaired second separated 1D potential `g(s) = (1/2)s² - (√2/3)s³`. -/
noncomputable def sawadaKoteraG (s : ℝ) : ℝ := (1 / 2 : ℝ) * s ^ 2 - (Real.sqrt 2 / 3) * s ^ 3
theorem sawadaKoteraG_def :
    sawadaKoteraG = fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 - (Real.sqrt 2 / 3) * s ^ 3 := by rfl
@[simp] theorem sawadaKoteraG_apply (s : ℝ) :
    sawadaKoteraG s = (1 / 2 : ℝ) * s ^ 2 - (Real.sqrt 2 / 3) * s ^ 3 := by rfl

/-- `sawadaKoteraF` is `C²`. -/
theorem contDiff_sawadaKoteraF : ContDiff ℝ 2 sawadaKoteraF := by
  rw [sawadaKoteraF_def]
  exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul (contDiff_id.pow 3))

/-- `sawadaKoteraG` is `C²`. -/
theorem contDiff_sawadaKoteraG : ContDiff ℝ 2 sawadaKoteraG := by
  rw [sawadaKoteraG_def]
  exact (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))

private lemma hasDerivAt_sawadaKoteraF (s : ℝ) :
    HasDerivAt sawadaKoteraF (s + Real.sqrt 2 * s ^ 2) s := by
  have h1 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
  have h2 := (hasDerivAt_pow 3 s).const_mul (Real.sqrt 2 / 3)
  exact (h1.fun_add h2).congr_deriv (by ring)

private lemma hasDerivAt_sawadaKoteraG (s : ℝ) :
    HasDerivAt sawadaKoteraG (s - Real.sqrt 2 * s ^ 2) s := by
  have h1 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
  have h2 := (hasDerivAt_pow 3 s).const_mul (Real.sqrt 2 / 3)
  exact (h1.fun_sub h2).congr_deriv (by ring)

/-- Exact derivative `f'(s) = s + √2 s²`. -/
theorem deriv_sawadaKoteraF (s : ℝ) : deriv sawadaKoteraF s = s + Real.sqrt 2 * s ^ 2 :=
  (hasDerivAt_sawadaKoteraF s).deriv

/-- Exact derivative `g'(s) = s - √2 s²`. -/
theorem deriv_sawadaKoteraG (s : ℝ) : deriv sawadaKoteraG s = s - Real.sqrt 2 * s ^ 2 :=
  (hasDerivAt_sawadaKoteraG s).deriv

private lemma sk_quad_plus_sq (x₀ x₁ : ℝ) :
    ((x₀ + x₁) / Real.sqrt 2) ^ 2 + ((x₀ - x₁) / Real.sqrt 2) ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs0]; rw [hs]; ring

private lemma sk_quad_sub_sq (x₀ x₁ : ℝ) :
    ((x₀ + x₁) / Real.sqrt 2) * ((x₀ - x₁) / Real.sqrt 2) = (x₀ ^ 2 - x₁ ^ 2) / 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs0]; rw [hs]; ring

private lemma sk_cubic_diff (x₀ x₁ : ℝ) :
    ((x₀ + x₁) / Real.sqrt 2) ^ 2 * ((x₀ - x₁) / Real.sqrt 2) +
        (1 / 3 : ℝ) * ((x₀ - x₁) / Real.sqrt 2) ^ 3 =
      (Real.sqrt 2 / 3) * (x₀ ^ 3 - x₁ ^ 3) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs]; norm_num
  field_simp [hs0]; rw [hs4]; ring

private lemma sk_cubic_sum (x₀ x₁ : ℝ) :
    ((x₀ + x₁) / Real.sqrt 2) * ((x₀ - x₁) / Real.sqrt 2) ^ 2 +
        (1 / 3 : ℝ) * ((x₀ + x₁) / Real.sqrt 2) ^ 3 =
      (Real.sqrt 2 / 3) * (x₀ ^ 3 + x₁ ^ 3) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs]; norm_num
  field_simp [hs0]; rw [hs4]; ring

/-- Repaired spectral separation of `sawadaKoteraPotential`:
`U(Q x) = (1/2)(x₁² + x₂²) + (√2/3)(x₁³ - x₂³) = f(x₁) + g(x₂)`. -/
theorem spectralPotential_sawadaKoteraPotential (x : EuclideanSpace ℝ (Fin 2)) :
    spectralPotential sawadaKoteraQ sawadaKoteraPotential x =
      sawadaKoteraF (x.ofLp 0) + sawadaKoteraG (x.ofLp 1) := by
  rw [spectralPotential_apply, sawadaKoteraPotential_apply, mulVecCLM_sawadaKoteraQ_zero,
    mulVecCLM_sawadaKoteraQ_one, sk_quad_plus_sq, add_assoc, sk_cubic_diff]
  simp only [sawadaKoteraF_apply, sawadaKoteraG_apply]; ring

/-- Separation of `sawadaKoteraPotential q` in spectral coordinates `x = Qᵀ q`. -/
theorem sawadaKoteraPotential_eq_separated (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraPotential q =
      sawadaKoteraF ((spectralCoord sawadaKoteraQ q).ofLp 0) +
        sawadaKoteraG ((spectralCoord sawadaKoteraQ q).ofLp 1) := by
  rw [← spectralPotential_spectralCoord sawadaKoteraQ_mem_orthogonalGroup sawadaKoteraPotential q,
    spectralPotential_sawadaKoteraPotential]

/-- Numerical check at `q = (1, 1)`: `U(1, 1) = 7/3`, `x₁ = √2`, `x₂ = 0`, and
`f(√2) + g(0) = 1 + 4/3 = 7/3`. -/
theorem sawadaKoteraPotential_one_one_check :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    sawadaKoteraPotential q = 7 / 3 ∧
      (spectralCoord sawadaKoteraQ q).ofLp 0 = Real.sqrt 2 ∧
      (spectralCoord sawadaKoteraQ q).ofLp 1 = 0 ∧
      sawadaKoteraF (Real.sqrt 2) + sawadaKoteraG 0 = 7 / 3 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sawadaKoteraPotential_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [spectralCoord_sawadaKoteraQ_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hs0]; rw [hs]; norm_num
  · rw [spectralCoord_sawadaKoteraQ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_div]
  · simp only [sawadaKoteraF_apply, sawadaKoteraG_apply]
    have hcub : Real.sqrt 2 * Real.sqrt 2 ^ 3 = 4 := by
      calc Real.sqrt 2 * Real.sqrt 2 ^ 3 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hs]; norm_num
    linarith [hs, hcub]

/-- The conjugate cubic potential `V(q) = q₁ q₂ + q₁ q₂² + (1/3) q₁³` paired with `J₂`. -/
noncomputable def sawadaKoteraConjugatePotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q.ofLp 0 * q.ofLp 1 + q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3
theorem sawadaKoteraConjugatePotential_def :
    sawadaKoteraConjugatePotential = fun q : EuclideanSpace ℝ (Fin 2) ↦
      q.ofLp 0 * q.ofLp 1 + q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3 := by rfl
@[simp] theorem sawadaKoteraConjugatePotential_apply (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraConjugatePotential q =
      q.ofLp 0 * q.ofLp 1 + q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3 := by rfl

/-- The equivalent quadratic potential `Ũ_{a,b}(q) = a U(q) + b V(q)` compatible with
`sawadaKoteraMatrix a b`. -/
noncomputable def sawadaKoteraCompatiblePotential (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (a / 2) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) + b * (q.ofLp 0 * q.ofLp 1) +
    a * (q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3) +
    b * (q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3)
theorem sawadaKoteraCompatiblePotential_def (a b : ℝ) :
    sawadaKoteraCompatiblePotential a b = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (a / 2) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) + b * (q.ofLp 0 * q.ofLp 1) +
        a * (q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3) +
        b * (q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3) := by rfl
@[simp] theorem sawadaKoteraCompatiblePotential_apply (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraCompatiblePotential a b q =
      (a / 2) * (q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2) + b * (q.ofLp 0 * q.ofLp 1) +
        a * (q.ofLp 0 ^ 2 * q.ofLp 1 + (1 / 3 : ℝ) * q.ofLp 1 ^ 3) +
        b * (q.ofLp 0 * q.ofLp 1 ^ 2 + (1 / 3 : ℝ) * q.ofLp 0 ^ 3) := by rfl

/-- Decomposition `Ũ_{a,b}(q) = a U(q) + b V(q)`. -/
theorem sawadaKoteraCompatiblePotential_eq_add_mul (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraCompatiblePotential a b q =
      a * sawadaKoteraPotential q + b * sawadaKoteraConjugatePotential q := by
  simp only [sawadaKoteraCompatiblePotential_apply, sawadaKoteraPotential_apply,
    sawadaKoteraConjugatePotential_apply]; ring

/-- The conjugate potential `sawadaKoteraConjugatePotential` is `C²`. -/
theorem contDiff_sawadaKoteraConjugatePotential :
    ContDiff ℝ 2 sawadaKoteraConjugatePotential := by
  rw [sawadaKoteraConjugatePotential_def]
  have h0 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 0) :=
    (skCoordCLM 0).contDiff
  have h1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q.ofLp 1) :=
    (skCoordCLM 1).contDiff
  exact ((h0.mul h1).add (h0.mul (h1.pow 2))).add (contDiff_const.mul (h0.pow 3))

/-- The compatible potential `sawadaKoteraCompatiblePotential a b` is `C²`. -/
theorem contDiff_sawadaKoteraCompatiblePotential (a b : ℝ) :
    ContDiff ℝ 2 (sawadaKoteraCompatiblePotential a b) := by
  rw [show sawadaKoteraCompatiblePotential a b =
      fun q ↦ a * sawadaKoteraPotential q + b * sawadaKoteraConjugatePotential q from
    funext (sawadaKoteraCompatiblePotential_eq_add_mul a b)]
  exact (contDiff_const.mul contDiff_sawadaKoteraPotential).add
    (contDiff_const.mul contDiff_sawadaKoteraConjugatePotential)

/-- Spectral pullback of `sawadaKoteraCompatiblePotential a b`:
`Ũ_{a,b}(Q x) = (a + b) f(x₁) + (a - b) g(x₂)`. -/
theorem spectralPotential_sawadaKoteraCompatiblePotential (a b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spectralPotential sawadaKoteraQ (sawadaKoteraCompatiblePotential a b) x =
      (a + b) * sawadaKoteraF (x.ofLp 0) + (a - b) * sawadaKoteraG (x.ofLp 1) := by
  rw [spectralPotential_apply, sawadaKoteraCompatiblePotential_eq_add_mul,
    ← spectralPotential_apply sawadaKoteraQ sawadaKoteraPotential x,
    spectralPotential_sawadaKoteraPotential, sawadaKoteraConjugatePotential_apply,
    mulVecCLM_sawadaKoteraQ_zero, mulVecCLM_sawadaKoteraQ_one, sk_quad_sub_sq, add_assoc,
    sk_cubic_sum]
  simp only [sawadaKoteraF_apply, sawadaKoteraG_apply]; ring

/-- Separation of `sawadaKoteraCompatiblePotential a b` in spectral coordinates `x = Qᵀ q`. -/
theorem sawadaKoteraCompatiblePotential_eq_separated (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraCompatiblePotential a b q =
      (a + b) * sawadaKoteraF ((spectralCoord sawadaKoteraQ q).ofLp 0) +
        (a - b) * sawadaKoteraG ((spectralCoord sawadaKoteraQ q).ofLp 1) := by
  rw [← spectralPotential_spectralCoord sawadaKoteraQ_mem_orthogonalGroup
    (sawadaKoteraCompatiblePotential a b) q, spectralPotential_sawadaKoteraCompatiblePotential]

private lemma hasFDerivAt_sawadaKoteraConjugatePotential (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt sawadaKoteraConjugatePotential
      (((q.ofLp 0 • skCoordCLM 1 + q.ofLp 1 • skCoordCLM 0) +
          (q.ofLp 0 • ((2 * q.ofLp 1) • skCoordCLM 1) + q.ofLp 1 ^ 2 • skCoordCLM 0)) +
        (q.ofLp 0 ^ 2) • skCoordCLM 0) q := by
  rw [sawadaKoteraConjugatePotential_def]
  have h0 := (skCoordCLM 0).hasFDerivAt (x := q)
  have h1 := (skCoordCLM 1).hasFDerivAt (x := q)
  have h1sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1 ^ 2)
      ((2 * q.ofLp 1) • skCoordCLM 1) q :=
    (h1.pow 2).congr_fderiv (by ext w; simp [skCoordCLM, mul_assoc])
  have h0cub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * y.ofLp 0 ^ 3)
      ((q.ofLp 0 ^ 2) • skCoordCLM 0) q :=
    ((h0.pow 3).const_mul (1 / 3 : ℝ)).congr_fderiv (by ext w; simp [skCoordCLM]; ring)
  exact ((h0.mul h1).add (h0.mul h1sq)).add h0cub

private lemma partialDeriv_sawadaKoteraConjugatePotential_zero (q : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv sawadaKoteraConjugatePotential 0 q = partialDeriv sawadaKoteraPotential 1 q := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_sawadaKoteraConjugatePotential q).fderiv,
    partialDeriv_sawadaKoteraPotential_one]
  simp only [add_apply, smul_apply, skCoordCLM_single_self,
    skCoordCLM_single_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, mul_one]; ring

private lemma partialDeriv_sawadaKoteraConjugatePotential_one (q : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv sawadaKoteraConjugatePotential 1 q = partialDeriv sawadaKoteraPotential 0 q := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_sawadaKoteraConjugatePotential q).fderiv,
    partialDeriv_sawadaKoteraPotential_zero]
  simp only [add_apply, smul_apply, skCoordCLM_single_self,
    skCoordCLM_single_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, mul_zero, mul_one]; ring

/-- Gradient compatibility `∇Ũ_{a,b}(q) = A ∇U(q)` for `A = sawadaKoteraMatrix a b`. -/
theorem gradient_sawadaKoteraCompatiblePotential (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (gradient (sawadaKoteraCompatiblePotential a b) q).ofLp =
      sawadaKoteraMatrix a b *ᵥ (gradient sawadaKoteraPotential q).ofLp := by
  have hU := differentiable_sawadaKoteraPotential q
  have hV : DifferentiableAt ℝ sawadaKoteraConjugatePotential q :=
    (contDiff_sawadaKoteraConjugatePotential.differentiable (by norm_num)) q
  have hfderiv : fderiv ℝ (sawadaKoteraCompatiblePotential a b) q =
      a • fderiv ℝ sawadaKoteraPotential q + b • fderiv ℝ sawadaKoteraConjugatePotential q := by
    rw [show sawadaKoteraCompatiblePotential a b =
        fun y ↦ a * sawadaKoteraPotential y + b * sawadaKoteraConjugatePotential y from
      funext (sawadaKoteraCompatiblePotential_eq_add_mul a b)]
    exact ((hU.hasFDerivAt.const_mul a).add (hV.hasFDerivAt.const_mul b)).fderiv
  ext i
  rw [← partialDeriv_apply, partialDeriv_eq_fderiv, hfderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialDeriv_eq_fderiv, ← partialDeriv_eq_fderiv, mulVec,
    dotProduct, Fin.sum_univ_two, ← partialDeriv_apply, ← partialDeriv_apply]
  fin_cases i <;> dsimp
  · rw [partialDeriv_sawadaKoteraConjugatePotential_zero]
    simp only [sawadaKoteraMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [partialDeriv_sawadaKoteraConjugatePotential_one]
    simp only [sawadaKoteraMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Dynamical equivalence `SameEulerLagrangeEqs (sawadaKoteraMatrix a b) U Ũ_{a,b}` whenever
`sawadaKoteraMatrix a b` is invertible (`a + b ≠ 0` and `a - b ≠ 0`). -/
theorem sameEulerLagrangeEqs_sawadaKotera {a b : ℝ} (hsum : a + b ≠ 0) (hdiff : a - b ≠ 0) :
    SameEulerLagrangeEqs (sawadaKoteraMatrix a b) sawadaKoteraPotential
      (sawadaKoteraCompatiblePotential a b) :=
  (sameEulerLagrangeEqs_iff_grad_eq ((isUnit_det_sawadaKoteraMatrix_iff a b).mpr ⟨hsum, hdiff⟩)
    sawadaKoteraPotential (sawadaKoteraCompatiblePotential a b)).mpr
      (gradient_sawadaKoteraCompatiblePotential a b)

end SpectralSeparation

/-! ### Decoupled equations of motion and conserved first integrals -/

section DynamicsAndIntegrals

private lemma hasDerivAt_fin2_iff {g h : ℝ → EuclideanSpace ℝ (Fin 2)} :
    (∀ t, HasDerivAt g (h t) t) ↔
      (∀ t, HasDerivAt (fun s ↦ (g s).ofLp 0) ((h t).ofLp 0) t) ∧
        (∀ t, HasDerivAt (fun s ↦ (g s).ofLp 1) ((h t).ofLp 1) t) := by
  constructor
  · intro hg
    exact ⟨fun t ↦ (skCoordCLM 0).hasFDerivAt.comp_hasDerivAt t (hg t),
      fun t ↦ (skCoordCLM 1).hasFDerivAt.comp_hasDerivAt t (hg t)⟩
  · rintro ⟨h0, h1⟩ t
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have hrec : ∀ w : EuclideanSpace ℝ (Fin 2), w.ofLp 0 • e0 + w.ofLp 1 • e1 = w := fun w ↦ by
      ext i; fin_cases i <;> simp [e0, e1]
    have hsum := ((h0 t).smul_const e0).fun_add ((h1 t).smul_const e1)
    have hfn : (fun s ↦ (g s).ofLp 0 • e0 + (g s).ofLp 1 • e1) = g := funext fun s ↦ hrec (g s)
    rwa [hfn, hrec (h t)] at hsum

private lemma hasFDerivAt_spectralSawadaKotera (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (spectralPotential sawadaKoteraQ sawadaKoteraPotential)
      ((x.ofLp 0 + Real.sqrt 2 * x.ofLp 0 ^ 2) • skCoordCLM 0 +
        (x.ofLp 1 - Real.sqrt 2 * x.ofLp 1 ^ 2) • skCoordCLM 1) x := by
  rw [show spectralPotential sawadaKoteraQ sawadaKoteraPotential =
      fun y ↦ sawadaKoteraF (y.ofLp 0) + sawadaKoteraG (y.ofLp 1) from
    funext spectralPotential_sawadaKoteraPotential]
  exact ((hasDerivAt_sawadaKoteraF (x.ofLp 0)).comp_hasFDerivAt x
    (skCoordCLM 0).hasFDerivAt).fun_add
      ((hasDerivAt_sawadaKoteraG (x.ofLp 1)).comp_hasFDerivAt x (skCoordCLM 1).hasFDerivAt)

private lemma partialDeriv_spectralSawadaKotera_zero (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv (spectralPotential sawadaKoteraQ sawadaKoteraPotential) 0 x =
      x.ofLp 0 + Real.sqrt 2 * x.ofLp 0 ^ 2 := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_spectralSawadaKotera x).fderiv]
  simp [skCoordCLM_single_self, skCoordCLM_single_ne (by decide : (1 : Fin 2) ≠ 0)]

private lemma partialDeriv_spectralSawadaKotera_one (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv (spectralPotential sawadaKoteraQ sawadaKoteraPotential) 1 x =
      x.ofLp 1 - Real.sqrt 2 * x.ofLp 1 ^ 2 := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_spectralSawadaKotera x).fderiv]
  simp [skCoordCLM_single_self, skCoordCLM_single_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Complete decoupling of the Sawada--Kotera Euler--Lagrange equations in spectral coordinates
`x = Qᵀ q`: `ẍ₁ + x₁ + √2 x₁² = 0` and `ẍ₂ + x₂ - √2 x₂² = 0`. -/
theorem isCanonicalEL_sawadaKoteraPotential_iff
    (q v acc : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCanonicalEL sawadaKoteraPotential q v acc ↔
      (∀ t, HasDerivAt (fun s ↦ (spectralCoord sawadaKoteraQ (q s)).ofLp 0)
        ((spectralCoord sawadaKoteraQ (v t)).ofLp 0) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (spectralCoord sawadaKoteraQ (q s)).ofLp 1)
        ((spectralCoord sawadaKoteraQ (v t)).ofLp 1) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (spectralCoord sawadaKoteraQ (v s)).ofLp 0)
        ((spectralCoord sawadaKoteraQ (acc t)).ofLp 0) t) ∧
      (∀ t, HasDerivAt (fun s ↦ (spectralCoord sawadaKoteraQ (v s)).ofLp 1)
        ((spectralCoord sawadaKoteraQ (acc t)).ofLp 1) t) ∧
      (∀ t, (spectralCoord sawadaKoteraQ (acc t)).ofLp 0 +
        ((spectralCoord sawadaKoteraQ (q t)).ofLp 0 +
          Real.sqrt 2 * ((spectralCoord sawadaKoteraQ (q t)).ofLp 0) ^ 2) = 0) ∧
      (∀ t, (spectralCoord sawadaKoteraQ (acc t)).ofLp 1 +
        ((spectralCoord sawadaKoteraQ (q t)).ofLp 1 -
          Real.sqrt 2 * ((spectralCoord sawadaKoteraQ (q t)).ofLp 1) ^ 2) = 0) := by
  rw [isCanonicalEL_iff_spectral sawadaKoteraQ_mem_orthogonalGroup
    differentiable_sawadaKoteraPotential, isCanonicalEL_iff,
    hasDerivAt_fin2_iff, hasDerivAt_fin2_iff]
  dsimp only [Function.comp_apply]
  simp only [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro heq; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have ht := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) (heq t)
      simpa only [PiLp.add_apply, PiLp.zero_apply, ← partialDeriv_apply,
        partialDeriv_spectralSawadaKotera_zero] using ht
    · have ht := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) (heq t)
      simpa only [PiLp.add_apply, PiLp.zero_apply, ← partialDeriv_apply,
        partialDeriv_spectralSawadaKotera_one] using ht
  · rintro ⟨h0, h1⟩ t; ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simpa only [PiLp.add_apply, PiLp.zero_apply, ← partialDeriv_apply,
        partialDeriv_spectralSawadaKotera_zero] using h0 t
    · simpa only [PiLp.add_apply, PiLp.zero_apply, ← partialDeriv_apply,
        partialDeriv_spectralSawadaKotera_one] using h1 t

/-- Whenever `a + b ≠ 0` and `a - b ≠ 0`, `IsQuadraticEL` for `(sawadaKoteraMatrix a b, Ũ_{a,b})`
is equivalent to `IsCanonicalEL sawadaKoteraPotential`. -/
theorem isQuadraticEL_sawadaKotera_iff {a b : ℝ} (hsum : a + b ≠ 0) (hdiff : a - b ≠ 0)
    (q v acc : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsQuadraticEL (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b) q v acc ↔
      IsCanonicalEL sawadaKoteraPotential q v acc :=
  (isCanonicalEL_iff_isQuadraticEL_of_sameEulerLagrangeEqs
    (sameEulerLagrangeEqs_sawadaKotera hsum hdiff)).symm

/-- First separated spectral coordinate energy `I₁ = (1/2) ẋ₁² + f(x₁)`. -/
noncomputable def sawadaKoteraI1 (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 0) ^ 2 +
    sawadaKoteraF ((spectralCoord sawadaKoteraQ q).ofLp 0)
theorem sawadaKoteraI1_def :
    sawadaKoteraI1 = fun q v : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 0) ^ 2 +
        sawadaKoteraF ((spectralCoord sawadaKoteraQ q).ofLp 0) := by rfl
@[simp] theorem sawadaKoteraI1_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraI1 q v = (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 0) ^ 2 +
      sawadaKoteraF ((spectralCoord sawadaKoteraQ q).ofLp 0) := by rfl

/-- Second separated spectral coordinate energy `I₂ = (1/2) ẋ₂² + g(x₂)`. -/
noncomputable def sawadaKoteraI2 (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 1) ^ 2 +
    sawadaKoteraG ((spectralCoord sawadaKoteraQ q).ofLp 1)
theorem sawadaKoteraI2_def :
    sawadaKoteraI2 = fun q v : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 1) ^ 2 +
        sawadaKoteraG ((spectralCoord sawadaKoteraQ q).ofLp 1) := by rfl
@[simp] theorem sawadaKoteraI2_apply (q v : EuclideanSpace ℝ (Fin 2)) :
    sawadaKoteraI2 q v = (1 / 2 : ℝ) * ((spectralCoord sawadaKoteraQ v).ofLp 1) ^ 2 +
      sawadaKoteraG ((spectralCoord sawadaKoteraQ q).ofLp 1) := by rfl

/-- Canonical energy identity `E = I₁ + I₂`. -/
theorem canonicalEnergy_sawadaKoteraPotential (q v : EuclideanSpace ℝ (Fin 2)) :
    canonicalEnergy sawadaKoteraPotential (q, v) = sawadaKoteraI1 q v + sawadaKoteraI2 q v := by
  rw [canonicalEnergy_spectral sawadaKoteraQ_mem_orthogonalGroup sawadaKoteraPotential q v,
    Fin.sum_univ_two, spectralPotential_sawadaKoteraPotential]
  simp only [sawadaKoteraI1_apply, sawadaKoteraI2_apply]; ring

/-- Quadratic energy identity `Ẽ = (a + b) I₁ + (a - b) I₂`. -/
theorem quadraticEnergy_sawadaKotera (a b : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    quadraticEnergy (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b) (q, v) =
      (a + b) * sawadaKoteraI1 q v + (a - b) * sawadaKoteraI2 q v := by
  rw [quadraticEnergy_spectral sawadaKoteraQ_mem_orthogonalGroup (sawadaKoteraQ_diagonalizes a b)
    (sawadaKoteraCompatiblePotential a b) q v, Fin.sum_univ_two,
    spectralPotential_sawadaKoteraCompatiblePotential]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sawadaKoteraI1_apply,
    sawadaKoteraI2_apply]; ring

/-- Linear combination formula `Ẽ = a E + b (I₁ - I₂)`. -/
theorem quadraticEnergy_sawadaKotera_eq_combo (a b : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    quadraticEnergy (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b) (q, v) =
      a * canonicalEnergy sawadaKoteraPotential (q, v) +
        b * (sawadaKoteraI1 q v - sawadaKoteraI2 q v) := by
  rw [quadraticEnergy_sawadaKotera, canonicalEnergy_sawadaKoteraPotential]; ring

/-- Conservation of the first separated energy `I₁` along canonical trajectories. -/
theorem sawadaKoteraI1_conserved {q v acc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hEL : IsCanonicalEL sawadaKoteraPotential q v acc) (s t : ℝ) :
    sawadaKoteraI1 (q s) (v s) = sawadaKoteraI1 (q t) (v t) := by
  rcases (isCanonicalEL_sawadaKoteraPotential_iff q v acc).mp hEL with
    ⟨hx1, _, hv1, _, heq1, _⟩
  have hd : ∀ r, HasDerivAt (fun u ↦ sawadaKoteraI1 (q u) (v u)) 0 r := fun r ↦ by
    have hkin := ((hv1 r).pow 2).const_mul (1 / 2 : ℝ)
    have hpot := (hasDerivAt_sawadaKoteraF _).comp r (hx1 r)
    have hlin := heq1 r
    exact (hkin.fun_add hpot).congr_deriv
      (by linear_combination (spectralCoord sawadaKoteraQ (v r)).ofLp 0 * hlin)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

/-- Conservation of the second separated energy `I₂` along canonical trajectories. -/
theorem sawadaKoteraI2_conserved {q v acc : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hEL : IsCanonicalEL sawadaKoteraPotential q v acc) (s t : ℝ) :
    sawadaKoteraI2 (q s) (v s) = sawadaKoteraI2 (q t) (v t) := by
  rcases (isCanonicalEL_sawadaKoteraPotential_iff q v acc).mp hEL with
    ⟨_, hx2, _, hv2, _, heq2⟩
  have hd : ∀ r, HasDerivAt (fun u ↦ sawadaKoteraI2 (q u) (v u)) 0 r := fun r ↦ by
    have hkin := ((hv2 r).pow 2).const_mul (1 / 2 : ℝ)
    have hpot := (hasDerivAt_sawadaKoteraG _).comp r (hx2 r)
    have hlin := heq2 r
    exact (hkin.fun_add hpot).congr_deriv
      (by linear_combination (spectralCoord sawadaKoteraQ (v r)).ofLp 1 * hlin)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s t

/-- Conservation of `canonicalEnergy sawadaKoteraPotential` and
`quadraticEnergy (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b)` along
canonical trajectories. -/
theorem sawadaKotera_energies_conserved (a b : ℝ)
    {q v acc : ℝ → EuclideanSpace ℝ (Fin 2)} (hEL : IsCanonicalEL sawadaKoteraPotential q v acc)
    (s t : ℝ) :
    canonicalEnergy sawadaKoteraPotential (q s, v s) =
        canonicalEnergy sawadaKoteraPotential (q t, v t) ∧
      quadraticEnergy (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b)
          (q s, v s) =
        quadraticEnergy (sawadaKoteraMatrix a b) (sawadaKoteraCompatiblePotential a b)
          (q t, v t) := by
  have h1 := sawadaKoteraI1_conserved hEL s t
  have h2 := sawadaKoteraI2_conserved hEL s t
  exact ⟨by
      rw [canonicalEnergy_sawadaKoteraPotential, canonicalEnergy_sawadaKoteraPotential, h1, h2],
    by rw [quadraticEnergy_sawadaKotera, quadraticEnergy_sawadaKotera, h1, h2]⟩

end DynamicsAndIntegrals

/-! ### Joint non-vacuity witness for `full_spectral_separation` -/

section NonVacuityWitness

/-- Joint non-vacuity witness applying `full_spectral_separation` to the two-dimensional
Sawada--Kotera system with `a = 2, b = 1` (eigenvalues `3` and `1`), together with non-gauge
equivalence. -/
theorem sawadaKotera_full_spectral_separation_witness :
    let A := sawadaKoteraMatrix 2 1
    let F := sawadaKoteraSpectralFramework 2 1 (by norm_num)
    A.IsSymm ∧ A ≠ 1 ∧ IsUnit A.det ∧
      F.eigenvalue 0 = 3 ∧ F.eigenvalue 1 = 1 ∧
      (∀ k, Module.finrank ℝ (F.eigenspace k) = 1) ∧
      ContDiff ℝ 2 sawadaKoteraPotential ∧
      ContDiff ℝ 2 (sawadaKoteraCompatiblePotential 2 1) ∧
      SameEulerLagrangeEqs A sawadaKoteraPotential (sawadaKoteraCompatiblePotential 2 1) ∧
      (¬ ∃ G : EuclideanSpace ℝ (Fin 2) → ℝ,
        ∀ q v, quadraticLagrangian A (sawadaKoteraCompatiblePotential 2 1) (q, v) =
          gaugeTransformedLagrangian (canonicalLagrangian sawadaKoteraPotential) G (q, v)) ∧
      (∃ f : Fin 2 → ℝ → ℝ,
        (∀ k, ContDiff ℝ 2 (f k)) ∧
        (∀ x, spectralPotential F.Q sawadaKoteraPotential x = ∑ k, f k (x.ofLp k)) ∧
        (∀ q, sawadaKoteraPotential q = ∑ k, f k ((spectralCoord F.Q q).ofLp k)) ∧
        (∀ x, spectralPotential F.Q (sawadaKoteraCompatiblePotential 2 1) x =
          ∑ k, F.eigenvalue k * f k (x.ofLp k)) ∧
        (∀ q, sawadaKoteraCompatiblePotential 2 1 q =
          ∑ k, F.eigenvalue k * f k ((spectralCoord F.Q q).ofLp k)) ∧
        (∀ q v a, IsCanonicalEL sawadaKoteraPotential q v a ↔ ∀ k,
          (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (q s)).ofLp k)
            ((spectralCoord F.Q (v t)).ofLp k) t) ∧
          (∀ t, HasDerivAt (fun s ↦ (spectralCoord F.Q (v s)).ofLp k)
            ((spectralCoord F.Q (a t)).ofLp k) t) ∧
          (∀ t, (spectralCoord F.Q (a t)).ofLp k +
            deriv (f k) ((spectralCoord F.Q (q t)).ofLp k) = 0)) ∧
        (∀ q v, canonicalEnergy sawadaKoteraPotential (q, v) =
          ∑ k, ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q q).ofLp k))) ∧
        (∀ q v, quadraticEnergy A (sawadaKoteraCompatiblePotential 2 1) (q, v) =
          ∑ k, F.eigenvalue k * ((1 / 2 : ℝ) * ((spectralCoord F.Q v).ofLp k) ^ 2 +
            f k ((spectralCoord F.Q q).ofLp k))) ∧
        (∀ q v a, IsCanonicalEL sawadaKoteraPotential q v a →
          (∀ k s t, (1 / 2 : ℝ) * ((spectralCoord F.Q (v s)).ofLp k) ^ 2 +
              f k ((spectralCoord F.Q (q s)).ofLp k) =
            (1 / 2 : ℝ) * ((spectralCoord F.Q (v t)).ofLp k) ^ 2 +
              f k ((spectralCoord F.Q (q t)).ofLp k)) ∧
          (∀ s t, canonicalEnergy sawadaKoteraPotential (q s, v s) =
              canonicalEnergy sawadaKoteraPotential (q t, v t) ∧
            quadraticEnergy A (sawadaKoteraCompatiblePotential 2 1) (q s, v s) =
              quadraticEnergy A (sawadaKoteraCompatiblePotential 2 1) (q t, v t)))) := by
  let A := sawadaKoteraMatrix 2 1
  let F := sawadaKoteraSpectralFramework 2 1 (by norm_num)
  have hsym := sawadaKoteraMatrix_isSymm 2 1
  have hne := sawadaKoteraMatrix_ne_one_of_ne 2 1 (Or.inl (by norm_num))
  have hdet := (isUnit_det_sawadaKoteraMatrix_iff 2 1).mpr ⟨by norm_num, by norm_num⟩
  have hl0 : F.eigenvalue 0 = 3 := by rw [sawadaKoteraSpectralFramework_eigenvalue_zero]; norm_num
  have hl1 : F.eigenvalue 1 = 1 := by rw [sawadaKoteraSpectralFramework_eigenvalue_one]; norm_num
  have hdim := forall_finrank_eigenspace_sawadaKotera 2 1 (by norm_num)
  have hU := contDiff_sawadaKoteraPotential
  have hUt := contDiff_sawadaKoteraCompatiblePotential 2 1
  have hEq := sameEulerLagrangeEqs_sawadaKotera (a := 2) (b := 1) (by norm_num) (by norm_num)
  have hng := quadraticLagrangian_not_gauge_of_ne_one hsym hne sawadaKoteraPotential
    (sawadaKoteraCompatiblePotential 2 1)
  exact ⟨hsym, hne, hdet, hl0, hl1, hdim, hU, hUt, hEq, hng,
    full_spectral_separation (le_rfl) F hdim hU hUt hEq⟩

end NonVacuityWitness

end Papers.arxiv_2605_15679
