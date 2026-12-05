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

public import Papers.arxiv_2605_15679.HenonHeiles
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hénon--Heiles Commutator Structure, Spectral Coordinates, and Parameter Classification

This module completes the formalization of Section 4.2 of Mattia Scomparin, *Spectral separation
of variables from equivalent Lagrangian systems* (`arXiv:2605.15679v1`), establishing the exact
repaired block-commutator entries `[∂²_{qq} U, A]`, the orthonormal eigenbasis coordinate
expansion of the generalized `n`-dimensional Hénon--Heiles potential, the constant-matrix
commutation classification, and the explicit decoupled structure when `a = 0`.

## Main declarations

* `henonHeilesInitCoord`, `henonHeilesGeneralBlockMatrix`: the isotropic coordinate projection
  `q_{1:n-1}` and general bordered block matrix with upper-left block `B`, border `v`, and scalar
  corner `d`.
* `henonHeiles_commutator_castSucc_castSucc`, `henonHeiles_commutator_castSucc_last`,
  `henonHeiles_commutator_last_castSucc`, `henonHeiles_commutator_last_last`: exact block entries
  of the commutator `[∂²_{qq} U(q), A]`.
* `henonHeilesHessianMatrix_comm_generalBlockMatrix_iff`,
  `henonHeilesHessianMatrix_comm_borderedMatrix_iff`: exact pointwise commutation criteria for
  general symmetric block matrices and for `henonHeilesBorderedMatrix`.
* `exists_orthonormal_henonHeilesDegenerateSubspace`: existence of an orthonormal basis of the
  `(n - 2)`-dimensional degenerate eigenspace `E_d(v₀)` whenever `v₀ ≠ 0`.
* `henonHeiles_eigenbasis_last_coord`, `henonHeiles_eigenbasis_sum_castSucc_sq`,
  `henonHeilesPotential_eigenbasis_expansion`: repaired spectral coordinate relations and
  potential expansion in an orthonormal eigenbasis `(e_1, …, e_m, u_+, u_-)`.
* `henonHeilesEigenbasisMatrix`, `henonHeilesEigenbasisMatrix_mem_orthogonalGroup`,
  `henonHeilesEigenbasisMatrix_diagonalizes`, `spectralPotential_henonHeilesEigenbasisMatrix`,
  `canonicalEnergy_henonHeilesEigenbasisMatrix`:
  the orthogonal eigenbasis matrix `Q ∈ O(m + 2)` diagonalizing `henonHeilesBorderedMatrix` and
  its associated `spectralPotential` and canonical energy.
* `henonHeiles_comm_const_symm_iff_dim2`, `henonHeiles_comm_const_symm_eq_scalar_of_three_le`,
  `henonHeiles_a_eq_zero_hessianMatrix_eq_diagonal`, `henonHeiles_a_eq_zero_diagonal_comm`:
  constant-matrix commutation classification across dimensions and parameter regimes.
* `henonHeilesPotential_a_eq_zero`, `isCanonicalEL_henonHeilesPotential_a_eq_zero_iff`: explicit
  separated potential and decoupled canonical Euler--Lagrange equations when `a = 0`.

## Source correspondence

* Section 4.2 (`sec:HHhigher`), Equations `eq:A_HH`, `eq:commHH`, `eq:mu`, lines 1201--1341, and
  Table `tab:separation-cases`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

private lemma sum_ite_left' {n : ℕ} (i : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ x : Fin n, (if i = x then c else 0) * f x = c * f i := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

private lemma sum_ite_right' {n : ℕ} (j : Fin n) (c : ℝ) (f : Fin n → ℝ) :
    ∑ x : Fin n, f x * (if x = j then c else 0) = f j * c := by
  rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj])
    (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp

private lemma norm_sq_sum_orthonormal {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : Fin n → E} (hu : Orthonormal ℝ u) (c : Fin n → ℝ) :
    ‖∑ i : Fin n, c i • u i‖ ^ 2 = ∑ i : Fin n, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i
    (fun j _ hji ↦ by
      rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu i j]; simp [Ne.symm hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim),
    inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu i i]; simp [pow_two]

section GeneralBlockCommutator

variable {m : ℕ}

/-- Projection extracting the isotropic subvector `q_{1:n-1} ∈ ℝ^{m+1}` from `q ∈ ℝ^{m+2}`. -/
noncomputable def henonHeilesInitCoord (q : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun i ↦ q.ofLp i.castSucc)
theorem henonHeilesInitCoord_def (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesInitCoord q = WithLp.toLp 2 (fun i ↦ q.ofLp i.castSucc) := by rfl
@[simp] theorem henonHeilesInitCoord_apply (q : EuclideanSpace ℝ (Fin (m + 2)))
    (i : Fin (m + 1)) : (henonHeilesInitCoord q).ofLp i = q.ofLp i.castSucc := by rfl

/-- Squared norm of `henonHeilesInitCoord q`. -/
theorem norm_sq_henonHeilesInitCoord (q : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖henonHeilesInitCoord q‖ ^ 2 = ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-- General `(m + 2) × (m + 2)` bordered block matrix with upper-left `(m + 1) × (m + 1)` block
`B`, border vector `v` and `vᵀ`, and lower-right scalar entry `d`. -/
def henonHeilesGeneralBlockMatrix (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun r c ↦
    Fin.lastCases (Fin.lastCases d (fun j ↦ v.ofLp j) c)
      (fun i ↦ Fin.lastCases (v.ofLp i) (fun j ↦ B i j) c) r
theorem henonHeilesGeneralBlockMatrix_def (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) :
    henonHeilesGeneralBlockMatrix B v d =
      Matrix.of fun r c ↦
        Fin.lastCases (Fin.lastCases d (fun j ↦ v.ofLp j) c)
          (fun i ↦ Fin.lastCases (v.ofLp i) (fun j ↦ B i j) c) r := by rfl
@[simp] theorem henonHeilesGeneralBlockMatrix_castSucc_castSucc
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ)
    (i j : Fin (m + 1)) : henonHeilesGeneralBlockMatrix B v d i.castSucc j.castSucc = B i j := by
  simp [henonHeilesGeneralBlockMatrix_def]
@[simp] theorem henonHeilesGeneralBlockMatrix_castSucc_last
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ)
    (i : Fin (m + 1)) :
    henonHeilesGeneralBlockMatrix B v d i.castSucc (Fin.last (m + 1)) = v.ofLp i := by
  simp [henonHeilesGeneralBlockMatrix_def]
@[simp] theorem henonHeilesGeneralBlockMatrix_last_castSucc
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ)
    (j : Fin (m + 1)) :
    henonHeilesGeneralBlockMatrix B v d (Fin.last (m + 1)) j.castSucc = v.ofLp j := by
  simp [henonHeilesGeneralBlockMatrix_def]
@[simp] theorem henonHeilesGeneralBlockMatrix_last_last
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) :
    henonHeilesGeneralBlockMatrix B v d (Fin.last (m + 1)) (Fin.last (m + 1)) = d := by
  simp [henonHeilesGeneralBlockMatrix_def]

/-- `henonHeilesGeneralBlockMatrix B v d` is symmetric if and only if `B` is symmetric. -/
theorem henonHeilesGeneralBlockMatrix_isSymm_iff (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) :
    (henonHeilesGeneralBlockMatrix B v d).IsSymm ↔ B.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrFun (congrFun h i.castSucc) j.castSucc,
    fun hB ↦ Matrix.ext fun r c ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp
  · simp
  · simp
  · simpa using hB.apply i j

/-- `henonHeilesBorderedMatrix d μ v` equals `henonHeilesGeneralBlockMatrix (d • 1) (μ • v) d`. -/
theorem henonHeilesBorderedMatrix_eq_generalBlockMatrix (d μ : ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesBorderedMatrix d μ v = henonHeilesGeneralBlockMatrix (d • 1) (μ • v) d := by
  ext r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c <;>
    simp [Matrix.one_apply]

/-- Upper-left `(i.castSucc, j.castSucc)` entry of `[H(q), A]`: the scalar block `(α + 2 a q_n) I`
commutes identically with every `B`, leaving `2 a (q_i v_j - v_i q_j)`. -/
theorem henonHeiles_commutator_castSucc_castSucc (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) (i j : Fin (m + 1)) :
    (henonHeilesHessianMatrix α β a b q * henonHeilesGeneralBlockMatrix B v d -
        henonHeilesGeneralBlockMatrix B v d * henonHeilesHessianMatrix α β a b q)
        i.castSucc j.castSucc =
      2 * a * (q.ofLp i.castSucc * v.ofLp j - v.ofLp i * q.ofLp j.castSucc) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp only [henonHeilesHessianMatrix_castSucc_castSucc, henonHeilesHessianMatrix_castSucc_last,
    henonHeilesHessianMatrix_last_castSucc, henonHeilesGeneralBlockMatrix_castSucc_castSucc,
    henonHeilesGeneralBlockMatrix_castSucc_last, henonHeilesGeneralBlockMatrix_last_castSucc]
  rw [sum_ite_left', sum_ite_right']; ring

/-- Upper-right `(i.castSucc, last)` entry of `[H(q), A]`. -/
theorem henonHeiles_commutator_castSucc_last (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) (i : Fin (m + 1)) :
    (henonHeilesHessianMatrix α β a b q * henonHeilesGeneralBlockMatrix B v d -
        henonHeilesGeneralBlockMatrix B v d * henonHeilesHessianMatrix α β a b q)
        i.castSucc (Fin.last (m + 1)) =
      (α + 2 * a * q.ofLp (Fin.last (m + 1)) - (β + 6 * b * q.ofLp (Fin.last (m + 1)))) *
          v.ofLp i +
        2 * a * (d * q.ofLp i.castSucc - (B *ᵥ fun k ↦ q.ofLp k.castSucc) i) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp only [henonHeilesHessianMatrix_castSucc_castSucc, henonHeilesHessianMatrix_castSucc_last,
    henonHeilesHessianMatrix_last_last, henonHeilesGeneralBlockMatrix_castSucc_castSucc,
    henonHeilesGeneralBlockMatrix_castSucc_last, henonHeilesGeneralBlockMatrix_last_last]
  rw [sum_ite_left', show ∑ x : Fin (m + 1), B i x * (2 * a * q.ofLp x.castSucc) =
    2 * a * ∑ x : Fin (m + 1), B i x * q.ofLp x.castSucc by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Lower-left `(last, j.castSucc)` entry of `[H(q), A]`. -/
theorem henonHeiles_commutator_last_castSucc (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) (j : Fin (m + 1)) :
    (henonHeilesHessianMatrix α β a b q * henonHeilesGeneralBlockMatrix B v d -
        henonHeilesGeneralBlockMatrix B v d * henonHeilesHessianMatrix α β a b q)
        (Fin.last (m + 1)) j.castSucc =
      (β + 6 * b * q.ofLp (Fin.last (m + 1)) - (α + 2 * a * q.ofLp (Fin.last (m + 1)))) *
          v.ofLp j +
        2 * a * ((Bᵀ *ᵥ fun k ↦ q.ofLp k.castSucc) j - d * q.ofLp j.castSucc) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp only [henonHeilesHessianMatrix_castSucc_castSucc, henonHeilesHessianMatrix_last_castSucc,
    henonHeilesHessianMatrix_last_last, henonHeilesGeneralBlockMatrix_castSucc_castSucc,
    henonHeilesGeneralBlockMatrix_last_castSucc, henonHeilesGeneralBlockMatrix_last_last]
  rw [sum_ite_right', show ∑ x : Fin (m + 1), 2 * a * q.ofLp x.castSucc * B x j =
    2 * a * ∑ x : Fin (m + 1), B x j * q.ofLp x.castSucc by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Lower-right `(last, last)` entry of `[H(q), A]`, which vanishes identically. -/
theorem henonHeiles_commutator_last_last (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) :
    (henonHeilesHessianMatrix α β a b q * henonHeilesGeneralBlockMatrix B v d -
        henonHeilesGeneralBlockMatrix B v d * henonHeilesHessianMatrix α β a b q)
        (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)]
  simp only [henonHeilesHessianMatrix_castSucc_last, henonHeilesHessianMatrix_last_castSucc,
    henonHeilesHessianMatrix_last_last, henonHeilesGeneralBlockMatrix_castSucc_last,
    henonHeilesGeneralBlockMatrix_last_castSucc, henonHeilesGeneralBlockMatrix_last_last]
  rw [show ∑ x : Fin (m + 1), 2 * a * q.ofLp x.castSucc * v.ofLp x =
      ∑ x : Fin (m + 1), v.ofLp x * (2 * a * q.ofLp x.castSucc) from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Pointwise commutation characterization between `henonHeilesHessianMatrix α β a b q` and a
symmetric block matrix `henonHeilesGeneralBlockMatrix B v d`. -/
theorem henonHeilesHessianMatrix_comm_generalBlockMatrix_iff (α β a b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : B.IsSymm) (v : EuclideanSpace ℝ (Fin (m + 1))) (d : ℝ) :
    henonHeilesHessianMatrix α β a b q * henonHeilesGeneralBlockMatrix B v d =
        henonHeilesGeneralBlockMatrix B v d * henonHeilesHessianMatrix α β a b q ↔
      (∀ i j : Fin (m + 1),
          2 * a * (q.ofLp i.castSucc * v.ofLp j - v.ofLp i * q.ofLp j.castSucc) = 0) ∧
        (∀ i : Fin (m + 1),
          (α + 2 * a * q.ofLp (Fin.last (m + 1)) - (β + 6 * b * q.ofLp (Fin.last (m + 1)))) *
              v.ofLp i +
            2 * a * (d * q.ofLp i.castSucc - (B *ᵥ fun k ↦ q.ofLp k.castSucc) i) = 0) := by
  rw [← sub_eq_zero]
  refine ⟨fun hzero ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, fun ⟨hul, hur⟩ ↦ Matrix.ext fun r c ↦ ?_⟩
  · rw [← henonHeiles_commutator_castSucc_castSucc α β a b q B v d i j, hzero]; rfl
  · rw [← henonHeiles_commutator_castSucc_last α β a b q B v d i, hzero]; rfl
  · simp only [Matrix.zero_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · exact henonHeiles_commutator_last_last α β a b q B v d
    · rw [henonHeiles_commutator_last_castSucc, hB.eq]; linarith [hur j]
    · rw [henonHeiles_commutator_castSucc_last]; exact hur i
    · rw [henonHeiles_commutator_castSucc_castSucc]; exact hul i j

/-- Pointwise commutation criterion for `henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q)`:
the `d q_{1:n-1}` terms cancel identically, leaving `(α - β + 2 (a - 3 b) q_n) (μ q_i) = 0`. -/
theorem henonHeilesHessianMatrix_comm_borderedMatrix_iff (α β a b d μ : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesHessianMatrix α β a b q *
          henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q) =
        henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q) *
          henonHeilesHessianMatrix α β a b q ↔
      ∀ i : Fin (m + 1),
        (α - β + 2 * (a - 3 * b) * q.ofLp (Fin.last (m + 1))) * (μ * q.ofLp i.castSucc) = 0 := by
  have hsymm : (d • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, transpose_smul, transpose_one]
  rw [henonHeilesBorderedMatrix_eq_generalBlockMatrix,
    henonHeilesHessianMatrix_comm_generalBlockMatrix_iff α β a b q hsymm]
  have hmulVec : ∀ i : Fin (m + 1),
      ((d • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *ᵥ fun k ↦ q.ofLp k.castSucc) i =
        d * q.ofLp i.castSucc := fun i ↦ by simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨fun ⟨_, hur⟩ i ↦ ?_, fun h ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi := hur i
    simp only [hmulVec, PiLp.smul_apply, smul_eq_mul, henonHeilesInitCoord_apply] at hi; linarith
  · simp only [PiLp.smul_apply, smul_eq_mul, henonHeilesInitCoord_apply]; ring
  · simp only [hmulVec, PiLp.smul_apply, smul_eq_mul, henonHeilesInitCoord_apply]; linarith [h i]

/-- Pointwise commutation criterion phrased directly for
`Optimization.hessianMatrix (henonHeilesPotential α β a b) q`. -/
theorem hessianMatrix_henonHeilesPotential_comm_borderedMatrix_iff (α β a b d μ : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    Optimization.hessianMatrix (henonHeilesPotential α β a b) q *
          henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q) =
        henonHeilesBorderedMatrix d μ (henonHeilesInitCoord q) *
          Optimization.hessianMatrix (henonHeilesPotential α β a b) q ↔
      ∀ i : Fin (m + 1),
        (α - β + 2 * (a - 3 * b) * q.ofLp (Fin.last (m + 1))) * (μ * q.ofLp i.castSucc) = 0 := by
  rw [hessianMatrix_henonHeilesPotential]
  exact henonHeilesHessianMatrix_comm_borderedMatrix_iff α β a b d μ q

end GeneralBlockCommutator

section EigenbasisExpansion

variable {m : ℕ}

/-- Every nonzero reference vector `v₀ ∈ ℝ^{m+1}` admits an `m`-element orthonormal family
spanning `henonHeilesDegenerateSubspace v₀`. -/
theorem exists_orthonormal_henonHeilesDegenerateSubspace
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0) :
    ∃ e : Fin m → EuclideanSpace ℝ (Fin (m + 2)),
      Orthonormal ℝ e ∧ ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀ := by
  have hdim : Module.finrank ℝ (henonHeilesDegenerateSubspace v₀) = m :=
    finrank_henonHeilesDegenerateSubspace hv₀
  let b := stdOrthonormalBasis ℝ (henonHeilesDegenerateSubspace v₀)
  refine ⟨fun k ↦ (b (k.cast hdim.symm) : EuclideanSpace ℝ (Fin (m + 2))), ?_, fun k ↦ (b _).2⟩
  rw [orthonormal_iff_ite]; intro i j
  change inner ℝ (b (i.cast hdim.symm)) (b (j.cast hdim.symm)) = if i = j then 1 else 0
  rw [orthonormal_iff_ite.mp b.orthonormal]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show i.cast hdim.symm ≠ j.cast hdim.symm from
      fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))]

private noncomputable def eigenbasisVec
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1))) :
    Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) :=
  Fin.lastCases (henonHeilesUnitEigenvectorMinus v₀)
    (Fin.lastCases (henonHeilesUnitEigenvectorPlus v₀) e)

private lemma orthonormal_eigenbasisVec
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀) :
    Orthonormal ℝ (eigenbasisVec e v₀) := by
  rw [orthonormal_iff_ite]; intro r c
  refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp [eigenbasisVec, norm_henonHeilesUnitEigenvectorMinus hv₀]
  · simp only [eigenbasisVec, Fin.lastCases_last, Fin.lastCases_castSucc,
      (Fin.castSucc_lt_last j).ne', ↓reduceIte]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Fin.lastCases_last]
      rw [real_inner_comm, inner_henonHeilesUnitEigenvectorPlus_minus]
    · simp only [Fin.lastCases_castSucc]
      rw [real_inner_comm, inner_degenerateSubspace_unitEigenvectorMinus_eq_zero (he_mem k)]
  · simp only [eigenbasisVec, Fin.lastCases_last, Fin.lastCases_castSucc,
      (Fin.castSucc_lt_last i).ne, ↓reduceIte]
    refine Fin.lastCases (by simp only [Fin.lastCases_last]; exact
      inner_henonHeilesUnitEigenvectorPlus_minus v₀) (fun k ↦ by
        simp only [Fin.lastCases_castSucc]
        exact inner_degenerateSubspace_unitEigenvectorMinus_eq_zero (he_mem k)) i
  · simp only [eigenbasisVec, Fin.lastCases_castSucc, Fin.castSucc_inj]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp [norm_henonHeilesUnitEigenvectorPlus hv₀]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, (Fin.castSucc_lt_last l).ne',
        ↓reduceIte]
      rw [real_inner_comm, inner_degenerateSubspace_unitEigenvectorPlus_eq_zero (he_mem l)]
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, (Fin.castSucc_lt_last k).ne,
        ↓reduceIte]
      exact inner_degenerateSubspace_unitEigenvectorPlus_eq_zero (he_mem k)
    · simp [Fin.castSucc_inj, orthonormal_iff_ite.mp he k l]

private lemma borderedMatrix_mulVec_deg (d μ : ℝ) {v₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {w : EuclideanSpace ℝ (Fin (m + 2))} (hw : w ∈ henonHeilesDegenerateSubspace v₀) :
    henonHeilesBorderedMatrix d μ v₀ *ᵥ w.ofLp = d • w.ofLp := by
  rcases (mem_henonHeilesDegenerateSubspace_iff v₀ w).mp hw with ⟨hlast, horth⟩
  ext r; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc (n := m + 1)]
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simp only [henonHeilesBorderedMatrix_last_castSucc, henonHeilesBorderedMatrix_last_last,
      hlast, mul_zero, add_zero]
    rw [show ∑ x : Fin (m + 1), μ * v₀.ofLp x * w.ofLp x.castSucc =
      μ * ∑ x : Fin (m + 1), w.ofLp x.castSucc * v₀.ofLp x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, horth, mul_zero]
  · simp only [henonHeilesBorderedMatrix_castSucc_castSucc,
      henonHeilesBorderedMatrix_castSucc_last, hlast, mul_zero, add_zero]; rw [sum_ite_left']

/-- Exact last coordinate `q_n = (x_+ - x_-) / √2` of a configuration expanded along an
orthonormal eigenbasis `(e, u_+, u_-)`. -/
theorem henonHeiles_eigenbasis_last_coord
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))}
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀)
    {q : EuclideanSpace ℝ (Fin (m + 2))} {x_deg : Fin m → ℝ} {x_plus x_minus : ℝ}
    (hq : q = (∑ k : Fin m, x_deg k • e k) + x_plus • henonHeilesUnitEigenvectorPlus v₀ +
      x_minus • henonHeilesUnitEigenvectorMinus v₀) :
    q.ofLp (Fin.last (m + 1)) = (x_plus - x_minus) / Real.sqrt 2 := by
  have hvnorm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
  subst hq
  have hsum : (∑ k : Fin m, x_deg k • e k).ofLp (Fin.last (m + 1)) = 0 := by
    rw [show (∑ k : Fin m, x_deg k • e k).ofLp (Fin.last (m + 1)) =
      ∑ k : Fin m, x_deg k * (e k).ofLp (Fin.last (m + 1)) by simp]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [(mem_henonHeilesDegenerateSubspace_iff v₀ (e k)).mp (he_mem k) |>.1, mul_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsum, zero_add,
    henonHeilesUnitEigenvectorPlus_def, henonHeilesUnitEigenvectorMinus_def,
    henonHeilesEigenvectorPlus_last, henonHeilesEigenvectorMinus_last]
  field_simp [hvnorm]; ring

/-- Exact isotropic sum-of-squares `∑_{i=1}^{m+1} q_i² = ∑_{k=1}^m x_k² + (x_+ + x_-)² / 2` in an
orthonormal eigenbasis `(e, u_+, u_-)`. -/
theorem henonHeiles_eigenbasis_sum_castSucc_sq
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀)
    {q : EuclideanSpace ℝ (Fin (m + 2))} {x_deg : Fin m → ℝ} {x_plus x_minus : ℝ}
    (hq : q = (∑ k : Fin m, x_deg k • e k) + x_plus • henonHeilesUnitEigenvectorPlus v₀ +
      x_minus • henonHeilesUnitEigenvectorMinus v₀) :
    ∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2 =
      (∑ k : Fin m, (x_deg k) ^ 2) + (x_plus + x_minus) ^ 2 / 2 := by
  let coeff : Fin (m + 2) → ℝ := Fin.lastCases x_minus (Fin.lastCases x_plus x_deg)
  have hq_eq : q = ∑ r : Fin (m + 2), coeff r • eigenbasisVec e v₀ r := by
    rw [hq, Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
    simp [coeff, eigenbasisVec]
  have hpyth : ‖q‖ ^ 2 = (∑ k : Fin m, (x_deg k) ^ 2) + x_plus ^ 2 + x_minus ^ 2 := by
    rw [hq_eq, norm_sq_sum_orthonormal (orthonormal_eigenbasisVec hv₀ he he_mem),
      Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]; simp [coeff]
  have hnorm : ‖q‖ ^ 2 =
      (∑ i : Fin (m + 1), (q.ofLp i.castSucc) ^ 2) + (q.ofLp (Fin.last (m + 1))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := m + 1)]
    simp [Real.norm_eq_abs, sq_abs]
  have hlast_sq : (q.ofLp (Fin.last (m + 1))) ^ 2 = (x_plus - x_minus) ^ 2 / 2 := by
    rw [henonHeiles_eigenbasis_last_coord hv₀ he_mem hq, div_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- Repaired expansion of `henonHeilesPotential α β a b q` in terms of the orthonormal eigenbasis
coordinates `(x_deg, x_plus, x_minus)`. -/
theorem henonHeilesPotential_eigenbasis_expansion (α β a b : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀)
    {q : EuclideanSpace ℝ (Fin (m + 2))} {x_deg : Fin m → ℝ} {x_plus x_minus : ℝ}
    (hq : q = (∑ k : Fin m, x_deg k • e k) + x_plus • henonHeilesUnitEigenvectorPlus v₀ +
      x_minus • henonHeilesUnitEigenvectorMinus v₀) :
    henonHeilesPotential α β a b q =
      (α / 2) * ((∑ k : Fin m, (x_deg k) ^ 2) + (x_plus + x_minus) ^ 2 / 2) +
        (β / 4) * (x_plus - x_minus) ^ 2 +
        a * ((x_plus - x_minus) / Real.sqrt 2) *
          ((∑ k : Fin m, (x_deg k) ^ 2) + (x_plus + x_minus) ^ 2 / 2) +
        b * ((x_plus - x_minus) / Real.sqrt 2) ^ 3 := by
  have hlast_sq : (q.ofLp (Fin.last (m + 1))) ^ 2 = (x_plus - x_minus) ^ 2 / 2 := by
    rw [henonHeiles_eigenbasis_last_coord hv₀ he_mem hq, div_pow, Real.sq_sqrt (by norm_num)]
  rw [henonHeilesPotential_apply, henonHeiles_eigenbasis_sum_castSucc_sq hv₀ he he_mem hq,
    hlast_sq, henonHeiles_eigenbasis_last_coord hv₀ he_mem hq]; ring

/-- The `(m + 2) × (m + 2)` matrix `Q = [e_0, …, e_{m-1}, u_+, u_-]` whose columns are the
orthonormal eigenbasis vectors. -/
noncomputable def henonHeilesEigenbasisMatrix
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  Matrix.of fun r c ↦
    (Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
      (henonHeilesUnitEigenvectorMinus v₀)
      (Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
        (henonHeilesUnitEigenvectorPlus v₀) e) c).ofLp r
theorem henonHeilesEigenbasisMatrix_def
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1))) :
    henonHeilesEigenbasisMatrix e v₀ =
      Matrix.of fun r c ↦
        (Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
          (henonHeilesUnitEigenvectorMinus v₀)
          (Fin.lastCases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (m + 2)))
            (henonHeilesUnitEigenvectorPlus v₀) e) c).ofLp r := by rfl
@[simp] theorem henonHeilesEigenbasisMatrix_castSucc_castSucc
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (r : Fin (m + 2)) (k : Fin m) :
    henonHeilesEigenbasisMatrix e v₀ r k.castSucc.castSucc = (e k).ofLp r := by
  simp [henonHeilesEigenbasisMatrix_def]
@[simp] theorem henonHeilesEigenbasisMatrix_last_castSucc
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (r : Fin (m + 2)) :
    henonHeilesEigenbasisMatrix e v₀ r (Fin.last m).castSucc =
      (henonHeilesUnitEigenvectorPlus v₀).ofLp r := by simp [henonHeilesEigenbasisMatrix_def]
@[simp] theorem henonHeilesEigenbasisMatrix_last
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (r : Fin (m + 2)) :
    henonHeilesEigenbasisMatrix e v₀ r (Fin.last (m + 1)) =
      (henonHeilesUnitEigenvectorMinus v₀).ofLp r := by simp [henonHeilesEigenbasisMatrix_def]

/-- `henonHeilesEigenbasisMatrix e v₀` belongs to the orthogonal group `O(m + 2)`. -/
theorem henonHeilesEigenbasisMatrix_mem_orthogonalGroup
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀) :
    henonHeilesEigenbasisMatrix e v₀ ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have horth := orthonormal_iff_ite.mp (orthonormal_eigenbasisVec hv₀ he he_mem)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← horth i j, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp [henonHeilesEigenbasisMatrix_def, eigenbasisVec, mul_comm]

/-- Orthogonal diagonalization `Qᵀ A Q = diag(d, …, d, d + μ ‖v₀‖, d - μ ‖v₀‖)` of
`henonHeilesBorderedMatrix d μ v₀`. -/
theorem henonHeilesEigenbasisMatrix_diagonalizes (d μ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀) :
    (henonHeilesEigenbasisMatrix e v₀)ᵀ * henonHeilesBorderedMatrix d μ v₀ *
        henonHeilesEigenbasisMatrix e v₀ =
      Matrix.diagonal
        (Fin.lastCases (d - μ * ‖v₀‖) (Fin.lastCases (d + μ * ‖v₀‖) fun _ ↦ d)) := by
  let eig : Fin (m + 2) → ℝ :=
    Fin.lastCases (d - μ * ‖v₀‖) (Fin.lastCases (d + μ * ‖v₀‖) fun _ ↦ d)
  have heig_col : ∀ c : Fin (m + 2),
      henonHeilesBorderedMatrix d μ v₀ *ᵥ (eigenbasisVec e v₀ c).ofLp =
        eig c • (eigenbasisVec e v₀ c).ofLp := fun c ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simpa [eigenbasisVec, eig] using henonHeilesBorderedMatrix_mulVec_unitMinus d μ v₀
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simpa [eigenbasisVec, eig] using henonHeilesBorderedMatrix_mulVec_unitPlus d μ v₀
      · simpa [eigenbasisVec, eig] using borderedMatrix_mulVec_deg d μ (he_mem k)
  have horth := orthonormal_iff_ite.mp (orthonormal_eigenbasisVec hv₀ he he_mem)
  ext r c; rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ s : Fin (m + 2),
      (henonHeilesBorderedMatrix d μ v₀ * henonHeilesEigenbasisMatrix e v₀) s c =
        eig c * (eigenbasisVec e v₀ c).ofLp s := fun s ↦ by
    simpa [henonHeilesEigenbasisMatrix_def, eigenbasisVec, Matrix.mul_apply, mulVec, dotProduct]
      using congrFun (heig_col c) s
  have hrow : ∀ s : Fin (m + 2),
      (henonHeilesEigenbasisMatrix e v₀)ᵀ r s = (eigenbasisVec e v₀ r).ofLp s := fun _ ↦ by
    simp [henonHeilesEigenbasisMatrix_def, eigenbasisVec]
  simp only [hrow, hcol]
  rw [show ∑ s : Fin (m + 2),
      (eigenbasisVec e v₀ r).ofLp s * (eig c * (eigenbasisVec e v₀ c).ofLp s) =
      eig c * inner ℝ (eigenbasisVec e v₀ r) (eigenbasisVec e v₀ c) by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring, horth r c, Matrix.diagonal_apply]
  by_cases hrc : r = c <;> [subst hrc; skip] <;> simp [eig, *]

/-- Action of `mulVecCLM (henonHeilesEigenbasisMatrix e v₀)` on spectral coordinates `x`. -/
theorem mulVecCLM_henonHeilesEigenbasisMatrix
    (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (v₀ : EuclideanSpace ℝ (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 2))) :
    mulVecCLM (henonHeilesEigenbasisMatrix e v₀) x =
      (∑ k : Fin m, x.ofLp k.castSucc.castSucc • e k) +
        x.ofLp (Fin.last m).castSucc • henonHeilesUnitEigenvectorPlus v₀ +
        x.ofLp (Fin.last (m + 1)) • henonHeilesUnitEigenvectorMinus v₀ := by
  ext r
  rw [mulVecCLM_apply_coord, Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
  have hsum : (∑ k : Fin m, x.ofLp k.castSucc.castSucc • e k).ofLp r =
      ∑ k : Fin m, (e k).ofLp r * x.ofLp k.castSucc.castSucc := by simp [mul_comm]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsum,
    henonHeilesEigenbasisMatrix_castSucc_castSucc, henonHeilesEigenbasisMatrix_last_castSucc,
    henonHeilesEigenbasisMatrix_last]; ring

/-- Repaired spectral potential `U(Q x)` of the generalized Hénon--Heiles system in the
orthonormal eigenbasis matrix `Q = henonHeilesEigenbasisMatrix e v₀`. -/
theorem spectralPotential_henonHeilesEigenbasisMatrix (α β a b : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀)
    (x : EuclideanSpace ℝ (Fin (m + 2))) :
    spectralPotential (henonHeilesEigenbasisMatrix e v₀) (henonHeilesPotential α β a b) x =
      (α / 2) *
          ((∑ k : Fin m, (x.ofLp k.castSucc.castSucc) ^ 2) +
            (x.ofLp (Fin.last m).castSucc + x.ofLp (Fin.last (m + 1))) ^ 2 / 2) +
        (β / 4) * (x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) ^ 2 +
        a * ((x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) / Real.sqrt 2) *
          ((∑ k : Fin m, (x.ofLp k.castSucc.castSucc) ^ 2) +
            (x.ofLp (Fin.last m).castSucc + x.ofLp (Fin.last (m + 1))) ^ 2 / 2) +
        b * ((x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) / Real.sqrt 2) ^ 3 := by
  rw [spectralPotential_apply]
  exact henonHeilesPotential_eigenbasis_expansion α β a b hv₀ he he_mem
    (mulVecCLM_henonHeilesEigenbasisMatrix e v₀ x)

/-- Canonical mechanical energy `E(q, v)` of the generalized Hénon--Heiles system expressed in the
orthonormal eigenbasis coordinates `x = Qᵀ q` and `ẋ = Qᵀ v`. -/
theorem canonicalEnergy_henonHeilesEigenbasisMatrix (α β a b : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin (m + 1))} (hv₀ : v₀ ≠ 0)
    {e : Fin m → EuclideanSpace ℝ (Fin (m + 2))} (he : Orthonormal ℝ e)
    (he_mem : ∀ k : Fin m, e k ∈ henonHeilesDegenerateSubspace v₀)
    (q v : EuclideanSpace ℝ (Fin (m + 2))) :
    let Q := henonHeilesEigenbasisMatrix e v₀
    let x := spectralCoord Q q
    let xd := spectralCoord Q v
    canonicalEnergy (henonHeilesPotential α β a b) (q, v) =
      (1 / 2 : ℝ) * ∑ k : Fin m, (xd.ofLp k.castSucc.castSucc) ^ 2 +
        (1 / 2 : ℝ) *
          ((xd.ofLp (Fin.last m).castSucc) ^ 2 + (xd.ofLp (Fin.last (m + 1))) ^ 2) +
        (α / 2) *
            ((∑ k : Fin m, (x.ofLp k.castSucc.castSucc) ^ 2) +
              (x.ofLp (Fin.last m).castSucc + x.ofLp (Fin.last (m + 1))) ^ 2 / 2) +
          (β / 4) * (x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) ^ 2 +
          a * ((x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) / Real.sqrt 2) *
            ((∑ k : Fin m, (x.ofLp k.castSucc.castSucc) ^ 2) +
              (x.ofLp (Fin.last m).castSucc + x.ofLp (Fin.last (m + 1))) ^ 2 / 2) +
          b * ((x.ofLp (Fin.last m).castSucc - x.ofLp (Fin.last (m + 1))) / Real.sqrt 2) ^ 3 := by
  have hQ := henonHeilesEigenbasisMatrix_mem_orthogonalGroup hv₀ he he_mem
  have hv_norm : ‖v‖ ^ 2 =
      (∑ k : Fin m, ((spectralCoord (henonHeilesEigenbasisMatrix e v₀) v).ofLp
        k.castSucc.castSucc) ^ 2) +
        ((spectralCoord (henonHeilesEigenbasisMatrix e v₀) v).ofLp
          (Fin.last m).castSucc) ^ 2 +
        ((spectralCoord (henonHeilesEigenbasisMatrix e v₀) v).ofLp (Fin.last (m + 1))) ^ 2 := by
    have hQv := mulVecCLM_spectralCoord hQ v
    conv_lhs => rw [← hQv]
    rw [norm_sq_mulVecCLM_orthogonal hQ, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]
  rw [canonicalEnergy_apply, hv_norm,
    ← spectralPotential_spectralCoord hQ (henonHeilesPotential α β a b) q,
    spectralPotential_henonHeilesEigenbasisMatrix α β a b hv₀ he he_mem]
  ring

end EigenbasisExpansion

section ConstantCommutation

/-- Classification of constant symmetric `2 × 2` matrices commuting with the classical
two-dimensional Hénon--Heiles Hessian when `a ≠ 0`: non-scalar solutions exist if and only if
`α = β` and `a = 3 * b` (the Sawada--Kotera integrable parameter regime). -/
theorem henonHeiles_comm_const_symm_iff_dim2 {α β a b : ℝ} (ha : a ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    (∀ q : EuclideanSpace ℝ (Fin 2),
        Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β a b) q * A =
          A * Optimization.hessianMatrix (henonHeilesPotential (m := 0) α β a b) q) ↔
      A 0 0 = A 1 1 ∧ (A 0 1 = 0 ∨ (α = β ∧ a = 3 * b)) := by
  let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q ↦ henonHeilesHessianMatrix (m := 0) α β a b q
  have h10 : A 1 0 = A 0 1 := hA.apply 0 1
  have h00 : ∀ q, H q 0 0 = α + 2 * a * q.ofLp 1 := fun q ↦
    henonHeilesHessianMatrix_castSucc_castSucc α β a b q 0 0
  have h01 : ∀ q, H q 0 1 = 2 * a * q.ofLp 0 := fun q ↦
    henonHeilesHessianMatrix_castSucc_last α β a b q 0
  have h10H : ∀ q, H q 1 0 = 2 * a * q.ofLp 0 := fun q ↦
    henonHeilesHessianMatrix_last_castSucc α β a b q 0
  have h11 : ∀ q, H q 1 1 = β + 6 * b * q.ofLp 1 := fun q ↦
    henonHeilesHessianMatrix_last_last α β a b q
  have hEntry : ∀ q : EuclideanSpace ℝ (Fin 2),
      (H q * A) 0 1 - (A * H q) 0 1 =
        (α - β + 2 * (a - 3 * b) * q.ofLp 1) * A 0 1 +
          2 * a * (A 1 1 - A 0 0) * q.ofLp 0 := fun q ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h11]; ring
  constructor
  · intro hcomm
    have hzero : ∀ q : EuclideanSpace ℝ (Fin 2),
        (α - β + 2 * (a - 3 * b) * q.ofLp 1) * A 0 1 +
          2 * a * (A 1 1 - A 0 0) * q.ofLp 0 = 0 := fun q ↦ by
      have hq : H q * A = A * H q := by
        simpa [H, hessianMatrix_henonHeilesPotential] using hcomm q
      linarith [congrFun (congrFun hq 0) 1, hEntry q]
    have h0 : (α - β) * A 0 1 = 0 := by simpa using hzero 0
    have h1 : (α - β + 2 * (a - 3 * b)) * A 0 1 = 0 := by
      simpa using hzero (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have h2 : (α - β) * A 0 1 + 2 * a * (A 1 1 - A 0 0) = 0 := by
      simpa using hzero (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hdiag : A 0 0 = A 1 1 := by
      have hmul : 2 * a * (A 1 1 - A 0 0) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero ha)]
    refine ⟨hdiag, ?_⟩
    by_cases hA01 : A 0 1 = 0
    · exact Or.inl hA01
    · have hαβ : α = β := by linarith [(mul_eq_zero.mp h0).resolve_right hA01]
      have hsub : 2 * (a - 3 * b) * A 0 1 = 0 := by linarith
      have hab : a = 3 * b := by linarith [(mul_eq_zero.mp hsub).resolve_right hA01]
      exact Or.inr ⟨hαβ, hab⟩
  · rintro ⟨hdiag, hcase⟩ q
    rw [hessianMatrix_henonHeilesPotential]; change H q * A = A * H q; ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        h00, h01, h10H, h11, h10, hdiag]
    · ring
    · rcases hcase with hA01 | ⟨rfl, rfl⟩ <;> [rw [hA01]; skip] <;> ring
    · rcases hcase with hA01 | ⟨rfl, rfl⟩ <;> [rw [hA01]; skip] <;> ring
    · ring

/-- In dimension `n = m + 2 ≥ 3` (`1 ≤ m`) with `a ≠ 0`, every constant symmetric matrix commuting
with the Hénon--Heiles Hessian at all configurations is a scalar multiple of the identity. -/
theorem henonHeiles_comm_const_symm_eq_scalar_of_three_le {m : ℕ} (hm : 1 ≤ m)
    {α β a b : ℝ} (ha : a ≠ 0) {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hA : A.IsSymm)
    (hcomm : ∀ q : EuclideanSpace ℝ (Fin (m + 2)),
      Optimization.hessianMatrix (henonHeilesPotential α β a b) q * A =
        A * Optimization.hessianMatrix (henonHeilesPotential α β a b) q) :
    ∃ d : ℝ, A = d • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) := by
  have hcommH : ∀ q : EuclideanSpace ℝ (Fin (m + 2)),
      henonHeilesHessianMatrix α β a b q * A = A * henonHeilesHessianMatrix α β a b q :=
    fun q ↦ by simpa [hessianMatrix_henonHeilesPotential] using hcomm q
  have h2a : (2 : ℝ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hoff : ∀ j : Fin (m + 1), A (Fin.last (m + 1)) j.castSucc = 0 := fun j ↦ by
    have hex : ∃ i : Fin (m + 1), i ≠ j := by
      by_cases hj : j = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
        subst hj; have := congrArg Fin.val h; dsimp at this; omega
      · exact ⟨⟨0, by omega⟩, Ne.symm hj⟩
    rcases hex with ⟨i, hij⟩
    let q : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single i.castSucc (1 : ℝ)
    have hq := congrFun (congrFun (hcommH q) i.castSucc) j.castSucc
    simp only [Matrix.mul_apply] at hq
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)] at hq
    simp only [henonHeilesHessianMatrix_castSucc_castSucc, henonHeilesHessianMatrix_castSucc_last,
      henonHeilesHessianMatrix_last_castSucc] at hq
    rw [sum_ite_left', sum_ite_right'] at hq
    have hqi : q.ofLp i.castSucc = 1 := by simp [q]
    have hqj : q.ofLp j.castSucc = 0 := by
      simp [q, show j.castSucc ≠ i.castSucc from fun h ↦ hij (Fin.castSucc_injective _ h).symm]
    rw [hqi, hqj] at hq
    have hmul : 2 * a * A (Fin.last (m + 1)) j.castSucc = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left h2a
  have hoff' : ∀ i : Fin (m + 1), A i.castSucc (Fin.last (m + 1)) = 0 := fun i ↦ by
    rw [hA.apply (Fin.last (m + 1)) i.castSucc]; exact hoff i
  refine ⟨A (Fin.last (m + 1)) (Fin.last (m + 1)), Matrix.ext fun r c ↦ ?_⟩
  refine Fin.lastCases (Fin.lastCases (by simp)
      (fun j ↦ by simp [hoff j, (Fin.castSucc_lt_last j).ne']) c)
    (fun i ↦ Fin.lastCases (by simp [hoff' i, (Fin.castSucc_lt_last i).ne]) (fun j ↦ ?_) c) r
  let q : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single j.castSucc (1 : ℝ)
  have hq := congrFun (congrFun (hcommH q) i.castSucc) (Fin.last (m + 1))
  simp only [Matrix.mul_apply] at hq
  rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m + 1)] at hq
  simp only [henonHeilesHessianMatrix_castSucc_castSucc, henonHeilesHessianMatrix_castSucc_last,
    henonHeilesHessianMatrix_last_last, hoff', mul_zero, Finset.sum_const_zero] at hq
  have hR : ∑ x : Fin (m + 1), A i.castSucc x.castSucc * (2 * a * q.ofLp x.castSucc) =
      A i.castSucc j.castSucc * (2 * a) := by
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by
      simp [q, show x.castSucc ≠ j.castSucc from fun h ↦ hxj (Fin.castSucc_injective _ h)])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [q]
  rw [hR] at hq
  by_cases hij : i = j
  · subst hij; rw [show q.ofLp i.castSucc = 1 by simp [q]] at hq
    have hmul : 2 * a * (A i.castSucc i.castSucc -
        A (Fin.last (m + 1)) (Fin.last (m + 1))) = 0 := by linarith
    simp [sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2a)]
  · rw [show q.ofLp i.castSucc = 0 by
      simp [q, show i.castSucc ≠ j.castSucc from fun h ↦ hij (Fin.castSucc_injective _ h)]] at hq
    have hzero : A i.castSucc j.castSucc = 0 :=
      (mul_eq_zero.mp (by linarith : 2 * a * A i.castSucc j.castSucc = 0)).resolve_left h2a
    simp [hzero, show i.castSucc ≠ j.castSucc from fun h ↦ hij (Fin.castSucc_injective _ h)]

/-- When `a = 0`, the generalized Hénon--Heiles Hessian is diagonal. -/
theorem henonHeiles_a_eq_zero_hessianMatrix_eq_diagonal {m : ℕ} (α β b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    Optimization.hessianMatrix (henonHeilesPotential α β 0 b) q =
      Matrix.diagonal (Fin.lastCases (β + 6 * b * q.ofLp (Fin.last (m + 1))) fun _ ↦ α) := by
  rw [hessianMatrix_henonHeilesPotential]; ext r c
  refine Fin.lastCases (Fin.lastCases (by simp)
      (fun j ↦ by simp [(Fin.castSucc_lt_last j).ne']) c)
    (fun i ↦ Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne]) (fun j ↦ ?_) c) r
  by_cases hij : i = j <;> [subst hij; skip]
  · simp
  · simp [hij, show i.castSucc ≠ j.castSucc from fun h ↦ hij (Fin.castSucc_injective _ h)]

/-- When `a = 0`, every constant diagonal matrix commutes with the Hénon--Heiles Hessian at all
configurations. -/
theorem henonHeiles_a_eq_zero_diagonal_comm {m : ℕ} (α β b : ℝ) (c : Fin (m + 2) → ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    Optimization.hessianMatrix (henonHeilesPotential α β 0 b) q * Matrix.diagonal c =
      Matrix.diagonal c * Optimization.hessianMatrix (henonHeilesPotential α β 0 b) q := by
  rw [henonHeiles_a_eq_zero_hessianMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]; congr 1; funext k; ring

/-- When `a = 0`, `henonHeilesPotential α β 0 b` splits into `m + 1` independent harmonic
oscillators `(α / 2) q_i²` plus the one-dimensional cubic potential `(β / 2) q_n² + b q_n³`. -/
theorem henonHeilesPotential_a_eq_zero {m : ℕ} (α β b : ℝ)
    (q : EuclideanSpace ℝ (Fin (m + 2))) :
    henonHeilesPotential α β 0 b q =
      (∑ i : Fin (m + 1), (α / 2) * (q.ofLp i.castSucc) ^ 2) +
        ((β / 2) * (q.ofLp (Fin.last (m + 1))) ^ 2 + b * (q.ofLp (Fin.last (m + 1))) ^ 3) := by
  rw [henonHeilesPotential_apply, ← Finset.mul_sum]; ring

/-- When `a = 0`, the canonical Euler--Lagrange system decouples into `m + 1` harmonic oscillator
equations `q̈_i + α q_i = 0` and the anharmonic equation `q̈_n + β q_n + 3 b q_n² = 0`. -/
theorem isCanonicalEL_henonHeilesPotential_a_eq_zero_iff {m : ℕ} (α β b : ℝ)
    (q v acc : ℝ → EuclideanSpace ℝ (Fin (m + 2))) :
    IsCanonicalEL (henonHeilesPotential (m := m) α β 0 b) q v acc ↔
      (∀ t, HasDerivAt q (v t) t) ∧ (∀ t, HasDerivAt v (acc t) t) ∧
        (∀ t (i : Fin (m + 1)), (acc t).ofLp i.castSucc + α * (q t).ofLp i.castSucc = 0) ∧
        (∀ t, (acc t).ofLp (Fin.last (m + 1)) +
          (β * (q t).ofLp (Fin.last (m + 1)) +
            3 * b * ((q t).ofLp (Fin.last (m + 1))) ^ 2) = 0) := by
  rw [isCanonicalEL_iff]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hel ↦
    ⟨fun t i ↦ ?_, fun t ↦ ?_⟩, fun ⟨hcast, hlast⟩ t ↦ ?_⟩
  · have hi : (acc t + gradient (henonHeilesPotential α β 0 b) (q t)).ofLp i.castSucc = 0 := by
      rw [hel t]; rfl
    simpa [PiLp.add_apply, ← partialDeriv_apply, partialDeriv_henonHeilesPotential_castSucc]
      using hi
  · have hlast :
        (acc t + gradient (henonHeilesPotential α β 0 b) (q t)).ofLp (Fin.last (m + 1)) = 0 := by
      rw [hel t]; rfl
    simpa [PiLp.add_apply, ← partialDeriv_apply, partialDeriv_henonHeilesPotential_last]
      using hlast
  · ext r; refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simpa [PiLp.add_apply, ← partialDeriv_apply, partialDeriv_henonHeilesPotential_last]
        using hlast t
    · simpa [PiLp.add_apply, ← partialDeriv_apply, partialDeriv_henonHeilesPotential_castSucc]
        using hcast t i

end ConstantCommutation

end Papers.arxiv_2605_15679
