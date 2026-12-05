module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Orthonormal-Basis Operator Calculus and Truncated Thermometer Gibbs State

This module develops finite-dimensional operator calculus in an orthonormal basis and formalizes
the $K$-level truncated thermometer Hamiltonian, partition function, and Gibbs density state across
all real inverse temperatures $\beta \in \mathbb{R}$ from Joye and Merkli, *The contact temperature
of arbitrary quantum states* (`arXiv:2606.31969v1`).

## Main declarations

- `matrixToCLM`, `matrixToCLM_apply_basis`, `inner_basis_matrixToCLM_basis`, `matrixToCLM_one`,
  `matrixToCLM_mul`, `matrixToCLM_diagonal`, `trace_matrixToCLM`, `tensorProduct_matrixToCLM`,
  `linearIsometryEquiv_eq_matrixToCLM`: continuous linear operators induced by matrices in an
  orthonormal basis, trace and tensor-product compatibility, and unitary matrix representations.
- `truncatedSystemHamiltonian`, `truncatedBathEnergy`, `truncatedBathHamiltonian`,
  `truncatedPartition`, `truncatedPartition_pos`, `truncatedPartition_zero`,
  `truncatedPartition_eq_of_ne_zero`, `truncatedBathGibbs`, `isDensityMatrix_truncatedBathGibbs`,
  `truncatedBathGibbs_eq_gibbsDensity`, `truncatedBathGibbsOp`: truncated thermometer Hamiltonian,
  partition function, and Gibbs state for arbitrary $\beta \in \mathbb{R}$.

## Source correspondence

Corresponds to Subsection 3.2 and Appendix A.2 of
`arXiv:2606.31969v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

namespace Papers.arxiv_2606_31969

/-! ### Section 1: Orthonormal-Basis Operator Calculus -/

section OperatorCalculus

variable {ι ι₁ ι₂ E F : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Continuous linear operator on `E` represented by matrix `M` in orthonormal basis `ψ`. -/
def matrixToCLM (ψ : OrthonormalBasis ι ℂ E) (M : Matrix ι ι ℂ) : E →L[ℂ] E :=
  ∑ i : ι, ∑ j : ι, M i j • InnerProductSpace.rankOne ℂ (ψ i) (ψ j)

/-- Definitional expansion of `matrixToCLM`. -/
theorem matrixToCLM_def (ψ : OrthonormalBasis ι ℂ E) (M : Matrix ι ι ℂ) :
    matrixToCLM ψ M = ∑ i : ι, ∑ j : ι, M i j • InnerProductSpace.rankOne ℂ (ψ i) (ψ j) := by
  rfl

/-- Action of `matrixToCLM ψ M` on a basis vector `ψ k`. -/
theorem matrixToCLM_apply_basis (ψ : OrthonormalBasis ι ℂ E) (M : Matrix ι ι ℂ) (k : ι) :
    matrixToCLM ψ M (ψ k) = ∑ i : ι, M i k • ψ i := by
  classical
  rw [matrixToCLM_def]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
    OrthonormalBasis.inner_eq_ite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Matrix entry recovery `⟪ψ i, matrixToCLM ψ M (ψ j)⟫_ℂ = M i j`. -/
@[simp, grind =]
theorem inner_basis_matrixToCLM_basis (ψ : OrthonormalBasis ι ℂ E) (M : Matrix ι ι ℂ) (i j : ι) :
    ⟪ψ i, matrixToCLM ψ M (ψ j)⟫_ℂ = M i j := by
  classical
  rw [matrixToCLM_apply_basis, inner_sum]
  simp_rw [inner_smul_right, OrthonormalBasis.inner_eq_ite]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- `matrixToCLM` maps the identity matrix to the identity operator. -/
theorem matrixToCLM_one [DecidableEq ι] (ψ : OrthonormalBasis ι ℂ E) :
    matrixToCLM ψ 1 = ContinuousLinearMap.id ℂ E := by
  apply ContinuousLinearMap.coe_injective
  apply ψ.toBasis.ext
  intro k
  change matrixToCLM ψ 1 (ψ k) = ContinuousLinearMap.id ℂ E (ψ k)
  rw [matrixToCLM_apply_basis, ContinuousLinearMap.id_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- `matrixToCLM` preserves matrix multiplication. -/
theorem matrixToCLM_mul (ψ : OrthonormalBasis ι ℂ E) (M₁ M₂ : Matrix ι ι ℂ) :
    matrixToCLM ψ (M₁ * M₂) = matrixToCLM ψ M₁ ∘L matrixToCLM ψ M₂ := by
  apply ContinuousLinearMap.coe_injective
  apply ψ.toBasis.ext
  intro k
  change matrixToCLM ψ (M₁ * M₂) (ψ k) = matrixToCLM ψ M₁ (matrixToCLM ψ M₂ (ψ k))
  rw [matrixToCLM_apply_basis, matrixToCLM_apply_basis, map_sum]
  simp_rw [map_smul, matrixToCLM_apply_basis, Matrix.mul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_comm]

/-- `matrixToCLM` on a diagonal matrix reduces to a single sum of rank-one projections. -/
theorem matrixToCLM_diagonal [DecidableEq ι] (ψ : OrthonormalBasis ι ℂ E) (w : ι → ℂ) :
    matrixToCLM ψ (Matrix.diagonal w) =
      ∑ i : ι, w i • InnerProductSpace.rankOne ℂ (ψ i) (ψ i) := by
  rw [matrixToCLM_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Operator trace of `matrixToCLM ψ M` equals the matrix trace `M.trace`. -/
theorem trace_matrixToCLM (ψ : OrthonormalBasis ι ℂ E) (M : Matrix ι ι ℂ) :
    LinearMap.trace ℂ E (matrixToCLM ψ M).toLinearMap = M.trace := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ ψ]
  simp only [ContinuousLinearMap.coe_coe, inner_basis_matrixToCLM_basis, Matrix.trace,
    Matrix.diag_apply]

/-- Tensor product of `matrixToCLM` operators equals `matrixToCLM` of the Kronecker product. -/
theorem tensorProduct_matrixToCLM [FiniteDimensional ℂ (E ⊗[ℂ] F)]
    (ψ₁ : OrthonormalBasis ι₁ ℂ E) (ψ₂ : OrthonormalBasis ι₂ ℂ F)
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (TensorProduct.map (matrixToCLM ψ₁ A).toLinearMap
      (matrixToCLM ψ₂ B).toLinearMap).toContinuousLinearMap =
      matrixToCLM (ψ₁.tensorProduct ψ₂) (A ⊗ₖ B) := by
  apply ContinuousLinearMap.coe_injective
  apply (ψ₁.tensorProduct ψ₂).toBasis.ext
  rintro ⟨i, j⟩
  rw [OrthonormalBasis.coe_toBasis]
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap']
  rw [matrixToCLM_apply_basis, OrthonormalBasis.tensorProduct_apply, TensorProduct.map_tmul]
  simp only [ContinuousLinearMap.coe_coe, matrixToCLM_apply_basis]
  rw [TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [OrthonormalBasis.tensorProduct_apply]
  simp [Matrix.kroneckerMap_apply]

/-- Every unitary operator `U : E ≃ₗᵢ[ℂ] E` and its inverse are represented in basis `ψ` by a
unitary matrix and its conjugate transpose. -/
theorem linearIsometryEquiv_eq_matrixToCLM [DecidableEq ι] [FiniteDimensional ℂ E]
    (ψ : OrthonormalBasis ι ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    let M : Matrix ι ι ℂ := Matrix.of fun i j ↦ ⟪ψ i, U (ψ j)⟫_ℂ
    U.toContinuousLinearMap = matrixToCLM ψ M ∧
      U.symm.toContinuousLinearMap = matrixToCLM ψ Mᴴ ∧
      M ∈ Matrix.unitaryGroup ι ℂ := by
  intro M
  have hU : U.toContinuousLinearMap = matrixToCLM ψ M := by
    apply ContinuousLinearMap.coe_injective
    apply ψ.toBasis.ext
    intro k
    change U (ψ k) = matrixToCLM ψ M (ψ k)
    rw [matrixToCLM_apply_basis]
    conv_lhs => rw [← ψ.sum_repr' (U (ψ k))]
    simp [M]
  have hUsymm : U.symm.toContinuousLinearMap = matrixToCLM ψ Mᴴ := by
    apply ContinuousLinearMap.coe_injective
    apply ψ.toBasis.ext
    intro k
    change U.symm (ψ k) = matrixToCLM ψ Mᴴ (ψ k)
    rw [matrixToCLM_apply_basis]
    conv_lhs => rw [← ψ.sum_repr' (U.symm (ψ k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply]
    simp only [M, Matrix.of_apply, RCLike.star_def, inner_conj_symm]
    rw [LinearIsometryEquiv.inner_map_eq_flip]
  have hmem : M ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have hcomp : matrixToCLM ψ (Mᴴ * M) = ContinuousLinearMap.id ℂ E := by
      rw [matrixToCLM_mul, ← hU, ← hUsymm]
      ext x
      simp
    have hij := congrArg (fun T : E →L[ℂ] E ↦ ⟪ψ i, T (ψ j)⟫_ℂ) hcomp
    rw [inner_basis_matrixToCLM_basis, ContinuousLinearMap.id_apply,
      OrthonormalBasis.inner_eq_ite] at hij
    simpa [Matrix.one_apply, Matrix.star_eq_conjTranspose] using hij
  exact ⟨hU, hUsymm, hmem⟩

end OperatorCalculus

/-! ### Section 2: Truncated Thermometer Hamiltonian, Partition Function, and Gibbs State -/

section ThermometerSetup

/-- System Hamiltonian
$H_{\mathrm{A}} = \sum_j \varepsilon_j |\psi_j^{\mathrm{A}}\rangle\langle\psi_j^{\mathrm{A}}|$ on
$\mathbb{C}^d$ for the finite-level truncated thermometer model. -/
def truncatedSystemHamiltonian {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  matrixToCLM ψA (Matrix.diagonal fun j ↦ (ε j : ℂ))

/-- Definitional expansion of `truncatedSystemHamiltonian`. -/
theorem truncatedSystemHamiltonian_def {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) :
    truncatedSystemHamiltonian ψA ε = matrixToCLM ψA (Matrix.diagonal fun j ↦ (ε j : ℂ)) := by
  rfl

/-- Eigenvalue action of `truncatedSystemHamiltonian` on system eigenstates. -/
@[simp, grind =]
theorem truncatedSystemHamiltonian_apply {d : ℕ}
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (ε : Fin d → ℝ) (j : Fin d) :
    truncatedSystemHamiltonian ψA ε (ψA j) = (ε j : ℂ) • ψA j := by
  rw [truncatedSystemHamiltonian_def, matrixToCLM_apply_basis, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Truncated thermometer energy level $\eta_k = k / N$. -/
def truncatedBathEnergy (N k : ℕ) : ℝ := (k : ℝ) / (N : ℝ)

/-- Definitional expansion of `truncatedBathEnergy`. -/
theorem truncatedBathEnergy_def (N k : ℕ) :
    truncatedBathEnergy N k = (k : ℝ) / (N : ℝ) := by
  rfl

/-- Evaluation of `truncatedBathEnergy`. -/
@[simp, grind =]
theorem truncatedBathEnergy_apply (N k : ℕ) :
    truncatedBathEnergy N k = (k : ℝ) / (N : ℝ) := by
  rfl

/-- Truncated thermometer Hamiltonian
$H_{\mathrm{B}, K} = \sum_{k=0}^K (k/N) |\psi_k^{\mathrm{B}}\rangle\langle\psi_k^{\mathrm{B}}|$ on
$\mathbb{C}^{K+1}$. -/
def truncatedBathHamiltonian (N K : ℕ) :
    EuclideanSpace ℂ (Fin (K + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (K + 1)) :=
  matrixToCLM (EuclideanSpace.basisFun (Fin (K + 1)) ℂ)
    (Matrix.diagonal fun k : Fin (K + 1) ↦ (truncatedBathEnergy N k : ℂ))

/-- Definitional expansion of `truncatedBathHamiltonian`. -/
theorem truncatedBathHamiltonian_def (N K : ℕ) :
    truncatedBathHamiltonian N K =
      matrixToCLM (EuclideanSpace.basisFun (Fin (K + 1)) ℂ)
        (Matrix.diagonal fun k : Fin (K + 1) ↦ (truncatedBathEnergy N k : ℂ)) := by
  rfl

/-- Eigenvalue action of `truncatedBathHamiltonian` on thermometer basis states. -/
theorem truncatedBathHamiltonian_apply (N K : ℕ) (k : Fin (K + 1)) :
    truncatedBathHamiltonian N K (EuclideanSpace.basisFun (Fin (K + 1)) ℂ k) =
      (truncatedBathEnergy N k : ℂ) • EuclideanSpace.basisFun (Fin (K + 1)) ℂ k := by
  rw [truncatedBathHamiltonian_def, matrixToCLM_apply_basis, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Partition function $Z_{\mathrm{B}, K}(\beta) = \sum_{k=0}^K e^{-\beta k / N}$ of the
$K$-level truncated thermometer. -/
def truncatedPartition (N K : ℕ) (β : ℝ) : ℝ :=
  ∑ k : Fin (K + 1), Real.exp (-β * (k : ℝ) / (N : ℝ))

/-- Definitional expansion of `truncatedPartition`. -/
theorem truncatedPartition_def (N K : ℕ) (β : ℝ) :
    truncatedPartition N K β = ∑ k : Fin (K + 1), Real.exp (-β * (k : ℝ) / (N : ℝ)) := by
  rfl

/-- The truncated partition function is strictly positive for all $\beta \in \mathbb{R}$. -/
theorem truncatedPartition_pos (N K : ℕ) (β : ℝ) : 0 < truncatedPartition N K β := by
  rw [truncatedPartition_def]
  exact Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- At $\beta = 0$, the truncated partition function equals $K + 1$. -/
@[simp, grind =]
theorem truncatedPartition_zero (N K : ℕ) :
    truncatedPartition N K 0 = (K + 1 : ℝ) := by
  simp [truncatedPartition_def]

/-- Closed geometric-series form of `truncatedPartition` for $\beta \neq 0$ and $N > 0$. -/
theorem truncatedPartition_eq_of_ne_zero {N : ℕ} (hN : 0 < N) (K : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    truncatedPartition N K β =
      (1 - Real.exp (-β * (K + 1 : ℝ) / (N : ℝ))) / (1 - Real.exp (-β / (N : ℝ))) := by
  rw [truncatedPartition_def,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.exp (-β * (k : ℝ) / (N : ℝ))) (K + 1)]
  set r : ℝ := Real.exp (-β / (N : ℝ))
  have hr_ne : r ≠ 1 := by
    intro hr1
    have harg : -β / (N : ℝ) = 0 := Real.exp_injective (hr1.trans Real.exp_zero.symm)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact hβ (neg_eq_zero.mp ((div_eq_zero_iff.mp harg).resolve_right hN0))
  have hterm : ∀ k : ℕ, Real.exp (-β * (k : ℝ) / (N : ℝ)) = r ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hr_ne (K + 1)]
  change (Real.exp (-β / (N : ℝ)) ^ (K + 1) - 1) / (Real.exp (-β / (N : ℝ)) - 1) = _
  rw [← Real.exp_nat_mul]
  have hpow : ((K + 1 : ℕ) : ℝ) * (-β / (N : ℝ)) = -β * (K + 1 : ℝ) / (N : ℝ) := by
    push_cast
    ring
  rw [hpow, ← neg_div_neg_eq (Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) - 1)
    (Real.exp (-β / (N : ℝ)) - 1)]
  dsimp only [r]
  ring_nf

/-- Truncated thermometer Gibbs density matrix $\tau_{\beta, K} = e^{-\beta H_{\mathrm{B}, K}} /
Z_{\mathrm{B}, K}(\beta)$ on $\mathbb{C}^{K+1}$, defined for every $\beta \in \mathbb{R}$. -/
def truncatedBathGibbs (N K : ℕ) (β : ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  Matrix.diagonal fun k : Fin (K + 1) ↦
    ((Real.exp (-β * (k : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ)

/-- Definitional expansion of `truncatedBathGibbs`. -/
theorem truncatedBathGibbs_def (N K : ℕ) (β : ℝ) :
    truncatedBathGibbs N K β =
      Matrix.diagonal fun k : Fin (K + 1) ↦
        ((Real.exp (-β * (k : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ) := by
  rfl

/-- Entrywise evaluation of `truncatedBathGibbs`. -/
@[simp, grind =]
theorem truncatedBathGibbs_apply (N K : ℕ) (β : ℝ) (j k : Fin (K + 1)) :
    truncatedBathGibbs N K β j k =
      if j = k then
        ((Real.exp (-β * (j : ℝ) / (N : ℝ)) / truncatedPartition N K β : ℝ) : ℂ)
      else 0 := by
  rw [truncatedBathGibbs_def]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp [hjk]

/-- For every $\beta \in \mathbb{R}$ (including $\beta \le 0$), `truncatedBathGibbs N K β` is a
valid quantum density matrix. -/
theorem isDensityMatrix_truncatedBathGibbs (N K : ℕ) (β : ℝ) :
    (truncatedBathGibbs N K β).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, truncatedBathGibbs_def]
  refine ⟨Matrix.PosSemidef.diagonal fun k ↦ ?_, ?_⟩
  · exact Complex.nonneg_iff.mpr
      ⟨by
        rw [Complex.ofReal_re]
        exact div_nonneg (Real.exp_pos _).le (truncatedPartition_pos N K β).le,
       by rw [Complex.ofReal_im]⟩
  · rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div, ← truncatedPartition_def,
      div_self (truncatedPartition_pos N K β).ne', Complex.ofReal_one]

/-- Compatibility of `truncatedBathGibbs` with `Matrix.gibbsDensity` across all $\beta \in
\mathbb{R}$. -/
theorem truncatedBathGibbs_eq_gibbsDensity (N K : ℕ) (β : ℝ) :
    truncatedBathGibbs N K β =
      Matrix.gibbsDensity
        (Matrix.diagonal fun k : Fin (K + 1) ↦ (truncatedBathEnergy N k : ℂ)) β⁻¹ := by
  by_cases hβ : β = 0
  · subst hβ
    rw [inv_zero, Matrix.gibbsDensity_zero_right, Fintype.card_fin]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [truncatedPartition_zero]
    · simp [hjk]
  · rw [Matrix.gibbsDensity_def, inv_inv]
    have hdiag : -(β • Matrix.diagonal fun k : Fin (K + 1) ↦ (truncatedBathEnergy N k : ℂ)) =
        Matrix.diagonal fun k : Fin (K + 1) ↦ ((-β * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      ext j k
      by_cases hjk : j = k
      · subst hjk
        simp [truncatedBathEnergy_apply]
        ring
      · simp [hjk]
    rw [hdiag]
    open scoped Matrix.Norms.L2Operator in
    have hexp : NormedSpace.exp
        (Matrix.diagonal fun k : Fin (K + 1) ↦ ((-β * (k : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        Matrix.diagonal fun k : Fin (K + 1) ↦
          ((Real.exp (-β * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      rw [Matrix.exp_diagonal]
      congr 1
      ext k
      rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    rw [hexp, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← truncatedPartition_def]
    have hre : RCLike.re ((truncatedPartition N K β : ℝ) : ℂ) = truncatedPartition N K β :=
      Complex.ofReal_re _
    rw [hre]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [Complex.real_smul, div_eq_inv_mul]
    · simp [hjk]

/-- Truncated thermometer Gibbs density operator on $\mathbb{C}^{K+1}$. -/
def truncatedBathGibbsOp (N K : ℕ) (β : ℝ) :
    EuclideanSpace ℂ (Fin (K + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (K + 1)) :=
  matrixToCLM (EuclideanSpace.basisFun (Fin (K + 1)) ℂ) (truncatedBathGibbs N K β)

/-- Definitional expansion of `truncatedBathGibbsOp`. -/
theorem truncatedBathGibbsOp_def (N K : ℕ) (β : ℝ) :
    truncatedBathGibbsOp N K β =
      matrixToCLM (EuclideanSpace.basisFun (Fin (K + 1)) ℂ) (truncatedBathGibbs N K β) := by
  rfl

end ThermometerSetup

end Papers.arxiv_2606_31969

end
