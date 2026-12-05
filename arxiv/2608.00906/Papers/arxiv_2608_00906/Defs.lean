module

/- Source paper attribution (adapted work):
Reza Rajaei, "A Short Note on the SWAP Fidelity", arXiv:2608.00906v1 (submitted 2026-08-02,
updated 2026-08-04), https://arxiv.org/abs/2608.00906v1. Copyright © 2026 Reza Rajaei.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.TensorProduct.Matrix

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# SWAP Operator, Quantum Marginals Couplings, and SWAP Fidelity

This module formalizes the foundational objects of Reza Rajaei, *A Short Note on the SWAP
Fidelity* (`arXiv:2608.00906v1`):

1. **The SWAP operator (`Papers.arxiv_2608_00906.swapOperator`)**: defined on
   `Matrix (m × m) (m × m) 𝕜` via the Kronecker commutation matrix `Matrix.kroneckerComm 𝕜 m m`,
   shown to represent `TensorProduct.comm 𝕜 (m → 𝕜) (m → 𝕜)` in the canonical tensor product basis
   ($|x\rangle \otimes |y\rangle \mapsto |y\rangle \otimes |x\rangle$), to act on vectorized
   product states by swapping factors, and to agree with the explicit `4 × 4` matrix in dimension
   $N = 2$.
2. **Quantum coupling feasible set (`Papers.arxiv_2608_00906.quantumCouplingSet`)**: the set
   $\Gamma^Q(\rho^A, \rho^B) = \{\rho^{AB} \in \Omega_{N^2} \mid \mathrm{Tr}_A(\rho^{AB}) =
   \rho^B,\ \mathrm{Tr}_B(\rho^{AB}) = \rho^A\}$, proved nonempty (via $\rho^A \otimes \rho^B$),
   convex, closed, and compact whenever $\rho^A$ and $\rho^B$ are density matrices.
3. **SWAP fidelity (`Papers.arxiv_2608_00906.swapFidelity`)**: the supremum
   $F_S(\rho^A, \rho^B) = \max_{\rho^{AB} \in \Gamma^Q(\rho^A, \rho^B)} \mathrm{Tr}(S\rho^{AB})$,
   shown to be real-valued on Hermitian matrices, attained at a maximizer in
   $\Gamma^Q(\rho^A, \rho^B)$, and symmetric ($F_S(\rho^A, \rho^B) = F_S(\rho^B, \rho^A)$).

## Main declarations

- `Papers.arxiv_2608_00906.swapOperator`, `Papers.arxiv_2608_00906.swapOperator_def`,
  `Papers.arxiv_2608_00906.swapOperator_apply`,
  `Papers.arxiv_2608_00906.swapOperator_isHermitian`,
  `Papers.arxiv_2608_00906.swapOperator_mul_self`,
  `Papers.arxiv_2608_00906.swapOperator_mulVec_mul`,
  `Papers.arxiv_2608_00906.toMatrix_tensorProduct_comm_eq_swapOperator`,
  `Papers.arxiv_2608_00906.swapOperator_fin_reindex_apply`,
  `Papers.arxiv_2608_00906.swapOperator_fin_two`.
- `Papers.arxiv_2608_00906.quantumCouplingSet`, `Papers.arxiv_2608_00906.quantumCouplingSet_def`,
  `Papers.arxiv_2608_00906.mem_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.kronecker_mem_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.quantumCouplingSet_nonempty`,
  `Papers.arxiv_2608_00906.convex_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.norm_apply_le_one_of_isDensityMatrix`,
  `Papers.arxiv_2608_00906.isClosed_setOf_isDensityMatrix`,
  `Papers.arxiv_2608_00906.isCompact_setOf_isDensityMatrix`,
  `Papers.arxiv_2608_00906.isClosed_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.isCompact_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.swapOperator_conj_mem_quantumCouplingSet_iff`.
- `Papers.arxiv_2608_00906.swapFidelity`, `Papers.arxiv_2608_00906.swapFidelity_def`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul_eq_ofReal_re`,
  `Papers.arxiv_2608_00906.exists_isMaxOn_swapFidelity`,
  `Papers.arxiv_2608_00906.le_swapFidelity_of_mem`,
  `Papers.arxiv_2608_00906.swapFidelity_le_of_forall`,
  `Papers.arxiv_2608_00906.eq_swapFidelity_of_isMaxOn`,
  `Papers.arxiv_2608_00906.isMaxOn_swapObjective_iff_eq_swapFidelity`,
  `Papers.arxiv_2608_00906.exists_mem_quantumCouplingSet_trace_eq_swapFidelity`,
  `Papers.arxiv_2608_00906.swapFidelity_comm`.

## Source correspondence

Corresponds to the Introduction (`main.tex`, lines 39–53) and the
SWAP operator construction in Section *A Few Observations* (lines 80–88).
See `README.md#formalization-notes` for the $N = 1$ boundary note on the Main Theorem.
-/

@[expose] public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2608_00906

open Matrix

/-! ### 1. The SWAP operator -/

section SwapOperator

/-- The SWAP operator $S$ on $(m \times m) \times (m \times m)$ matrices over `𝕜`, defined as the
square Kronecker commutation permutation matrix `Matrix.kroneckerComm 𝕜 m m`. -/
def swapOperator (𝕜 m : Type*) [Semiring 𝕜] [DecidableEq m] :
    Matrix (m × m) (m × m) 𝕜 :=
  kroneckerComm 𝕜 m m

/-- Definitional expansion of `swapOperator`. -/
theorem swapOperator_def (𝕜 m : Type*) [Semiring 𝕜] [DecidableEq m] :
    swapOperator 𝕜 m = kroneckerComm 𝕜 m m := by rfl

/-- Entrywise evaluation of `swapOperator`. -/
@[simp, grind =]
theorem swapOperator_apply {𝕜 m : Type*} [Semiring 𝕜] [DecidableEq m]
    (ij kl : m × m) :
    swapOperator 𝕜 m ij kl = if ij.swap = kl then 1 else 0 := by
  simp [swapOperator_def]

/-- The transpose of `swapOperator` is itself. -/
@[simp, grind =]
theorem swapOperator_transpose (𝕜 m : Type*) [Semiring 𝕜] [DecidableEq m] :
    (swapOperator 𝕜 m)ᵀ = swapOperator 𝕜 m := by
  simp [swapOperator_def]

/-- The conjugate transpose of `swapOperator` is itself. -/
@[simp, grind =]
theorem swapOperator_conjTranspose (𝕜 m : Type*) [Semiring 𝕜] [StarRing 𝕜] [DecidableEq m] :
    (swapOperator 𝕜 m)ᴴ = swapOperator 𝕜 m := by
  simp [swapOperator_def]

/-- `swapOperator` is Hermitian. -/
theorem swapOperator_isHermitian (𝕜 m : Type*) [Semiring 𝕜] [StarRing 𝕜] [DecidableEq m] :
    (swapOperator 𝕜 m).IsHermitian :=
  swapOperator_conjTranspose 𝕜 m

/-- `swapOperator` is an involution: $S^2 = I$. -/
@[simp, grind =]
theorem swapOperator_mul_self (𝕜 m : Type*) [Semiring 𝕜] [Fintype m] [DecidableEq m] :
    swapOperator 𝕜 m * swapOperator 𝕜 m = 1 := by
  simp [swapOperator_def]

/-- `swapOperator` is invertible over any semiring. -/
theorem isUnit_swapOperator (𝕜 m : Type*) [Semiring 𝕜] [Fintype m] [DecidableEq m] :
    IsUnit (swapOperator 𝕜 m) :=
  ⟨⟨swapOperator 𝕜 m, swapOperator 𝕜 m, swapOperator_mul_self 𝕜 m,
    swapOperator_mul_self 𝕜 m⟩, rfl⟩

/-- Conjugating a matrix on `m × m` by `swapOperator` swaps both row and column factors. -/
theorem swapOperator_mul_mul_swapOperator {𝕜 m : Type*} [Semiring 𝕜] [Fintype m] [DecidableEq m]
    (M : Matrix (m × m) (m × m) 𝕜) :
    swapOperator 𝕜 m * M * swapOperator 𝕜 m = M.submatrix Prod.swap Prod.swap := by
  simpa [swapOperator_def] using kroneckerComm_mul_mul_kroneckerComm M

/-- Conjugating a square matrix on `m × m` by `swapOperator` preserves its determinant. -/
theorem det_swapOperator_mul_mul_swapOperator {𝕜 m : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m]
    (M : Matrix (m × m) (m × m) 𝕜) :
    (swapOperator 𝕜 m * M * swapOperator 𝕜 m).det = M.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, swapOperator_mul_self, det_one, one_mul]

/-- Acting on a product state vector $|x\rangle \otimes |y\rangle$ by `swapOperator`
produces $|y\rangle \otimes |x\rangle$. -/
theorem swapOperator_mulVec_mul {𝕜 m : Type*} [CommSemiring 𝕜] [Fintype m] [DecidableEq m]
    (x y : m → 𝕜) :
    swapOperator 𝕜 m *ᵥ (fun p : m × m ↦ x p.1 * y p.2) = fun p : m × m ↦ y p.1 * x p.2 := by
  rw [swapOperator_def, mulVec_kroneckerComm]
  ext ⟨a, b⟩
  simp [mul_comm]

/-- In the tensor-product standard basis on `(m → 𝕜) ⊗[𝕜] (m → 𝕜)`, the matrix of the
coordinate-free SWAP isomorphism `TensorProduct.comm 𝕜 (m → 𝕜) (m → 𝕜)` equals
`swapOperator 𝕜 m`. -/
theorem toMatrix_tensorProduct_comm_eq_swapOperator {𝕜 m : Type*} [CommRing 𝕜] [Fintype m]
    [DecidableEq m] :
    let b := Pi.basisFun 𝕜 m
    LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
        (TensorProduct.comm 𝕜 (m → 𝕜) (m → 𝕜)).toLinearMap =
      swapOperator 𝕜 m := by
  intro b
  rw [TensorProduct.toMatrix_comm b b]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.one_apply, Prod.swap]

/-- Reindexing `swapOperator 𝕜 (Fin N)` along `finProdFinEquiv` yields $1$ at
`(finProdFinEquiv (a, b), finProdFinEquiv (c, d))` if and only if $(b, a) = (c, d)$, and $0$
otherwise. -/
theorem swapOperator_fin_reindex_apply {𝕜 : Type*} [Semiring 𝕜] (N : ℕ) (a b c d : Fin N) :
    (swapOperator 𝕜 (Fin N)).reindex finProdFinEquiv finProdFinEquiv
        (finProdFinEquiv (a, b)) (finProdFinEquiv (c, d)) =
      if (b, a) = (c, d) then 1 else 0 := by
  simp [reindex_apply, Prod.swap]

/-- Explicit $4 \times 4$ matrix representation of `swapOperator 𝕜 (Fin 2)` under
`finProdFinEquiv`. -/
theorem swapOperator_fin_two (𝕜 : Type*) [Semiring 𝕜] :
    (swapOperator 𝕜 (Fin 2)).reindex finProdFinEquiv finProdFinEquiv =
      Matrix.of fun i j : Fin 4 ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then
          (1 : 𝕜)
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reindex_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

end SwapOperator

/-! ### 2. Density-matrix compactness and the quantum coupling set $\Gamma^Q$ -/

section QuantumCouplingSet

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every entry of a density matrix over an `RCLike` field has norm at most $1$. -/
theorem norm_apply_le_one_of_isDensityMatrix {n : Type*} [Fintype n] {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (a b : n) : ‖ρ a b‖ ≤ 1 := by
  have hdiag_nn : ∀ i : n, 0 ≤ RCLike.re (ρ i i) := fun i ↦
    (RCLike.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1
  have hdiag_im : ∀ i : n, RCLike.im (ρ i i) = 0 := fun i ↦
    (RCLike.nonneg_iff.mp hρ.posSemidef.diag_nonneg).2
  have hre_sum : ∑ i : n, RCLike.re (ρ i i) = 1 := by
    have htr := congrArg RCLike.re hρ.trace
    simpa [Matrix.trace, Matrix.diag_apply, map_sum, RCLike.one_re] using htr
  have hdiag_le : ∀ i : n, ‖ρ i i‖ ≤ 1 := fun i ↦ by
    have hle : RCLike.re (ρ i i) ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hdiag_nn j) (Finset.mem_univ i)).trans_eq hre_sum
    have hcoe : ((RCLike.re (ρ i i) : ℝ) : 𝕜) = ρ i i := by
      have hconj : starRingEnd 𝕜 (ρ i i) = ρ i i := RCLike.conj_eq_iff_im.mpr (hdiag_im i)
      exact RCLike.conj_eq_iff_re.mp hconj
    have hnorm : ‖ρ i i‖ = RCLike.re (ρ i i) := by
      calc
        ‖ρ i i‖ = ‖((RCLike.re (ρ i i) : ℝ) : 𝕜)‖ := by rw [hcoe]
        _ = RCLike.re (ρ i i) := RCLike.norm_of_nonneg (hdiag_nn i)
    exact hnorm.le.trans hle
  exact hρ.posSemidef.norm_le_of_norm_apply_self_le hdiag_le a b

/-- The set of `n × n` positive semidefinite matrices over an `RCLike` field is closed. -/
theorem isClosed_setOf_posSemidef (n : Type*) [Finite n] :
    IsClosed {M : Matrix n n 𝕜 | M.PosSemidef} := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have h_eq : {M : Matrix n n 𝕜 | M.PosSemidef} =
      {M : Matrix n n 𝕜 | M.IsHermitian} ∩
        ⋂ x : n → 𝕜, {M : Matrix n n 𝕜 | 0 ≤ star x ⬝ᵥ M *ᵥ x} := by
    ext M
    simp [Matrix.posSemidef_iff_dotProduct_mulVec]
  rw [h_eq]
  refine IsClosed.inter ?_ (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  · have hq : {M : Matrix n n 𝕜 | 0 ≤ star x ⬝ᵥ M *ᵥ x} =
        {M : Matrix n n 𝕜 | 0 ≤ RCLike.re (star x ⬝ᵥ M *ᵥ x)} ∩
          {M : Matrix n n 𝕜 | RCLike.im (star x ⬝ᵥ M *ᵥ x) = 0} := by
      ext M
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        RCLike.nonneg_iff]
    rw [hq]
    have hcont : Continuous fun M : Matrix n n 𝕜 ↦ star x ⬝ᵥ M *ᵥ x :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact (isClosed_Ici.preimage (RCLike.continuous_re.comp hcont)).inter
      (isClosed_singleton.preimage (RCLike.continuous_im.comp hcont))

/-- The set of `n × n` density matrices over an `RCLike` field is closed. -/
theorem isClosed_setOf_isDensityMatrix (n : Type*) [Fintype n] :
    IsClosed {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} := by
  have h_eq : {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} =
      {ρ : Matrix n n 𝕜 | ρ.PosSemidef} ∩ {ρ : Matrix n n 𝕜 | ρ.trace = 1} := by
    ext ρ
    exact isDensityMatrix_iff
  rw [h_eq]
  exact (isClosed_setOf_posSemidef n).inter
    (isClosed_singleton.preimage continuous_id.matrix_trace)

/-- The set of `n × n` density matrices over an `RCLike` field is compact. -/
theorem isCompact_setOf_isDensityMatrix (n : Type*) [Fintype n] :
    IsCompact {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} := by
  let box : Set (Matrix n n 𝕜) :=
    Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦ Metric.closedBall (0 : 𝕜) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : 𝕜) 1
  refine hbox.of_isClosed_subset (isClosed_setOf_isDensityMatrix n) fun ρ hρ i _ j _ ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_apply_le_one_of_isDensityMatrix hρ i j

variable {m : Type*} [Fintype m]

/-- The quantum coupling set $\Gamma^Q(\rho^A, \rho^B)$ consisting of all bipartite density
matrices $\rho^{AB}$ on `m × m` with $\mathrm{Tr}_A(\rho^{AB}) = \rho^B$ (`partialTraceLeft`)
and $\mathrm{Tr}_B(\rho^{AB}) = \rho^A$ (`partialTraceRight`). -/
def quantumCouplingSet (ρA ρB : Matrix m m 𝕜) : Set (Matrix (m × m) (m × m) 𝕜) :=
  {ρAB | ρAB.IsDensityMatrix ∧ ρAB.partialTraceLeft = ρB ∧ ρAB.partialTraceRight = ρA}

/-- Definitional expansion of `quantumCouplingSet`. -/
theorem quantumCouplingSet_def (ρA ρB : Matrix m m 𝕜) :
    quantumCouplingSet ρA ρB =
      {ρAB | ρAB.IsDensityMatrix ∧ ρAB.partialTraceLeft = ρB ∧ ρAB.partialTraceRight = ρA} := by
  rfl

/-- Membership characterization for `quantumCouplingSet`. -/
@[simp, grind =]
theorem mem_quantumCouplingSet (ρA ρB : Matrix m m 𝕜) (ρAB : Matrix (m × m) (m × m) 𝕜) :
    ρAB ∈ quantumCouplingSet ρA ρB ↔
      ρAB.IsDensityMatrix ∧ ρAB.partialTraceLeft = ρB ∧ ρAB.partialTraceRight = ρA := by
  rfl

/-- The product state $\rho^A \otimes \rho^B$ belongs to $\Gamma^Q(\rho^A, \rho^B)$ whenever
$\rho^A$ and $\rho^B$ are density matrices. -/
theorem kronecker_mem_quantumCouplingSet {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    ρA ⊗ₖ ρB ∈ quantumCouplingSet ρA ρB := by
  rw [mem_quantumCouplingSet]
  refine ⟨isDensityMatrix_iff.mpr ⟨hA.posSemidef.kronecker hB.posSemidef, ?_⟩, ?_, ?_⟩
  · rw [trace_kronecker, hA.trace, hB.trace, mul_one]
  · rw [partialTraceLeft_kronecker, hA.trace, one_smul]
  · rw [partialTraceRight_kronecker, hB.trace, one_smul]

/-- Whenever $\rho^A$ and $\rho^B$ are density matrices, $\Gamma^Q(\rho^A, \rho^B)$ is
nonempty. -/
theorem quantumCouplingSet_nonempty {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    (quantumCouplingSet ρA ρB).Nonempty :=
  ⟨ρA ⊗ₖ ρB, kronecker_mem_quantumCouplingSet hA hB⟩

/-- Every element of $\Gamma^Q(\rho^A, \rho^B)$ is a density matrix. -/
theorem isDensityMatrix_of_mem_quantumCouplingSet {ρA ρB : Matrix m m 𝕜}
    {ρAB : Matrix (m × m) (m × m) 𝕜} (h : ρAB ∈ quantumCouplingSet ρA ρB) :
    ρAB.IsDensityMatrix :=
  (mem_quantumCouplingSet ρA ρB ρAB).mp h |>.1

/-- The quantum coupling set $\Gamma^Q(\rho^A, \rho^B)$ is convex over $\mathbb{R}$. -/
theorem convex_quantumCouplingSet (ρA ρB : Matrix m m 𝕜) :
    Convex ℝ (quantumCouplingSet ρA ρB) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  obtain ⟨hD₁, hL₁, hR₁⟩ := (mem_quantumCouplingSet ρA ρB M₁).mp hM₁
  obtain ⟨hD₂, hL₂, hR₂⟩ := (mem_quantumCouplingSet ρA ρB M₂).mp hM₂
  refine ⟨convex_setOf_isDensityMatrix hD₁ hD₂ ha hb hab, ?_, ?_⟩
  · rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_smul, hL₁, hL₂, ← add_smul,
      hab, one_smul]
  · rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_smul, hR₁, hR₂,
      ← add_smul, hab, one_smul]

private theorem continuous_partialTraceLeft (n p : Type*) [Fintype n] :
    Continuous (partialTraceLeft (R := 𝕜) (m := n) (n := p)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [partialTraceLeft_apply]
  fun_prop

private theorem continuous_partialTraceRight (n p : Type*) [Fintype p] :
    Continuous (partialTraceRight (R := 𝕜) (m := n) (n := p)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [partialTraceRight_apply]
  fun_prop

/-- The quantum coupling set $\Gamma^Q(\rho^A, \rho^B)$ is closed. -/
theorem isClosed_quantumCouplingSet (ρA ρB : Matrix m m 𝕜) :
    IsClosed (quantumCouplingSet ρA ρB) := by
  have h_eq : quantumCouplingSet ρA ρB =
      {ρAB : Matrix (m × m) (m × m) 𝕜 | ρAB.IsDensityMatrix} ∩
        ({ρAB | ρAB.partialTraceLeft = ρB} ∩ {ρAB | ρAB.partialTraceRight = ρA}) := by
    ext ρAB
    simp
  rw [h_eq]
  refine (isClosed_setOf_isDensityMatrix (m × m)).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_singleton.preimage (continuous_partialTraceLeft (𝕜 := 𝕜) m m)
  · exact isClosed_singleton.preimage (continuous_partialTraceRight (𝕜 := 𝕜) m m)

/-- The quantum coupling set $\Gamma^Q(\rho^A, \rho^B)$ is compact. -/
theorem isCompact_quantumCouplingSet (ρA ρB : Matrix m m 𝕜) :
    IsCompact (quantumCouplingSet ρA ρB) :=
  (isCompact_setOf_isDensityMatrix (m × m)).of_isClosed_subset
    (isClosed_quantumCouplingSet ρA ρB) fun _ h ↦ h.1

variable [DecidableEq m]

/-- Conjugating a matrix on `m × m` by `swapOperator` exchanges its left and right partial
traces. -/
@[simp]
theorem partialTraceLeft_swapOperator_conj (M : Matrix (m × m) (m × m) 𝕜) :
    (swapOperator 𝕜 m * M * swapOperator 𝕜 m).partialTraceLeft = M.partialTraceRight := by
  rw [swapOperator_mul_mul_swapOperator]
  ext i j
  simp [partialTraceLeft_apply, partialTraceRight_apply]

/-- Conjugating a matrix on `m × m` by `swapOperator` exchanges its right and left partial
traces. -/
@[simp]
theorem partialTraceRight_swapOperator_conj (M : Matrix (m × m) (m × m) 𝕜) :
    (swapOperator 𝕜 m * M * swapOperator 𝕜 m).partialTraceRight = M.partialTraceLeft := by
  rw [swapOperator_mul_mul_swapOperator]
  ext i j
  simp [partialTraceLeft_apply, partialTraceRight_apply]

/-- Conjugating by `swapOperator` maps $\Gamma^Q(\rho^A, \rho^B)$ bijectively onto
$\Gamma^Q(\rho^B, \rho^A)$. -/
theorem swapOperator_conj_mem_quantumCouplingSet_iff {ρA ρB : Matrix m m 𝕜}
    (M : Matrix (m × m) (m × m) 𝕜) :
    swapOperator 𝕜 m * M * swapOperator 𝕜 m ∈ quantumCouplingSet ρB ρA ↔
      M ∈ quantumCouplingSet ρA ρB := by
  have hS : (swapOperator 𝕜 m)ᴴ * swapOperator 𝕜 m = 1 := by
    rw [swapOperator_conjTranspose, swapOperator_mul_self]
  simp only [mem_quantumCouplingSet, partialTraceLeft_swapOperator_conj,
    partialTraceRight_swapOperator_conj]
  have hD : (swapOperator 𝕜 m * M * swapOperator 𝕜 m).IsDensityMatrix ↔ M.IsDensityMatrix := by
    nth_rw 2 [← swapOperator_conjTranspose 𝕜 m]
    exact isDensityMatrix_conj_iff_of_conjTranspose_mul_self hS
  rw [hD, and_congr_right_iff]
  intro _
  exact and_comm

end QuantumCouplingSet

/-! ### 3. SWAP fidelity, attainment, and symmetry -/

section SwapFidelity

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The SWAP fidelity $F_S(\rho^A, \rho^B) = \max_{\rho^{AB} \in \Gamma^Q(\rho^A, \rho^B)}
\mathrm{Tr}(S\rho^{AB})$. -/
noncomputable def swapFidelity (ρA ρB : Matrix m m 𝕜) : ℝ :=
  sSup ((fun ρAB ↦ RCLike.re (swapOperator 𝕜 m * ρAB).trace) '' quantumCouplingSet ρA ρB)

/-- Definitional expansion of `swapFidelity`. -/
theorem swapFidelity_def (ρA ρB : Matrix m m 𝕜) :
    swapFidelity ρA ρB =
      sSup ((fun ρAB ↦ RCLike.re (swapOperator 𝕜 m * ρAB).trace) '' quantumCouplingSet ρA ρB) := by
  rfl

/-- For any Hermitian matrix $M$ on `m × m`, $\mathrm{Tr}(S M)$ is real, equal to the coercion of
its real part. -/
theorem trace_swapOperator_mul_eq_ofReal_re {M : Matrix (m × m) (m × m) 𝕜}
    (hM : M.IsHermitian) :
    (swapOperator 𝕜 m * M).trace = ((RCLike.re (swapOperator 𝕜 m * M).trace : ℝ) : 𝕜) := by
  refine (RCLike.conj_eq_iff_re.mp ?_).symm
  rw [← RCLike.star_def, ← trace_conjTranspose, conjTranspose_mul, hM.eq,
    swapOperator_conjTranspose, trace_mul_comm]

/-- Conjugating $M$ by `swapOperator` preserves $\mathrm{Tr}(S M)$. -/
@[simp]
theorem trace_swapOperator_mul_conj_swapOperator (M : Matrix (m × m) (m × m) 𝕜) :
    (swapOperator 𝕜 m * (swapOperator 𝕜 m * M * swapOperator 𝕜 m)).trace =
      (swapOperator 𝕜 m * M).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, swapOperator_mul_self, one_mul, trace_mul_comm]

private theorem continuous_re_trace_swapOperator_mul :
    Continuous fun M : Matrix (m × m) (m × m) 𝕜 ↦ RCLike.re (swapOperator 𝕜 m * M).trace := by
  refine RCLike.continuous_re.comp ?_
  exact (continuous_const.matrix_mul continuous_id).matrix_trace

/-- Whenever $\rho^A$ and $\rho^B$ are density matrices, the SWAP fidelity objective attains its
maximum on $\Gamma^Q(\rho^A, \rho^B)$. -/
theorem exists_isMaxOn_swapFidelity {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    ∃ ρAB ∈ quantumCouplingSet ρA ρB,
      IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) (quantumCouplingSet ρA ρB) ρAB :=
  (isCompact_quantumCouplingSet ρA ρB).exists_isMaxOn (quantumCouplingSet_nonempty hA hB)
    continuous_re_trace_swapOperator_mul.continuousOn

/-- Every feasible coupling $\rho^{AB} \in \Gamma^Q(\rho^A, \rho^B)$ satisfies
$\mathrm{Re}\,\mathrm{Tr}(S\rho^{AB}) \le F_S(\rho^A, \rho^B)$. -/
theorem le_swapFidelity_of_mem {ρA ρB : Matrix m m 𝕜} {ρAB : Matrix (m × m) (m × m) 𝕜}
    (hmem : ρAB ∈ quantumCouplingSet ρA ρB) :
    RCLike.re (swapOperator 𝕜 m * ρAB).trace ≤ swapFidelity ρA ρB := by
  rw [swapFidelity_def]
  have hbdd : BddAbove
      ((fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) '' quantumCouplingSet ρA ρB) :=
    ((isCompact_quantumCouplingSet ρA ρB).image continuous_re_trace_swapOperator_mul).bddAbove
  exact le_csSup hbdd (Set.mem_image_of_mem _ hmem)

/-- If $\mathrm{Re}\,\mathrm{Tr}(S\rho^{AB}) \le c$ for all $\rho^{AB} \in \Gamma^Q(\rho^A, \rho^B)$
with $\rho^A, \rho^B$ density matrices, then $F_S(\rho^A, \rho^B) \le c$. -/
theorem swapFidelity_le_of_forall {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) {c : ℝ}
    (hc : ∀ ρAB ∈ quantumCouplingSet ρA ρB, RCLike.re (swapOperator 𝕜 m * ρAB).trace ≤ c) :
    swapFidelity ρA ρB ≤ c := by
  rw [swapFidelity_def]
  refine csSup_le ((quantumCouplingSet_nonempty hA hB).image _) ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hc M hM

/-- Any `IsMaxOn` maximizer of $\mathrm{Re}\,\mathrm{Tr}(S \cdot)$ on $\Gamma^Q(\rho^A, \rho^B)$
attains `swapFidelity ρA ρB`. -/
theorem eq_swapFidelity_of_isMaxOn {ρA ρB : Matrix m m 𝕜} {ρAB : Matrix (m × m) (m × m) 𝕜}
    (hmem : ρAB ∈ quantumCouplingSet ρA ρB)
    (hmax : IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace)
      (quantumCouplingSet ρA ρB) ρAB) :
    RCLike.re (swapOperator 𝕜 m * ρAB).trace = swapFidelity ρA ρB := by
  refine le_antisymm (le_swapFidelity_of_mem hmem) ?_
  have hne : (quantumCouplingSet ρA ρB).Nonempty := ⟨ρAB, hmem⟩
  rw [swapFidelity_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hmax hM

/-- A feasible coupling $\rho^{AB} \in \Gamma^Q(\rho^A, \rho^B)$ is an `IsMaxOn` maximizer if
and only if $\mathrm{Re}\,\mathrm{Tr}(S\rho^{AB}) = F_S(\rho^A, \rho^B)$. -/
theorem isMaxOn_swapObjective_iff_eq_swapFidelity {ρA ρB : Matrix m m 𝕜}
    {ρAB : Matrix (m × m) (m × m) 𝕜} (hmem : ρAB ∈ quantumCouplingSet ρA ρB) :
    IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) (quantumCouplingSet ρA ρB) ρAB ↔
      RCLike.re (swapOperator 𝕜 m * ρAB).trace = swapFidelity ρA ρB :=
  ⟨eq_swapFidelity_of_isMaxOn hmem, fun heq _ hM ↦ (le_swapFidelity_of_mem hM).trans_eq heq.symm⟩

/-- Whenever $\rho^A$ and $\rho^B$ are density matrices, there exists $\rho^{AB} \in
\Gamma^Q(\rho^A, \rho^B)$ achieving $\mathrm{Tr}(S\rho^{AB}) = F_S(\rho^A, \rho^B)$. -/
theorem exists_mem_quantumCouplingSet_trace_eq_swapFidelity {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    ∃ ρAB ∈ quantumCouplingSet ρA ρB,
      RCLike.re (swapOperator 𝕜 m * ρAB).trace = swapFidelity ρA ρB ∧
        (swapOperator 𝕜 m * ρAB).trace = (swapFidelity ρA ρB : 𝕜) := by
  obtain ⟨ρAB, hmem, hmax⟩ := exists_isMaxOn_swapFidelity hA hB
  have hre := eq_swapFidelity_of_isMaxOn hmem hmax
  have hherm := (isDensityMatrix_of_mem_quantumCouplingSet hmem).isHermitian
  refine ⟨ρAB, hmem, hre, ?_⟩
  rw [trace_swapOperator_mul_eq_ofReal_re hherm, hre]

/-- Symmetry of the SWAP fidelity: $F_S(\rho^A, \rho^B) = F_S(\rho^B, \rho^A)$. -/
theorem swapFidelity_comm (ρA ρB : Matrix m m 𝕜) :
    swapFidelity ρA ρB = swapFidelity ρB ρA := by
  have himg :
      ((fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) '' quantumCouplingSet ρA ρB) =
        ((fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) '' quantumCouplingSet ρB ρA) := by
    ext r
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨swapOperator 𝕜 m * M * swapOperator 𝕜 m,
        (swapOperator_conj_mem_quantumCouplingSet_iff M).mpr hM, ?_⟩
      dsimp only
      rw [trace_swapOperator_mul_conj_swapOperator]
    · rintro ⟨M, hM, rfl⟩
      refine ⟨swapOperator 𝕜 m * M * swapOperator 𝕜 m, ?_, ?_⟩
      · have hM' : swapOperator 𝕜 m * M * swapOperator 𝕜 m ∈ quantumCouplingSet ρA ρB ↔
            M ∈ quantumCouplingSet ρB ρA := swapOperator_conj_mem_quantumCouplingSet_iff M
        exact hM'.mpr hM
      · dsimp only
        rw [trace_swapOperator_mul_conj_swapOperator]
  rw [swapFidelity_def, swapFidelity_def, himg]

end SwapFidelity

end Papers.arxiv_2608_00906
