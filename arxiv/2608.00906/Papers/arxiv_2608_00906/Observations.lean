module

/- Source paper attribution (adapted work):
Reza Rajaei, "A Short Note on the SWAP Fidelity", arXiv:2608.00906v1 (submitted 2026-08-02,
updated 2026-08-04), https://arxiv.org/abs/2608.00906v1. Copyright © 2026 Reza Rajaei.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import Papers.arxiv_2608_00906.Defs

/-!
# Block Matrix Representation, Partial Traces, and SWAP Fidelity Characterization

This module formalizes Section *A Few Observations* of Reza Rajaei, *A Short Note on the SWAP
Fidelity* (`arXiv:2608.00906v1`, lines 56–136):

1. **Block-matrix partial traces**: identifying $N^2 \times N^2$ matrices with $N \times N$
   matrices of $N \times N$ blocks $X_{ij}$ via `Matrix.comp`, the partial traces are
   $(\mathrm{Tr}(X_{ij}))_{i,j}$ (`Matrix.partialTraceRight`) and $\sum_i X_{ii}$
   (`Matrix.partialTraceLeft`).
2. **Explicit trace formula $\mathrm{Tr}(S A)$**: proving $(SA)_{(a,b),(a,b)} = [X_{ba}]_{ab}$
   and $\mathrm{Tr}(S A) = \sum_{i,j} [X_{ij}]_{ji}$, together with the explicit $N = 2$ expansion.
3. **Equivalent block optimization**: defining `Papers.arxiv_2608_00906.blockFeasibleSet` from
   conditions (i)–(iii), proving that block constraints automatically enforce unit trace
   ($\rho^{AB} \in \Omega_{N^2}$) and establish $F_S(\rho^A, \rho^B) = \max \{ \sum_{i,j}
   [X_{ij}]_{ji} \mid X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B) \}$ via symmetry
   $F_S(\rho^A, \rho^B) = F_S(\rho^B, \rho^A)$.

## Main declarations

- `Papers.arxiv_2608_00906.partialTraceRight_comp`,
  `Papers.arxiv_2608_00906.partialTraceRight_comp_apply`,
  `Papers.arxiv_2608_00906.partialTraceLeft_comp`,
  `Papers.arxiv_2608_00906.partialTraceRight_eq_map_trace_comp_symm`,
  `Papers.arxiv_2608_00906.partialTraceLeft_eq_sum_diag_comp_symm`.
- `Papers.arxiv_2608_00906.diag_swapOperator_mul`,
  `Papers.arxiv_2608_00906.diag_swapOperator_mul_comp`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul_comp`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul_comp_fin_two`.
- `Papers.arxiv_2608_00906.blockFeasibleSet`, `Papers.arxiv_2608_00906.blockFeasibleSet_def`,
  `Papers.arxiv_2608_00906.mem_blockFeasibleSet`,
  `Papers.arxiv_2608_00906.isDensityMatrix_comp_of_mem_blockFeasibleSet`,
  `Papers.arxiv_2608_00906.comp_mem_quantumCouplingSet_comm_iff`,
  `Papers.arxiv_2608_00906.comp_symm_mem_blockFeasibleSet_iff`,
  `Papers.arxiv_2608_00906.blockFeasibleSet_nonempty`,
  `Papers.arxiv_2608_00906.swapFidelity_eq_sSup_blockFeasibleSet`,
  `Papers.arxiv_2608_00906.exists_isMaxOn_blockFeasibleSet`,
  `Papers.arxiv_2608_00906.re_sum_block_le_swapFidelity_of_mem`,
  `Papers.arxiv_2608_00906.isMaxOn_blockFeasibleSet_iff_eq_swapFidelity`.

## Source correspondence

Corresponds to Section *A Few Observations* (`main.tex`,
lines 56–136). See `README.md#formalization-notes` for the $N = 1$ boundary note on the Main
Theorem and the partial-trace ordering note.
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2608_00906

open Matrix

section PartialTracesAndTraceFormula

variable {𝕜 m : Type*}

/-- The right partial trace of a block matrix `Matrix.comp m m m m 𝕜 X` is the matrix of
blockwise traces `X.map Matrix.trace`. -/
@[simp]
theorem partialTraceRight_comp [AddCommMonoid 𝕜] [Fintype m]
    (X : Matrix m m (Matrix m m 𝕜)) :
    (Matrix.comp m m m m 𝕜 X).partialTraceRight = X.map Matrix.trace := by
  ext i j
  simp [partialTraceRight_apply]
  rfl

/-- Entrywise form of `partialTraceRight_comp`. -/
theorem partialTraceRight_comp_apply [AddCommMonoid 𝕜] [Fintype m]
    (X : Matrix m m (Matrix m m 𝕜)) (i j : m) :
    (Matrix.comp m m m m 𝕜 X).partialTraceRight i j = (X i j).trace := by
  rw [partialTraceRight_comp, Matrix.map_apply]

/-- The left partial trace of a block matrix `Matrix.comp m m m m 𝕜 X` is the sum of its
diagonal blocks $\sum_i X_{ii}$. -/
@[simp]
theorem partialTraceLeft_comp [AddCommMonoid 𝕜] [Fintype m]
    (X : Matrix m m (Matrix m m 𝕜)) :
    (Matrix.comp m m m m 𝕜 X).partialTraceLeft = ∑ i, X i i := by
  ext a b
  simp [partialTraceLeft_apply, Matrix.sum_apply]

/-- Expressing `Matrix.partialTraceRight A` in terms of the block decomposition
`(Matrix.comp m m m m 𝕜).symm A`. -/
theorem partialTraceRight_eq_map_trace_comp_symm [AddCommMonoid 𝕜] [Fintype m]
    (A : Matrix (m × m) (m × m) 𝕜) :
    A.partialTraceRight = ((Matrix.comp m m m m 𝕜).symm A).map Matrix.trace := by
  simpa using partialTraceRight_comp ((Matrix.comp m m m m 𝕜).symm A)

/-- Expressing `Matrix.partialTraceLeft A` in terms of the block decomposition
`(Matrix.comp m m m m 𝕜).symm A`. -/
theorem partialTraceLeft_eq_sum_diag_comp_symm [AddCommMonoid 𝕜] [Fintype m]
    (A : Matrix (m × m) (m × m) 𝕜) :
    A.partialTraceLeft = ∑ i, (Matrix.comp m m m m 𝕜).symm A i i := by
  simpa using partialTraceLeft_comp ((Matrix.comp m m m m 𝕜).symm A)

/-- The $(a, b)$-th diagonal entry of $S A$ equals $A_{(b, a), (a, b)}$. -/
@[simp]
theorem diag_swapOperator_mul [Semiring 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix (m × m) (m × m) 𝕜) (a b : m) :
    (swapOperator 𝕜 m * A) (a, b) (a, b) = A (b, a) (a, b) := by
  simp [Matrix.mul_apply]

/-- For a block matrix `A = Matrix.comp m m m m 𝕜 X`, the $(a, b)$-th diagonal entry of $S A$
equals $[X_{ba}]_{ab}$. -/
theorem diag_swapOperator_mul_comp [Semiring 𝕜] [Fintype m] [DecidableEq m]
    (X : Matrix m m (Matrix m m 𝕜)) (a b : m) :
    (swapOperator 𝕜 m * Matrix.comp m m m m 𝕜 X) (a, b) (a, b) = X b a a b := by
  simp

/-- Explicit formula for $\mathrm{Tr}(S A)$: $\mathrm{Tr}(S A) = \sum_{i, j} A_{(i, j), (j, i)}$.
-/
theorem trace_swapOperator_mul [Semiring 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix (m × m) (m × m) 𝕜) :
    (swapOperator 𝕜 m * A).trace = ∑ i, ∑ j, A (i, j) (j, i) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp_rw [Matrix.diag_apply, diag_swapOperator_mul]
  exact Finset.sum_comm

/-- Block formula for $\mathrm{Tr}(S A)$ when $A$ is built from $N \times N$ blocks $X_{ij}$:
$\mathrm{Tr}(S A) = \sum_{i, j} [X_{ij}]_{ji}$. -/
@[simp]
theorem trace_swapOperator_mul_comp [Semiring 𝕜] [Fintype m] [DecidableEq m]
    (X : Matrix m m (Matrix m m 𝕜)) :
    (swapOperator 𝕜 m * Matrix.comp m m m m 𝕜 X).trace = ∑ i, ∑ j, X i j j i := by
  rw [trace_swapOperator_mul]
  rfl

/-- Explicit $N = 2$ verification of $\mathrm{Tr}(S A) = [X_{11}]_{11} + [X_{12}]_{21} +
[X_{21}]_{12} + [X_{22}]_{22}$. -/
theorem trace_swapOperator_mul_comp_fin_two [Semiring 𝕜]
    (X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) 𝕜)) :
    (swapOperator 𝕜 (Fin 2) * Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) 𝕜 X).trace =
      X 0 0 0 0 + X 0 1 1 0 + X 1 0 0 1 + X 1 1 1 1 := by
  rw [trace_swapOperator_mul_comp]
  simp [Fin.sum_univ_two, add_assoc]

end PartialTracesAndTraceFormula

/-! ### Block-matrix optimization characterization of SWAP fidelity -/

section BlockCharacterization

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]

/-- The block-matrix feasible set corresponding to conditions (i)–(iii) in *A Few Observations*:
families $X = (X_{ij})_{i,j}$ such that $\sum_i X_{ii} = \rho^A$,
$(\mathrm{Tr}(X_{ij}))_{i,j} = \rho^B$, and the assembled block matrix `Matrix.comp m m m m 𝕜 X`
is positive semidefinite. -/
def blockFeasibleSet (ρA ρB : Matrix m m 𝕜) : Set (Matrix m m (Matrix m m 𝕜)) :=
  {X | (∑ i, X i i = ρA) ∧ (X.map Matrix.trace = ρB) ∧ (Matrix.comp m m m m 𝕜 X).PosSemidef}

/-- Definitional expansion of `blockFeasibleSet`. -/
theorem blockFeasibleSet_def (ρA ρB : Matrix m m 𝕜) :
    blockFeasibleSet ρA ρB =
      {X | (∑ i, X i i = ρA) ∧ (X.map Matrix.trace = ρB) ∧
        (Matrix.comp m m m m 𝕜 X).PosSemidef} := by
  rfl

/-- Membership characterization for `blockFeasibleSet`. -/
@[simp, grind =]
theorem mem_blockFeasibleSet (ρA ρB : Matrix m m 𝕜) (X : Matrix m m (Matrix m m 𝕜)) :
    X ∈ blockFeasibleSet ρA ρB ↔
      (∑ i, X i i = ρA) ∧ (X.map Matrix.trace = ρB) ∧ (Matrix.comp m m m m 𝕜 X).PosSemidef := by
  rfl

private lemma trace_comp_eq_trace_sum_diag (X : Matrix m m (Matrix m m 𝕜)) :
    (Matrix.comp m m m m 𝕜 X).trace = (∑ i, X i i).trace := by
  rw [← trace_partialTraceLeft, partialTraceLeft_comp]

/-- Any feasible block family $X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$ with $\rho^A$
a density matrix assembles to a density matrix `Matrix.comp m m m m 𝕜 X` (automatically having
trace $1$). -/
theorem isDensityMatrix_comp_of_mem_blockFeasibleSet {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) {X : Matrix m m (Matrix m m 𝕜)}
    (hX : X ∈ blockFeasibleSet ρA ρB) :
    (Matrix.comp m m m m 𝕜 X).IsDensityMatrix := by
  obtain ⟨hsum, _, hpsd⟩ := (mem_blockFeasibleSet ρA ρB X).mp hX
  refine isDensityMatrix_iff.mpr ⟨hpsd, ?_⟩
  rw [trace_comp_eq_trace_sum_diag, hsum, hA.trace]

/-- Whenever $\rho^A$ is a density matrix, `Matrix.comp m m m m 𝕜 X` lies in
$\Gamma^Q(\rho^B, \rho^A)$ if and only if $X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$. -/
theorem comp_mem_quantumCouplingSet_comm_iff {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (X : Matrix m m (Matrix m m 𝕜)) :
    Matrix.comp m m m m 𝕜 X ∈ quantumCouplingSet ρB ρA ↔ X ∈ blockFeasibleSet ρA ρB := by
  rw [mem_quantumCouplingSet, mem_blockFeasibleSet, partialTraceLeft_comp, partialTraceRight_comp]
  constructor
  · rintro ⟨hD, hsum, hmap⟩
    exact ⟨hsum, hmap, hD.posSemidef⟩
  · rintro ⟨hsum, hmap, hpsd⟩
    refine ⟨?_, hsum, hmap⟩
    refine isDensityMatrix_iff.mpr ⟨hpsd, ?_⟩
    rw [trace_comp_eq_trace_sum_diag, hsum, hA.trace]

/-- Equivalence between membership of `(Matrix.comp m m m m 𝕜).symm M` in
`blockFeasibleSet ρA ρB` and membership of $M$ in $\Gamma^Q(\rho^B, \rho^A)$ when
$\rho^A$ is a density matrix. -/
theorem comp_symm_mem_blockFeasibleSet_iff {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (M : Matrix (m × m) (m × m) 𝕜) :
    (Matrix.comp m m m m 𝕜).symm M ∈ blockFeasibleSet ρA ρB ↔ M ∈ quantumCouplingSet ρB ρA := by
  rw [← comp_mem_quantumCouplingSet_comm_iff hA ((Matrix.comp m m m m 𝕜).symm M),
    Equiv.apply_symm_apply]

/-- Whenever $\rho^A$ and $\rho^B$ are density matrices, `blockFeasibleSet ρA ρB` is
nonempty. -/
theorem blockFeasibleSet_nonempty {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    (blockFeasibleSet ρA ρB).Nonempty := by
  obtain ⟨M, hM⟩ := quantumCouplingSet_nonempty hB hA
  exact ⟨(Matrix.comp m m m m 𝕜).symm M, (comp_symm_mem_blockFeasibleSet_iff hA M).mpr hM⟩

variable [DecidableEq m]

/-- Equivalent block characterization of the SWAP fidelity whenever $\rho^A$ is a density matrix:
$F_S(\rho^A, \rho^B) = \sup \{ \mathrm{Re} \sum_{i,j} [X_{ij}]_{ji} \mid
X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B) \}$. -/
theorem swapFidelity_eq_sSup_blockFeasibleSet {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) :
    swapFidelity ρA ρB =
      sSup ((fun X ↦ RCLike.re (∑ i, ∑ j, X i j j i)) '' blockFeasibleSet ρA ρB) := by
  have himg :
      ((fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace) '' quantumCouplingSet ρB ρA) =
        ((fun X ↦ RCLike.re (∑ i, ∑ j, X i j j i)) '' blockFeasibleSet ρA ρB) := by
    ext r
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨(Matrix.comp m m m m 𝕜).symm M, (comp_symm_mem_blockFeasibleSet_iff hA M).mpr hM, ?_⟩
      dsimp only
      rw [← trace_swapOperator_mul_comp, Equiv.apply_symm_apply]
    · rintro ⟨X, hX, rfl⟩
      refine ⟨Matrix.comp m m m m 𝕜 X, (comp_mem_quantumCouplingSet_comm_iff hA X).mpr hX, ?_⟩
      dsimp only
      rw [trace_swapOperator_mul_comp]
  rw [swapFidelity_comm, swapFidelity_def, himg]

/-- Every $X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$ with $\rho^A$ a density matrix
satisfies $\mathrm{Re} \sum_{i,j} [X_{ij}]_{ji} \le F_S(\rho^A, \rho^B)$. -/
theorem re_sum_block_le_swapFidelity_of_mem {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) {X : Matrix m m (Matrix m m 𝕜)}
    (hX : X ∈ blockFeasibleSet ρA ρB) :
    RCLike.re (∑ i, ∑ j, X i j j i) ≤ swapFidelity ρA ρB := by
  rw [swapFidelity_comm, ← trace_swapOperator_mul_comp]
  exact le_swapFidelity_of_mem ((comp_mem_quantumCouplingSet_comm_iff hA X).mpr hX)

/-- Whenever $\rho^A$ and $\rho^B$ are density matrices, there exists a block family
$X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$ attaining `swapFidelity ρA ρB`. -/
theorem exists_isMaxOn_blockFeasibleSet {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    ∃ X ∈ blockFeasibleSet ρA ρB,
      IsMaxOn (fun Y ↦ RCLike.re (∑ i, ∑ j, Y i j j i)) (blockFeasibleSet ρA ρB) X ∧
        RCLike.re (∑ i, ∑ j, X i j j i) = swapFidelity ρA ρB := by
  obtain ⟨M, hM, hmax⟩ := exists_isMaxOn_swapFidelity hB hA
  refine ⟨(Matrix.comp m m m m 𝕜).symm M, (comp_symm_mem_blockFeasibleSet_iff hA M).mpr hM, ?_, ?_⟩
  · intro Y hY
    change RCLike.re (∑ i, ∑ j, Y i j j i) ≤
      RCLike.re (∑ i, ∑ j, ((Matrix.comp m m m m 𝕜).symm M) i j j i)
    rw [← trace_swapOperator_mul_comp, ← trace_swapOperator_mul_comp, Equiv.apply_symm_apply]
    exact hmax ((comp_mem_quantumCouplingSet_comm_iff hA Y).mpr hY)
  · rw [← trace_swapOperator_mul_comp, Equiv.apply_symm_apply, eq_swapFidelity_of_isMaxOn hM hmax,
      swapFidelity_comm]

/-- Whenever $\rho^A$ is a density matrix, a feasible block family
$X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$ is an `IsMaxOn` maximizer if and only if
$\mathrm{Re} \sum_{i,j} [X_{ij}]_{ji} = F_S(\rho^A, \rho^B)$. -/
theorem isMaxOn_blockFeasibleSet_iff_eq_swapFidelity {ρA ρB : Matrix m m 𝕜}
    (hA : ρA.IsDensityMatrix) {X : Matrix m m (Matrix m m 𝕜)}
    (hX : X ∈ blockFeasibleSet ρA ρB) :
    IsMaxOn (fun Y ↦ RCLike.re (∑ i, ∑ j, Y i j j i)) (blockFeasibleSet ρA ρB) X ↔
      RCLike.re (∑ i, ∑ j, X i j j i) = swapFidelity ρA ρB := by
  have hcomp := (comp_mem_quantumCouplingSet_comm_iff hA X).mpr hX
  constructor
  · intro hmax
    have hmaxM : IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace)
        (quantumCouplingSet ρB ρA) (Matrix.comp m m m m 𝕜 X) := by
      intro M hM
      change RCLike.re (swapOperator 𝕜 m * M).trace ≤
        RCLike.re (swapOperator 𝕜 m * Matrix.comp m m m m 𝕜 X).trace
      have hY : RCLike.re (∑ i, ∑ j, ((Matrix.comp m m m m 𝕜).symm M) i j j i) ≤
          RCLike.re (∑ i, ∑ j, X i j j i) :=
        hmax ((comp_symm_mem_blockFeasibleSet_iff hA M).mpr hM)
      rwa [← trace_swapOperator_mul_comp, ← trace_swapOperator_mul_comp, Equiv.apply_symm_apply]
        at hY
    rw [← trace_swapOperator_mul_comp, eq_swapFidelity_of_isMaxOn hcomp hmaxM, swapFidelity_comm]
  · intro heq Y hY
    exact (re_sum_block_le_swapFidelity_of_mem hA hY).trans_eq heq.symm

end BlockCharacterization

end Papers.arxiv_2608_00906
