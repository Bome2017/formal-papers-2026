module

/- Source paper attribution (adapted work):
Reza Rajaei, "A Short Note on the SWAP Fidelity", arXiv:2608.00906v1 (submitted 2026-08-02,
updated 2026-08-04), https://arxiv.org/abs/2608.00906v1. Copyright © 2026 Reza Rajaei.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import Papers.arxiv_2608_00906.Observations

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Singularity of SWAP Fidelity Maximizers

This module formalizes Section *Main Theorem* of Reza Rajaei, *A Short Note on the SWAP Fidelity*
(`arXiv:2608.00906v1`, lines 137–193), together with concrete $N = 2$ witnesses and the compiling
$N = 1$ boundary counterexample documented in `README.md#formalization-notes`:

1. **Positive eigenvalues of nonsingular PSD matrices**: a positive semidefinite matrix over an
   `RCLike` field with nonzero determinant is positive definite and has strictly positive
   eigenvalues.
2. **Trace-preserving off-diagonal perturbation (`Papers.arxiv_2608_00906.swapPerturbation`)**: for
   any distinct indices $i_0 \ne i_1$, the self-adjoint matrix $J$ with $1$ at
   $((i_0, i_1), (i_1, i_0))$ and $((i_1, i_0), (i_0, i_1))$ and $0$ elsewhere has
   $\mathrm{Tr}_A(J) = 0$, $\mathrm{Tr}_B(J) = 0$, $\mathrm{Tr}(J) = 0$, and
   $\mathrm{Tr}(S J) = 2$. In `Fin N` with $N \ge 2$ and $i_0 = 0, i_1 = N - 1$, these entries
   sit at $(N - 1, N^2 - N)$ and $(N^2 - N, N - 1)$ (1-based $(N, N^2 - N + 1)$ and
   $(N^2 - N + 1, N)$, i.e., $[X_{1N}]_{N1}$ and $[X_{N1}]_{1N}$).
3. **Open-cone persistence and strict improvement**: if $A \in \Gamma^Q(\rho^A, \rho^B)$ has
   $\det(A) \ne 0$, then $A + \varepsilon J \in \Gamma^Q(\rho^A, \rho^B)$ for small
   $\varepsilon > 0$ with $\mathrm{Re}\,\mathrm{Tr}(S(A + \varepsilon J)) =
   \mathrm{Re}\,\mathrm{Tr}(SA) + 2\varepsilon > \mathrm{Re}\,\mathrm{Tr}(SA)$.
4. **Main Theorem**: for any nontrivial index type (`[Nontrivial m]`, and in particular `Fin N`
   with $2 \le N$), every matrix achieving the SWAP fidelity maximum has determinant zero, in both
   the $\Gamma^Q(\rho^A, \rho^B)$ coupling formulation and the block-matrix formulation.
5. **Non-vacuity and $N = 1$ boundary counterexample**: explicit $N = 2$ Bell-state maximizer
   witnessing joint satisfiability of all hypotheses with $\det = 0$, and the $N = 1$
   counterexample showing that for $N = 1$, $\rho^A = \rho^B = (1) \in \Omega_1$ has unique
   maximizer $A = (1)$ with $\det(A) = 1 \ne 0$.

## Main declarations

- `Papers.arxiv_2608_00906.eigenvalues_pos_of_posSemidef_of_det_ne_zero`,
  `Papers.arxiv_2608_00906.exists_pos_posDef_add_smul`.
- `Papers.arxiv_2608_00906.swapPerturbation`, `Papers.arxiv_2608_00906.swapPerturbation_def`,
  `Papers.arxiv_2608_00906.swapPerturbation_apply`,
  `Papers.arxiv_2608_00906.isHermitian_swapPerturbation`,
  `Papers.arxiv_2608_00906.partialTraceLeft_swapPerturbation`,
  `Papers.arxiv_2608_00906.partialTraceRight_swapPerturbation`,
  `Papers.arxiv_2608_00906.trace_swapPerturbation`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul_swapPerturbation`,
  `Papers.arxiv_2608_00906.swapPerturbation_fin_reindex_apply`,
  `Papers.arxiv_2608_00906.swapPerturbation_fin_two`,
  `Papers.arxiv_2608_00906.trace_swapOperator_mul_add_smul_swapPerturbation_fin_two`.
- `Papers.arxiv_2608_00906.exists_pos_mem_quantumCouplingSet_add_smul_swapPerturbation`,
  `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.det_eq_zero_of_eq_swapFidelity`,
  `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_blockFeasibleSet`,
  `Papers.arxiv_2608_00906.det_eq_zero_of_eq_swapFidelity_fin`,
  `Papers.arxiv_2608_00906.exists_maximizer_and_det_eq_zero`.
- `Papers.arxiv_2608_00906.re_trace_swapOperator_mul_le_one_of_isDensityMatrix`,
  `Papers.arxiv_2608_00906.bellState`,
  `Papers.arxiv_2608_00906.bellState_mem_quantumCouplingSet`,
  `Papers.arxiv_2608_00906.bellState_isMaxOn_swapFidelity`,
  `Papers.arxiv_2608_00906.swapFidelity_half_one_fin_two_eq_one`,
  `Papers.arxiv_2608_00906.bellState_det_eq_zero`.
- `Papers.arxiv_2608_00906.swapFidelityMaximizer_det_ne_zero_fin_one`,
  `Papers.arxiv_2608_00906.swapPerturbation_fin_one_partialTraceLeft_ne_zero`,
  `Papers.arxiv_2608_00906.swapPerturbation_fin_one_partialTraceRight_ne_zero`.

## Source correspondence

Corresponds to Section *Main Theorem* (`main.tex`,
lines 137–193). See `README.md#formalization-notes` for the $N = 1$ boundary note on Theorem 1.
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2608_00906

open Matrix

/-! ### 1. Positive definiteness, open-cone persistence, and perturbation $J$ -/

section Perturbation

/-- If a positive semidefinite matrix over an `RCLike` field has nonzero determinant, then it is
positive definite and all of its Hermitian eigenvalues are strictly positive. -/
theorem eigenvalues_pos_of_posSemidef_of_det_ne_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hdet : A.det ≠ 0) :
    A.PosDef ∧ ∀ i, 0 < hA.isHermitian.eigenvalues i := by
  have hpd : A.PosDef := hA.posDef_iff_det_ne_zero.mpr hdet
  exact ⟨hpd, fun i ↦ hpd.eigenvalues_pos i⟩

/-- Openness of the positive definite cone in Hermitian matrices: for any positive definite matrix
$A$ and Hermitian matrix $J$, there exists $\varepsilon > 0$ such that $A + \varepsilon J$ is
positive definite. -/
theorem exists_pos_posDef_add_smul {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {A J : Matrix n n 𝕜} (hA : A.PosDef) (hJ : J.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (A + (ε : 𝕜) • J).PosDef := by
  let S : Set (selfAdjoint (Matrix n n 𝕜)) :=
    {M : selfAdjoint (Matrix n n 𝕜) | (M : Matrix n n 𝕜).PosDef}
  have hS : IsOpen S := Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hHerm : ∀ t : ℝ, IsSelfAdjoint (A + (t : 𝕜) • J) := fun t ↦ by
    rw [← isHermitian_iff_isSelfAdjoint]
    have ht : IsSelfAdjoint (t : 𝕜) := by
      rw [isSelfAdjoint_iff, RCLike.star_def, RCLike.conj_ofReal]
    exact hA.isHermitian.add (hJ.smul ht)
  let f : ℝ → selfAdjoint (Matrix n n 𝕜) := fun t ↦ ⟨A + (t : 𝕜) • J, hHerm t⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ hHerm
    have hsmul : (fun t : ℝ ↦ A + (t : 𝕜) • J) = fun t : ℝ ↦ A + t • J :=
      funext fun t ↦ by ext i j; simp
    rw [hsmul]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hmem0 : (0 : ℝ) ∈ f ⁻¹' S := by
    change (A + ((0 : ℝ) : 𝕜) • J).PosDef
    simpa using hA
  have hnhds : f ⁻¹' S ∈ nhds (0 : ℝ) := (hS.preimage hf_cont).mem_nhds hmem0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ_pos).le]
    linarith
  exact hball hmem

/-- The self-adjoint perturbation matrix $J$ with $1$ at $((i_0, i_1), (i_1, i_0))$ and
$((i_1, i_0), (i_0, i_1))$ and $0$ elsewhere. For `Fin N` with $i_0 = 0$ and $i_1 = N - 1$,
this places $1$ at the $(N, N^2 - N + 1)$ and $(N^2 - N + 1, N)$ entries corresponding to
$[X_{1N}]_{N1}$ and $[X_{N1}]_{1N}$. -/
def swapPerturbation (𝕜 : Type*) {m : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq m]
    (i₀ i₁ : m) : Matrix (m × m) (m × m) 𝕜 :=
  Matrix.of fun p q ↦
    if (p = (i₀, i₁) ∧ q = (i₁, i₀)) ∨ (p = (i₁, i₀) ∧ q = (i₀, i₁)) then 1 else 0

/-- Definitional expansion of `swapPerturbation`. -/
theorem swapPerturbation_def (𝕜 : Type*) {m : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq m]
    (i₀ i₁ : m) :
    swapPerturbation 𝕜 i₀ i₁ =
      Matrix.of fun p q ↦
        if (p = (i₀, i₁) ∧ q = (i₁, i₀)) ∨ (p = (i₁, i₀) ∧ q = (i₀, i₁)) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `swapPerturbation`. -/
@[simp, grind =]
theorem swapPerturbation_apply (𝕜 : Type*) {m : Type*} [Zero 𝕜] [One 𝕜] [DecidableEq m]
    (i₀ i₁ : m) (p q : m × m) :
    swapPerturbation 𝕜 i₀ i₁ p q =
      if (p = (i₀, i₁) ∧ q = (i₁, i₀)) ∨ (p = (i₁, i₀) ∧ q = (i₀, i₁)) then 1 else 0 := by
  rfl

/-- `swapPerturbation` is Hermitian for any pair of indices. -/
theorem isHermitian_swapPerturbation (𝕜 : Type*) {m : Type*} [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq m] (i₀ i₁ : m) :
    (swapPerturbation 𝕜 i₀ i₁).IsHermitian := by
  ext p q
  rw [conjTranspose_apply, swapPerturbation_apply, swapPerturbation_apply]
  have hcond :
      ((q = (i₀, i₁) ∧ p = (i₁, i₀)) ∨ (q = (i₁, i₀) ∧ p = (i₀, i₁))) ↔
        ((p = (i₀, i₁) ∧ q = (i₁, i₀)) ∨ (p = (i₁, i₀) ∧ q = (i₀, i₁))) := by
    tauto
  simp only [hcond]
  split_ifs <;> simp

/-- When $i_0 \ne i_1$, the left partial trace of `swapPerturbation 𝕜 i₀ i₁` vanishes. -/
@[simp]
theorem partialTraceLeft_swapPerturbation (𝕜 : Type*) {m : Type*} [AddCommMonoidWithOne 𝕜]
    [Fintype m] [DecidableEq m] {i₀ i₁ : m} (hi : i₀ ≠ i₁) :
    (swapPerturbation 𝕜 i₀ i₁).partialTraceLeft = 0 := by
  ext a b
  rw [partialTraceLeft_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [swapPerturbation_apply]
  split_ifs with h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hi ((Prod.ext_iff.mp h1).1.symm.trans (Prod.ext_iff.mp h2).1)).elim
    · exact (hi ((Prod.ext_iff.mp h2).1.symm.trans (Prod.ext_iff.mp h1).1)).elim
  · rfl

/-- When $i_0 \ne i_1$, the right partial trace of `swapPerturbation 𝕜 i₀ i₁` vanishes. -/
@[simp]
theorem partialTraceRight_swapPerturbation (𝕜 : Type*) {m : Type*} [AddCommMonoidWithOne 𝕜]
    [Fintype m] [DecidableEq m] {i₀ i₁ : m} (hi : i₀ ≠ i₁) :
    (swapPerturbation 𝕜 i₀ i₁).partialTraceRight = 0 := by
  ext a b
  rw [partialTraceRight_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [swapPerturbation_apply]
  split_ifs with h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (hi.symm ((Prod.ext_iff.mp h1).2.symm.trans (Prod.ext_iff.mp h2).2)).elim
    · exact (hi ((Prod.ext_iff.mp h1).2.symm.trans (Prod.ext_iff.mp h2).2)).elim
  · rfl

/-- When $i_0 \ne i_1$, the trace of `swapPerturbation 𝕜 i₀ i₁` is zero. -/
@[simp]
theorem trace_swapPerturbation (𝕜 : Type*) {m : Type*} [AddCommMonoidWithOne 𝕜]
    [Fintype m] [DecidableEq m] {i₀ i₁ : m} (hi : i₀ ≠ i₁) :
    (swapPerturbation 𝕜 i₀ i₁).trace = 0 := by
  rw [← trace_partialTraceLeft, partialTraceLeft_swapPerturbation 𝕜 hi, trace_zero]

/-- When $i_0 \ne i_1$, the product `swapOperator 𝕜 m * swapPerturbation 𝕜 i₀ i₁`
has trace $2$. -/
@[simp]
theorem trace_swapOperator_mul_swapPerturbation (𝕜 : Type*) {m : Type*} [Semiring 𝕜]
    [Fintype m] [DecidableEq m] {i₀ i₁ : m} (hi : i₀ ≠ i₁) :
    (swapOperator 𝕜 m * swapPerturbation 𝕜 i₀ i₁).trace = 2 := by
  rw [trace_swapOperator_mul]
  have hterm (a b : m) :
      swapPerturbation 𝕜 i₀ i₁ (a, b) (b, a) =
        (if (a, b) = (i₀, i₁) then (1 : 𝕜) else 0) +
          (if (a, b) = (i₁, i₀) then (1 : 𝕜) else 0) := by
    by_cases hp1 : (a, b) = (i₀, i₁)
    · rcases Prod.ext_iff.mp hp1 with ⟨rfl, rfl⟩
      simp [hi]
    · by_cases hp2 : (a, b) = (i₁, i₀)
      · rcases Prod.ext_iff.mp hp2 with ⟨rfl, rfl⟩
        simp [hi.symm]
      · simp [swapPerturbation_apply, hp1, hp2]
  simp_rw [hterm, Finset.sum_add_distrib, ← Fintype.sum_prod_type', Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact one_add_one_eq_two

/-- Under `finProdFinEquiv` for $N \ge 2$, `swapPerturbation 𝕜 ⟨0, _⟩ ⟨N - 1, _⟩`
has $1$ precisely at the 0-based linear indices $(N - 1, N^2 - N)$ and $(N^2 - N, N - 1)$
(1-based $(N, N^2 - N + 1)$ and $(N^2 - N + 1, N)$). -/
theorem swapPerturbation_fin_reindex_apply (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {N : ℕ} (hN : 2 ≤ N)
    (p q : Fin (N * N)) :
    (swapPerturbation 𝕜 (⟨0, by omega⟩ : Fin N) ⟨N - 1, by omega⟩).reindex
        finProdFinEquiv finProdFinEquiv p q =
      if (p.1 = N - 1 ∧ q.1 = N * N - N) ∨ (p.1 = N * N - N ∧ q.1 = N - 1) then
        1
      else 0 := by
  have hN_le : N ≤ N * N := by simpa using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  have hlt1 : N - 1 < N * N := by omega
  have hlt2 : N * N - N < N * N := by omega
  have h1 : finProdFinEquiv ((⟨0, by omega⟩ : Fin N), (⟨N - 1, by omega⟩ : Fin N)) =
      ⟨N - 1, hlt1⟩ := by
    ext
    simp [finProdFinEquiv]
  have h2 : finProdFinEquiv ((⟨N - 1, by omega⟩ : Fin N), (⟨0, by omega⟩ : Fin N)) =
      ⟨N * N - N, hlt2⟩ := by
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    rw [zero_add, Nat.mul_sub_left_distrib, mul_one]
  rw [reindex_apply, submatrix_apply, swapPerturbation_apply]
  simp only [Equiv.symm_apply_eq, h1, h2, Fin.ext_iff]

/-- Explicit $4 \times 4$ matrix form of `swapPerturbation 𝕜 (0 : Fin 2) 1` matching
Section *Main Theorem* for $N = 2$. -/
theorem swapPerturbation_fin_two (𝕜 : Type*) [Zero 𝕜] [One 𝕜] :
    (swapPerturbation 𝕜 (0 : Fin 2) 1).reindex finProdFinEquiv finProdFinEquiv =
      Matrix.of fun i j : Fin 4 ↦
        if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : 𝕜) else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reindex_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- Explicit $N = 2$ trace computation $\mathrm{Tr}(S (A + \varepsilon J)) = \sum_{i,j}
[X_{ij}]_{ji} + 2\varepsilon$. -/
theorem trace_swapOperator_mul_add_smul_swapPerturbation_fin_two {𝕜 : Type*} [CommRing 𝕜]
    (X : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) 𝕜)) (ε : 𝕜) :
    (swapOperator 𝕜 (Fin 2) *
        (Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) 𝕜 X +
          ε • swapPerturbation 𝕜 (0 : Fin 2) 1)).trace =
      (∑ i, ∑ j, X i j j i) + 2 * ε := by
  have hne : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
  rw [Matrix.mul_add, trace_add, trace_swapOperator_mul_comp, Matrix.mul_smul, trace_smul,
    trace_swapOperator_mul_swapPerturbation 𝕜 hne, smul_eq_mul, mul_comm ε 2]

end Perturbation

/-! ### 2. Main theorem: every SWAP fidelity maximizer is singular when `N ≥ 2` -/

section MainTheorem

/-- If $A \in \Gamma^Q(\rho^A, \rho^B)$ has nonzero determinant and $i_0 \ne i_1$, then for some
$\varepsilon > 0$ the perturbed matrix $A + \varepsilon J$ remains in $\Gamma^Q(\rho^A, \rho^B)$
and strictly increases $\mathrm{Re}\,\mathrm{Tr}(S \cdot)$ by $2\varepsilon$. -/
theorem exists_pos_mem_quantumCouplingSet_add_smul_swapPerturbation {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {ρA ρB : Matrix m m 𝕜} {A : Matrix (m × m) (m × m) 𝕜}
    (hmem : A ∈ quantumCouplingSet ρA ρB) (hdet : A.det ≠ 0) {i₀ i₁ : m} (hi : i₀ ≠ i₁) :
    ∃ ε : ℝ, 0 < ε ∧
      (A + (ε : 𝕜) • swapPerturbation 𝕜 i₀ i₁) ∈ quantumCouplingSet ρA ρB ∧
      RCLike.re (swapOperator 𝕜 m * (A + (ε : 𝕜) • swapPerturbation 𝕜 i₀ i₁)).trace =
        RCLike.re (swapOperator 𝕜 m * A).trace + 2 * ε := by
  set J : Matrix (m × m) (m × m) 𝕜 := swapPerturbation 𝕜 i₀ i₁
  have hD := isDensityMatrix_of_mem_quantumCouplingSet hmem
  have hpd := (eigenvalues_pos_of_posSemidef_of_det_ne_zero hD.posSemidef hdet).1
  obtain ⟨ε, hε, hpdε⟩ := exists_pos_posDef_add_smul hpd (isHermitian_swapPerturbation 𝕜 i₀ i₁)
  refine ⟨ε, hε, ?_, ?_⟩
  · rw [mem_quantumCouplingSet] at hmem ⊢
    refine ⟨isDensityMatrix_iff.mpr ⟨hpdε.posSemidef, ?_⟩, ?_, ?_⟩
    · rw [trace_add, trace_smul, hmem.1.trace, trace_swapPerturbation 𝕜 hi, smul_zero, add_zero]
    · rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_swapPerturbation 𝕜 hi,
        smul_zero, add_zero, hmem.2.1]
    · rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_swapPerturbation 𝕜 hi,
        smul_zero, add_zero, hmem.2.2]
  · rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul,
      trace_swapOperator_mul_swapPerturbation 𝕜 hi, smul_eq_mul, map_add, mul_comm (ε : 𝕜) 2,
      show (2 : 𝕜) * (ε : 𝕜) = ((2 * ε : ℝ) : 𝕜) by push_cast; ring, RCLike.ofReal_re]

/-- **Main Theorem (coupling-set `IsMaxOn` form, general `[Nontrivial m]`)**: any matrix
$A \in \Gamma^Q(\rho^A, \rho^B)$ achieving the maximum of $\mathrm{Re}\,\mathrm{Tr}(S \cdot)$ on
$\Gamma^Q(\rho^A, \rho^B)$ has determinant zero. -/
theorem det_eq_zero_of_isMaxOn_quantumCouplingSet {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Nontrivial m] {ρA ρB : Matrix m m 𝕜} {A : Matrix (m × m) (m × m) 𝕜}
    (hmem : A ∈ quantumCouplingSet ρA ρB)
    (hmax : IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 m * M).trace)
      (quantumCouplingSet ρA ρB) A) :
    A.det = 0 := by
  by_contra hdet
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne m
  obtain ⟨ε, hε, hmemε, htrε⟩ :=
    exists_pos_mem_quantumCouplingSet_add_smul_swapPerturbation hmem hdet hi
  have hle := hmax hmemε
  change RCLike.re (swapOperator 𝕜 m * (A + (ε : 𝕜) • swapPerturbation 𝕜 i₀ i₁)).trace ≤
    RCLike.re (swapOperator 𝕜 m * A).trace at hle
  linarith

/-- **Main Theorem (SWAP fidelity value form, general `[Nontrivial m]`)**: any matrix
$A \in \Gamma^Q(\rho^A, \rho^B)$ satisfying $\mathrm{Re}\,\mathrm{Tr}(S A) = F_S(\rho^A, \rho^B)$
has determinant zero. -/
theorem det_eq_zero_of_eq_swapFidelity {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Nontrivial m] {ρA ρB : Matrix m m 𝕜} {A : Matrix (m × m) (m × m) 𝕜}
    (hmem : A ∈ quantumCouplingSet ρA ρB)
    (heq : RCLike.re (swapOperator 𝕜 m * A).trace = swapFidelity ρA ρB) :
    A.det = 0 :=
  det_eq_zero_of_isMaxOn_quantumCouplingSet hmem
    ((isMaxOn_swapObjective_iff_eq_swapFidelity hmem).mpr heq)

/-- **Main Theorem (block-matrix formulation, general `[Nontrivial m]`)**: for any nontrivial
index type `m` ($N \ge 2$), any block family $X \in \mathrm{blockFeasibleSet}(\rho^A, \rho^B)$
maximizing $\mathrm{Re} \sum_{i,j} [X_{ij}]_{ji}$ with $\rho^A$ a density matrix has assembled
block determinant zero. -/
theorem det_eq_zero_of_isMaxOn_blockFeasibleSet {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Nontrivial m] {ρA ρB : Matrix m m 𝕜} (hA : ρA.IsDensityMatrix)
    {X : Matrix m m (Matrix m m 𝕜)} (hX : X ∈ blockFeasibleSet ρA ρB)
    (hmax : IsMaxOn (fun Y ↦ RCLike.re (∑ i, ∑ j, Y i j j i)) (blockFeasibleSet ρA ρB) X) :
    (Matrix.comp m m m m 𝕜 X).det = 0 := by
  have heq := (isMaxOn_blockFeasibleSet_iff_eq_swapFidelity hA hX).mp hmax
  have hcomp := (comp_mem_quantumCouplingSet_comm_iff hA X).mpr hX
  rw [← trace_swapOperator_mul_comp] at heq
  exact det_eq_zero_of_eq_swapFidelity hcomp (heq.trans (swapFidelity_comm ρA ρB))

/-- **Main Theorem (`Fin N` SWAP fidelity value form for $2 \le N$)** on flat
$N^2 \times N^2$ matrices `Matrix (Fin (N * N)) (Fin (N * N)) 𝕜` via `finProdFinEquiv`. -/
theorem det_eq_zero_of_eq_swapFidelity_fin {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 2 ≤ N)
    {ρA ρB : Matrix (Fin N) (Fin N) 𝕜} {A : Matrix (Fin (N * N)) (Fin (N * N)) 𝕜}
    (hmem : A.reindex finProdFinEquiv.symm finProdFinEquiv.symm ∈ quantumCouplingSet ρA ρB)
    (heq : RCLike.re (swapOperator 𝕜 (Fin N) *
        A.reindex finProdFinEquiv.symm finProdFinEquiv.symm).trace = swapFidelity ρA ρB) :
    A.det = 0 := by
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hdet := det_eq_zero_of_eq_swapFidelity hmem heq
  simpa [Matrix.reindex_apply, Matrix.det_submatrix_equiv_self] using hdet

/-- **Existence and singularity of SWAP fidelity maximizers (`Fin N`, $2 \le N$)**: for any
density matrices $\rho^A, \rho^B \in \Omega_N$ ($N \ge 2$), there exists a maximizer
$A \in \Gamma^Q(\rho^A, \rho^B)$ achieving $F_S(\rho^A, \rho^B)$ and every such maximizer has
$\det(A) = 0$. -/
theorem exists_maximizer_and_det_eq_zero {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (hN : 2 ≤ N)
    {ρA ρB : Matrix (Fin N) (Fin N) 𝕜} (hA : ρA.IsDensityMatrix) (hB : ρB.IsDensityMatrix) :
    ∃ A ∈ quantumCouplingSet ρA ρB,
      RCLike.re (swapOperator 𝕜 (Fin N) * A).trace = swapFidelity ρA ρB ∧ A.det = 0 := by
  have _ : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨A, hmem, hre, _⟩ := exists_mem_quantumCouplingSet_trace_eq_swapFidelity hA hB
  exact ⟨A, hmem, hre, det_eq_zero_of_eq_swapFidelity hmem hre⟩

end MainTheorem

/-! ### 3. Concrete $N = 2$ Bell-state witness and $N = 1$ boundary counterexample -/

section WitnessesAndCounterexample

/-- Universal upper bound $\mathrm{Re}\,\mathrm{Tr}(S M) \le 1$ for every bipartite density
matrix $M \in \Omega_{N^2}$ via Cauchy–Schwarz and AM–GM. -/
theorem re_trace_swapOperator_mul_le_one_of_isDensityMatrix {𝕜 m : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : Matrix (m × m) (m × m) 𝕜} (hM : M.IsDensityMatrix) :
    RCLike.re (swapOperator 𝕜 m * M).trace ≤ 1 := by
  have hentry (a b : m) :
      RCLike.re (M (b, a) (a, b)) ≤
        (RCLike.re (M (b, a) (b, a)) + RCLike.re (M (a, b) (a, b))) / 2 := by
    have hba_nn : 0 ≤ RCLike.re (M (b, a) (b, a)) :=
      (RCLike.nonneg_iff.mp hM.posSemidef.diag_nonneg).1
    have hab_nn : 0 ≤ RCLike.re (M (a, b) (a, b)) :=
      (RCLike.nonneg_iff.mp hM.posSemidef.diag_nonneg).1
    have hre_sq : (RCLike.re (M (b, a) (a, b))) ^ 2 ≤ RCLike.normSq (M (b, a) (a, b)) := by
      simpa only [sq] using RCLike.re_sq_le_normSq (M (b, a) (a, b))
    have hcs : RCLike.normSq (M (b, a) (a, b)) ≤
        RCLike.re (M (b, a) (b, a)) * RCLike.re (M (a, b) (a, b)) :=
      hM.posSemidef.normSq_le (b, a) (a, b)
    have hamgm :
        RCLike.re (M (b, a) (b, a)) * RCLike.re (M (a, b) (a, b)) ≤
          ((RCLike.re (M (b, a) (b, a)) + RCLike.re (M (a, b) (a, b))) / 2) ^ 2 := by
      nlinarith [sq_nonneg (RCLike.re (M (b, a) (b, a)) - RCLike.re (M (a, b) (a, b)))]
    have hsq :
        (RCLike.re (M (b, a) (a, b))) ^ 2 ≤
          ((RCLike.re (M (b, a) (b, a)) + RCLike.re (M (a, b) (a, b))) / 2) ^ 2 :=
      hre_sq.trans (hcs.trans hamgm)
    exact le_of_sq_le_sq hsq (by linarith)
  rw [trace_swapOperator_mul, map_sum]
  simp_rw [map_sum]
  calc
    ∑ i : m, ∑ j : m, RCLike.re (M (i, j) (j, i))
      ≤ ∑ i : m, ∑ j : m,
          (RCLike.re (M (i, j) (i, j)) + RCLike.re (M (j, i) (j, i))) / 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa using hentry j i
    _ = ((∑ i : m, ∑ j : m, RCLike.re (M (i, j) (i, j))) +
          (∑ i : m, ∑ j : m, RCLike.re (M (j, i) (j, i)))) / 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = (RCLike.re M.trace + RCLike.re M.trace) / 2 := by
        have htr1 : (∑ i : m, ∑ j : m, RCLike.re (M (i, j) (i, j))) = RCLike.re M.trace := by
          rw [Matrix.trace, map_sum, Fintype.sum_prod_type]
          rfl
        have htr2 : (∑ i : m, ∑ j : m, RCLike.re (M (j, i) (j, i))) = RCLike.re M.trace := by
          rw [Finset.sum_comm]
          exact htr1
        rw [htr1, htr2]
    _ = 1 := by
        have htr : RCLike.re M.trace = 1 := by rw [hM.trace, RCLike.one_re]
        rw [htr]
        norm_num

/-- The $2$-qubit maximally entangled Bell state $|\Phi^+\rangle\langle\Phi^+| =
\frac{1}{2} \sum_{i,j \in \mathrm{Fin}\,2} |ii\rangle\langle jj|$ on `Fin 2 × Fin 2`. -/
noncomputable def bellState (𝕜 : Type*) [RCLike 𝕜] :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
  (1 / 2 : ℝ) •
    vecMulVec (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : 𝕜) else 0)
      (star fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : 𝕜) else 0)

/-- The maximally mixed qubit state $\frac{1}{2} I_2$ is a density matrix. -/
theorem isDensityMatrix_half_one_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).IsDensityMatrix := by
  simpa [Fintype.card_fin] using isDensityMatrix_inv_card_smul_one (𝕜 := 𝕜) (m := Fin 2)

/-- The $2$-qubit Bell state belongs to $\Gamma^Q(\frac{1}{2} I_2, \frac{1}{2} I_2)$. -/
theorem bellState_mem_quantumCouplingSet (𝕜 : Type*) [RCLike 𝕜] :
    bellState 𝕜 ∈
      quantumCouplingSet ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) := by
  rw [mem_quantumCouplingSet]
  refine ⟨isDensityMatrix_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · have hpsd := posSemidef_vecMulVec_self_star
      (fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : 𝕜) else 0)
    exact hpsd.smul (by norm_num)
  · simp only [bellState, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply]
    simp [← add_smul]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bellState, partialTraceLeft_apply, vecMulVec_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bellState, partialTraceRight_apply, vecMulVec_apply]

private lemma re_trace_swapOperator_mul_bellState (𝕜 : Type*) [RCLike 𝕜] :
    RCLike.re (swapOperator 𝕜 (Fin 2) * bellState 𝕜).trace = 1 := by
  rw [trace_swapOperator_mul]
  simp only [bellState, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two]
  simp [RCLike.smul_re]
  norm_num

/-- The $2$-qubit Bell state achieves `IsMaxOn` for the SWAP fidelity on
$\Gamma^Q(\frac{1}{2} I_2, \frac{1}{2} I_2)$, with $F_S(\frac{1}{2} I_2, \frac{1}{2} I_2) = 1$,
and provides a joint non-vacuity witness with `(bellState 𝕜).det = 0`. -/
theorem bellState_isMaxOn_swapFidelity (𝕜 : Type*) [RCLike 𝕜] :
    IsMaxOn (fun M ↦ RCLike.re (swapOperator 𝕜 (Fin 2) * M).trace)
      (quantumCouplingSet ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)))
      (bellState 𝕜) := by
  intro M hM
  change RCLike.re (swapOperator 𝕜 (Fin 2) * M).trace ≤
    RCLike.re (swapOperator 𝕜 (Fin 2) * bellState 𝕜).trace
  rw [re_trace_swapOperator_mul_bellState]
  exact re_trace_swapOperator_mul_le_one_of_isDensityMatrix
    (isDensityMatrix_of_mem_quantumCouplingSet hM)

/-- Exact evaluation $F_S(\frac{1}{2} I_2, \frac{1}{2} I_2) = 1$. -/
theorem swapFidelity_half_one_fin_two_eq_one (𝕜 : Type*) [RCLike 𝕜] :
    swapFidelity ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) = 1 := by
  have heq := eq_swapFidelity_of_isMaxOn (bellState_mem_quantumCouplingSet 𝕜)
    (bellState_isMaxOn_swapFidelity 𝕜)
  exact heq.symm.trans (re_trace_swapOperator_mul_bellState 𝕜)

/-- Determinant of `bellState 𝕜` equals $0$. -/
theorem bellState_det_eq_zero (𝕜 : Type*) [RCLike 𝕜] :
    (bellState 𝕜).det = 0 :=
  det_eq_zero_of_isMaxOn_quantumCouplingSet (bellState_mem_quantumCouplingSet 𝕜)
    (bellState_isMaxOn_swapFidelity 𝕜)

/-- **$N = 1$ Boundary Counterexample (`README.md#formalization-notes`)**: for $N = 1$,
$\rho^A = \rho^B = (1)$ are
valid density matrices in $\Omega_1$, the unique feasible coupling $A = (1)$ in
$\Gamma^Q(\rho^A, \rho^B)$ achieves the maximum $F_S(\rho^A, \rho^B) = 1$, and yet
$\det(A) = 1 \ne 0$. -/
theorem swapFidelityMaximizer_det_ne_zero_fin_one :
    let ρ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
    ρ.IsDensityMatrix ∧
      A ∈ quantumCouplingSet ρ ρ ∧
      IsMaxOn (fun M ↦ RCLike.re (swapOperator ℂ (Fin 1) * M).trace)
        (quantumCouplingSet ρ ρ) A ∧
      RCLike.re (swapOperator ℂ (Fin 1) * A).trace = swapFidelity ρ ρ ∧
      A.det = 1 ∧
      A.det ≠ 0 := by
  intro ρ A
  have hρ : ρ.IsDensityMatrix := by
    refine isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, ?_⟩
    simp [ρ]
  have hA : A ∈ quantumCouplingSet ρ ρ := by
    rw [mem_quantumCouplingSet]
    refine ⟨isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, ?_⟩, ?_, ?_⟩
    · simp [A]
    · ext i j
      fin_cases i; fin_cases j
      simp [A, ρ, partialTraceLeft_apply]
    · ext i j
      fin_cases i; fin_cases j
      simp [A, ρ, partialTraceRight_apply]
  have huniq : ∀ M ∈ quantumCouplingSet ρ ρ, M = A := by
    intro M hM
    have htr : M.trace = 1 := (isDensityMatrix_of_mem_quantumCouplingSet hM).trace
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁; fin_cases j₂
    simpa [A, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using htr
  have hmax : IsMaxOn (fun M ↦ RCLike.re (swapOperator ℂ (Fin 1) * M).trace)
      (quantumCouplingSet ρ ρ) A := by
    intro M hM
    change RCLike.re (swapOperator ℂ (Fin 1) * M).trace ≤
      RCLike.re (swapOperator ℂ (Fin 1) * A).trace
    rw [huniq M hM]
  refine ⟨hρ, hA, hmax, eq_swapFidelity_of_isMaxOn hA hmax, det_one, ?_⟩
  simp [A]

/-- For $N = 1$, the paper's perturbation matrix `swapPerturbation ℂ (0 : Fin 1) 0` (where
$N = N^2 - N + 1 = 1$) has nonzero left partial trace (`1 ≠ 0`), showing where the proof
construction of $J$ requires $N \ge 2$. -/
theorem swapPerturbation_fin_one_partialTraceLeft_ne_zero :
    (swapPerturbation ℂ (0 : Fin 1) 0).partialTraceLeft ≠ 0 := by
  intro h
  have h00 := congr_fun₂ h 0 0
  simp [partialTraceLeft_apply] at h00

/-- For $N = 1$, the paper's perturbation matrix `swapPerturbation ℂ (0 : Fin 1) 0` has nonzero
right partial trace (`1 ≠ 0`). -/
theorem swapPerturbation_fin_one_partialTraceRight_ne_zero :
    (swapPerturbation ℂ (0 : Fin 1) 0).partialTraceRight ≠ 0 := by
  intro h
  have h00 := congr_fun₂ h 0 0
  simp [partialTraceRight_apply] at h00

end WitnessesAndCounterexample

end Papers.arxiv_2608_00906
