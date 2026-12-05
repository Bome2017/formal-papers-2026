module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2604_25042.LeastSquaresCompilation
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.SpecialFunctions.Exponential

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Unitary Approximation Error Bounds, Complexity Decompositions, Regularization, and Weighted Costs

This module formalizes in Lean with standard Lean axioms Sections 3.5--3.9 of Jack Weinberg and
Narayanan Rengaswamy, *Stabilizers for Compiling Logical Circuits under Hardware Constraints*
(`arXiv:2604.25042v1`).

We establish the Duhamel unitary approximation error bounds for general complete normed real
algebras and for skew-Hermitian and `su(2^n)` Hamiltonians in both Frobenius and `ℓ₂` operator
norms, prove subspace-monotonicity of Hilbert--Schmidt projection error, analyze the nullspace and
orthogonal-complement structure of `M` and `M ∘ A` together with asymptotic `O(2^{6n})` naive and
`O(2^{(ω + 2)n})` improved complexity bounds and parallel width bounds, prove convexity and ADMM
consensus equivalence for the `ℓ₂`-`ℓ₁` basis-regularized compilation objective, and construct the
weighted Hamiltonian cost operator `J` together with its Moore--Penrose optimal stabilizer
compiler and binary-weight reduction to unweighted projection compilation.

## Main declarations

* `Papers.arxiv_2604_25042.norm_exp_sub_exp_le`,
  `Papers.arxiv_2604_25042.norm_exp_sub_exp_le_of_norm_le`,
  `Papers.arxiv_2604_25042.exp_mem_unitaryGroup_of_conjTranspose_eq_neg`,
  `Papers.arxiv_2604_25042.unitary_approximation_error_frobenius_diff`,
  `Papers.arxiv_2604_25042.unitary_approximation_error_frobenius`,
  `Papers.arxiv_2604_25042.unitary_approximation_error_su`,
  `Papers.arxiv_2604_25042.unitary_approximation_error_l2Op`,
  `Papers.arxiv_2604_25042.unitary_approximation_error_l2Op_skewHermitian`,
  `Papers.arxiv_2604_25042.norm_sub_projAccessible_mono`: Duhamel exponential perturbation
  bounds, Frobenius and `ℓ₂`-operator unitary approximation bounds, and subspace monotonicity of
  accessible projection error.
* `Papers.arxiv_2604_25042.ker_incompatibilityMap`,
  `Papers.arxiv_2604_25042.incompatibilityMap_eq_neg_unitaryConjSu_of_mem_orthogonal`,
  `Papers.arxiv_2604_25042.ker_incompatibility_comp_inclusion`,
  `Papers.arxiv_2604_25042.kerIncompatibilityCompInclusionEquiv`,
  `Papers.arxiv_2604_25042.finrank_ker_incompatibility_comp_inclusion`,
  `Papers.arxiv_2604_25042.injective_incompatibility_comp_inclusion_iff_inf_eq_bot`,
  `Papers.arxiv_2604_25042.finrank_accessible_add_orthogonal`,
  `Papers.arxiv_2604_25042.projectionMinimizer_normal_eq`,
  `Papers.arxiv_2604_25042.projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le`,
  `Papers.arxiv_2604_25042.projectionMinimizer_eq_neg_adjoint_of_mem_orthogonal`: structural
  nullspace, orthogonal-complement, normal-equation, and partial-isometry adjoint characterizations
  of `M`, `M ∘ A`, and `projectionMinimizer`.
* `Papers.arxiv_2604_25042.naive_pseudoinverse_complexity_isBigO`,
  `Papers.arxiv_2604_25042.naive_total_complexity_isBigO`,
  `Papers.arxiv_2604_25042.improved_complexity_sum_isBigO`,
  `Papers.arxiv_2604_25042.improved_complexity_total_isBigO`,
  `Papers.arxiv_2604_25042.parallel_width_le`: asymptotic `IsBigO` time complexity bounds and
  parallel width bound.
* `Papers.arxiv_2604_25042.basisL1Norm`, `Papers.arxiv_2604_25042.convexOn_basisL1Norm`,
  `Papers.arxiv_2604_25042.l2L1RegularizedObjective`,
  `Papers.arxiv_2604_25042.convexOn_l2L1RegularizedObjective`,
  `Papers.arxiv_2604_25042.admm_consensus_sInf_eq`,
  `Papers.arxiv_2604_25042.l2L1RegularizedObjective_admm_splitting`: coordinate `ℓ₁` norm with
  respect to a real basis of `su(2^n)`, `ℓ₂`-`ℓ₁` regularized objective convexity, and ADMM
  consensus reformulation.
* `Papers.arxiv_2604_25042.weightedCostMatrixOperator`,
  `Papers.arxiv_2604_25042.weightedCostOperator`,
  `Papers.arxiv_2604_25042.weightedCompilationLoss`,
  `Papers.arxiv_2604_25042.weightedProjectionMinimizer`,
  `Papers.arxiv_2604_25042.weighted_projection_minimizer_isLeastSquaresSol`,
  `Papers.arxiv_2604_25042.weighted_projection_minimizer_minNorm`,
  `Papers.arxiv_2604_25042.weightedCompiledHamiltonian_codespace_action`,
  `Papers.arxiv_2604_25042.weightedCompilationLoss_eq_compilationLoss_of_orthonormalBasis`:
  weighted Hamiltonian cost operator `J` on matrices and `su(2^n)`, Moore--Penrose optimal weighted
  stabilizer, codespace exactness, and binary-cost specialization.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`):

* Section 3.5, Theorem 3.25 (`thm:unitary-error`, lines 605--624) and Remark 3.26 (lines
  626--629): `norm_exp_sub_exp_le`, `norm_exp_sub_exp_le_of_norm_le`,
  `exp_mem_unitaryGroup_of_conjTranspose_eq_neg`, `unitary_approximation_error_frobenius_diff`,
  `unitary_approximation_error_frobenius`, `unitary_approximation_error_su`,
  `unitary_approximation_error_l2Op`, `unitary_approximation_error_l2Op_skewHermitian`,
  `accessibleSubmodule_mono`, `norm_sub_projAccessible_mono`.
* Section 3.6, Table 1 (`tab:complexity`, lines 632--657):
  `naive_pseudoinverse_complexity_isBigO`, `naive_total_complexity_isBigO`.
* Section 3.7, Theorem 3.27 (`thm:improved-complexity`, lines 659--725) and Remark 3.28 (lines
  727--732): `ker_incompatibilityMap`, `incompatibilityMap_eq_neg_unitaryConjSu_of_mem_orthogonal`,
  `ker_incompatibility_comp_inclusion`, `kerIncompatibilityCompInclusionEquiv`,
  `finrank_ker_incompatibility_comp_inclusion`,
  `injective_incompatibility_comp_inclusion_iff_inf_eq_bot`, `finrank_accessible_add_orthogonal`,
  `incompatibilityMap_eq_neg_orthogonal_proj`,
  `incompatibilityMap_comp_stabilizerInclusion_of_mem_orthogonal`, `projectionMinimizer_normal_eq`,
  `projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le`,
  `projectionMinimizer_eq_neg_adjoint_of_mem_orthogonal`, `step_a_conjTranspose_isBigO`,
  `improved_complexity_sum_isBigO`, `improved_complexity_total_isBigO`, `parallel_width_le`.
* Section 3.8 (`subsec:Regularization`, lines 735--753), Equation (`l1-l2 minimization`):
  `basisL1Norm`, `basisL1Norm_eq_sum_fintype`, `convexOn_basisL1Norm`,
  `l2L1RegularizedObjective`, `l2L1RegularizedObjective_zero`,
  `convexOn_l2L1RegularizedObjective`, `admm_consensus_sInf_eq`,
  `l2L1RegularizedObjective_admm_splitting`.
* Section 3.9 (`subsec:Weighted-Hamiltonians`, lines 756--777), Definition 3.29
  (`def:Hamiltonian-cost`): `weightedCostMatrixOperator`, `weightedCostOperator`,
  `coe_weightedCostOperator_apply`, `weightedCostOperator_apply`,
  `weightedCostOperator_apply_of_norm_eq_one`, `weightedCompilationLoss`,
  `weightedProjectionMinimizer`, `weighted_projection_minimizer_isLeastSquaresSol`,
  `weighted_projection_minimizer_minNorm`, `existsUnique_minNorm_weightedCompilationLoss`,
  `weightedCompiledHamiltonian`, `weightedCompiledHamiltonian_codespace_action`,
  `weightedCompilationLoss_eq_compilationLoss_of_orthonormalBasis`.

## Formalization Notes

1. In `arXiv:2604.25042v1`, Theorem `\label{thm:unitary-error}` states
   `‖exp(H) - exp(V)‖ ≤ ‖H - V‖ exp(‖H‖)` for `V = proj_ℋ H` in *any* sub-multiplicative norm by
   substituting `max(‖H‖, ‖V‖) = ‖H‖`. Because `proj_ℋ` is orthogonal with respect to the
   Hilbert--Schmidt inner product, `‖V‖ ≤ ‖H‖` need not hold in arbitrary similarity-rescaled
   sub-multiplicative norms. Here we establish the general unital Banach-algebra bound with
   `max ‖H‖ ‖V‖` (`norm_exp_sub_exp_le`), its specialization under `‖V‖ ≤ ‖H‖`
   (`norm_exp_sub_exp_le_of_norm_le`, `unitary_approximation_error_l2Op`), and the unconditional
   skew-Hermitian bounds in the Frobenius and `ℓ₂` operator norms
   (`unitary_approximation_error_frobenius`, `unitary_approximation_error_su`,
   `unitary_approximation_error_l2Op_skewHermitian`).
2. In the proof of Theorem `\label{thm:improved-complexity}`, `(M ∘ A)` is in general
   `-proj_{ℋ⊥} ∘ Ad_C ∘ A` rather than isometric on `(ker(M ∘ A))⊥`. We establish the exact
   nullspace isomorphism `ker(M ∘ A) ≃ₗ[ℝ] ℋ ⊓ su(C⊥)`, the repaired partial-isometry adjoint
   formula `(projectionMinimizer = -(M ∘ A)† M(H_naive))` whenever `Ad_C ∘ A` maps `(ker(M ∘ A))⊥`
   into `ℋ⊥` (`projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le`), and the asymptotic
   `O(2^{(ω + 2)n})` complexity bound from `dim ℋ + dim ℋ⊥ = 2^{2n} - 1`.
-/

public section

noncomputable section

open scoped Asymptotics InnerProductSpace Matrix

namespace Papers.arxiv_2604_25042

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Repaired Unitary Approximation Error Bounds and Subspace Monotonicity -/

/-- In any complete normed `ℝ`-algebra whose identity element satisfies `‖1‖ ≤ 1`, the difference
of exponentials satisfies `‖exp H - exp V‖ ≤ ‖H - V‖ * Real.exp (max ‖H‖ ‖V‖)`. -/
theorem norm_exp_sub_exp_le {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (hone : ‖(1 : R)‖ ≤ 1) (H V : R) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ * Real.exp (max ‖H‖ ‖V‖) := by
  have hduh : NormedSpace.exp H - NormedSpace.exp V =
      ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V) := by
    simpa only [add_sub_cancel] using TauCeti.exp_add_sub_exp_eq_integral V (H - V)
  rw [hduh]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V)‖ ≤
        ‖H - V‖ * Real.exp (max ‖H‖ ‖V‖) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have he₁ : ‖NormedSpace.exp ((1 - t) • H)‖ ≤ Real.exp (‖H‖ * (1 - t)) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht1] using
        TauCeti.norm_exp_smul_le hone H (1 - t)
    have he₂ : ‖NormedSpace.exp (t • V)‖ ≤ Real.exp (‖V‖ * t) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ht0] using
        TauCeti.norm_exp_smul_le hone V t
    have hexp_le : Real.exp (‖H‖ * (1 - t) + ‖V‖ * t) ≤ Real.exp (max ‖H‖ ‖V‖) := by
      rw [Real.exp_le_exp]
      have hH_le : ‖H‖ * (1 - t) ≤ max ‖H‖ ‖V‖ * (1 - t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ht1
      have hV_le : ‖V‖ * t ≤ max ‖H‖ ‖V‖ * t :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ht0
      linarith
    calc
      ‖NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V)‖
          ≤ ‖NormedSpace.exp ((1 - t) • H) * (H - V)‖ * ‖NormedSpace.exp (t • V)‖ :=
            norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((1 - t) • H)‖ * ‖H - V‖) * ‖NormedSpace.exp (t • V)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (Real.exp (‖H‖ * (1 - t)) * ‖H - V‖) * Real.exp (‖V‖ * t) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right he₁ (norm_nonneg _)) he₂
              (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      _ = ‖H - V‖ * Real.exp (‖H‖ * (1 - t) + ‖V‖ * t) := by rw [Real.exp_add]; ring
      _ ≤ ‖H - V‖ * Real.exp (max ‖H‖ ‖V‖) :=
            mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- In any complete normed `ℝ`-algebra with `‖1‖ ≤ 1`, if `‖V‖ ≤ ‖H‖`, then
`‖exp H - exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖`. -/
theorem norm_exp_sub_exp_le_of_norm_le {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (hone : ‖(1 : R)‖ ≤ 1) {H V : R} (hV : ‖V‖ ≤ ‖H‖) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖ := by
  simpa only [max_eq_left hV] using norm_exp_sub_exp_le hone H V

/-- The matrix exponential of any skew-Hermitian complex matrix `A` (`Aᴴ = -A`) lies in
`Matrix.unitaryGroup N ℂ`. -/
theorem exp_mem_unitaryGroup_of_conjTranspose_eq_neg {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : Aᴴ = -A) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup N ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hA,
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

private lemma skewHermitian_real_smul {N : Type*} {A : Matrix N N ℂ} (hA : Aᴴ = -A) (r : ℝ) :
    (r • A)ᴴ = -(r • A) := by
  rw [Matrix.conjTranspose_smul, star_trivial, hA, smul_neg]

private lemma exp_congr_top_matrix {N : Type*} [Fintype N] [DecidableEq N]
    {τ₁ τ₂ : TopologicalSpace (Matrix N N ℂ)} (hτ : τ₁ = τ₂)
    (h₁ : @IsTopologicalRing (Matrix N N ℂ) τ₁ _)
    (h₂ : @IsTopologicalRing (Matrix N N ℂ) τ₂ _)
    (A : Matrix N N ℂ) :
    @NormedSpace.exp (Matrix N N ℂ) _ τ₁ h₁ A =
      @NormedSpace.exp (Matrix N N ℂ) _ τ₂ h₂ A := by
  subst hτ
  rfl

private lemma exp_frobenius_eq_exp {N : Type*} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) :
    (open scoped Matrix.Norms.Frobenius in
      let _ : TopologicalSpace (Matrix N N ℂ) :=
        (Matrix.frobeniusNormedRing (m := N) (α := ℂ)).toMetricSpace
          |>.toUniformSpace |>.toTopologicalSpace
      NormedSpace.exp A) = NormedSpace.exp A :=
  exp_congr_top_matrix rfl
    (open scoped Matrix.Norms.Frobenius in
      let _ : TopologicalSpace (Matrix N N ℂ) :=
        (Matrix.frobeniusNormedRing (m := N) (α := ℂ)).toMetricSpace
          |>.toUniformSpace |>.toTopologicalSpace
      inferInstance)
    inferInstance A

open scoped Matrix.Norms.Frobenius in
/-- For skew-Hermitian matrices `H` and `V`, the Frobenius distance between their matrix
exponentials is bounded directly by `‖H - V‖`. -/
theorem unitary_approximation_error_frobenius_diff {N : Type*} [Fintype N] [DecidableEq N]
    {H V : Matrix N N ℂ} (hH : Hᴴ = -H) (hV : Vᴴ = -V) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ := by
  let _ : @CompleteSpace (Matrix N N ℂ)
      (Matrix.frobeniusNormedAddCommGroup (m := N) (n := N) (α := ℂ)).toUniformSpace :=
    inferInstanceAs (CompleteSpace (N → N → ℂ))
  have hduh := @TauCeti.exp_add_sub_exp_eq_integral (Matrix N N ℂ)
    Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra _ V (H - V)
  simp_rw [add_sub_cancel, exp_frobenius_eq_exp] at hduh
  rw [hduh]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V)‖ ≤ ‖H - V‖ := by
    intro t _
    let U₁ : Matrix.unitaryGroup N ℂ :=
      ⟨NormedSpace.exp ((1 - t) • H),
        exp_mem_unitaryGroup_of_conjTranspose_eq_neg (skewHermitian_real_smul hH (1 - t))⟩
    let U₂ : Matrix.unitaryGroup N ℂ :=
      ⟨NormedSpace.exp (t • V),
        exp_mem_unitaryGroup_of_conjTranspose_eq_neg (skewHermitian_real_smul hV t)⟩
    have heq : ‖(U₁ : Matrix N N ℂ) * (H - V) * (U₂ : Matrix N N ℂ)‖ = ‖H - V‖ := by
      rw [Matrix.mul_assoc, Matrix.frobenius_norm_unitary_mul U₁ _,
        Matrix.frobenius_norm_mul_unitary _ U₂]
    exact heq.le
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

open scoped Matrix.Norms.Frobenius in
/-- Repaired Frobenius-norm unitary approximation bound for skew-Hermitian matrices `H` and `V`:
`‖exp H - exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖`. -/
theorem unitary_approximation_error_frobenius {N : Type*} [Fintype N] [DecidableEq N]
    {H V : Matrix N N ℂ} (hH : Hᴴ = -H) (hV : Vᴴ = -V) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖ := by
  calc
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ :=
      unitary_approximation_error_frobenius_diff hH hV
    _ = ‖H - V‖ * 1 := (mul_one _).symm
    _ ≤ ‖H - V‖ * Real.exp ‖H‖ :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg H)) (norm_nonneg (H - V))

open scoped Matrix.Norms.Frobenius in
/-- Unitary approximation error bound on `su(2 ^ n)` for the Hilbert--Schmidt orthogonal projection
`projAccessible ℋ hℋ H` onto any accessible Lie subalgebra `ℋ ≤ su(2 ^ n)`. -/
theorem unitary_approximation_error_su {n : ℕ}
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    ‖NormedSpace.exp H.1 - NormedSpace.exp (projAccessible ℋ hℋ H).1‖ ≤
      ‖H - projAccessible ℋ hℋ H‖ * Real.exp ‖H‖ := by
  have hH : H.1ᴴ = -H.1 := (LieAlgebra.Unitary.mem_su.mp H.2).1
  have hV : (projAccessible ℋ hℋ H).1ᴴ = -(projAccessible ℋ hℋ H).1 :=
    (LieAlgebra.Unitary.mem_su.mp (projAccessible ℋ hℋ H).2).1
  rw [su_norm_eq_frobenius (H - projAccessible ℋ hℋ H), su_norm_eq_frobenius H, Submodule.coe_sub]
  exact unitary_approximation_error_frobenius hH hV

open scoped Matrix.Norms.L2Operator in
/-- In the `ℓ₂` operator norm, any complex matrices `H` and `V` satisfying `‖V‖ ≤ ‖H‖` obey
`‖exp H - exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖`. -/
theorem unitary_approximation_error_l2Op {N : Type*} [Fintype N] [DecidableEq N]
    {H V : Matrix N N ℂ} (hV : ‖V‖ ≤ ‖H‖) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖ := by
  let _ : NormedAlgebra ℝ (Matrix N N ℂ) := Matrix.l2OpNormedAlgebraReal
  exact norm_exp_sub_exp_le_of_norm_le Matrix.l2_opNorm_one_le hV

open scoped Matrix.Norms.L2Operator in
/-- In the `ℓ₂` operator norm, skew-Hermitian matrices `H` and `V` unconditionally satisfy both
`‖exp H - exp V‖ ≤ ‖H - V‖` and `‖exp H - exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖`. -/
theorem unitary_approximation_error_l2Op_skewHermitian {N : Type*} [Fintype N] [DecidableEq N]
    {H V : Matrix N N ℂ} (hH : Hᴴ = -H) (hV : Vᴴ = -V) :
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ ∧
      ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ * Real.exp ‖H‖ := by
  let _ : NormedAlgebra ℝ (Matrix N N ℂ) := Matrix.l2OpNormedAlgebraReal
  have hduh : NormedSpace.exp H - NormedSpace.exp V =
      ∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V) := by
    simpa only [add_sub_cancel] using TauCeti.exp_add_sub_exp_eq_integral V (H - V)
  have hdiff : ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ := by
    rw [hduh]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖NormedSpace.exp ((1 - t) • H) * (H - V) * NormedSpace.exp (t • V)‖ ≤ ‖H - V‖ := by
      intro t _
      let U₁ : Matrix.unitaryGroup N ℂ :=
        ⟨NormedSpace.exp ((1 - t) • H),
          exp_mem_unitaryGroup_of_conjTranspose_eq_neg (skewHermitian_real_smul hH (1 - t))⟩
      let U₂ : Matrix.unitaryGroup N ℂ :=
        ⟨NormedSpace.exp (t • V),
          exp_mem_unitaryGroup_of_conjTranspose_eq_neg (skewHermitian_real_smul hV t)⟩
      have heq : ‖(U₁ : Matrix N N ℂ) * (H - V) * (U₂ : Matrix N N ℂ)‖ = ‖H - V‖ := by
        rw [Matrix.mul_assoc, Matrix.l2_opNorm_unitary_mul U₁ _,
          Matrix.l2_opNorm_mul_unitary _ U₂]
      exact heq.le
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  refine ⟨hdiff, ?_⟩
  calc
    ‖NormedSpace.exp H - NormedSpace.exp V‖ ≤ ‖H - V‖ := hdiff
    _ = ‖H - V‖ * 1 := (mul_one _).symm
    _ ≤ ‖H - V‖ * Real.exp ‖H‖ :=
      mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg H)) (norm_nonneg (H - V))

/-- Inclusion of accessible Lie subalgebras induces inclusion of their accessible submodules in
`su(2 ^ n)`. -/
theorem accessibleSubmodule_mono {n : ℕ}
    {ℋ₁ ℋ₂ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hle : ℋ₁ ≤ ℋ₂) (hℋ₂ : ℋ₂ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    accessibleSubmodule ℋ₁ (hle.trans hℋ₂) ≤ accessibleSubmodule ℋ₂ hℋ₂ := by
  intro X hX
  rw [mem_accessibleSubmodule_iff] at hX ⊢
  exact hle hX

/-- Enlarging the accessible Lie subalgebra `ℋ₁ ≤ ℋ₂` never increases the Hilbert--Schmidt
projection error `‖H - proj_ℋ H‖`. -/
theorem norm_sub_projAccessible_mono {n : ℕ}
    {ℋ₁ ℋ₂ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hle : ℋ₁ ≤ ℋ₂) (hℋ₂ : ℋ₂ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    ‖H - projAccessible ℋ₂ hℋ₂ H‖ ≤ ‖H - projAccessible ℋ₁ (hle.trans hℋ₂) H‖ := by
  let U₂ := accessibleSubmodule ℋ₂ hℋ₂
  let v₁ := projAccessible ℋ₁ (hle.trans hℋ₂) H
  have hv₁ : v₁ ∈ U₂ :=
    accessibleSubmodule_mono hle hℋ₂
      ((mem_accessibleSubmodule_iff ℋ₁ (hle.trans hℋ₂) v₁).mpr
        (projAccessible_apply_mem ℋ₁ (hle.trans hℋ₂) H))
  have horth : ⟪H - U₂.starProjection H, U₂.starProjection H - v₁⟫_ℝ = 0 :=
    U₂.starProjection_inner_eq_zero H _ (U₂.sub_mem (U₂.starProjection_apply_mem H) hv₁)
  have hdecomp : H - v₁ = (H - U₂.starProjection H) + (U₂.starProjection H - v₁) := by abel
  have hpyth : ‖H - v₁‖ ^ 2 =
      ‖H - U₂.starProjection H‖ ^ 2 + ‖U₂.starProjection H - v₁‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [projAccessible_def ℋ₂ hℋ₂, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [sq_nonneg ‖U₂.starProjection H - v₁‖]

/-- Enlarging the accessible Lie subalgebra `ℋ₁ ≤ ℋ₂` monotonically tightens the upper bound
`‖H - proj_ℋ H‖ * Real.exp ‖H‖` on unitary approximation error. -/
theorem unitary_error_bound_mono {n : ℕ}
    {ℋ₁ ℋ₂ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hle : ℋ₁ ≤ ℋ₂) (hℋ₂ : ℋ₂ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (H : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    ‖H - projAccessible ℋ₂ hℋ₂ H‖ * Real.exp ‖H‖ ≤
      ‖H - projAccessible ℋ₁ (hle.trans hℋ₂) H‖ * Real.exp ‖H‖ :=
  mul_le_mul_of_nonneg_right (norm_sub_projAccessible_mono hle hℋ₂ H) (Real.exp_nonneg _)

/-! ### Section 2: Structural Decompositions of `M` and `M ∘ A` and Improved Complexity -/

/-- Canonical real linear isomorphism between `ker (M ∘ A)` and the intersection
`accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK` (`ℋ ∩ su(C⊥)`). -/
def kerIncompatibilityCompInclusionEquiv {n k : ℕ} (hk : k ≤ n)
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    LinearMap.ker
        ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap ≃ₗ[ℝ]
      ↥(accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK) :=
  let φ : LinearMap.ker
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap →ₗ[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
    (unitaryConjSu hC).toLinearMap ∘ₗ (stabilizerInclusion hk hK).toLinearMap ∘ₗ
      (LinearMap.ker
        ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap).subtype
  let f := φ.codRestrict (accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK) fun u ↦ by
    have hu : incompatibilityMap hC ℋ hℋ (stabilizerInclusion hk hK u.1) = 0 :=
      LinearMap.mem_ker.mp u.2
    rw [incompatibilityMap_apply, sub_eq_zero, projAccessible_eq_self_iff,
      ← mem_accessibleSubmodule_iff ℋ hℋ] at hu
    have hstab : φ u ∈ stabilizerSubmodule hk C K hC hK := by
      rw [mem_stabilizerSubmodule_iff, mem_stabilizerSubalgebra_iff]
      exact ⟨u.1.1, u.1.2, (coe_unitaryConjSu_stabilizerInclusion hk hC hK u.1).symm⟩
    exact ⟨hu, hstab⟩
  LinearEquiv.ofBijective f
    ⟨fun u v huv ↦ Subtype.ext <|
      stabilizerInclusion_injective hk hK ((unitaryConjSu hC).injective (Subtype.mk.inj huv)),
     fun y ↦ by
      have hacc : y.1 ∈ accessibleSubmodule ℋ hℋ := y.2.1
      have hstab : y.1 ∈ stabilizerSubmodule hk C K hC hK := y.2.2
      rw [mem_stabilizerSubmodule_iff, mem_stabilizerSubalgebra_iff] at hstab
      obtain ⟨H_stab, hSu, hEq⟩ := hstab
      let u : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) := ⟨H_stab, hSu⟩
      have hu_eq : unitaryConjSu hC (stabilizerInclusion hk hK u) = y.1 :=
        Subtype.ext ((coe_unitaryConjSu_stabilizerInclusion hk hC hK u).trans hEq)
      have hker : u ∈ LinearMap.ker
          ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap := by
        change incompatibilityMap hC ℋ hℋ (stabilizerInclusion hk hK u) = 0
        rw [incompatibilityMap_apply, hu_eq, sub_eq_zero, projAccessible_eq_self_iff]
        exact (mem_accessibleSubmodule_iff ℋ hℋ y.1).mp hacc
      exact ⟨⟨u, hker⟩, Subtype.ext hu_eq⟩⟩

section StructuralDecompositions

variable {n k : ℕ} (hk : k ≤ n) {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
  (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))

/-- The kernel of `incompatibilityMap hC ℋ hℋ` is `Cᴴ ℋ C`, the image of `accessibleSubmodule ℋ hℋ`
under `(unitaryConjSu hC).symm`. -/
theorem ker_incompatibilityMap :
    LinearMap.ker (incompatibilityMap hC ℋ hℋ).toLinearMap =
      (accessibleSubmodule ℋ hℋ).map (unitaryConjSu hC).symm.toLinearEquiv.toLinearMap := by
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, incompatibilityMap_apply, sub_eq_zero,
    projAccessible_eq_self_iff, ← mem_accessibleSubmodule_iff ℋ hℋ, Submodule.mem_map]
  refine ⟨fun hv ↦ ⟨unitaryConjSu hC v, hv,
      LinearIsometryEquiv.symm_apply_apply (unitaryConjSu hC) v⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  simpa only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply] using hw

/-- `incompatibilityMap hC ℋ hℋ` equals minus the orthogonal projection onto
`(accessibleSubmodule ℋ hℋ)ᗮ` composed with `unitaryConjSu hC`. -/
theorem incompatibilityMap_eq_neg_orthogonal_proj (v : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    incompatibilityMap hC ℋ hℋ v =
      -(accessibleSubmodule ℋ hℋ)ᗮ.starProjection (unitaryConjSu hC v) := by
  rw [incompatibilityMap_apply, projAccessible_def, Submodule.starProjection_orthogonal_val,
    neg_sub]

/-- On the orthogonal complement `(ker M)ᗮ = (Cᴴ ℋ C)ᗮ`, the incompatibility map acts as
`v ↦ -C v Cᴴ`. -/
theorem incompatibilityMap_eq_neg_unitaryConjSu_of_mem_orthogonal
    {v : LieAlgebra.Unitary.su (Fin (2 ^ n))}
    (hv : v ∈ (LinearMap.ker (incompatibilityMap hC ℋ hℋ).toLinearMap)ᗮ) :
    incompatibilityMap hC ℋ hℋ v = -unitaryConjSu hC v := by
  have hmem : unitaryConjSu hC v ∈ (accessibleSubmodule ℋ hℋ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw_ker : (unitaryConjSu hC).symm w ∈
        LinearMap.ker (incompatibilityMap hC ℋ hℋ).toLinearMap := by
      rw [ker_incompatibilityMap]; exact ⟨w, hw, rfl⟩
    have hinner : ⟪(unitaryConjSu hC).symm w, v⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ hw_ker
    calc
      ⟪w, unitaryConjSu hC v⟫_ℝ
          = ⟪unitaryConjSu hC ((unitaryConjSu hC).symm w), unitaryConjSu hC v⟫_ℝ := by
              rw [LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪(unitaryConjSu hC).symm w, v⟫_ℝ := (unitaryConjSu hC).inner_map_map _ _
      _ = 0 := hinner
  rw [incompatibilityMap_eq_neg_orthogonal_proj,
    (accessibleSubmodule ℋ hℋ)ᗮ.starProjection_eq_self_iff.mpr hmem]

/-- Whenever `unitaryConjSu hC (stabilizerInclusion hk hK u)` lies in `(accessibleSubmodule ℋ hℋ)ᗮ`,
`(M ∘ A) u` equals `-unitaryConjSu hC (stabilizerInclusion hk hK u)`. -/
theorem incompatibilityMap_comp_stabilizerInclusion_of_mem_orthogonal
    {u : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))}
    (hu : unitaryConjSu hC (stabilizerInclusion hk hK u) ∈ (accessibleSubmodule ℋ hℋ)ᗮ) :
    ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)) u =
      -unitaryConjSu hC (stabilizerInclusion hk hK u) := by
  rw [ContinuousLinearMap.comp_apply, incompatibilityMap_eq_neg_orthogonal_proj,
    (accessibleSubmodule ℋ hℋ)ᗮ.starProjection_eq_self_iff.mpr hu]

/-- Preimage characterization of `ker (M ∘ A)`: the nullspace of `M ∘ A` is `A⁻¹(Cᴴ ℋ C)`. -/
theorem ker_incompatibility_comp_inclusion :
    LinearMap.ker ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap =
      Submodule.comap (stabilizerInclusion hk hK).toLinearMap
        ((accessibleSubmodule ℋ hℋ).map (unitaryConjSu hC).symm.toLinearEquiv.toLinearMap) := by
  rw [← ker_incompatibilityMap hC ℋ hℋ]
  rfl

/-- Underlying `su(2 ^ n)` element of `kerIncompatibilityCompInclusionEquiv`. -/
theorem coe_kerIncompatibilityCompInclusionEquiv_apply
    (u : LinearMap.ker
      ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap) :
    (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ u :
        LieAlgebra.Unitary.su (Fin (2 ^ n))) =
      unitaryConjSu hC (stabilizerInclusion hk hK u.1) := by
  rfl

/-- The real dimension of `ker (M ∘ A)` equals the real dimension of `ℋ ∩ su(C⊥)`. -/
theorem finrank_ker_incompatibility_comp_inclusion :
    Module.finrank ℝ
        (LinearMap.ker
          ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap) =
      Module.finrank ℝ ↥(accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK) :=
  (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ).finrank_eq

/-- The composite operator `M ∘ A` is injective if and only if `ℋ` and `su(C⊥)` intersect
trivially (`accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK = ⊥`). -/
theorem injective_incompatibility_comp_inclusion_iff_inf_eq_bot :
    Function.Injective ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)) ↔
      accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK = ⊥ := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro y hy
    let u := (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ).symm ⟨y, hy⟩
    let v : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) := u.1
    have hv0 : v = 0 := by
      have hmem : v ∈ LinearMap.ker
          ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap := u.2
      rwa [hbot, Submodule.mem_bot] at hmem
    have hy_eq : (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ u :
        LieAlgebra.Unitary.su (Fin (2 ^ n))) = y :=
      congrArg Subtype.val
        ((kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ).apply_symm_apply ⟨y, hy⟩)
    rw [← hy_eq, coe_kerIncompatibilityCompInclusionEquiv_apply]
    change unitaryConjSu hC (stabilizerInclusion hk hK v) = 0
    rw [hv0, map_zero, map_zero]
  · intro hbot
    rw [Submodule.eq_bot_iff]
    intro u hu
    let z : LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
      (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ ⟨u, hu⟩).1
    have himg : z = 0 := by
      have hmem : z ∈ accessibleSubmodule ℋ hℋ ⊓ stabilizerSubmodule hk C K hC hK :=
        (kerIncompatibilityCompInclusionEquiv hk hC hK ℋ hℋ ⟨u, hu⟩).2
      rwa [hbot, Submodule.mem_bot] at hmem
    have hval : z = unitaryConjSu hC (stabilizerInclusion hk hK u) := by
      exact coe_kerIncompatibilityCompInclusionEquiv_apply hk hC hK ℋ hℋ ⟨u, hu⟩
    rw [hval] at himg
    have hsu0 : stabilizerInclusion hk hK u = 0 :=
      (unitaryConjSu hC).injective (by simpa only [map_zero] using himg)
    exact stabilizerInclusion_injective hk hK (by simpa only [map_zero] using hsu0)

/-- Orthogonal dimension identity in `su(2 ^ n)`:
`dim_ℝ ℋ + dim_ℝ ℋᗮ = 2 ^ (2 * n) - 1`. -/
theorem finrank_accessible_add_orthogonal :
    Module.finrank ℝ (accessibleSubmodule ℋ hℋ) +
      Module.finrank ℝ (accessibleSubmodule ℋ hℋ)ᗮ = 2 ^ (2 * n) - 1 := by
  rw [Submodule.finrank_add_finrank_orthogonal (accessibleSubmodule ℋ hℋ), finrank_su_two_pow]

/-- Normal equation satisfied by `projectionMinimizer`:
`(M ∘ A)† ((M ∘ A) H_stab^*) = -(M ∘ A)† M(K (H_logical ⊕ 0) Kᴴ)`. -/
theorem projectionMinimizer_normal_eq
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).adjoint
        (((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK))
          (projectionMinimizer hk hC hK ℋ hℋ H_logical)) =
      -((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).adjoint
        (incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) := by
  let T := (incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)
  let b := -incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)
  have hls : ContinuousLinearMap.IsLeastSquaresSol T b
      (projectionMinimizer hk hC hK ℋ hℋ H_logical) := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    intro H'
    simpa only [T, b, ← compilationLoss_eq_norm_sq] using
      projectionMinimizer_isLeastSquaresSol hk hC hK ℋ hℋ H_logical H'
  have hnorm_eq : T.adjoint (T (projectionMinimizer hk hC hK ℋ hℋ H_logical) - b) = 0 :=
    ContinuousLinearMap.isLeastSquaresSol_iff_normal_eq.mp hls
  rw [map_sub, sub_eq_zero] at hnorm_eq
  simpa only [T, b, map_neg] using hnorm_eq

private lemma adjoint_apply_mem_ker_orthogonal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (y : F) :
    T.adjoint y ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hTx : T x = 0 := hx
  rw [hTx, inner_zero_left]

/-- Repaired partial-isometry adjoint formula for `projectionMinimizer`: whenever `Ad_C ∘ A` maps
`(ker (M ∘ A))ᗮ` into `ℋᗮ`, `M ∘ A` acts as a partial isometry and the unique minimum-norm optimal
stabilizer is `-(M ∘ A)† M(K (H_logical ⊕ 0) Kᴴ)`. -/
theorem projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le
    (horth : ∀ u ∈ (LinearMap.ker
        ((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap)ᗮ,
      unitaryConjSu hC (stabilizerInclusion hk hK u) ∈ (accessibleSubmodule ℋ hℋ)ᗮ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    projectionMinimizer hk hC hK ℋ hℋ H_logical =
      -((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).adjoint
        (incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) := by
  let T := (incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)
  let Kker := LinearMap.ker T.toLinearMap
  let b := -incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)
  let x₀ := T.adjoint b
  have hx₀_orth : x₀ ∈ Kkerᗮ := adjoint_apply_mem_ker_orthogonal T b
  have hTT : ∀ u ∈ Kkerᗮ, T.adjoint (T u) = u := by
    intro u hu
    apply ext_inner_right ℝ
    intro w
    let w_ker := Kker.starProjection w
    let w_orth := Kkerᗮ.starProjection w
    have hw_decomp : w = w_ker + w_orth :=
      (Submodule.starProjection_add_starProjection_orthogonal w).symm
    have hTw_ker : T w_ker = 0 := Kker.starProjection_apply_mem w
    have hTw : T w = T w_orth := by
      conv_lhs => rw [hw_decomp]
      rw [map_add, hTw_ker, zero_add]
    have hTu_eq : T u = -unitaryConjSu hC (stabilizerInclusion hk hK u) :=
      incompatibilityMap_comp_stabilizerInclusion_of_mem_orthogonal hk hC hK ℋ hℋ (horth u hu)
    have hTw_orth_eq : T w_orth = -unitaryConjSu hC (stabilizerInclusion hk hK w_orth) :=
      incompatibilityMap_comp_stabilizerInclusion_of_mem_orthogonal hk hC hK ℋ hℋ
        (horth w_orth (Kkerᗮ.starProjection_apply_mem w))
    have huw_ker : ⟪u, w_ker⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal Kker u).mp hu w_ker (Kker.starProjection_apply_mem w)
    have hiso : ⟪stabilizerInclusion hk hK u, stabilizerInclusion hk hK w_orth⟫_ℝ =
        ⟪u, w_orth⟫_ℝ := by
      rw [stabilizerInclusion_def]
      exact (stabilizerInclusionLinearIsometry hk hK).inner_map_map u w_orth
    rw [ContinuousLinearMap.adjoint_inner_left, hTw, hTu_eq, hTw_orth_eq, inner_neg_left,
      inner_neg_right, neg_neg, (unitaryConjSu hC).inner_map_map, hiso]
    conv_rhs => rw [hw_decomp]
    rw [inner_add_right, huw_ker, zero_add]
  have hls : ContinuousLinearMap.IsLeastSquaresSol T b x₀ := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_normal_eq, map_sub, hTT x₀ hx₀_orth]
    exact sub_self (T.adjoint b)
  have hmin_x₀ : ∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      compilationLoss hk hC hK ℋ hℋ H_logical x₀ ≤
        compilationLoss hk hC hK ℋ hℋ H_logical H' := by
    intro H'
    rw [compilationLoss_eq_norm_sq, compilationLoss_eq_norm_sq]
    exact ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp hls H'
  have hnorm_x₀ : ∀ H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      (∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        compilationLoss hk hC hK ℋ hℋ H_logical H_stab ≤
          compilationLoss hk hC hK ℋ hℋ H_logical H') →
      ‖x₀‖ ≤ ‖H_stab‖ := by
    intro H_stab hmin_stab
    have hls_stab : ContinuousLinearMap.IsLeastSquaresSol T b H_stab := by
      rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
      intro H'
      simpa only [T, b, ← compilationLoss_eq_norm_sq] using hmin_stab H'
    have hdiff_ker : H_stab - x₀ ∈ Kker := by
      change T (H_stab - x₀) = 0
      rw [map_sub, sub_eq_zero]
      exact ContinuousLinearMap.apply_eq_of_isLeastSquaresSol hls_stab hls
    have hinner0 : ⟪x₀, H_stab - x₀⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal Kker x₀).mp hx₀_orth _ hdiff_ker
    have hsplit : H_stab = x₀ + (H_stab - x₀) := by abel
    have hpyth : ‖H_stab‖ ^ 2 = ‖x₀‖ ^ 2 + ‖H_stab - x₀‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, hinner0, mul_zero, add_zero]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith [sq_nonneg ‖H_stab - x₀‖]
  have hex := existsUnique_minNorm_compilationLoss hk hC hK ℋ hℋ H_logical
  have heq : projectionMinimizer hk hC hK ℋ hℋ H_logical = x₀ :=
    hex.unique
      ⟨projectionMinimizer_isLeastSquaresSol hk hC hK ℋ hℋ H_logical,
        fun _ hmin ↦ projectionMinimizer_minNorm hk hC hK ℋ hℋ H_logical hmin⟩
      ⟨hmin_x₀, hnorm_x₀⟩
  simpa only [x₀, b, T, map_neg] using heq

/-- When `su(C⊥)` is wholly orthogonal to `ℋ` (`Ad_C ∘ A` maps all of `su(2^n - 2^k)` into `ℋᗮ`),
`M ∘ A` is an isometry and `projectionMinimizer` equals `-(M ∘ A)† M(K (H_logical ⊕ 0) Kᴴ)`. -/
theorem projectionMinimizer_eq_neg_adjoint_of_mem_orthogonal
    (horth : ∀ u : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      unitaryConjSu hC (stabilizerInclusion hk hK u) ∈ (accessibleSubmodule ℋ hℋ)ᗮ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    projectionMinimizer hk hC hK ℋ hℋ H_logical =
      -((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).adjoint
        (incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)) :=
  projectionMinimizer_eq_neg_adjoint_of_ker_orthogonal_le hk hC hK ℋ hℋ
    (fun u _ ↦ horth u) H_logical

/-- The parallel width `max (dim_ℝ ℋ) (dim_ℝ ℋᗮ)` never exceeds `2 ^ (2 * n) - 1`. -/
theorem parallel_width_le :
    max (Module.finrank ℝ (accessibleSubmodule ℋ hℋ))
      (Module.finrank ℝ (accessibleSubmodule ℋ hℋ)ᗮ) ≤ 2 ^ (2 * n) - 1 := by
  have h := finrank_accessible_add_orthogonal ℋ hℋ
  omega

end StructuralDecompositions

/-! ### Section 3: Asymptotic Time Complexity Bounds -/

/-- For any fixed logical qubit count `k`, the naive pseudoinverse cost
`(2 ^ n - 2 ^ k) ^ 4 * 2 ^ (2 * n)` is `O(2 ^ (6 * n))` as `n → ∞`. -/
theorem naive_pseudoinverse_complexity_isBigO (k : ℕ) :
    (fun n : ℕ ↦ ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (6 * n)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hsub : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sub_le (2 ^ n) (2 ^ k)
  have hpow4 : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * n) := by
    calc
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 ≤ ((2 : ℝ) ^ n) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 4
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_mul, mul_comm]
  have hmul : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (6 * n) := by
    calc
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n)
          ≤ (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right hpow4 (by positivity)
      _ = (2 : ℝ) ^ (6 * n) := by rw [← pow_add]; congr 1; omega
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hmul

/-- For any fixed `k : ℕ` and matrix multiplication exponent `ω ≤ 6`, the sum of all eight naive
compilation step complexities is `O(2 ^ (6 * n))`. -/
theorem naive_total_complexity_isBigO (k : ℕ) {ω : ℝ} (hω : ω ≤ 6) :
    (fun n : ℕ ↦
        (2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ (ω * (n : ℝ)) +
        (2 : ℝ) ^ (4 * n) + (2 : ℝ) ^ (4 * n) +
        ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) +
        ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) +
        ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (6 * n)) := by
  refine Asymptotics.IsBigO.of_bound 8 (Filter.Eventually.of_forall fun n ↦ ?_)
  have h26 : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (6 * n) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have h46 : (2 : ℝ) ^ (4 * n) ≤ (2 : ℝ) ^ (6 * n) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hω6 : (2 : ℝ) ^ (ω * (n : ℝ)) ≤ (2 : ℝ) ^ (6 * n) := by
    have hexp : ω * (n : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg n)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
      (Real.rpow_natCast 2 (6 * n))
  have hsub : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sub_le (2 ^ n) (2 ^ k)
  have hsub4 : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (6 * n) := by
    calc
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n)
          ≤ ((2 : ℝ) ^ n) ^ 4 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 4) (by positivity)
      _ = (2 : ℝ) ^ (6 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hsub2 : ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (6 * n) := by
    calc
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n)
          ≤ ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ (2 * n) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hsub 2) (by positivity)
      _ = (2 : ℝ) ^ (4 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (6 * n) := h46
  have hnonneg : 0 ≤
      (2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ (2 * n) + (2 : ℝ) ^ (ω * (n : ℝ)) +
      (2 : ℝ) ^ (4 * n) + (2 : ℝ) ^ (4 * n) +
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 4 * (2 : ℝ) ^ (2 * n) +
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) +
      ((2 ^ n - 2 ^ k : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) := by
    have hω_nn : 0 ≤ (2 : ℝ) ^ (ω * (n : ℝ)) := Real.rpow_nonneg zero_le_two _
    positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  linarith

/-- Whenever `2 ≤ ω`, the `O(2 ^ (2 * n))` conjugate-transpose cost is `O(2 ^ (ω * n))`. -/
theorem step_a_conjTranspose_isBigO {ω : ℝ} (hω : 2 ≤ ω) :
    (fun n : ℕ ↦ (2 : ℝ) ^ (2 * n)) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (ω * (n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hexp : ((2 * n : ℕ) : ℝ) ≤ ω * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg n)
  have hle : (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (ω * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 (2 * n)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  exact hle

/-- For any family of accessible Lie subalgebras `ℋ n ≤ su(2 ^ n)` and any exponent `ω : ℝ`,
`(dim ℋ_n) * 2 ^ (ω n) + (dim ℋ_nᗮ) * 2 ^ (ω n)` is `O(2 ^ ((ω + 2) n))`. -/
theorem improved_complexity_sum_isBigO
    (ℋ : ∀ n : ℕ, LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ∀ n : ℕ, ℋ n ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (ω : ℝ) :
    (fun n : ℕ ↦
        (Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n)) : ℝ) *
          (2 : ℝ) ^ (ω * (n : ℝ)) +
        (Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n))ᗮ : ℝ) *
          (2 : ℝ) ^ (ω * (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((ω + 2) * (n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  let d₁ := Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n))
  let d₂ := Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n))ᗮ
  have hsum_nat : d₁ + d₂ ≤ 2 ^ (2 * n) := by
    rw [finrank_accessible_add_orthogonal (ℋ n) (hℋ n)]
    exact Nat.sub_le _ _
  have hsum_real : (d₁ : ℝ) + (d₂ : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
    have h1 : (d₁ : ℝ) + (d₂ : ℝ) ≤ ((2 ^ (2 * n) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    have h2 : ((2 ^ (2 * n) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    exact h1.trans_eq h2
  have hrpow_nn : 0 ≤ (2 : ℝ) ^ (ω * (n : ℝ)) := Real.rpow_nonneg zero_le_two _
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((ω + 2) * (n : ℝ)) := Real.rpow_nonneg zero_le_two _
  have hlhs_nn : 0 ≤ (d₁ : ℝ) * (2 : ℝ) ^ (ω * (n : ℝ)) +
      (d₂ : ℝ) * (2 : ℝ) ^ (ω * (n : ℝ)) := by positivity
  rw [one_mul, Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  calc
    (d₁ : ℝ) * (2 : ℝ) ^ (ω * (n : ℝ)) + (d₂ : ℝ) * (2 : ℝ) ^ (ω * (n : ℝ))
        = ((d₁ : ℝ) + (d₂ : ℝ)) * (2 : ℝ) ^ (ω * (n : ℝ)) := (add_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ)) * (2 : ℝ) ^ (ω * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_real hrpow_nn
    _ = (2 : ℝ) ^ ((ω + 2) * (n : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring

/-- For `2 ≤ ω`, the full improved compilation cost including the `2 ^ (2 * n)` conjugate-transpose
step is `O(2 ^ ((ω + 2) n))`. -/
theorem improved_complexity_total_isBigO
    (ℋ : ∀ n : ℕ, LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ∀ n : ℕ, ℋ n ≤ LieAlgebra.Unitary.su (Fin (2 ^ n))) {ω : ℝ} (hω : 2 ≤ ω) :
    (fun n : ℕ ↦
        (Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n)) : ℝ) * (2 : ℝ) ^ (ω * (n : ℝ)) +
        ((2 : ℝ) ^ (2 * n) +
          (Module.finrank ℝ (accessibleSubmodule (ℋ n) (hℋ n))ᗮ : ℝ) *
            (2 : ℝ) ^ (ω * (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((ω + 2) * (n : ℝ))) := by
  have hω_le : (fun n : ℕ ↦ (2 : ℝ) ^ (ω * (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((ω + 2) * (n : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hsum :=
    (improved_complexity_sum_isBigO ℋ hℋ ω).add ((step_a_conjTranspose_isBigO hω).trans hω_le)
  refine hsum.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### Section 4: `ℓ₂`-`ℓ₁` Basis-Regularized Objective, Convexity, and ADMM Splitting -/

/-- Coordinate `ℓ₁` norm of `x : V` with respect to a real vector-space basis `b` of `V`. -/
def basisL1Norm {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (x : V) : ℝ :=
  (b.repr x).sum fun _ c ↦ |c|

section BasisL1Norm

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis ι ℝ V)

/-- Unapplied definitional formula for `basisL1Norm`. -/
theorem basisL1Norm_def : basisL1Norm b = fun x ↦ (b.repr x).sum fun _ c ↦ |c| := by rfl

@[simp, grind =]
theorem basisL1Norm_apply (x : V) : basisL1Norm b x = (b.repr x).sum fun _ c ↦ |c| := by rfl

/-- Over a `Fintype` index set `ι`, `basisL1Norm b x` equals `∑ i : ι, |b.repr x i|`. -/
theorem basisL1Norm_eq_sum_fintype [Fintype ι] (x : V) :
    basisL1Norm b x = ∑ i : ι, |b.repr x i| :=
  Finsupp.sum_fintype (b.repr x) (fun _ c ↦ |c|) (fun _ ↦ abs_zero)

/-- `basisL1Norm` maps `0` to `0`. -/
theorem basisL1Norm_zero : basisL1Norm b 0 = 0 := by simp [basisL1Norm_apply]

/-- `basisL1Norm b x` is nonnegative for every `x : V`. -/
theorem basisL1Norm_nonneg (x : V) : 0 ≤ basisL1Norm b x := by
  rw [basisL1Norm_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Absolute homogeneity of `basisL1Norm` under real scalar multiplication. -/
theorem basisL1Norm_smul (r : ℝ) (x : V) :
    basisL1Norm b (r • x) = |r| * basisL1Norm b x := by
  rw [basisL1Norm_apply, basisL1Norm_apply, map_smul,
    Finsupp.sum_of_support_subset (r • b.repr x) Finsupp.support_smul
      (fun _ c ↦ |c|) (fun _ _ ↦ abs_zero), Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]

/-- Triangle inequality for `basisL1Norm`. -/
theorem basisL1Norm_add_le (x y : V) :
    basisL1Norm b (x + y) ≤ basisL1Norm b x + basisL1Norm b y := by
  classical
  let s : Finset ι := (b.repr x).support ∪ (b.repr y).support
  have hsub_xy : (b.repr (x + y)).support ⊆ s := by rw [map_add]; exact Finsupp.support_add
  rw [basisL1Norm_apply, basisL1Norm_apply, basisL1Norm_apply,
    Finsupp.sum_of_support_subset (b.repr (x + y)) hsub_xy (fun _ c ↦ |c|) (fun _ _ ↦ abs_zero),
    Finsupp.sum_of_support_subset (b.repr x) Finset.subset_union_left
      (fun _ c ↦ |c|) (fun _ _ ↦ abs_zero),
    Finsupp.sum_of_support_subset (b.repr y) Finset.subset_union_right
      (fun _ c ↦ |c|) (fun _ _ ↦ abs_zero), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact abs_add_le _ _

/-- `basisL1Norm b x` vanishes if and only if `x = 0`. -/
theorem basisL1Norm_eq_zero_iff (x : V) : basisL1Norm b x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    rw [basisL1Norm_apply, Finsupp.sum,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at h0
    apply b.repr.injective
    rw [map_zero]; ext i; rw [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ (b.repr x).support
    · exact abs_eq_zero.mp (h0 i hi)
    · simpa using hi
  · rintro rfl; exact basisL1Norm_zero b

/-- `basisL1Norm b` is convex on `Set.univ`. -/
theorem convexOn_basisL1Norm : ConvexOn ℝ Set.univ (basisL1Norm b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc _ ↦ ?_⟩
  calc
    basisL1Norm b (a • x + c • y)
        ≤ basisL1Norm b (a • x) + basisL1Norm b (c • y) := basisL1Norm_add_le b _ _
    _ = a * basisL1Norm b x + c * basisL1Norm b y := by
          rw [basisL1Norm_smul, basisL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hc]

end BasisL1Norm

/-- `ℓ₂`-`ℓ₁` basis-regularized stabilizer compilation objective combining device-incompatibility
loss with `lam`-weighted `ℓ₁` sparsity of the compiled physical Hamiltonian in basis `ℬ`. -/
def l2L1RegularizedObjective {n k : ℕ} (hk : k ≤ n) {ι : Type*}
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (ℬ : Module.Basis ι ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n)))) (lam : ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) : ℝ :=
  compilationLoss hk hC hK ℋ hℋ H_logical H_stab +
    lam * basisL1Norm ℬ
      (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
        unitaryConjSu hC (naiveEncodedSu hk hK H_logical))

private lemma convexOn_comp_affine {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {f : F → ℝ} (hf : ConvexOn ℝ Set.univ f) (L : E →ₗ[ℝ] F) (c : F) :
    ConvexOn ℝ Set.univ (fun x ↦ f (L x + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : L (a • x + b • y) + c = a • (L x + c) + b • (L y + c) := by
    calc
      L (a • x + b • y) + c = a • L x + b • L y + (a + b) • c := by
        rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (L x + c) + b • (L y + c) := by
        rw [add_smul, smul_add, smul_add]
        abel
  dsimp only
  rw [haff]
  exact hf.2 trivial trivial ha hb hab

private lemma convexOn_norm_sq_univ {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    ConvexOn ℝ Set.univ (fun z : F ↦ ‖z‖ ^ 2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have htri : ‖a • z₁ + b • z₂‖ ≤ a * ‖z₁‖ + b * ‖z₂‖ := by
    calc
      ‖a • z₁ + b • z₂‖ ≤ ‖a • z₁‖ + ‖b • z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • z₁ + b • z₂‖ ^ 2 ≤ (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - (a * ‖z₁‖ + b * ‖z₂‖) ^ 2 =
      a * b * (‖z₁‖ - ‖z₂‖) ^ 2 := by
    rw [hb_eq]
    ring
  have hnn : 0 ≤ a * b * (‖z₁‖ - ‖z₂‖) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- Unconstrained minimization of `f x + g x` has the same infimum value as the ADMM consensus
problem minimizing `f x + g z` subject to `x - z = 0`. -/
theorem admm_consensus_sInf_eq {E : Type*} [AddGroup E] (f g : E → ℝ) :
    sInf {r : ℝ | ∃ x : E, r = f x + g x} =
      sInf {r : ℝ | ∃ x z : E, x - z = 0 ∧ r = f x + g z} := by
  congr 1
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x, sub_self x, rfl⟩
  · rintro ⟨x, z, hxz, rfl⟩
    rw [sub_eq_zero.mp hxz]
    exact ⟨z, rfl⟩

section RegularizedObjective

variable {n k : ℕ} (hk : k ≤ n) {ι : Type*} {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
  (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
  (ℬ : Module.Basis ι ℝ (LieAlgebra.Unitary.su (Fin (2 ^ n))))

/-- Unapplied definitional formula for `l2L1RegularizedObjective`. -/
theorem l2L1RegularizedObjective_def (lam : ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical =
      fun H_stab ↦ compilationLoss hk hC hK ℋ hℋ H_logical H_stab +
        lam * basisL1Norm ℬ
          (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
            unitaryConjSu hC (naiveEncodedSu hk hK H_logical)) := by rfl

@[simp, grind =]
theorem l2L1RegularizedObjective_apply (lam : ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical H_stab =
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab +
        lam * basisL1Norm ℬ
          (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
            unitaryConjSu hC (naiveEncodedSu hk hK H_logical)) := by rfl

/-- Explicit operator-residual expansion of `l2L1RegularizedObjective` in terms of `M ∘ A` and
`M(K (H_logical ⊕ 0) Kᴴ)`. -/
theorem l2L1RegularizedObjective_eq_norm_sq_add (lam : ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical H_stab =
      ‖((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)) H_stab +
          incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)‖ ^ 2 +
        lam * basisL1Norm ℬ
          (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
            unitaryConjSu hC (naiveEncodedSu hk hK H_logical)) := by
  rw [l2L1RegularizedObjective_apply, compilationLoss_eq_norm_sq, sub_neg_eq_add]

/-- At regularization weight `lam = 0`, `l2L1RegularizedObjective` reduces to `compilationLoss`. -/
theorem l2L1RegularizedObjective_zero (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ 0 H_logical H_stab =
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab := by simp [l2L1RegularizedObjective_apply]

/-- For `0 ≤ lam`, `l2L1RegularizedObjective` is nonnegative. -/
theorem l2L1RegularizedObjective_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    0 ≤ l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical H_stab :=
  add_nonneg (compilationLoss_nonneg hk hC hK ℋ hℋ H_logical H_stab)
    (mul_nonneg hlam (basisL1Norm_nonneg ℬ _))

/-- `compilationLoss` is convex on `su(2 ^ n - 2 ^ k)`. -/
theorem convexOn_compilationLoss (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    ConvexOn ℝ Set.univ (compilationLoss hk hC hK ℋ hℋ H_logical) := by
  have heq : compilationLoss hk hC hK ℋ hℋ H_logical = fun H_stab ↦
      ‖((incompatibilityMap hC ℋ hℋ).comp (stabilizerInclusion hk hK)).toLinearMap H_stab +
        incompatibilityMap hC ℋ hℋ (naiveEncodedSu hk hK H_logical)‖ ^ 2 := by
    ext H_stab; rw [compilationLoss_eq_norm_sq, sub_neg_eq_add, ContinuousLinearMap.coe_coe]
  rw [heq]; exact convexOn_comp_affine convexOn_norm_sq_univ _ _

/-- For every regularization weight `lam ≥ 0`, `l2L1RegularizedObjective` is convex on
`su(2 ^ n - 2 ^ k)`. -/
theorem convexOn_l2L1RegularizedObjective {lam : ℝ} (hlam : 0 ≤ lam)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    ConvexOn ℝ Set.univ (l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical) := by
  let L_phys : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →ₗ[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
    (unitaryConjSu hC).toLinearMap ∘ₗ (stabilizerInclusion hk hK).toLinearMap
  have hg : ConvexOn ℝ Set.univ (fun H_stab ↦
      lam • basisL1Norm ℬ (L_phys H_stab + unitaryConjSu hC (naiveEncodedSu hk hK H_logical))) :=
    (convexOn_comp_affine (convexOn_basisL1Norm ℬ) L_phys _).smul hlam
  exact (convexOn_compilationLoss hk hC hK ℋ hℋ H_logical).add hg

/-- ADMM consensus splitting of `l2L1RegularizedObjective` into two convex summands coupled by
`I x - I z = 0`. -/
theorem l2L1RegularizedObjective_admm_splitting {lam : ℝ} (hlam : 0 ≤ lam)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    let f := compilationLoss hk hC hK ℋ hℋ H_logical
    let g := fun H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) ↦
      lam * basisL1Norm ℬ
        (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
          unitaryConjSu hC (naiveEncodedSu hk hK H_logical))
    ConvexOn ℝ Set.univ f ∧ ConvexOn ℝ Set.univ g ∧
      sInf {r : ℝ | ∃ x, r = l2L1RegularizedObjective hk hC hK ℋ hℋ ℬ lam H_logical x} =
        sInf {r : ℝ | ∃ x z,
          (LinearMap.id (R := ℝ)) x - (LinearMap.id (R := ℝ)) z = 0 ∧ r = f x + g z} := by
  intro f g
  let L_phys : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) →ₗ[ℝ]
      LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
    (unitaryConjSu hC).toLinearMap ∘ₗ (stabilizerInclusion hk hK).toLinearMap
  have hg : ConvexOn ℝ Set.univ g :=
    (convexOn_comp_affine (convexOn_basisL1Norm ℬ) L_phys _).smul hlam
  exact ⟨convexOn_compilationLoss hk hC hK ℋ hℋ H_logical, hg, admm_consensus_sInf_eq f g⟩

end RegularizedObjective

/-! ### Section 5: Weighted Hamiltonian Cost `J` and Weighted Moore--Penrose Compilation -/

private lemma starProjection_span_singleton_of_ne_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E} (hu : u ≠ 0) (x : E) :
    (ℝ ∙ u).starProjection x = (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
  have hnorm_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
  intro w hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hux : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm u x
  rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, hux,
    real_inner_self_eq_norm_sq u, RCLike.conj_to_real]
  calc
    r * ⟪u, x⟫_ℝ - ⟪u, x⟫_ℝ / ‖u‖ ^ 2 * (r * ‖u‖ ^ 2)
        = r * (⟪u, x⟫_ℝ - (⟪u, x⟫_ℝ / ‖u‖ ^ 2) * ‖u‖ ^ 2) := by ring
    _ = 0 := by rw [div_mul_cancel₀ _ hnorm_sq_ne, sub_self, mul_zero]

private lemma hsInnerReal_add_right {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℂ) :
    hsInnerReal A (B + C) = hsInnerReal A B + hsInnerReal A C := by
  rw [hsInnerReal_def, hsInnerReal_def, hsInnerReal_def, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re]

private lemma hsInnerReal_real_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) (r : ℝ) :
    hsInnerReal A (r • B) = r * hsInnerReal A B := by
  rw [hsInnerReal_def, hsInnerReal_def, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Weighted Hamiltonian cost operator `J : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℝ]
Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` sending `γ` to `∑ j, w_j proj_{H_cost j}(γ)` with respect
to the real Hilbert--Schmidt inner product. -/
def weightedCostMatrixOperator {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (w : ι → ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℝ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun γ := ∑ j : ι,
    if H_cost j = 0 then 0
    else w j • ((hsInnerReal (H_cost j) γ / hsInnerReal (H_cost j) (H_cost j)) • H_cost j)
  map_add' γ₁ γ₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h0
    · simp
    · rw [hsInnerReal_add_right, add_div, add_smul, smul_add]
  map_smul' r γ := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h0
    · simp
    · rw [hsInnerReal_real_smul_right, mul_div_assoc, ← smul_smul, smul_comm r (w j)]

/-- For every nonzero matrix `A`, `hsInnerReal A A` is nonzero. -/
theorem hsInnerReal_self_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (hA : A ≠ 0) : hsInnerReal A A ≠ 0 :=
  mt (hsInnerReal_self_eq_zero_iff A).mp hA

/-- Guarded explicit Hilbert--Schmidt formula for `weightedCostMatrixOperator` when every
direction `H_cost j` is nonzero. -/
theorem weightedCostMatrixOperator_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (w : ι → ℝ)
    (hne : ∀ j : ι, H_cost j ≠ 0) (γ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    weightedCostMatrixOperator H_cost w γ =
      ∑ j : ι,
        w j • ((hsInnerReal (H_cost j) γ / hsInnerReal (H_cost j) (H_cost j)) • H_cost j) := by
  dsimp [weightedCostMatrixOperator]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h0 ↦ (hne j h0).elim

/-- Continuous linear weighted Hamiltonian cost operator `J : su(2 ^ n) →L[ℝ] su(2 ^ n)` defined
by `J = ∑ j, w j • (ℝ ∙ H_cost j).starProjection`. -/
def weightedCostOperator {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) →L[ℝ] LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  ∑ j : ι, w j • (ℝ ∙ H_cost j).starProjection

/-- Definitional formula for `weightedCostOperator`. -/
theorem weightedCostOperator_def {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ) :
    weightedCostOperator H_cost w = ∑ j : ι, w j • (ℝ ∙ H_cost j).starProjection := by rfl

/-- Guarded pointwise evaluation of `weightedCostOperator` when every `H_cost j` is nonzero
(ensuring `‖H_cost j‖ ^ 2 ≠ 0`). -/
theorem weightedCostOperator_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (hne : ∀ j : ι, H_cost j ≠ 0) (γ : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    weightedCostOperator H_cost w γ =
      ∑ j : ι, w j • ((⟪H_cost j, γ⟫_ℝ / ‖H_cost j‖ ^ 2) • H_cost j) := by
  rw [weightedCostOperator_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, starProjection_span_singleton_of_ne_zero (hne j) γ]

/-- `weightedCostOperator` on `su(2 ^ n)` agrees entrywise with `weightedCostMatrixOperator` on
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
@[simp, grind =]
theorem coe_weightedCostOperator_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (γ : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    (weightedCostOperator H_cost w γ).1 =
      weightedCostMatrixOperator (fun j ↦ (H_cost j).1) w γ.1 := by
  rw [weightedCostOperator_def, FunLike.coe_sum, Finset.sum_apply, Submodule.coe_sum]
  dsimp [weightedCostMatrixOperator]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj0
  · have hj : H_cost j = 0 := Subtype.ext hj0
    simp [hj]
  · have hj : H_cost j ≠ 0 := fun h ↦ hj0 (congrArg Subtype.val h)
    rw [FunLike.coe_smul, Pi.smul_apply, SetLike.val_smul,
      starProjection_span_singleton_of_ne_zero hj γ, SetLike.val_smul, su_inner_eq_hsInnerReal,
      ← real_inner_self_eq_norm_sq, su_inner_eq_hsInnerReal]

/-- Pointwise evaluation of `weightedCostOperator` for unit-norm directions `‖H_cost j‖ = 1`. -/
theorem weightedCostOperator_apply_of_norm_eq_one {n : ℕ} {ι : Type*} [Fintype ι]
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (hnorm : ∀ j : ι, ‖H_cost j‖ = 1) (γ : LieAlgebra.Unitary.su (Fin (2 ^ n))) :
    weightedCostOperator H_cost w γ = ∑ j : ι, w j • (⟪H_cost j, γ⟫_ℝ • H_cost j) := by
  have hne : ∀ j : ι, H_cost j ≠ 0 := fun j hj ↦ by
    have h1 := hnorm j; rw [hj, norm_zero] at h1; exact zero_ne_one h1
  rw [weightedCostOperator_apply H_cost w hne γ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hnorm j, one_pow, div_one]

/-- Squared Hilbert--Schmidt weighted compilation cost
`‖J(C A(H_stab) Cᴴ + C K (H_logical ⊕ 0) Kᴴ Cᴴ)‖ ^ 2`. -/
def weightedCompilationLoss {n k : ℕ} (hk : k ≤ n) {ι : Type*} [Fintype ι]
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) : ℝ :=
  ‖weightedCostOperator H_cost w
      (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
        unitaryConjSu hC (naiveEncodedSu hk hK H_logical))‖ ^ 2

/-- Optimal weighted stabilizer `-(J ∘ Ad_C ∘ A)⁺ (J (C K (H_logical ⊕ 0) Kᴴ Cᴴ))` via the
Moore--Penrose pseudoinverse. -/
def weightedProjectionMinimizer {n k : ℕ} (hk : k ≤ n) {ι : Type*} [Fintype ι]
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)) :=
  -((weightedCostOperator H_cost w).comp
      ((unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (stabilizerInclusion hk hK))).toLinearMap.moorePenroseInverse
    (weightedCostOperator H_cost w (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)))

/-- Physical Hamiltonian `H_naive + C A(H_stab_weighted^*) Cᴴ` produced by weighted compilation. -/
def weightedCompiledHamiltonian {n k : ℕ} (hk : k ≤ n) {ι : Type*} [Fintype ι]
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  unitaryConjSu hC (naiveEncodedSu hk hK H_logical) +
    unitaryConjSu hC
      (stabilizerInclusion hk hK (weightedProjectionMinimizer hk hC hK H_cost w H_logical))

section WeightedCompilation

variable {n k : ℕ} (hk : k ≤ n) {ι : Type*} [Fintype ι]
  {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
  (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
  (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)

/-- Unapplied definitional formula for `weightedCompilationLoss`. -/
theorem weightedCompilationLoss_def (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    weightedCompilationLoss hk hC hK H_cost w H_logical = fun H_stab ↦
      ‖weightedCostOperator H_cost w
          (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
            unitaryConjSu hC (naiveEncodedSu hk hK H_logical))‖ ^ 2 := by rfl

@[simp, grind =]
theorem weightedCompilationLoss_apply (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    weightedCompilationLoss hk hC hK H_cost w H_logical H_stab =
      ‖weightedCostOperator H_cost w
          (unitaryConjSu hC (stabilizerInclusion hk hK H_stab) +
            unitaryConjSu hC (naiveEncodedSu hk hK H_logical))‖ ^ 2 := by rfl

/-- `weightedCompilationLoss` is always nonnegative. -/
theorem weightedCompilationLoss_nonneg (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    0 ≤ weightedCompilationLoss hk hC hK H_cost w H_logical H_stab := sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- `weightedCompilationLoss` coincides with the squared Frobenius norm of
`weightedCostMatrixOperator` applied to `stabilizerEmbed + naivePhysicalHamiltonian`. -/
theorem weightedCompilationLoss_eq_frobenius_norm_sq
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    weightedCompilationLoss hk hC hK H_cost w H_logical H_stab =
      ‖weightedCostMatrixOperator (fun j ↦ (H_cost j).1) w
          (stabilizerEmbed hk C K H_stab.1 +
            naivePhysicalHamiltonian hk C K H_logical.1)‖ ^ 2 := by
  rw [weightedCompilationLoss_apply, su_norm_eq_frobenius, coe_weightedCostOperator_apply,
    AddMemClass.coe_add, coe_unitaryConjSu_stabilizerInclusion, coe_unitaryConjSu_naiveEncodedSu]

/-- Definitional formula for `weightedProjectionMinimizer`. -/
theorem weightedProjectionMinimizer_def (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    weightedProjectionMinimizer hk hC hK H_cost w H_logical =
      -((weightedCostOperator H_cost w).comp
          ((unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (stabilizerInclusion hk hK))).toLinearMap.moorePenroseInverse
        (weightedCostOperator H_cost w (unitaryConjSu hC (naiveEncodedSu hk hK H_logical))) := by
  rfl

private lemma weightedCompilationLoss_eq_leastSquares_sq
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    weightedCompilationLoss hk hC hK H_cost w H_logical H_stab =
      ‖((weightedCostOperator H_cost w).comp
            ((unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap.comp
              (stabilizerInclusion hk hK))) H_stab -
          (-weightedCostOperator H_cost w
            (unitaryConjSu hC (naiveEncodedSu hk hK H_logical)))‖ ^ 2 := by
  rw [weightedCompilationLoss_apply, map_add, sub_neg_eq_add]; rfl

private lemma weightedProjectionMinimizer_eq_moorePenrose_neg
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    weightedProjectionMinimizer hk hC hK H_cost w H_logical =
      ((weightedCostOperator H_cost w).comp
          ((unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap.comp
            (stabilizerInclusion hk hK))).toLinearMap.moorePenroseInverse
        (-weightedCostOperator H_cost w (unitaryConjSu hC (naiveEncodedSu hk hK H_logical))) := by
  rw [weightedProjectionMinimizer_def, map_neg]

/-- `weightedProjectionMinimizer` globally minimizes `weightedCompilationLoss` over all
`H_stab ∈ su(2 ^ n - 2 ^ k)`. -/
theorem weighted_projection_minimizer_isLeastSquaresSol
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    weightedCompilationLoss hk hC hK H_cost w H_logical
        (weightedProjectionMinimizer hk hC hK H_cost w H_logical) ≤
      weightedCompilationLoss hk hC hK H_cost w H_logical H_stab := by
  rw [weightedCompilationLoss_eq_leastSquares_sq, weightedCompilationLoss_eq_leastSquares_sq,
    weightedProjectionMinimizer_eq_moorePenrose_neg]
  exact ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp
    (ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse _ _) H_stab

/-- `weightedProjectionMinimizer` has minimal Hilbert--Schmidt norm among all global minimizers of
`weightedCompilationLoss`. -/
theorem weighted_projection_minimizer_minNorm
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    {H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))}
    (hmin : ∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      weightedCompilationLoss hk hC hK H_cost w H_logical H_stab ≤
        weightedCompilationLoss hk hC hK H_cost w H_logical H') :
    ‖weightedProjectionMinimizer hk hC hK H_cost w H_logical‖ ≤ ‖H_stab‖ := by
  rw [weightedProjectionMinimizer_eq_moorePenrose_neg]
  refine ContinuousLinearMap.norm_moorePenroseInverse_le_of_isLeastSquaresSol ?_
  rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
  intro H'
  simpa only [← weightedCompilationLoss_eq_leastSquares_sq] using hmin H'

/-- Existence and uniqueness of the minimum-norm global minimizer of `weightedCompilationLoss`. -/
theorem existsUnique_minNorm_weightedCompilationLoss
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    ∃! H_star : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
      (∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        weightedCompilationLoss hk hC hK H_cost w H_logical H_star ≤
          weightedCompilationLoss hk hC hK H_cost w H_logical H') ∧
      ∀ H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
        (∀ H' : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k)),
          weightedCompilationLoss hk hC hK H_cost w H_logical H_stab ≤
            weightedCompilationLoss hk hC hK H_cost w H_logical H') →
        ‖H_star‖ ≤ ‖H_stab‖ := by
  refine ⟨weightedProjectionMinimizer hk hC hK H_cost w H_logical,
    ⟨weighted_projection_minimizer_isLeastSquaresSol hk hC hK H_cost w H_logical,
      fun _ hmin ↦ weighted_projection_minimizer_minNorm hk hC hK H_cost w H_logical hmin⟩, ?_⟩
  rintro H_star ⟨hmin, hnorm⟩
  have hls : ContinuousLinearMap.IsLeastSquaresSol
      ((weightedCostOperator H_cost w).comp
        ((unitaryConjSu hC).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (stabilizerInclusion hk hK)))
      (-weightedCostOperator H_cost w
        (unitaryConjSu hC (naiveEncodedSu hk hK H_logical))) H_star := by
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    intro H'; simpa only [← weightedCompilationLoss_eq_leastSquares_sq] using hmin H'
  rw [weightedProjectionMinimizer_eq_moorePenrose_neg]
  exact ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le hls
    (by simpa only [← weightedProjectionMinimizer_eq_moorePenrose_neg] using
      hnorm _ (weighted_projection_minimizer_isLeastSquaresSol hk hC hK H_cost w H_logical))

end WeightedCompilation

/-- `weightedCompiledHamiltonian` implements the exact logical unitary `exp(H_logical)` on the
encoded codespace. -/
theorem weightedCompiledHamiltonian_codespace_action {n k : ℕ} (hk : k ≤ n) {ι : Type*}
    [Fintype ι] {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK_iso : IsCodeBasisIsometry hk K)
    (H_cost : ι → LieAlgebra.Unitary.su (Fin (2 ^ n))) (w : ι → ℝ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k))) (ψ : Fin (2 ^ k) → ℂ) :
    NormedSpace.exp
        (weightedCompiledHamiltonian hk hC hK_iso.mem_unitaryGroup H_cost w H_logical).1 *ᵥ
        (C *ᵥ ketAncillaZero hk ψ) =
      C *ᵥ ketAncillaZero hk (NormedSpace.exp H_logical.1 *ᵥ ψ) := by
  have hval :
      (weightedCompiledHamiltonian hk hC hK_iso.mem_unitaryGroup H_cost w H_logical).1 =
        naivePhysicalHamiltonian hk C K H_logical.1 +
          stabilizerEmbed hk C K
            (weightedProjectionMinimizer hk hC hK_iso.mem_unitaryGroup H_cost w H_logical).1 := by
    rw [weightedCompiledHamiltonian, AddMemClass.coe_add, coe_unitaryConjSu_naiveEncodedSu,
      coe_unitaryConjSu_stabilizerInclusion]
  rw [(stabilizer_equivalence_sufficient hC hK_iso H_logical.2
    (weightedProjectionMinimizer hk hC hK_iso.mem_unitaryGroup H_cost w H_logical).2 hval).2 ψ,
    naive_implementation_correct hC hK_iso H_logical.1 ψ]

/-- Binary-cost specialization: when `b` is an orthonormal basis of `(accessibleSubmodule ℋ hℋ)ᗮ`
assigned unit weights `1`, `weightedCompilationLoss` equals unweighted `compilationLoss`. -/
theorem weightedCompilationLoss_eq_compilationLoss_of_orthonormalBasis
    {n k : ℕ} (hk : k ≤ n) {ι : Type*} [Fintype ι]
    {C K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hC : C ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ℋ : LieSubalgebra ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
    (hℋ : ℋ ≤ LieAlgebra.Unitary.su (Fin (2 ^ n)))
    (b : OrthonormalBasis ι ℝ (accessibleSubmodule ℋ hℋ)ᗮ)
    (H_logical : LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (H_stab : LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    weightedCompilationLoss hk hC hK (fun j ↦ (b j : LieAlgebra.Unitary.su (Fin (2 ^ n))))
        (fun _ ↦ 1) H_logical H_stab =
      compilationLoss hk hC hK ℋ hℋ H_logical H_stab := by
  have hJ : ∀ γ : LieAlgebra.Unitary.su (Fin (2 ^ n)),
      weightedCostOperator (fun j ↦ (b j : LieAlgebra.Unitary.su (Fin (2 ^ n)))) (fun _ ↦ 1) γ =
        (accessibleSubmodule ℋ hℋ)ᗮ.starProjection γ := by
    intro γ
    have hnorm1 : ∀ j : ι, ‖(b j : LieAlgebra.Unitary.su (Fin (2 ^ n)))‖ = 1 := fun j ↦ by
      rw [Submodule.norm_coe]; exact b.orthonormal.1 j
    rw [weightedCostOperator_apply_of_norm_eq_one _ _ hnorm1 γ,
      b.starProjection_eq_sum_rankOne, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_smul, InnerProductSpace.rankOne_apply]
  rw [weightedCompilationLoss_apply, hJ, add_comm, compilationLoss_eq_norm_sq, sub_neg_eq_add,
    ← compilation_residual_eq, projAccessible_def, Submodule.starProjection_orthogonal_val,
    ← norm_neg, neg_sub]

end Papers.arxiv_2604_25042

end
