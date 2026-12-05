module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, "Eigenvalues and
   eigenfunctions of the non-local dispersal with Neumann-type boundary condition and symmetric
   kernel", arXiv:2605.25154, https://arxiv.org/abs/2605.25154. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2605_25154.Defs

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Sequences
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

/-!
# Galerkin Approximation and Inductive Construction of Non-Local Eigenpairs

Formalizes the finite-dimensional Galerkin discretization of the non-local Neumann eigenvalue
problem $\mathcal{L}v = \beta v$ on $L^2(\Omega)$, the variational attainment of discrete
principal eigenvalues, convergence of discrete eigenvalues to $\beta_1$, strong $L^2(\Omega)$
convergence of Galerkin eigenfunctions via compactness of $\mathcal{K}$ and the spectral-gap
coercivity of $\beta_1 + b(x)$, and the inductive construction of higher eigenpairs
$(\beta_k, v_k)$.

## Main declarations

- `galerkinKernelMat`, `galerkinMultMat`, `galerkinKernelMat_isSymm`, `galerkinMultMat_isSymm`,
  `galerkin_projection_iff`, `galerkin_constraint_iff`: finite-dimensional Galerkin matrix
  formulation (`\label{lem:galerkin_approximation}`).
- `discreteConstraintSet`, `discretePrincipalEigenvalue`, `exists_discrete_maximizer`:
  variational attainment and discrete eigenvector equation
  (`\label{prp:finite_dimensional_minimizer}`).
- `discretePrincipalEigenvalue_mono`, `tendsto_discrete_principal_eigenvalue`: monotonicity and
  convergence of discrete principal eigenvalues (`\label{lem:convergence_principal_eigenvalue}`).
- `exists_subseq_tendsto_principal_eigenfunction`: weak-to-strong convergence of Galerkin
  principal eigenfunctions (`\label{lem:convergence_principal_eigenfunction}`).
- `inductive_eigenpair_step`: inductive existence of higher eigenpairs on orthogonal complements
  (`\label{lem:inductive_step}`).

## Source correspondence

- `main.tex` (`arXiv:2605.25154`):
  - Lemma 3.1 (`\label{lem:galerkin_approximation}`, lines 594–646): `galerkinKernelMat`,
    `galerkinMultMat`, `galerkinKernelMat_isSymm`, `galerkinMultMat_isSymm`,
    `galerkin_projection_iff`, `galerkin_constraint_iff`.
  - Proposition 3.1 (`\label{prp:finite_dimensional_minimizer}`, lines 649–664):
    `discreteConstraintSet`, `discretePrincipalEigenvalue`, `exists_discrete_maximizer`.
  - Lemma 3.2 (`\label{lem:convergence_principal_eigenvalue}`, lines 668–686):
    `discretePrincipalEigenvalue_mono`, `tendsto_discrete_principal_eigenvalue`.
  - Lemma 3.3 (`\label{lem:convergence_principal_eigenfunction}`, lines 690–797):
    `exists_subseq_tendsto_principal_eigenfunction`.
  - Lemma 3.4 (`\label{lem:inductive_step}`, lines 807–872): `inductive_eigenpair_step`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2605_25154

/-! ### Galerkin matrices and finite-dimensional reduction (Lemma 3.1) -/

section GalerkinMatrices

/-- Galerkin kernel matrix `A_{i,j} = ⟪𝓚 φ_j, φ_i⟫` on `span{φ_0, ..., φ_N}`
(`\label{lem:galerkin_approximation}`). -/
@[expose]
def galerkinKernelMat {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦ ⟪nonlocalKernelOp J Ω (φ j), φ i⟫_ℝ

@[simp]
theorem galerkinKernelMat_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (i j : Fin (N + 1)) :
    galerkinKernelMat J Ω φ N i j = ⟪nonlocalKernelOp J Ω (φ j), φ i⟫_ℝ :=
  rfl

/-- Galerkin multiplication matrix `B_{i,j} = ⟪𝓜 φ_j, φ_i⟫` on `span{φ_0, ..., φ_N}`
(`\label{lem:galerkin_approximation}`). -/
@[expose]
def galerkinMultMat {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j ↦ ⟪nonlocalMultOp J Ω (φ j), φ i⟫_ℝ

@[simp]
theorem galerkinMultMat_apply {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (i j : Fin (N + 1)) :
    galerkinMultMat J Ω φ N i j = ⟪nonlocalMultOp J Ω (φ j), φ i⟫_ℝ :=
  rfl

/-- Symmetry of the Galerkin kernel matrix `galerkinKernelMat J Ω φ N`
(`\label{lem:galerkin_approximation}`). -/
theorem galerkinKernelMat_isSymm {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    (galerkinKernelMat J Ω φ N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinKernelMat_apply]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalKernelOp hΩ hJ.continuous hJ.symm)
  exact (hsym (φ i) (φ j)).trans (real_inner_comm (nonlocalKernelOp J Ω (φ j)) (φ i))

/-- Symmetry of the Galerkin multiplication matrix `galerkinMultMat J Ω φ N`
(`\label{lem:galerkin_approximation}`). -/
theorem galerkinMultMat_isSymm {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    (galerkinMultMat J Ω φ N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinMultMat_apply]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalMultOp hΩ hJ.continuous)
  exact (hsym (φ i) (φ j)).trans (real_inner_comm (nonlocalMultOp J Ω (φ j)) (φ i))

private lemma inner_sum_basis_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ⟪∑ m : Fin (N + 1), c m • φ m, φ i⟫_ℝ = c i := by
  rw [sum_inner]
  have horth := orthonormal_iff_ite.mp φ.orthonormal
  simp only [real_inner_smul_left, horth, Fin.val_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma norm_sq_sum_basis_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (c : Fin (N + 1) → ℝ) :
    ‖∑ m : Fin (N + 1), c m • φ m‖ ^ 2 = ∑ m : Fin (N + 1), (c m) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, inner_sum_basis_eq, sq]

private lemma inner_nonlocalNeumannOp_sum_basis {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (c : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    ⟪nonlocalNeumannOp J Ω (∑ m : Fin (N + 1), c m • φ m), φ i⟫_ℝ =
      ((galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) *ᵥ c) i := by
  rw [map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left, nonlocalNeumannOp_apply, inner_sub_left,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, galerkinKernelMat_apply, galerkinMultMat_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Equivalence between the Galerkin projected eigenvalue equation on `span{φ_0, ..., φ_N}` and
the matrix eigenvalue system `(A - B)c = β c` (`\label{lem:galerkin_approximation}`). -/
theorem galerkin_projection_iff {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (c : Fin (N + 1) → ℝ) (β : ℝ) :
    let v : Lp ℝ 2 (volume.restrict Ω) := ∑ m : Fin (N + 1), c m • φ m
    (∀ i : Fin (N + 1), ⟪nonlocalNeumannOp J Ω v, φ i⟫_ℝ = β * ⟪v, φ i⟫_ℝ) ↔
      (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) *ᵥ c = β • c := by
  dsimp only
  simp_rw [inner_nonlocalNeumannOp_sum_basis, inner_sum_basis_eq]
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- Equivalence between membership `v ∈ A₁ ∩ V_N` and the discrete normalization and zero-mean
constraints `c 0 = 0 ∧ ∑ m, c_m^2 = 1` (`\label{lem:galerkin_approximation}`). -/
theorem galerkin_constraint_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    (hφ0 : φ 0 = trivialEigenfunction Ω) (N : ℕ) (c : Fin (N + 1) → ℝ) :
    (∑ m : Fin (N + 1), c m • φ m) ∈ admissibleFirstSet Ω ↔
      c 0 = 0 ∧ ∑ m : Fin (N + 1), (c m) ^ 2 = 1 := by
  rw [mem_admissibleFirstSet_iff, ← inner_trivialEigenfunction_eq_zero_iff hΩ, ← hφ0]
  have h0 : φ 0 = φ ((0 : Fin (N + 1)) : ℕ) := rfl
  rw [h0, inner_sum_basis_eq, and_comm]
  refine and_congr_right fun _ ↦ ?_
  rw [← norm_sq_sum_basis_eq]
  exact ⟨fun h ↦ by rw [h, one_pow],
    fun h ↦ by nlinarith [norm_nonneg (∑ m : Fin (N + 1), c m • φ m)]⟩

private lemma discrete_rayleigh_eq_inner {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin (N + 1))) :
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c) c =
      ⟪nonlocalNeumannOp J Ω (∑ m : Fin (N + 1), c m • φ m),
        ∑ m : Fin (N + 1), c m • φ m⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, inner_nonlocalNeumannOp_sum_basis]
  simp only [star_trivial]
  rfl

end GalerkinMatrices

/-! ### Finite-dimensional variational maximization (Proposition 3.1) -/

section DiscreteMinimizer

/-- Discrete Galerkin constraint set `C_N = {c ∈ ℝ^{N+1} : c_0 = 0 ∧ ‖c‖ = 1}`
(`\label{prp:finite_dimensional_minimizer}`). -/
def discreteConstraintSet (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {c | c 0 = 0 ∧ ‖c‖ = 1}

@[simp]
theorem mem_discreteConstraintSet_iff {N : ℕ} {c : EuclideanSpace ℝ (Fin (N + 1))} :
    c ∈ discreteConstraintSet N ↔ c 0 = 0 ∧ ‖c‖ = 1 :=
  Iff.rfl

/-- Discrete Galerkin principal eigenvalue `β₁^N = sup_{c ∈ C_N} ⟪(A - B)c, c⟫`
(`\eqref{eq:variational_discrete}`). -/
def discretePrincipalEigenvalue {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) : ℝ :=
  sSup (Set.range fun c : discreteConstraintSet N ↦
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c.1)
      c.1)

private def discreteOrthoConstraintSet (m N : ℕ) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {c | (∀ i : Fin m, ∀ hi : (i : ℕ) < N + 1, c ⟨i, hi⟩ = 0) ∧ ‖c‖ = 1}

private def discreteOrthoRayleighSup {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (m N : ℕ) : ℝ :=
  sSup (Set.range fun c : discreteOrthoConstraintSet m N ↦
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c.1)
      c.1)

private lemma discreteOrthoConstraintSet_one_eq (N : ℕ) :
    discreteOrthoConstraintSet 1 N = discreteConstraintSet N := by
  ext c
  simp only [discreteOrthoConstraintSet, discreteConstraintSet, Set.mem_ofPred_eq,
    Fin.forall_fin_one, Fin.val_zero]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 (Nat.zero_lt_succ N), h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun _ ↦ h0, h1⟩⟩

private lemma discreteOrthoRayleighSup_one_eq {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    discreteOrthoRayleighSup J Ω φ 1 N = discretePrincipalEigenvalue J Ω φ N := by
  rw [discreteOrthoRayleighSup, discretePrincipalEigenvalue, discreteOrthoConstraintSet_one_eq]

private lemma isCompact_discreteOrthoConstraintSet (m N : ℕ) :
    IsCompact (discreteOrthoConstraintSet m N) := by
  have hclosed : IsClosed (discreteOrthoConstraintSet m N) := by
    have h1 : IsClosed {c : EuclideanSpace ℝ (Fin (N + 1)) |
        ∀ i : Fin m, ∀ hi : (i : ℕ) < N + 1, c ⟨i, hi⟩ = 0} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun hi ↦ ?_
      exact isClosed_eq (EuclideanSpace.proj (⟨i, hi⟩ : Fin (N + 1))).continuous continuous_const
    have h2 : IsClosed {c : EuclideanSpace ℝ (Fin (N + 1)) | ‖c‖ = 1} :=
      isClosed_eq continuous_norm continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (discreteOrthoConstraintSet m N) :=
    (Metric.isBounded_sphere (x := (0 : EuclideanSpace ℝ (Fin (N + 1)))) (r := 1)).subset
      fun c hc ↦ by simp [hc.2]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma nonempty_discreteOrthoConstraintSet {m N : ℕ} (hmN : m ≤ N) :
    (discreteOrthoConstraintSet m N).Nonempty := by
  let idx : Fin (N + 1) := ⟨m, Nat.lt_succ_of_le hmN⟩
  refine ⟨EuclideanSpace.single idx 1, fun i hi ↦ ?_, ?_⟩
  · have hne : idx ≠ ⟨i, hi⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [idx] at hval
      omega
    simp [EuclideanSpace.single, Ne.symm hne]
  · rw [EuclideanSpace.norm_eq]
    simp [EuclideanSpace.single]

private lemma isSymmetric_toEuclideanLin_galerkin {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) (N : ℕ) :
    (Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) :
      EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1))).IsSymmetric := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (galerkinKernelMat_isSymm hΩ hJ φ N).sub (galerkinMultMat_isSymm hΩ hJ φ N)

private lemma mulVec_eq_smul_of_isMaxOn {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    {m : ℕ} {β_prev : Fin m → ℝ}
    (hφ_eig : ∀ i : Fin m, nonlocalNeumannOp J Ω (φ i) = β_prev i • φ i)
    {N : ℕ} {c_star : EuclideanSpace ℝ (Fin (N + 1))}
    (hc_mem : c_star ∈ discreteOrthoConstraintSet m N)
    (hc_max : IsMaxOn (fun c ↦ inner ℝ ((Matrix.toEuclideanLin
        (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c) c)
      (discreteOrthoConstraintSet m N) c_star) :
    let μ := inner ℝ ((Matrix.toEuclideanLin
      (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c_star) c_star
    (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) *ᵥ c_star.ofLp = μ • c_star.ofLp := by
  intro μ
  let M := galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N
  let T := Matrix.toEuclideanLin M
  have hTsym := isSymmetric_toEuclideanLin_galerkin hΩ hJ φ N
  have hL_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalNeumannOp hΩ hJ.continuous hJ.symm)
  have hT_inv : ∀ i : Fin m, ∀ hi : (i : ℕ) < N + 1, T c_star ⟨i, hi⟩ = 0 := by
    intro i hi
    change (M *ᵥ c_star.ofLp) ⟨i, hi⟩ = 0
    have hsym_eq : ⟪nonlocalNeumannOp J Ω (∑ m : Fin (N + 1), c_star m • φ m), φ (i : ℕ)⟫_ℝ =
        ⟪∑ m : Fin (N + 1), c_star m • φ m, nonlocalNeumannOp J Ω (φ (i : ℕ))⟫_ℝ :=
      hL_sym _ _
    have hφ_i : nonlocalNeumannOp J Ω (φ (i : ℕ)) = β_prev i • φ (i : ℕ) := hφ_eig i
    have hfin : (φ (i : ℕ)) = φ (⟨i, hi⟩ : Fin (N + 1)) := rfl
    rw [← inner_nonlocalNeumannOp_sum_basis]
    change ⟪nonlocalNeumannOp J Ω (∑ m : Fin (N + 1), c_star m • φ m), φ (i : ℕ)⟫_ℝ = 0
    rw [hsym_eq, hφ_i, real_inner_smul_right, hfin, inner_sum_basis_eq, hc_mem.1 i hi, mul_zero]
  have horth_step : ∀ w : EuclideanSpace ℝ (Fin (N + 1)),
      (∀ i : Fin m, ∀ hi : (i : ℕ) < N + 1, w ⟨i, hi⟩ = 0) →
      ⟪w, c_star⟫_ℝ = 0 → ⟪T c_star, w⟫_ℝ = 0 := by
    intro w hw_zero hw_orth
    have hquad : ∀ t : ℝ, 2 * t * ⟪T c_star, w⟫_ℝ ≤ t ^ 2 * (μ * ‖w‖ ^ 2 - ⟪T w, w⟫_ℝ) := by
      intro t
      let z := c_star + t • w
      have hz_norm_sq : ‖z‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        have h1 : ⟪c_star, c_star⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hc_mem.2, one_pow]
        have h2 : ⟪c_star, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
        calc ⟪c_star + t • w, c_star + t • w⟫_ℝ
            = ⟪c_star, c_star⟫_ℝ + t * ⟪c_star, w⟫_ℝ + t * ⟪w, c_star⟫_ℝ +
                t * (t * ⟪w, w⟫_ℝ) := by
              simp only [inner_add_left, inner_add_right, real_inner_smul_left,
                real_inner_smul_right]
              ring
          _ = 1 + t ^ 2 * ‖w‖ ^ 2 := by
              rw [h1, h2, hw_orth, real_inner_self_eq_norm_sq]; ring
      have hz_pos : 0 < ‖z‖ := by
        have hsq_pos : 0 < ‖z‖ ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg ‖w‖]
        exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg z]
      let u := ‖z‖⁻¹ • z
      have hu_mem : u ∈ discreteOrthoConstraintSet m N := by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · simp [u, z, hc_mem.1 i hi, hw_zero i hi]
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz_pos, inv_mul_cancel₀ hz_pos.ne']
      have hu_le : ⟪T u, u⟫_ℝ ≤ μ := hc_max hu_mem
      have hTz : ⟪T z, z⟫_ℝ = μ + 2 * t * ⟪T c_star, w⟫_ℝ + t ^ 2 * ⟪T w, w⟫_ℝ := by
        have hsym_w : ⟪T w, c_star⟫_ℝ = ⟪T c_star, w⟫_ℝ := by
          rw [hTsym w c_star, real_inner_comm]
        calc ⟪T (c_star + t • w), c_star + t • w⟫_ℝ
            = ⟪T c_star, c_star⟫_ℝ + t * ⟪T c_star, w⟫_ℝ + t * ⟪T w, c_star⟫_ℝ +
                t * (t * ⟪T w, w⟫_ℝ) := by
              simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
                real_inner_smul_right]
              ring
          _ = μ + 2 * t * ⟪T c_star, w⟫_ℝ + t ^ 2 * ⟪T w, w⟫_ℝ := by
              rw [hsym_w]; ring
      have hTu : ⟪T u, u⟫_ℝ = (‖z‖ ^ 2)⁻¹ * ⟪T z, z⟫_ℝ := by
        simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hTu, hTz, hz_norm_sq] at hu_le
      have hden : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg ‖w‖]
      have hmul := mul_le_mul_of_nonneg_left hu_le hden.le
      rw [← mul_assoc, mul_inv_cancel₀ hden.ne', one_mul] at hmul
      linarith
    let C := |μ * ‖w‖ ^ 2 - ⟪T w, w⟫_ℝ| + 1
    have hC : 0 < C := by positivity
    by_contra hne
    set t := ⟪T c_star, w⟫_ℝ / C
    have h1 := hquad t
    have hbound : μ * ‖w‖ ^ 2 - ⟪T w, w⟫_ℝ ≤ C :=
      le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one)
    have h2 : t ^ 2 * (μ * ‖w‖ ^ 2 - ⟪T w, w⟫_ℝ) ≤ t ^ 2 * C :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg t)
    have h3 : t ^ 2 * C = t * ⟪T c_star, w⟫_ℝ := by
      dsimp [t]; field_simp [hC.ne']
    have h1' : 2 * (t * ⟪T c_star, w⟫_ℝ) ≤ t ^ 2 * (μ * ‖w‖ ^ 2 - ⟪T w, w⟫_ℝ) := by
      linarith [h1, show 2 * t * ⟪T c_star, w⟫_ℝ = 2 * (t * ⟪T c_star, w⟫_ℝ) by ring]
    have hpos : 0 < t * ⟪T c_star, w⟫_ℝ := by
      have hsq_pos : 0 < ⟪T c_star, w⟫_ℝ ^ 2 := sq_pos_of_ne_zero hne
      have heq_div : t * ⟪T c_star, w⟫_ℝ = ⟪T c_star, w⟫_ℝ ^ 2 / C := by dsimp [t]; ring
      rw [heq_div]
      exact div_pos hsq_pos hC
    have h4 : 2 * (t * ⟪T c_star, w⟫_ℝ) ≤ t * ⟪T c_star, w⟫_ℝ := by linarith [h1', h2, h3]
    linarith [h4, hpos]
  let w0 := T c_star - μ • c_star
  have hw0_zero : ∀ i : Fin m, ∀ hi : (i : ℕ) < N + 1, w0 ⟨i, hi⟩ = 0 := by
    intro i hi
    simp [w0, hT_inv i hi, hc_mem.1 i hi]
  have hw0_orth : ⟪w0, c_star⟫_ℝ = 0 := by
    have hc1 : ⟪c_star, c_star⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hc_mem.2, one_pow]
    simp only [w0, inner_sub_left, real_inner_smul_left, hc1, mul_one]
    exact sub_self _
  have hw0_orth2 : ⟪T c_star, w0⟫_ℝ = 0 := horth_step w0 hw0_zero hw0_orth
  have hw0_self : ⟪w0, w0⟫_ℝ = 0 := by
    calc ⟪w0, w0⟫_ℝ = ⟪T c_star, w0⟫_ℝ - μ * ⟪c_star, w0⟫_ℝ := by
          simp only [w0, inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hw0_orth2, real_inner_comm, hw0_orth, mul_zero, sub_zero]
  have hw0_eq : T c_star = μ • c_star := sub_eq_zero.mp (inner_self_eq_zero.mp hw0_self)
  exact congrArg WithLp.ofLp hw0_eq

private lemma galerkin_quadratic_le_discreteOrthoRayleighSup {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) {m N : ℕ}
    {c : EuclideanSpace ℝ (Fin (N + 1))} (hc : c ∈ discreteOrthoConstraintSet m N) :
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c) c ≤
      discreteOrthoRayleighSup J Ω φ m N := by
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun z ↦
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) z) z
  have hf_cont : Continuous f :=
    Continuous.inner (LinearMap.continuous_of_finiteDimensional _) continuous_id
  have hbdd : BddAbove (Set.range fun z : discreteOrthoConstraintSet m N ↦ f z.1) := by
    rw [← Set.image_eq_range]
    exact ((isCompact_discreteOrthoConstraintSet m N).image hf_cont).bddAbove
  exact le_csSup hbdd ⟨⟨c, hc⟩, rfl⟩

private lemma exists_discrete_ortho_maximizer {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    {m : ℕ} {β_prev : Fin m → ℝ}
    (hφ_eig : ∀ i : Fin m, nonlocalNeumannOp J Ω (φ i) = β_prev i • φ i)
    {N : ℕ} (hmN : m ≤ N) :
    ∃ c_star ∈ discreteOrthoConstraintSet m N,
      inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N))
        c_star) c_star = discreteOrthoRayleighSup J Ω φ m N ∧
      (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) *ᵥ c_star.ofLp =
        discreteOrthoRayleighSup J Ω φ m N • c_star.ofLp := by
  let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun c ↦
    inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c) c
  have hf_cont : Continuous f :=
    Continuous.inner (LinearMap.continuous_of_finiteDimensional _) continuous_id
  obtain ⟨c_star, hc_mem, hc_max⟩ := (isCompact_discreteOrthoConstraintSet m N).exists_isMaxOn
    (nonempty_discreteOrthoConstraintSet hmN) hf_cont.continuousOn
  have hsup : f c_star = discreteOrthoRayleighSup J Ω φ m N := by
    refine le_antisymm (galerkin_quadratic_le_discreteOrthoRayleighSup J Ω φ hc_mem) ?_
    refine csSup_le ⟨f c_star, ⟨⟨c_star, hc_mem⟩, rfl⟩⟩ ?_
    rintro _ ⟨c, rfl⟩
    exact hc_max c.2
  refine ⟨c_star, hc_mem, hsup, ?_⟩
  rw [← hsup]
  exact mulVec_eq_smul_of_isMaxOn hΩ hJ hφ_eig hc_mem hc_max

/-- Proposition 3.1 (`\label{prp:finite_dimensional_minimizer}`): for `1 ≤ N`, the discrete
variational problem attains its supremum at a unit vector `c* ∈ C_N` solving
`(A - B)c* = β₁^N c*`. -/
theorem exists_discrete_maximizer {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    (hφ0 : φ 0 = trivialEigenfunction Ω) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c_star ∈ discreteConstraintSet N,
      inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N))
        c_star) c_star = discretePrincipalEigenvalue J Ω φ N ∧
      (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N) *ᵥ c_star.ofLp =
        discretePrincipalEigenvalue J Ω φ N • c_star.ofLp := by
  have hφ_eig : ∀ i : Fin 1, nonlocalNeumannOp J Ω (φ i) = (0 : ℝ) • φ i := by
    intro i
    fin_cases i
    simp [hφ0, nonlocalNeumannOp_trivialEigenfunction hΩ hJ.continuous]
  obtain ⟨c_star, hc_mem, hsup, heig⟩ :=
    exists_discrete_ortho_maximizer hΩ hJ hφ_eig hN
  rw [discreteOrthoConstraintSet_one_eq] at hc_mem
  rw [discreteOrthoRayleighSup_one_eq] at hsup heig
  exact ⟨c_star, hc_mem, hsup, heig⟩

end DiscreteMinimizer

/-! ### Monotonicity and convergence of discrete eigenvalues (Lemma 3.2) -/

section EigenvalueConvergence

private lemma sum_basis_mem_admissibleOrthoSet_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) {m : ℕ}
    {prev : Fin m → Lp ℝ 2 (volume.restrict Ω)} (hφ_prev : ∀ i : Fin m, φ i = prev i)
    (N : ℕ) (c : EuclideanSpace ℝ (Fin (N + 1))) :
    (∑ j : Fin (N + 1), c j • φ j) ∈ admissibleOrthoSet Ω prev ↔
      c ∈ discreteOrthoConstraintSet m N := by
  rw [mem_admissibleOrthoSet_iff]
  have hnorm_iff : ‖∑ j : Fin (N + 1), c j • φ j‖ = 1 ↔ ‖c‖ = 1 := by
    have h1 : ‖∑ j : Fin (N + 1), c j • φ j‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_sum_basis_eq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg c],
      fun h ↦ by nlinarith [norm_nonneg (∑ j : Fin (N + 1), c j • φ j)]⟩
  rw [hnorm_iff, and_comm]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h i hi
    have h0 := h i
    rw [← hφ_prev i] at h0
    have hfin : (φ (i : ℕ)) = φ (⟨i, hi⟩ : Fin (N + 1)) := rfl
    rw [hfin, inner_sum_basis_eq] at h0
    exact h0
  · intro h i
    rw [← hφ_prev i]
    by_cases hi : (i : ℕ) < N + 1
    · have hfin : (φ (i : ℕ)) = φ (⟨i, hi⟩ : Fin (N + 1)) := rfl
      rw [hfin, inner_sum_basis_eq]
      exact h i hi
    · rw [sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have horth := orthonormal_iff_ite.mp φ.orthonormal j i
      have hne : (j : ℕ) ≠ (i : ℕ) := by omega
      simp [real_inner_smul_left, horth, hne]

private lemma discreteOrthoRayleighSup_mono_succ {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))) {m N : ℕ} (hmN : m ≤ N) :
    discreteOrthoRayleighSup J Ω φ m N ≤ discreteOrthoRayleighSup J Ω φ m (N + 1) := by
  refine csSup_le ⟨_, ⟨⟨_, (nonempty_discreteOrthoConstraintSet hmN).some_mem⟩, rfl⟩⟩ ?_
  rintro _ ⟨c, rfl⟩
  dsimp only
  let c' : EuclideanSpace ℝ (Fin (N + 2)) :=
    WithLp.toLp 2 fun j : Fin (N + 2) ↦ if hj : (j : ℕ) < N + 1 then c.1 ⟨j, hj⟩ else 0
  have hc'_last : c' (Fin.last (N + 1)) = 0 := dite_eq_right (lt_irrefl (N + 1))
  have hc'_cast : ∀ j : Fin (N + 1), c' (Fin.castSucc j) = c.1 j := fun j ↦ dite_eq_left j.2
  have hc'_mem : c' ∈ discreteOrthoConstraintSet m (N + 1) := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : (i : ℕ) < N + 1 := by omega
      have hval : c' ⟨i, hi⟩ = c.1 ⟨i, hi'⟩ := dite_eq_left hi'
      rw [hval]
      exact c.2.1 i hi'
    · have hsq : ‖c'‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hc'_last, norm_zero, sq, zero_mul,
          add_zero]
        simp_rw [hc'_cast]
        rw [← EuclideanSpace.norm_sq_eq, c.2.2, one_pow]
      nlinarith [norm_nonneg c']
  have hsum_eq : ∑ j : Fin (N + 2), c' j • φ j = ∑ j : Fin (N + 1), c.1 j • φ j := by
    rw [Fin.sum_univ_castSucc, hc'_last, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc'_cast]
    rfl
  have hval : inner ℝ ((Matrix.toEuclideanLin
      (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N)) c.1) c.1 =
      inner ℝ ((Matrix.toEuclideanLin
        (galerkinKernelMat J Ω φ (N + 1) - galerkinMultMat J Ω φ (N + 1))) c') c' := by
    rw [discrete_rayleigh_eq_inner, discrete_rayleigh_eq_inner, hsum_eq]
  rw [hval]
  exact galerkin_quadratic_le_discreteOrthoRayleighSup J Ω φ hc'_mem

private lemma discreteOrthoRayleighSup_le_orthoRayleighSup {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))} {m : ℕ}
    {prev : Fin m → Lp ℝ 2 (volume.restrict Ω)} (hφ_prev : ∀ i : Fin m, φ i = prev i)
    {N : ℕ} (hmN : m ≤ N) :
    discreteOrthoRayleighSup J Ω φ m N ≤ orthoRayleighSup J Ω prev := by
  refine csSup_le ⟨_, ⟨⟨_, (nonempty_discreteOrthoConstraintSet hmN).some_mem⟩, rfl⟩⟩ ?_
  rintro _ ⟨c, rfl⟩
  dsimp only
  rw [discrete_rayleigh_eq_inner]
  have hv : (∑ j : Fin (N + 1), c.1 j • φ j) ∈ admissibleOrthoSet Ω prev :=
    (sum_basis_mem_admissibleOrthoSet_iff φ hφ_prev N c.1).2 c.2
  exact inner_le_orthoRayleighSup hΩ hJ hv

private lemma orthoRayleighSup_trivial_eq {n : ℕ} (J : EuclideanSpace ℝ (Fin n) → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) :
    orthoRayleighSup J Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) = principalRayleighSup J Ω := by
  have hadm : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) =
      admissibleFirstSet Ω := by
    ext v
    simp [inner_trivialEigenfunction_eq_zero_iff hΩ]
  change sSup (Set.range fun v : admissibleOrthoSet Ω (fun _ : Fin 1 ↦ trivialEigenfunction Ω) ↦
    ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ) =
    sSup (Set.range fun v : admissibleFirstSet Ω ↦ ⟪nonlocalNeumannOp J Ω v.1, v.1⟫_ℝ)
  rw [hadm]

/-- Lemma 3.2 (`\label{lem:convergence_principal_eigenvalue}`, monotonicity and upper bound):
for `1 ≤ N`, `β₁^N ≤ β₁^{N+1}` and `β₁^N ≤ β₁`. -/
theorem discretePrincipalEigenvalue_mono {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    (hφ0 : φ 0 = trivialEigenfunction Ω) {N : ℕ} (hN : 1 ≤ N) :
    discretePrincipalEigenvalue J Ω φ N ≤ discretePrincipalEigenvalue J Ω φ (N + 1) ∧
      discretePrincipalEigenvalue J Ω φ N ≤ principalRayleighSup J Ω := by
  refine ⟨?_, ?_⟩
  · rw [← discreteOrthoRayleighSup_one_eq, ← discreteOrthoRayleighSup_one_eq]
    exact discreteOrthoRayleighSup_mono_succ φ hN
  · rw [← discreteOrthoRayleighSup_one_eq, ← orthoRayleighSup_trivial_eq J hΩ]
    exact discreteOrthoRayleighSup_le_orthoRayleighSup hΩ hJ
      (fun i ↦ by fin_cases i; exact hφ0) hN

private lemma tendsto_discreteOrthoRayleighSup {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))} {m : ℕ}
    {prev : Fin m → Lp ℝ 2 (volume.restrict Ω)} (hφ_prev : ∀ i : Fin m, φ i = prev i) :
    Filter.Tendsto (fun N ↦ discreteOrthoRayleighSup J Ω φ m N) Filter.atTop
      (nhds (orthoRayleighSup J Ω prev)) := by
  let β : ℕ → ℝ := fun k ↦ discreteOrthoRayleighSup J Ω φ m (k + m)
  have hmono : Monotone β := monotone_nat_of_le_succ fun k ↦ by
    simpa [β, Nat.add_right_comm] using
      discreteOrthoRayleighSup_mono_succ (J := J) (Ω := Ω) φ (by omega : m ≤ k + m)
  have hbdd : BddAbove (Set.range β) := ⟨orthoRayleighSup J Ω prev, by
    rintro _ ⟨k, rfl⟩
    exact discreteOrthoRayleighSup_le_orthoRayleighSup hΩ hJ hφ_prev (by omega)⟩
  let L := ⨆ k : ℕ, β k
  have ht_shift : Filter.Tendsto β Filter.atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have ht : Filter.Tendsto (fun N ↦ discreteOrthoRayleighSup J Ω φ m N) Filter.atTop (nhds L) := by
    rw [← tendsto_add_atTop_iff_nat m]
    exact ht_shift
  have hL_le : L ≤ orthoRayleighSup J Ω prev := ciSup_le fun k ↦
    discreteOrthoRayleighSup_le_orthoRayleighSup hΩ hJ hφ_prev (by omega)
  have hφm_mem : φ m ∈ admissibleOrthoSet Ω prev := by
    refine ⟨φ.orthonormal.1 m, fun i ↦ ?_⟩
    rw [← hφ_prev i]
    exact φ.orthonormal.2 (by omega)
  have hle_L : orthoRayleighSup J Ω prev ≤ L := by
    refine csSup_le ⟨_, ⟨⟨φ m, hφm_mem⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    let u_N : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun N ↦ φ.finiteProjection N u.1
    have hu_lim : Filter.Tendsto u_N Filter.atTop (nhds u.1) := φ.tendsto_finiteProjection u.1
    have hnorm_lim : Filter.Tendsto (fun N ↦ ‖u_N N‖) Filter.atTop (nhds 1) := by
      simpa [u.2.1] using hu_lim.norm
    have hev_pos : ∀ᶠ N in Filter.atTop, (1 / 2 : ℝ) < ‖u_N N‖ :=
      hnorm_lim.eventually (Ioi_mem_nhds (by norm_num))
    let w_N : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun N ↦ ‖u_N N‖⁻¹ • u_N N
    have hw_lim : Filter.Tendsto w_N Filter.atTop (nhds u.1) := by
      have hinv : Filter.Tendsto (fun N ↦ ‖u_N N‖⁻¹) Filter.atTop (nhds (1 : ℝ)) := by
        simpa using hnorm_lim.inv₀ one_ne_zero
      simpa [w_N] using hinv.smul hu_lim
    have hquad_cont : Continuous (fun v : Lp ℝ 2 (volume.restrict Ω) ↦
        ⟪nonlocalNeumannOp J Ω v, v⟫_ℝ) :=
      (nonlocalNeumannOp J Ω).continuous.inner continuous_id
    have hquad_lim : Filter.Tendsto (fun N ↦ ⟪nonlocalNeumannOp J Ω (w_N N), w_N N⟫_ℝ)
        Filter.atTop (nhds ⟪nonlocalNeumannOp J Ω u.1, u.1⟫_ℝ) :=
      hquad_cont.continuousAt.tendsto.comp hw_lim
    have hev_le : ∀ᶠ N in Filter.atTop, ⟪nonlocalNeumannOp J Ω (w_N N), w_N N⟫_ℝ ≤ L := by
      filter_upwards [hev_pos, eventually_ge_atTop m] with N hpos hmN
      have hnpos : 0 < ‖u_N N‖ := lt_trans (by norm_num) hpos
      let c_N : EuclideanSpace ℝ (Fin (N + 1)) := ‖u_N N‖⁻¹ • φ.coordinateCutoff N u.1
      have hw_sum : w_N N = ∑ j : Fin (N + 1), c_N j • φ j := by
        have hproj : u_N N = ∑ j : Fin (N + 1), (φ.coordinateCutoff N u.1) j • φ j := by
          simp [u_N, HilbertBasis.finiteProjection_apply, HilbertBasis.coordinateCutoff_apply]
        simp only [w_N, c_N, hproj, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      have hw_mem : w_N N ∈ admissibleOrthoSet Ω prev := by
        refine ⟨?_, fun i ↦ ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnpos, inv_mul_cancel₀ hnpos.ne']
        · simp only [w_N, u_N, HilbertBasis.finiteProjection_apply, real_inner_smul_left,
            sum_inner, ← hφ_prev i]
          have hzero_sum : ∑ j : Fin (N + 1), φ.repr u.1 j * ⟪φ j, φ i⟫_ℝ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hji : (j : ℕ) = (i : ℕ)
            · have hj_eq : (j : ℕ) = i := hji
              rw [hj_eq, HilbertBasis.repr_apply_apply, hφ_prev i, real_inner_comm, u.2.2 i,
                zero_mul]
            · simp [orthonormal_iff_ite.mp φ.orthonormal j i, hji]
          rw [hzero_sum, mul_zero]
      have hc_mem : c_N ∈ discreteOrthoConstraintSet m N :=
        (sum_basis_mem_admissibleOrthoSet_iff φ hφ_prev N c_N).1 (hw_sum ▸ hw_mem)
      have hle_disc : ⟪nonlocalNeumannOp J Ω (w_N N), w_N N⟫_ℝ ≤
          discreteOrthoRayleighSup J Ω φ m N := by
        rw [hw_sum, ← discrete_rayleigh_eq_inner]
        exact galerkin_quadratic_le_discreteOrthoRayleighSup J Ω φ hc_mem
      have hN_eq : N = (N - m) + m := (Nat.sub_add_cancel hmN).symm
      have hdisc_le_L : discreteOrthoRayleighSup J Ω φ m N ≤ L := by
        rw [hN_eq]
        exact le_ciSup hbdd (N - m)
      exact hle_disc.trans hdisc_le_L
    exact le_of_tendsto hquad_lim hev_le
  rwa [le_antisymm hL_le hle_L] at ht

/-- Lemma 3.2 (`\label{lem:convergence_principal_eigenvalue}`, convergence): the discrete
principal eigenvalues `β₁^N` converge to `principalRayleighSup J Ω` as `N → ∞`. -/
theorem tendsto_discrete_principal_eigenvalue {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    (hφ0 : φ 0 = trivialEigenfunction Ω) :
    Filter.Tendsto (fun N ↦ discretePrincipalEigenvalue J Ω φ N) Filter.atTop
      (nhds (principalRayleighSup J Ω)) := by
  have ht := tendsto_discreteOrthoRayleighSup hΩ hJ
    (prev := fun _ : Fin 1 ↦ trivialEigenfunction Ω) (fun i ↦ by fin_cases i; exact hφ0)
  simp_rw [discreteOrthoRayleighSup_one_eq] at ht
  rwa [orthoRayleighSup_trivial_eq J hΩ] at ht

end EigenvalueConvergence

/-! ### Weak-to-strong convergence of Galerkin eigenfunctions (Lemma 3.3) -/

section EigenfunctionConvergence

private lemma exists_subseq_tendsto_coord {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (x : ℕ → Lp ℝ 2 (volume.restrict Ω)) (hx : ∀ k, ‖x k‖ ≤ 1) :
    ∃ (η : ℕ → ℕ) (a : ℕ → ℝ), StrictMono η ∧
      ∀ i : ℕ, Filter.Tendsto (fun k ↦ ⟪φ i, x (η k)⟫_ℝ) Filter.atTop (nhds (a i)) := by
  have hmem : ∀ (i : ℕ) (s : ℕ → ℕ) (k : ℕ), ⟪φ i, x (s k)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i s k
    rw [Set.mem_Icc, ← abs_le]
    calc |⟪φ i, x (s k)⟫_ℝ| ≤ ‖φ i‖ * ‖x (s k)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (le_of_eq (φ.orthonormal.1 i)) (hx (s k)) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hex : ∀ (i : ℕ) (s : ℕ → ℕ),
      ∃ (ai : ℝ) (g : ℕ → ℕ),
        StrictMono g ∧ Filter.Tendsto (fun k ↦ ⟪φ i, x (s (g k))⟫_ℝ) Filter.atTop (nhds ai) := by
    intro i s
    obtain ⟨ai, _, g, hg_mono, hg_lim⟩ := isCompact_Icc.tendsto_subseq (hmem i s)
    exact ⟨ai, g, hg_mono, hg_lim⟩
  let step : ℕ → (ℕ → ℕ) → ℝ × (ℕ → ℕ) := fun i s ↦
    ⟨(hex i s).choose, (hex i s).choose_spec.choose⟩
  have hstep_mono : ∀ i s, StrictMono (step i s).2 := fun i s ↦
    (hex i s).choose_spec.choose_spec.1
  have hstep_lim : ∀ i s,
      Filter.Tendsto (fun k ↦ ⟪φ i, x (s ((step i s).2 k))⟫_ℝ) Filter.atTop (nhds (step i s).1) :=
    fun i s ↦ (hex i s).choose_spec.choose_spec.2
  let recSeq : ℕ → ℕ → ℕ :=
    Nat.rec (step 0 id).2 fun m ih ↦ ih ∘ (step (m + 1) ih).2
  let a : ℕ → ℝ := fun m ↦
    match m with
    | 0 => (step 0 id).1
    | m + 1 => (step (m + 1) (recSeq m)).1
  have hrec_mono : ∀ m, StrictMono (recSeq m) := by
    intro m
    induction m with
    | zero => exact hstep_mono 0 id
    | succ m ih => exact ih.comp (hstep_mono (m + 1) (recSeq m))
  have hrec_sub : ∀ m d, ∃ h : ℕ → ℕ, StrictMono h ∧ recSeq (m + d) = recSeq m ∘ h := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨h, hh_mono, hh_eq⟩ := ih
      refine ⟨h ∘ (step (m + d + 1) (recSeq (m + d))).2,
        hh_mono.comp (hstep_mono _ _), ?_⟩
      change recSeq (m + d) ∘ (step (m + d + 1) (recSeq (m + d))).2 = _
      rw [hh_eq]
      rfl
  have hrec_lim : ∀ m,
      Filter.Tendsto (fun k ↦ ⟪φ m, x (recSeq m k)⟫_ℝ) Filter.atTop (nhds (a m)) := by
    intro m
    cases m with
    | zero => exact hstep_lim 0 id
    | succ m => exact hstep_lim (m + 1) (recSeq m)
  refine ⟨fun k ↦ recSeq k k, a, ?_, ?_⟩
  · intro k₁ k₂ hk
    obtain ⟨h, hh_mono, hh_eq⟩ := hrec_sub k₁ (k₂ - k₁)
    have hk_add : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_cancel' hk.le
    rw [hk_add] at hh_eq
    have hle : k₂ ≤ h k₂ := hh_mono.id_le k₂
    change recSeq k₁ k₁ < recSeq k₂ k₂
    rw [hh_eq]
    exact hrec_mono k₁ (lt_of_lt_of_le hk hle)
  · intro i
    have hi_lim := Metric.tendsto_atTop.mp (hrec_lim i)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hi_lim ε hε
    refine ⟨max i K₀, fun k hk ↦ ?_⟩
    have hik : i ≤ k := le_of_max_le_left hk
    have hKk : K₀ ≤ k := le_of_max_le_right hk
    obtain ⟨h, hh_mono, hh_eq⟩ := hrec_sub i (k - i)
    rw [Nat.add_sub_cancel' hik] at hh_eq
    have hle : K₀ ≤ h k := le_trans hKk (hh_mono.id_le k)
    change dist ⟪φ i, x (recSeq k k)⟫_ℝ (a i) < ε
    rw [hh_eq]
    exact hK₀ (h k) hle

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_weak_limit_of_bounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)))
    (x : ℕ → Lp ℝ 2 (volume.restrict Ω)) (hx : ∀ k, ‖x k‖ ≤ 1) :
    ∃ (η : ℕ → ℕ) (v : Lp ℝ 2 (volume.restrict Ω)),
      StrictMono η ∧ ‖v‖ ≤ 1 ∧
      ∀ y : Lp ℝ 2 (volume.restrict Ω),
        Filter.Tendsto (fun k ↦ ⟪x (η k), y⟫_ℝ) Filter.atTop (nhds ⟪v, y⟫_ℝ) := by
  obtain ⟨η, a, hη_mono, ha_lim⟩ := exists_subseq_tendsto_coord φ x hx
  have hsum_le : ∀ M : ℕ, ∑ i ∈ Finset.range M, (a i) ^ 2 ≤ 1 := by
    intro M
    have ht : Filter.Tendsto (fun k ↦ ∑ i ∈ Finset.range M, ⟪φ i, x (η k)⟫_ℝ ^ 2)
        Filter.atTop (nhds (∑ i ∈ Finset.range M, (a i) ^ 2)) :=
      tendsto_finset_sum_real _ fun i _ ↦ (ha_lim i).pow 2
    refine le_of_tendsto' ht fun k ↦ ?_
    have hbessel := φ.orthonormal.sum_inner_products_le (x (η k)) (s := Finset.range M)
    simp only [Real.norm_eq_abs, sq_abs] at hbessel
    calc ∑ i ∈ Finset.range M, ⟪φ i, x (η k)⟫_ℝ ^ 2
        ≤ ‖x (η k)‖ ^ 2 := hbessel
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx (η k)) 2
      _ = 1 := one_pow 2
  have ha_summable : Summable (fun i ↦ (a i) ^ 2) :=
    summable_of_sum_range_le (fun i ↦ sq_nonneg (a i)) hsum_le
  have ha_memℓp : Memℓp a 2 := by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
    exact ha_summable.congr fun i ↦ by simp [Real.norm_eq_abs, sq_abs]
  let u_lp : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨a, ha_memℓp⟩
  let v := φ.repr.symm u_lp
  have hv_coord : ∀ i : ℕ, ⟪φ i, v⟫_ℝ = a i := fun i ↦ by
    rw [← φ.repr_apply_apply, φ.repr.apply_symm_apply]
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [φ.repr.symm.norm_map, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have htsum_le : ∑' i, ‖u_lp i‖ ^ (2 : ℝ) ≤ 1 := by
      have heq : (fun i ↦ ‖u_lp i‖ ^ (2 : ℝ)) = fun i ↦ (a i) ^ 2 := by
        ext i; simp [u_lp, Real.norm_eq_abs, sq_abs]
      rw [heq]
      refine ha_summable.tsum_le_of_sum_le fun s ↦ ?_
      have hsub : s ⊆ Finset.range (s.sup (fun i ↦ i) + 1) := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ i) hi))
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (hsum_le (s.sup (fun i ↦ i) + 1))
    calc (∑' i, ‖u_lp i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (1 : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_le_rpow
          (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) htsum_le (by norm_num)
      _ = 1 := Real.one_rpow _
  refine ⟨η, v, hη_mono, hv_norm, fun y ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (φ.tendsto_finiteProjection y) (ε / 3) (by positivity)
  let yM := φ.finiteProjection M y
  have hyM_dist : ‖y - yM‖ < ε / 3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hM M le_rfl
  have ht_yM : Filter.Tendsto (fun k ↦ ⟪x (η k), yM⟫_ℝ) Filter.atTop (nhds ⟪v, yM⟫_ℝ) := by
    simp only [yM, HilbertBasis.finiteProjection_apply, inner_sum, real_inner_smul_right]
    refine tendsto_finset_sum_real _ fun i _ ↦ Filter.Tendsto.const_mul _ ?_
    have hflip : ∀ z : Lp ℝ 2 (volume.restrict Ω), ⟪z, φ i⟫_ℝ = ⟪φ i, z⟫_ℝ :=
      fun z ↦ real_inner_comm (φ i) z
    simp_rw [hflip, hv_coord i]
    exact ha_lim i
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht_yM (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hsplit : ⟪x (η k), y⟫_ℝ - ⟪v, y⟫_ℝ =
      ⟪x (η k), y - yM⟫_ℝ + (⟪x (η k), yM⟫_ℝ - ⟪v, yM⟫_ℝ) + ⟪v, yM - y⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right]
    ring
  have h1 : |⟪x (η k), y - yM⟫_ℝ| ≤ ε / 3 := by
    calc |⟪x (η k), y - yM⟫_ℝ| ≤ ‖x (η k)‖ * ‖y - yM‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (ε / 3) := mul_le_mul (hx (η k)) hyM_dist.le (norm_nonneg _) zero_le_one
      _ = ε / 3 := one_mul _
  have h2 : |⟪x (η k), yM⟫_ℝ - ⟪v, yM⟫_ℝ| < ε / 3 := by
    simpa [Real.dist_eq] using hK k hk
  have h3 : |⟪v, yM - y⟫_ℝ| ≤ ε / 3 := by
    calc |⟪v, yM - y⟫_ℝ| ≤ ‖v‖ * ‖yM - y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (ε / 3) := by
          rw [norm_sub_rev]
          exact mul_le_mul hv_norm hyM_dist.le (norm_nonneg _) zero_le_one
      _ = ε / 3 := one_mul _
  calc |⟪x (η k), y⟫_ℝ - ⟪v, y⟫_ℝ|
      ≤ |⟪x (η k), y - yM⟫_ℝ + (⟪x (η k), yM⟫_ℝ - ⟪v, yM⟫_ℝ)| + |⟪v, yM - y⟫_ℝ| := by
          rw [hsplit]; exact abs_add_le _ _
    _ ≤ |⟪x (η k), y - yM⟫_ℝ| + |⟪x (η k), yM⟫_ℝ - ⟪v, yM⟫_ℝ| + |⟪v, yM - y⟫_ℝ| := by
          gcongr
          exact abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma tendsto_nonlocalKernelOp_of_weak {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (u : ℕ → Lp ℝ 2 (volume.restrict Ω)) (hu : ∀ k, ‖u k‖ ≤ 1)
    (v : Lp ℝ 2 (volume.restrict Ω))
    (hweak : ∀ y : Lp ℝ 2 (volume.restrict Ω),
      Filter.Tendsto (fun k ↦ ⟪u k, y⟫_ℝ) Filter.atTop (nhds ⟪v, y⟫_ℝ)) :
    Filter.Tendsto (fun k ↦ nonlocalKernelOp J Ω (u k)) Filter.atTop
      (nhds (nonlocalKernelOp J Ω v)) := by
  let K := nonlocalKernelOp J Ω
  obtain ⟨C_set, hC_comp, hC_nhds⟩ := isCompactOperator_nonlocalKernelOp hΩ hJ.continuous
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hC_nhds
  let ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  have hK_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalKernelOp hΩ hJ.continuous hJ.symm)
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex_seq : ∀ m : ℕ, ∃ k ≥ m, ε ≤ dist (K (u k)) (K v) := hfreq
  let r : ℕ → ℕ := Nat.rec (hex_seq 0).choose fun m ih ↦ (hex_seq (ih + 1)).choose
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun m ↦ by
    have hge := (hex_seq (r m + 1)).choose_spec.1
    change r m < (hex_seq (r m + 1)).choose
    omega
  have hr_ge : ∀ m, ε ≤ dist (K (u (r m))) (K v) := by
    intro m
    cases m with
    | zero => exact (hex_seq 0).choose_spec.2
    | succ m => exact (hex_seq (r m + 1)).choose_spec.2
  have hmem_C : ∀ m, ρ • K (u (r m)) ∈ C_set := fun m ↦ by
    have hball : ρ • u (r m) ∈ Metric.ball (0 : Lp ℝ 2 (volume.restrict Ω)) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      calc ρ * ‖u (r m)‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (hu (r m)) hρ_pos.le
        _ < δ := by dsimp [ρ]; linarith
    have hmem' : K (ρ • u (r m)) ∈ C_set := hδ_sub hball
    rwa [map_smul] at hmem'
  obtain ⟨w', _, s, hs_mono, hs_lim'⟩ := hC_comp.tendsto_subseq hmem_C
  let w := ρ⁻¹ • w'
  have hs_lim : Filter.Tendsto (fun m ↦ K (u (r (s m)))) Filter.atTop (nhds w) := by
    have hscaled : Filter.Tendsto (fun m ↦ ρ⁻¹ • (ρ • K (u (r (s m))))) Filter.atTop
        (nhds (ρ⁻¹ • w')) :=
      (continuous_const_smul ρ⁻¹).continuousAt.tendsto.comp hs_lim'
    simpa [w, smul_smul, inv_mul_cancel₀ hρ_pos.ne'] using hscaled
  have hw_eq : w = K v := by
    apply ext_inner_right ℝ
    intro y
    have h1 : Filter.Tendsto (fun m ↦ ⟪K (u (r (s m))), y⟫_ℝ) Filter.atTop (nhds ⟪w, y⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hs_lim
    have h2 : Filter.Tendsto (fun m ↦ ⟪K (u (r (s m))), y⟫_ℝ) Filter.atTop (nhds ⟪K v, y⟫_ℝ) := by
      have hlhs : (fun m ↦ ⟪K (u (r (s m))), y⟫_ℝ) = fun m ↦ ⟪u (r (s m)), K y⟫_ℝ :=
        funext fun m ↦ hK_sym _ _
      have hKv : ⟪K v, y⟫_ℝ = ⟪v, K y⟫_ℝ := hK_sym v y
      rw [hlhs, hKv]
      exact (hweak (K y)).comp (hr_mono.comp hs_mono).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rw [hw_eq] at hs_lim
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs_lim ε hε
  have hM' : dist (K (u (r (s M)))) (K v) < ε := hM M le_rfl
  linarith [hM', hr_ge (s M)]

private lemma tendsto_inner_nonlocalKernelOp_of_weak {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (u : ℕ → Lp ℝ 2 (volume.restrict Ω)) (hu : ∀ k, ‖u k‖ ≤ 1)
    (v : Lp ℝ 2 (volume.restrict Ω))
    (hweak : ∀ y : Lp ℝ 2 (volume.restrict Ω),
      Filter.Tendsto (fun k ↦ ⟪u k, y⟫_ℝ) Filter.atTop (nhds ⟪v, y⟫_ℝ)) :
    Filter.Tendsto (fun k ↦ ⟪nonlocalKernelOp J Ω (u k), u k⟫_ℝ) Filter.atTop
      (nhds ⟪nonlocalKernelOp J Ω v, v⟫_ℝ) := by
  let K := nonlocalKernelOp J Ω
  have hK_strong := tendsto_nonlocalKernelOp_of_weak hΩ hJ u hu v hweak
  have h1 : Filter.Tendsto (fun k ↦ ⟪K (u k) - K v, u k⟫_ℝ) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ ‖K (u k) - K v‖) (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · calc ‖⟪K (u k) - K v, u k⟫_ℝ‖ ≤ ‖K (u k) - K v‖ * ‖u k‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖K (u k) - K v‖ * 1 := mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)
        _ = ‖K (u k) - K v‖ := mul_one _
    · have hdist : Filter.Tendsto (fun k ↦ dist (K (u k)) (K v)) Filter.atTop
          (nhds (dist (K v) (K v))) :=
        hK_strong.dist tendsto_const_nhds
      simpa [dist_eq_norm] using hdist
  have h2 : Filter.Tendsto (fun k ↦ ⟪K v, u k - v⟫_ℝ) Filter.atTop (nhds 0) := by
    have hdiff : (fun k ↦ ⟪K v, u k - v⟫_ℝ) = fun k ↦ ⟪u k, K v⟫_ℝ - ⟪v, K v⟫_ℝ := by
      ext k; rw [inner_sub_right, real_inner_comm (K v), real_inner_comm (K v)]
    rw [hdiff]
    have hsub : Filter.Tendsto (fun k ↦ ⟪u k, K v⟫_ℝ - ⟪v, K v⟫_ℝ) Filter.atTop
        (nhds (⟪v, K v⟫_ℝ - ⟪v, K v⟫_ℝ)) :=
      (hweak (K v)).sub tendsto_const_nhds
    simpa [sub_self] using hsub
  have heq : (fun k ↦ ⟪K (u k), u k⟫_ℝ) =
      fun k ↦ ⟪K (u k) - K v, u k⟫_ℝ + ⟪K v, u k - v⟫_ℝ + ⟪K v, v⟫_ℝ := by
    ext k
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [heq]
  simpa using (h1.add h2).add tendsto_const_nhds

private lemma coercivity_nonlocalMultOp {n : ℕ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {β c : ℝ} (hc : 2 * c ≤ β - supContinuousSpectrum J Ω)
    (w : Lp ℝ 2 (volume.restrict Ω)) :
    (2 * c) * ‖w‖ ^ 2 ≤ ⟪β • w + nonlocalMultOp J Ω w, w⟫_ℝ := by
  have hnorm_int : (2 * c) * ‖w‖ ^ 2 =
      ∫ x, (2 * c) * (w x) ^ 2 ∂(volume.restrict Ω) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [inner, RCLike.re_to_real, star_trivial]
    ring
  have hop_int : ⟪β • w + nonlocalMultOp J Ω w, w⟫_ℝ =
      ∫ x, (β + localPotential J Ω x) * (w x) ^ 2 ∂(volume.restrict Ω) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (β • w) (nonlocalMultOp J Ω w), Lp.coeFn_smul β w,
      coeFn_nonlocalMultOp hΩ hJ.continuous w] with x hadd hsmul hM
    simp only [inner, RCLike.re_to_real, star_trivial, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      smul_eq_mul, hM]
    ring
  rw [hnorm_int, hop_int]
  have hsq : Integrable (fun x ↦ ‖w x‖ ^ 2) (volume.restrict Ω) := by
    have h0 := (Lp.memLp w).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h0
  have hsq' : Integrable (fun x ↦ (w x) ^ 2) (volume.restrict Ω) := by
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hint_lhs : Integrable (fun x ↦ (2 * c) * (w x) ^ 2) (volume.restrict Ω) :=
    hsq'.const_mul (2 * c)
  have hint_rhs : Integrable (fun x ↦ (β + localPotential J Ω x) * (w x) ^ 2)
      (volume.restrict Ω) := by
    have hae : (fun x ↦ (β + localPotential J Ω x) * (w x) ^ 2) =ᵐ[volume.restrict Ω]
        fun x ↦ ⟪(β • w + nonlocalMultOp J Ω w) x, w x⟫_ℝ := by
      filter_upwards [Lp.coeFn_add (β • w) (nonlocalMultOp J Ω w), Lp.coeFn_smul β w,
        coeFn_nonlocalMultOp hΩ hJ.continuous w] with x hadd hsmul hM
      simp only [inner, RCLike.re_to_real, star_trivial, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
        smul_eq_mul, hM]
      ring
    exact (L2.integrable_inner (β • w + nonlocalMultOp J Ω w) w).congr hae.symm
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  have hmin := minLocalPotential_le_localPotential hΩ hJ.continuous (subset_closure hx)
  have hsup := supContinuousSpectrum_eq_neg_minLocalPotential hΩ hJ.continuous
  have hwt : 2 * c ≤ β + localPotential J Ω x := by linarith
  exact mul_le_mul_of_nonneg_right hwt (sq_nonneg (w x))

private lemma exists_subseq_tendsto_ortho_eigenpair {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))} {m : ℕ}
    {prev : Fin m → Lp ℝ 2 (volume.restrict Ω)}
    (hφ_prev : ∀ i : Fin m, φ i = prev i)
    {β_prev : Fin m → ℝ}
    (hprev_eig : ∀ i : Fin m, nonlocalNeumannOp J Ω (prev i) = β_prev i • prev i)
    (hgap : supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev)
    (c : ∀ N : ℕ, m ≤ N → EuclideanSpace ℝ (Fin (N + 1)))
    (hc_mem : ∀ N (hmN : m ≤ N), c N hmN ∈ discreteOrthoConstraintSet m N)
    (hc_max : ∀ N (hmN : m ≤ N),
      inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N))
        (c N hmN)) (c N hmN) = discreteOrthoRayleighSup J Ω φ m N) :
    ∃ (ψ : ℕ → ℕ) (hψ : ∀ k, m ≤ ψ k) (v_next : Lp ℝ 2 (volume.restrict Ω)),
      StrictMono ψ ∧
      v_next ∈ admissibleOrthoSet Ω prev ∧
      Filter.Tendsto (fun k ↦ ∑ i : Fin (ψ k + 1), c (ψ k) (hψ k) i • φ i) Filter.atTop
        (nhds v_next) ∧
      IsNonlocalEigenpair J Ω (orthoRayleighSup J Ω prev) v_next := by
  let β_lim := orthoRayleighSup J Ω prev
  let idx : ℕ → ℕ := fun k ↦ k + m
  have hidx_ge : ∀ k, m ≤ idx k := fun k ↦ Nat.le_add_left m k
  let u : ℕ → Lp ℝ 2 (volume.restrict Ω) := fun k ↦
    ∑ i : Fin (idx k + 1), c (idx k) (hidx_ge k) i • φ i
  let μ : ℕ → ℝ := fun k ↦ discreteOrthoRayleighSup J Ω φ m (idx k)
  have hu_adm : ∀ k, u k ∈ admissibleOrthoSet Ω prev := fun k ↦
    (sum_basis_mem_admissibleOrthoSet_iff φ hφ_prev (idx k) (c (idx k) (hidx_ge k))).2
      (hc_mem (idx k) (hidx_ge k))
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k ↦ (hu_adm k).1
  have hφ_eig : ∀ i : Fin m, nonlocalNeumannOp J Ω (φ i) = β_prev i • φ i := fun i ↦ by
    rw [hφ_prev i]; exact hprev_eig i
  have hu_galerkin : ∀ k (j : Fin (idx k + 1)),
      ⟪nonlocalNeumannOp J Ω (u k), φ j⟫_ℝ = μ k * ⟪u k, φ j⟫_ℝ := by
    intro k j
    have heig := mulVec_eq_smul_of_isMaxOn hΩ hJ hφ_eig (hc_mem (idx k) (hidx_ge k)) ?_
    · rw [hc_max (idx k) (hidx_ge k)] at heig
      exact (galerkin_projection_iff J Ω φ (idx k) (c (idx k) (hidx_ge k)).ofLp (μ k)).2 heig j
    · intro x hx
      rw [Set.mem_ofPred_eq]
      dsimp only
      rw [hc_max (idx k) (hidx_ge k)]
      exact galerkin_quadratic_le_discreteOrthoRayleighSup J Ω φ hx
  have hu_quad : ∀ k, ⟪nonlocalNeumannOp J Ω (u k), u k⟫_ℝ = μ k := fun k ↦ by
    rw [← discrete_rayleigh_eq_inner]
    exact hc_max (idx k) (hidx_ge k)
  have hμ_lim : Filter.Tendsto μ Filter.atTop (nhds β_lim) :=
    (tendsto_discreteOrthoRayleighSup hΩ hJ hφ_prev).comp (tendsto_add_atTop_nat m)
  obtain ⟨η, v_next, hη_mono, _, hweak⟩ :=
    exists_weak_limit_of_bounded φ u fun k ↦ (hu_norm k).le
  have hL_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_nonlocalNeumannOp hΩ hJ.continuous hJ.symm)
  have hv_eig : nonlocalNeumannOp J Ω v_next = β_lim • v_next := by
    apply φ.repr.injective
    ext i
    rw [φ.repr_apply_apply, φ.repr_apply_apply]
    have h1 : Filter.Tendsto (fun k ↦ ⟪nonlocalNeumannOp J Ω (u (η k)), φ i⟫_ℝ)
        Filter.atTop (nhds ⟪φ i, nonlocalNeumannOp J Ω v_next⟫_ℝ) := by
      have hsym_eq : ∀ k, ⟪nonlocalNeumannOp J Ω (u (η k)), φ i⟫_ℝ =
          ⟪u (η k), nonlocalNeumannOp J Ω (φ i)⟫_ℝ := fun k ↦ hL_sym _ _
      simp_rw [hsym_eq]
      have hsym_rhs : ⟪φ i, nonlocalNeumannOp J Ω v_next⟫_ℝ =
          ⟪v_next, nonlocalNeumannOp J Ω (φ i)⟫_ℝ :=
        (real_inner_comm (nonlocalNeumannOp J Ω v_next) (φ i)).trans (hL_sym v_next (φ i))
      rw [hsym_rhs]
      exact hweak (nonlocalNeumannOp J Ω (φ i))
    have h2 : Filter.Tendsto (fun k ↦ ⟪nonlocalNeumannOp J Ω (u (η k)), φ i⟫_ℝ)
        Filter.atTop (nhds ⟪φ i, β_lim • v_next⟫_ℝ) := by
      have hev : ∀ᶠ k in Filter.atTop,
          ⟪nonlocalNeumannOp J Ω (u (η k)), φ i⟫_ℝ = μ (η k) * ⟪u (η k), φ i⟫_ℝ := by
        filter_upwards [eventually_ge_atTop i] with k hik
        have hi_lt : i < idx (η k) + 1 := by
          have hk_le : k ≤ η k := hη_mono.id_le k
          dsimp [idx]
          omega
        exact hu_galerkin (η k) ⟨i, hi_lt⟩
      refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
      have hrhs : ⟪φ i, β_lim • v_next⟫_ℝ = β_lim * ⟪v_next, φ i⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_comm (φ i) v_next]
      rw [hrhs]
      exact (hμ_lim.comp hη_mono.tendsto_atTop).mul (hweak (φ i))
    exact tendsto_nhds_unique h1 h2
  have hK_quad_lim : Filter.Tendsto (fun k ↦ ⟪nonlocalKernelOp J Ω (u (η k)), u (η k)⟫_ℝ)
      Filter.atTop (nhds ⟪nonlocalKernelOp J Ω v_next, v_next⟫_ℝ) :=
    tendsto_inner_nonlocalKernelOp_of_weak hΩ hJ (fun k ↦ u (η k))
      (fun k ↦ (hu_norm (η k)).le) v_next hweak
  let T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    β_lim • ContinuousLinearMap.id ℝ _ + nonlocalMultOp J Ω
  have hT_sym : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
    intro x y
    have hMsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_nonlocalMultOp hΩ hJ.continuous)
    have hMxy : ⟪nonlocalMultOp J Ω x, y⟫_ℝ = ⟪x, nonlocalMultOp J Ω y⟫_ℝ := hMsym x y
    simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hMxy]
  have hT_u_lim : Filter.Tendsto (fun k ↦ ⟪T (u (η k)), u (η k)⟫_ℝ) Filter.atTop
      (nhds ⟪nonlocalKernelOp J Ω v_next, v_next⟫_ℝ) := by
    have heq : (fun k ↦ ⟪T (u (η k)), u (η k)⟫_ℝ) =
        fun k ↦ β_lim + ⟪nonlocalKernelOp J Ω (u (η k)), u (η k)⟫_ℝ - μ (η k) := by
      ext k
      have h1 : ⟪u (η k), u (η k)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_norm (η k), one_pow]
      have h2 := hu_quad (η k)
      rw [nonlocalNeumannOp_apply, inner_sub_left] at h2
      simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left, h1]
      linarith
    rw [heq]
    have hlim := ((tendsto_const_nhds (x := β_lim)).add hK_quad_lim).sub
      (hμ_lim.comp hη_mono.tendsto_atTop)
    simpa using hlim
  have hT_diff_lim : Filter.Tendsto
      (fun k ↦ ⟪T (u (η k) - v_next), u (η k) - v_next⟫_ℝ) Filter.atTop (nhds 0) := by
    have heq : (fun k ↦ ⟪T (u (η k) - v_next), u (η k) - v_next⟫_ℝ) =
        fun k ↦ ⟪T (u (η k)), u (η k)⟫_ℝ - 2 * ⟪u (η k), T v_next⟫_ℝ + ⟪T v_next, v_next⟫_ℝ := by
      ext k
      have hsym1 : ⟪T (u (η k)), v_next⟫_ℝ = ⟪u (η k), T v_next⟫_ℝ := hT_sym _ _
      have hsym2 : ⟪T v_next, u (η k)⟫_ℝ = ⟪u (η k), T v_next⟫_ℝ :=
        (hT_sym v_next (u (η k))).trans ((real_inner_comm (T (u (η k))) v_next).trans hsym1)
      calc ⟪T (u (η k) - v_next), u (η k) - v_next⟫_ℝ
          = ⟪T (u (η k)), u (η k)⟫_ℝ - ⟪T (u (η k)), v_next⟫_ℝ -
              ⟪T v_next, u (η k)⟫_ℝ + ⟪T v_next, v_next⟫_ℝ := by
            simp only [map_sub, inner_sub_left, inner_sub_right]; ring
        _ = ⟪T (u (η k)), u (η k)⟫_ℝ - 2 * ⟪u (η k), T v_next⟫_ℝ + ⟪T v_next, v_next⟫_ℝ := by
            rw [hsym1, hsym2]; ring
    rw [heq]
    have hlim := (hT_u_lim.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul (hweak (T v_next)))).add
      (tendsto_const_nhds (x := ⟪T v_next, v_next⟫_ℝ))
    have hzero : ⟪nonlocalKernelOp J Ω v_next, v_next⟫_ℝ - 2 * ⟪v_next, T v_next⟫_ℝ +
        ⟪T v_next, v_next⟫_ℝ = 0 := by
      have hcomm : ⟪v_next, T v_next⟫_ℝ = ⟪T v_next, v_next⟫_ℝ := real_inner_comm _ _
      have heig_inner : ⟪nonlocalNeumannOp J Ω v_next, v_next⟫_ℝ = ⟪β_lim • v_next, v_next⟫_ℝ := by
        rw [hv_eig]
      rw [nonlocalNeumannOp_apply, inner_sub_left, real_inner_smul_left] at heig_inner
      simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
        real_inner_smul_left] at hcomm ⊢
      rw [hcomm]
      linarith
    rwa [hzero] at hlim
  let c_gap := (β_lim - supContinuousSpectrum J Ω) / 2
  have hc_pos : 0 < c_gap := sub_pos.mpr hgap |> fun h ↦ half_pos h
  have hnorm_sq_lim : Filter.Tendsto (fun k ↦ ‖u (η k) - v_next‖ ^ 2) Filter.atTop (nhds 0) := by
    have hscaled : Filter.Tendsto (fun k ↦ (2 * c_gap) * ‖u (η k) - v_next‖ ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hT_diff_lim
      have hc_le : 2 * c_gap ≤ β_lim - supContinuousSpectrum J Ω := by dsimp [c_gap]; linarith
      simpa [T] using coercivity_nonlocalMultOp hΩ hJ hc_le (u (η k) - v_next)
    have hdiv := hscaled.const_mul (2 * c_gap)⁻¹
    have hsimp : (fun k ↦ (2 * c_gap)⁻¹ * ((2 * c_gap) * ‖u (η k) - v_next‖ ^ 2)) =
        fun k ↦ ‖u (η k) - v_next‖ ^ 2 := by
      ext k; field_simp [hc_pos.ne']
    rw [hsimp, mul_zero] at hdiv
    exact hdiv
  have hstrong : Filter.Tendsto (fun k ↦ u (η k)) Filter.atTop (nhds v_next) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun k ↦ ‖u (η k) - v_next‖) Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq_lim.sqrt
    exact h0
  have hv_norm_one : ‖v_next‖ = 1 := by
    have hn_lim : Filter.Tendsto (fun k ↦ ‖u (η k)‖) Filter.atTop (nhds ‖v_next‖) := hstrong.norm
    simp_rw [hu_norm] at hn_lim
    exact tendsto_nhds_unique hn_lim tendsto_const_nhds
  have hv_adm : v_next ∈ admissibleOrthoSet Ω prev := by
    refine ⟨hv_norm_one, fun i ↦ ?_⟩
    have h_inner_lim : Filter.Tendsto (fun k ↦ ⟪u (η k), prev i⟫_ℝ) Filter.atTop
        (nhds ⟪v_next, prev i⟫_ℝ) := hweak (prev i)
    simp_rw [(hu_adm _).2 i] at h_inner_lim
    exact tendsto_nhds_unique h_inner_lim tendsto_const_nhds
  have hv_ne_zero : v_next ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm_one; norm_num at hv_norm_one
  let ψ : ℕ → ℕ := fun k ↦ idx (η k)
  have hψ_ge : ∀ k, m ≤ ψ k := fun k ↦ by dsimp [ψ, idx]; omega
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hη_mono hab) m
  exact ⟨ψ, hψ_ge, v_next, hψ_mono, hv_adm, hstrong, ⟨hv_eig, hv_ne_zero⟩⟩

/-- Lemma 3.3 (`\label{lem:convergence_principal_eigenfunction}`): along a subsequence, the
Galerkin functions built from discrete maximizers converge strongly in `L²(Ω)` to an
eigenfunction `v₁ ∈ A₁` with eigenvalue `β₁ = principalRayleighSup J Ω`. -/
theorem exists_subseq_tendsto_principal_eigenfunction {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    (hgap : supContinuousSpectrum J Ω < principalRayleighSup J Ω)
    {φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω))}
    (hφ0 : φ 0 = trivialEigenfunction Ω)
    (c : ∀ N : ℕ, 1 ≤ N → EuclideanSpace ℝ (Fin (N + 1)))
    (hc_mem : ∀ N (hN : 1 ≤ N), c N hN ∈ discreteConstraintSet N)
    (hc_max : ∀ N (hN : 1 ≤ N),
      inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N))
        (c N hN)) (c N hN) = discretePrincipalEigenvalue J Ω φ N) :
    ∃ (ψ : ℕ → ℕ) (hψ : ∀ m, 1 ≤ ψ m) (v₁ : Lp ℝ 2 (volume.restrict Ω)),
      StrictMono ψ ∧
      v₁ ∈ admissibleFirstSet Ω ∧
      Filter.Tendsto (fun m ↦ ∑ i : Fin (ψ m + 1), c (ψ m) (hψ m) i • φ i) Filter.atTop
        (nhds v₁) ∧
      IsNonlocalEigenpair J Ω (principalRayleighSup J Ω) v₁ := by
  let prev : Fin 1 → Lp ℝ 2 (volume.restrict Ω) := fun _ ↦ trivialEigenfunction Ω
  have hφ_prev : ∀ i : Fin 1, φ i = prev i := fun i ↦ by fin_cases i; exact hφ0
  have hprev_eig : ∀ i : Fin 1, nonlocalNeumannOp J Ω (prev i) = (0 : ℝ) • prev i := fun i ↦ by
    fin_cases i; simp [prev, nonlocalNeumannOp_trivialEigenfunction hΩ hJ.continuous]
  have hadm : admissibleOrthoSet Ω prev = admissibleFirstSet Ω := by
    ext v; simp [prev, inner_trivialEigenfunction_eq_zero_iff hΩ]
  have hsup_eq : orthoRayleighSup J Ω prev = principalRayleighSup J Ω :=
    orthoRayleighSup_trivial_eq J hΩ
  obtain ⟨ψ, hψ, v₁, hψ_mono, hv₁_adm, hv₁_lim, hv₁_eig⟩ :=
    exists_subseq_tendsto_ortho_eigenpair hΩ hJ hφ_prev hprev_eig (hsup_eq.symm ▸ hgap) c
      (fun N hN ↦ (discreteOrthoConstraintSet_one_eq N).symm ▸ hc_mem N hN)
      (fun N hN ↦ (hc_max N hN).trans (discreteOrthoRayleighSup_one_eq J Ω φ N).symm)
  exact ⟨ψ, hψ, v₁, hψ_mono, hadm ▸ hv₁_adm, hv₁_lim, hsup_eq ▸ hv₁_eig⟩

end EigenfunctionConvergence

/-! ### Orthonormal basis extension and inductive step (Lemma 3.4) -/

section InductiveStep

private lemma not_finiteDimensional_Lp {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict Ω)) := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀
  let d := Module.finrank ℝ (Lp ℝ 2 (volume.restrict Ω))
  let N := d + 1
  let δ := r / (2 * (N : ℝ))
  have hδ : 0 < δ := div_pos hr (by positivity)
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let c : Fin N → EuclideanSpace ℝ (Fin n) := fun j ↦ x₀ + ((2 * (j : ℝ) + 1) * δ) • e₀
  let B : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ Metric.ball (c j) δ
  have hB_sub : ∀ j, B j ⊆ Ω := by
    intro j y hy
    apply hball
    rw [Metric.mem_ball] at hy ⊢
    have hj_succ : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
    have hdist_c : dist (c j) x₀ = (2 * (j : ℝ) + 1) * δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    calc dist y x₀ ≤ dist y (c j) + dist (c j) x₀ := dist_triangle _ _ _
      _ < δ + (2 * (j : ℝ) + 1) * δ := by linarith [hy, hdist_c]
      _ = (2 * (j : ℝ) + 2) * δ := by ring
      _ ≤ (2 * (N : ℝ)) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = r := by
          dsimp [δ]
          rw [mul_div_cancel₀ _ (by positivity : (2 * (N : ℝ)) ≠ 0)]
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro y hyi hyj
    rw [Metric.mem_ball] at hyi hyj
    have hne : (i : ℝ) ≠ (j : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hij)
    have habs_ge : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hdist_c : dist (c i) (c j) = 2 * |(i : ℝ) - (j : ℝ)| * δ := by
      have hdiff : c i - c j = (2 * ((i : ℝ) - (j : ℝ)) * δ) • e₀ := by
        dsimp [c]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [dist_eq_norm, hdiff, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ]
    have htri := dist_triangle (c i) y (c j)
    rw [dist_comm (c i) y] at htri
    nlinarith
  have hB_meas : ∀ j, (volume.restrict Ω) (B j) = volume (B j) := by
    intro j
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr (hB_sub j)]
  have hB_pos : ∀ j, 0 < (volume.restrict Ω) (B j) := fun j ↦ by
    rw [hB_meas j]
    exact Metric.isOpen_ball.measure_pos volume ⟨c j, Metric.mem_ball_self hδ⟩
  have hB_lt_top : ∀ j, (volume.restrict Ω) (B j) < ⊤ := fun j ↦ by
    rw [hB_meas j]
    exact lt_of_le_of_lt (measure_mono (hB_sub j)) hΩ.volume_lt_top
  let f : Fin N → Lp ℝ 2 (volume.restrict Ω) := fun j ↦
    indicatorConstLp 2 measurableSet_ball (hB_lt_top j).ne
      ((volume.real (B j)) ^ (-(1 : ℝ) / 2))
  have hf_ortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      have hnorm : ‖f i‖ = 1 := by
        rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
        have hvol_pos : 0 < volume.real (B i) := by
          rw [Measure.real, ← hB_meas i]
          exact ENNReal.toReal_pos (hB_pos i).ne' (hB_lt_top i).ne
        have hvol_eq : (volume.restrict Ω).real (Metric.ball (c i) δ) = volume.real (B i) :=
          congrArg ENNReal.toReal (hB_meas i)
        rw [hvol_eq, ENNReal.toReal_ofNat, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hvol_pos _), ← Real.rpow_add hvol_pos]
        norm_num
      rw [hnorm, one_pow]
    · simp only [hij, ↓reduceIte, L2.inner_def]
      have hae : (fun x ↦ ⟪f i x, f j x⟫_ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ 0 := by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume.restrict Ω) (s := B i)
            (c := (volume.real (B i)) ^ (-(1 : ℝ) / 2)),
          indicatorConstLp_coeFn (p := 2) (μ := volume.restrict Ω) (s := B j)
            (c := (volume.real (B j)) ^ (-(1 : ℝ) / 2))] with x hxi hxj
        simp only [inner, RCLike.re_to_real, star_trivial, mul_eq_zero]
        have hfi : f i x = (B i).indicator (fun _ ↦ (volume.real (B i)) ^ (-(1 : ℝ) / 2)) x := hxi
        have hfj : f j x = (B j).indicator (fun _ ↦ (volume.real (B j)) ^ (-(1 : ℝ) / 2)) x := hxj
        rw [hfi, hfj]
        by_cases hmem : x ∈ B i
        · have hnot : x ∉ B j := Set.disjoint_left.mp (hB_disj hij) hmem
          exact Or.inl (Set.indicator_of_notMem hnot _)
        · exact Or.inr (Set.indicator_of_notMem hmem _)
      rw [integral_congr_ae hae, integral_zero]
  have hcard := hf_ortho.linearIndependent.fintype_card_le_finrank
  simp only [Fintype.card_fin, N, d] at hcard
  omega

private lemma exists_hilbertBasis_extending_fin {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedOpenDomain Ω)
    {k : ℕ} {prev : Fin k → Lp ℝ 2 (volume.restrict Ω)}
    (hprev : Orthonormal ℝ prev) :
    ∃ φ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict Ω)),
      ∀ i : Fin k, φ i = prev i := by
  classical
  let H : Type := Lp ℝ 2 (volume.restrict Ω)
  have hprev_inj : Function.Injective prev := by
    intro i j hij
    by_contra hne
    have horth := orthonormal_iff_ite.mp hprev i j
    simp only [hne, ↓reduceIte] at horth
    rw [hij, real_inner_self_eq_norm_sq, hprev.1 j, one_pow] at horth
    norm_num at horth
  let s : Set H := Set.range prev
  have hs_ortho : Orthonormal ℝ ((↑) : s → H) := by
    rw [orthonormal_iff_ite]
    intro x y
    obtain ⟨i, hi⟩ := x.2
    obtain ⟨j, hj⟩ := y.2
    rw [← hi, ← hj, orthonormal_iff_ite.mp hprev i j]
    by_cases hij : i = j
    · subst hij
      simp [Subtype.ext (hi.symm.trans hj)]
    · have hxy : x ≠ y := fun h ↦
        hij (hprev_inj (hi.trans ((congrArg Subtype.val h).trans hj.symm)))
      simp [hij, hxy]
  obtain ⟨w, b, hsub, hb_coe⟩ := hs_ortho.exists_hilbertBasis_extension
  have hw_countable : Countable w := by
    have hdisj : ∀ x y : w, x ≠ y →
        Disjoint (Metric.ball (x : H) (1 / 2)) (Metric.ball (y : H) (1 / 2)) := by
      intro x y hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball] at hzx hzy
      have horth := orthonormal_iff_ite.mp b.orthonormal x y
      simp only [hxy, ↓reduceIte, hb_coe] at horth
      have hnx : ‖(x : H)‖ = 1 := by
        have := b.orthonormal.1 x; rwa [hb_coe] at this
      have hny : ‖(y : H)‖ = 1 := by
        have := b.orthonormal.1 y; rwa [hb_coe] at this
      have hdist_sq : dist (x : H) (y : H) ^ 2 = 2 := by
        have hyx : ⟪(y : H), (x : H)⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hyx, horth, hnx, hny]
        norm_num
      have htri := dist_triangle (x : H) z (y : H)
      have hzx' : dist (x : H) z < 1 / 2 := by rw [dist_comm]; exact hzx
      have hdist_nonneg : 0 ≤ dist (x : H) (y : H) := dist_nonneg
      nlinarith
    have _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    obtain ⟨B_cnt, hB_cnt, _, hB_basis⟩ :=
      TopologicalSpace.exists_countable_basis (Lp ℝ 2 (volume.restrict Ω))
    have hU : ∀ x : w, ∃ U ∈ B_cnt, (x : H) ∈ U ∧ U ⊆ Metric.ball (x : H) (1 / 2) := fun x ↦
      hB_basis.isOpen_iff.mp Metric.isOpen_ball (x : H) (Metric.mem_ball_self (by norm_num))
    let g : w → B_cnt := fun x ↦ ⟨(hU x).choose, (hU x).choose_spec.1⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      by_contra hne
      have hmem_x : (x : H) ∈ (g x).1 := (hU x).choose_spec.2.1
      have hmem_y : (x : H) ∈ (g y).1 := hxy ▸ hmem_x
      exact Set.disjoint_left.mp (hdisj x y hne) ((hU x).choose_spec.2.2 hmem_x)
        ((hU y).choose_spec.2.2 hmem_y)
    have : Countable B_cnt := hB_cnt.to_subtype
    exact hg_inj.countable
  have hw_infinite : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have _ := Fintype.ofFinite w
    exact not_finiteDimensional_Lp hn hΩ (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let e_s : Fin k ≃ s := Equiv.ofInjective prev hprev_inj
  let restSet : Set w := {x : w | (x : H) ∉ s}
  have hrest_inf : Infinite restSet := by
    have hfin_pre : ({x : w | (x : H) ∈ s}).Finite :=
      (Set.toFinite s).preimage Subtype.val_injective.injOn
    have hdiff : (Set.univ \ {x : w | (x : H) ∈ s}).Infinite :=
      (Set.infinite_univ_iff.mpr hw_infinite).sdiff hfin_pre
    have heq : restSet = Set.univ \ {x : w | (x : H) ∈ s} := by ext x; simp [restSet]
    exact (heq ▸ hdiff).to_subtype
  have _ : Countable w := hw_countable
  have henc_rest : Encodable restSet := @Encodable.ofCountable _ Subtype.countable
  let e_rest : ℕ ≃ restSet :=
    (@Denumerable.eqv _ (@Denumerable.ofEncodableOfInfinite _ henc_rest hrest_inf)).symm
  let e : ℕ ≃ w :=
    { toFun := fun m ↦ if hm : m < k then ⟨(e_s ⟨m, hm⟩).1, hsub (e_s ⟨m, hm⟩).2⟩
        else (e_rest (m - k)).1
      invFun := fun x ↦ if hx : (x : H) ∈ s then (e_s.symm ⟨x, hx⟩ : ℕ)
        else k + e_rest.symm ⟨x, hx⟩
      left_inv := fun m ↦ by
        dsimp only
        split_ifs with hm h1 h2
        · simp
        · exact absurd (e_s ⟨m, hm⟩).2 h1
        · exact absurd h2 (e_rest (m - k)).2
        · simp only [Subtype.coe_eta, Equiv.symm_apply_apply]; omega
      right_inv := fun x ↦ by
        dsimp only
        split_ifs with hx h1 h2
        · ext; simp
        · exact absurd (e_s.symm ⟨x, hx⟩).2 h1
        · omega
        · have hsub_eq : k + e_rest.symm ⟨x, hx⟩ - k = e_rest.symm ⟨x, hx⟩ :=
            Nat.add_sub_cancel_left k _
          simp only [hsub_eq, Equiv.apply_symm_apply] }
  let v_nat : ℕ → H := fun m ↦ (e m : H)
  have hv_ortho : Orthonormal ℝ v_nat := by
    rw [orthonormal_iff_ite]
    intro a b_idx
    have horth := orthonormal_iff_ite.mp b.orthonormal (e a) (e b_idx)
    simp only [hb_coe, e.injective.eq_iff] at horth
    exact horth
  have hv_span : (Submodule.span ℝ (Set.range v_nat))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    apply b.repr.injective
    ext y
    rw [map_zero, b.repr_apply_apply, hb_coe]
    have hy_mem : (y : H) ∈ Set.range v_nat := ⟨e.symm y, by simp [v_nat]⟩
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hy_mem) hz
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_span, fun i ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  dsimp [v_nat, e]
  rw [dite_eq_left i.2]
  rfl

/-- Lemma 3.4 (`\label{lem:inductive_step}`): given `k` orthonormal eigenpairs
`(β_j, v_j)` of `nonlocalNeumannOp J Ω` and the spectral-gap condition
`supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev`, there exists an eigenpair
`(orthoRayleighSup J Ω prev, v_next)` with `v_next ∈ admissibleOrthoSet Ω prev`. -/
theorem inductive_eigenpair_step {n : ℕ} (hn : 1 ≤ n)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedOpenDomain Ω) (hJ : KernelProperties J)
    {k : ℕ} {prev : Fin k → Lp ℝ 2 (volume.restrict Ω)}
    (hprev_ortho : Orthonormal ℝ prev)
    {β_prev : Fin k → ℝ}
    (hprev_eig : ∀ i : Fin k, nonlocalNeumannOp J Ω (prev i) = β_prev i • prev i)
    (hgap : supContinuousSpectrum J Ω < orthoRayleighSup J Ω prev) :
    ∃ v_next ∈ admissibleOrthoSet Ω prev,
      IsNonlocalEigenpair J Ω (orthoRayleighSup J Ω prev) v_next := by
  obtain ⟨φ, hφ_prev⟩ := exists_hilbertBasis_extending_fin hn hΩ hprev_ortho
  have hφ_eig : ∀ i : Fin k, nonlocalNeumannOp J Ω (φ i) = β_prev i • φ i := fun i ↦ by
    rw [hφ_prev i]; exact hprev_eig i
  let c : ∀ N : ℕ, k ≤ N → EuclideanSpace ℝ (Fin (N + 1)) := fun N hkN ↦
    (exists_discrete_ortho_maximizer hΩ hJ hφ_eig hkN).choose
  have hc_mem : ∀ N (hkN : k ≤ N), c N hkN ∈ discreteOrthoConstraintSet k N :=
    fun N hkN ↦ (exists_discrete_ortho_maximizer hΩ hJ hφ_eig hkN).choose_spec.1
  have hc_max : ∀ N (hkN : k ≤ N),
      inner ℝ ((Matrix.toEuclideanLin (galerkinKernelMat J Ω φ N - galerkinMultMat J Ω φ N))
        (c N hkN)) (c N hkN) = discreteOrthoRayleighSup J Ω φ k N :=
    fun N hkN ↦ (exists_discrete_ortho_maximizer hΩ hJ hφ_eig hkN).choose_spec.2.1
  obtain ⟨_, _, v_next, _, hv_adm, _, hv_eig⟩ :=
    exists_subseq_tendsto_ortho_eigenpair hΩ hJ hφ_prev hprev_eig hgap c hc_mem hc_max
  exact ⟨v_next, hv_adm, hv_eig⟩

end InductiveStep

end Papers.arxiv_2605_25154
