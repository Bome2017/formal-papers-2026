module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, Cole Kelson-Packer, "A
   majorization relation for a sum of two tensor products of positive semidefinite operators",
   arXiv:2607.07913, https://arxiv.org/abs/2607.07913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.InnerProductSpace.PiTensorProduct
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Tensor-Product Hilbert Spaces, Spectral Decompositions, and Majorization

This module sets up the finite-dimensional tensor-product Hilbert space notation and
spectral-majorization definitions used throughout the formalization of `arXiv:2607.07913`, building
directly on the canonical `PiTensorProduct` inner product space and orthonormal product basis from
`PaperLib.Analysis.InnerProductSpace.PiTensorProduct`:

1. **Tensor-product Hilbert space & product orthonormal bases**: abbreviates
   `TensorSpace 𝕜 d := ⨂[𝕜] i, EuclideanSpace 𝕜 (Fin (d i))` equipped with the canonical
   `PiTensorProduct.instInnerProductSpace` instance, delegates product orthonormal bases to
   `OrthonormalBasis.piTensorProduct`, and establishes symmetry, positivity, and exact product
   eigenbases for `PiTensorProduct.map A`.
2. **Top-eigenvalue sums, decreasing operator rearrangements, and majorization**: defines
   `topEigSum` ($\sigma_k(X)$), `sortedOp` ($X^\downarrow$), and `tensorEigVec`
   ($\bigotimes_{i=1}^n \lambda(A_i)$), and links them to `TauCeti.MajorizedBy`.

## Main declarations

* `Papers.«arxiv-2607.07913».TensorSpace`: the finite tensor product
  `⨂[𝕜] i : Fin n, EuclideanSpace 𝕜 (Fin (d i))`.
* `Papers.«arxiv-2607.07913».finrank_tensorSpace`: dimension formula
  $\dim_{\mathbb{K}}(\bigotimes_{i=1}^n \mathbb{K}^{d_i}) = \prod_{i=1}^n d_i$.
* `Papers.«arxiv-2607.07913».prodOrthonormalBasis`, `Papers.«arxiv-2607.07913».stdProdBasis`:
  orthonormal product bases via `OrthonormalBasis.piTensorProduct`.
* `Papers.«arxiv-2607.07913».isSymmetric_piTensorProductMap`,
  `Papers.«arxiv-2607.07913».isPositive_piTensorProductMap`: symmetry and positivity of tensor
  products of symmetric/positive operators.
* `Papers.«arxiv-2607.07913».topEigSum`, `Papers.«arxiv-2607.07913».sortedOp`,
  `Papers.«arxiv-2607.07913».tensorEigVec`,
  `Papers.«arxiv-2607.07913».majorizedBy_eigenvalues_iff_topEigSum_le`: spectral majorization
  definitions and characterizations.

## Source correspondence

* Section `\label{sec: intro}` (`main.tex`, lines 65–95): vector
  majorization `TauCeti.MajorizedBy`, sorted eigenvalues `LinearMap.IsSymmetric.eigenvalues`,
  standard product basis `prodOrthonormalBasis`.
* Section `\label{sec: reduction}` (`main.tex`, lines 119–172):
  decreasing operator rearrangement $X^\downarrow$ (`sortedOp`), top-$k$ eigenvalue sum
  $\sigma_k(X)$ (`topEigSum`), and tensor-product eigenbases for $\bigotimes_{i=1}^n A_i$.
-/

public section

namespace Papers.arxiv_2607_07913

open scoped InnerProductSpace BigOperators TensorProduct PiTensorProduct OrthonormalBasis

/-! ### 1. Finite Tensor Products of Euclidean Spaces -/

section TensorHilbert

variable (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (d : Fin n → ℕ)

/-- The finite tensor product $\bigotimes_{i=1}^n \mathbb{K}^{d_i}$ of Euclidean spaces. -/
abbrev TensorSpace : Type _ :=
  ⨂[𝕜] i : Fin n, EuclideanSpace 𝕜 (Fin (d i))

namespace TensorHilbert

/-- Finite-dimensionality of `TensorSpace 𝕜 d`. -/
scoped instance instFiniteDimensionalTensorSpace :
    FiniteDimensional 𝕜 (TensorSpace 𝕜 d) :=
  Module.Finite.of_basis
    (Basis.piTensorProduct fun i ↦ (EuclideanSpace.basisFun (Fin (d i)) 𝕜).toBasis)

end TensorHilbert

open scoped TensorHilbert

/-- Dimension formula $\dim_{\mathbb{K}}\!\left(\bigotimes_{i=1}^n \mathbb{K}^{d_i}\right) =
\prod_{i=1}^n d_i$. -/
theorem finrank_tensorSpace :
    Module.finrank 𝕜 (TensorSpace 𝕜 d) = ∏ i : Fin n, d i := by
  simpa [TensorSpace] using
    PiTensorProduct.finrank_piTensorProduct (R := 𝕜)
      (V := fun i : Fin n ↦ EuclideanSpace 𝕜 (Fin (d i)))

/-- Product orthonormal basis $\bigotimes_{i=1}^n b_{i, x_i}$ of `TensorSpace 𝕜 d` induced by
orthonormal bases $b_i$ of the tensor factors, via `OrthonormalBasis.piTensorProduct`. -/
noncomputable abbrev prodOrthonormalBasis
    (b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i)))) :
    OrthonormalBasis (∀ i : Fin n, Fin (d i)) 𝕜 (TensorSpace 𝕜 d) :=
  OrthonormalBasis.piTensorProduct b

/-- Evaluating `prodOrthonormalBasis 𝕜 d b` at `p` yields the pure tensor `⨂ₜ[𝕜] i, b i (p i)`. -/
theorem prodOrthonormalBasis_apply
    (b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
    (p : ∀ i : Fin n, Fin (d i)) :
    prodOrthonormalBasis 𝕜 d b p = ⨂ₜ[𝕜] i, b i (p i) :=
  OrthonormalBasis.piTensorProduct_apply b p

/-- The standard product orthonormal basis $\ket{\mathbf{e}_x} = \bigotimes_{i=1}^n \ket{e_{x_i}}$
of `TensorSpace 𝕜 d`. -/
noncomputable def stdProdBasis :
    OrthonormalBasis (∀ i : Fin n, Fin (d i)) 𝕜 (TensorSpace 𝕜 d) :=
  prodOrthonormalBasis 𝕜 d fun i ↦ EuclideanSpace.basisFun (Fin (d i)) 𝕜

@[simp]
theorem stdProdBasis_apply (p : ∀ i : Fin n, Fin (d i)) :
    stdProdBasis 𝕜 d p = ⨂ₜ[𝕜] i, EuclideanSpace.basisFun (Fin (d i)) 𝕜 (p i) :=
  prodOrthonormalBasis_apply 𝕜 d _ p

/-! ### 2. Tensor Products of Symmetric and Positive Operators -/

/-- Symmetry of `PiTensorProduct.map A` when each factor `A i` is symmetric. -/
theorem isSymmetric_piTensorProductMap
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsSymmetric) :
    (PiTensorProduct.map A).IsSymmetric := by
  intro x y
  refine PiTensorProduct.induction_on' x ?_ (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · intro r u
    refine PiTensorProduct.induction_on' y ?_ (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · intro s v
      simp only [map_smul, PiTensorProduct.tprodCoeff_eq_smul_tprod, PiTensorProduct.map_tprod,
        inner_smul_left, inner_smul_right, PiTensorProduct.inner_tprod]
      congr 2
      exact Finset.prod_congr rfl fun i _ ↦ hA i (u i) (v i)
    · simp only [inner_add_right, map_add, hy₁, hy₂]
  · simp only [map_add, inner_add_left, hx₁, hx₂]

/-- Each product basis vector `prodOrthonormalBasis 𝕜 d b p` is an eigenvector of
`PiTensorProduct.map A` with eigenvalue `∏ i, μ i (p i)` whenever `A i (b i j) = μ i j • b i j`. -/
theorem piTensorProductMap_prodOrthonormalBasis
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))))
    (μ : ∀ i : Fin n, Fin (d i) → ℝ)
    (heig : ∀ i j, A i (b i j) = (μ i j : 𝕜) • b i j)
    (p : ∀ i : Fin n, Fin (d i)) :
    PiTensorProduct.map A (prodOrthonormalBasis 𝕜 d b p) =
      ((∏ i : Fin n, μ i (p i) : ℝ) : 𝕜) • prodOrthonormalBasis 𝕜 d b p := by
  rw [prodOrthonormalBasis_apply, PiTensorProduct.map_tprod]
  have hfun : (fun i : Fin n ↦ A i (b i (p i))) = fun i ↦ ((μ i (p i) : ℝ) : 𝕜) • b i (p i) :=
    funext fun i ↦ heig i (p i)
  rw [hfun, MultilinearMap.map_smul_univ, RCLike.ofReal_prod]
  simp only [RingHom.id_apply]

/-- Positivity of `PiTensorProduct.map A` when each factor `A i` is positive (`A i ≥ 0`). -/
theorem isPositive_piTensorProductMap
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    (PiTensorProduct.map A).IsPositive := by
  refine ⟨isSymmetric_piTensorProductMap 𝕜 d fun i ↦ (hA i).isSymmetric, fun x ↦ ?_⟩
  let b : ∀ i : Fin n, OrthonormalBasis (Fin (d i)) 𝕜 (EuclideanSpace 𝕜 (Fin (d i))) :=
    fun i ↦ (hA i).isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let μ : ∀ i : Fin n, Fin (d i) → ℝ :=
    fun i ↦ (hA i).isSymmetric.eigenvalues finrank_euclideanSpace_fin
  let B := prodOrthonormalBasis 𝕜 d b
  have hexp : x = ∑ p, B.repr x p • B p := (B.sum_repr x).symm
  rw [hexp, map_sum, inner_sum, map_sum]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [sum_inner]
  have hdiag :
      (∑ q : ∀ i : Fin n, Fin (d i),
        ⟪PiTensorProduct.map A (B.repr x q • B q), B.repr x p • B p⟫_𝕜) =
      starRingEnd 𝕜 (B.repr x p) * (B.repr x p * ((∏ i, μ i (p i) : ℝ) : 𝕜)) := by
    rw [Finset.sum_eq_single p]
    · rw [map_smul, piTensorProductMap_prodOrthonormalBasis 𝕜 d b μ
        (fun i j ↦ (hA i).isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin j) p]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K, B.orthonormal.1 p]
      simp [mul_comm, mul_left_comm]
    · intro q _ hqp
      rw [map_smul, piTensorProductMap_prodOrthonormalBasis 𝕜 d b μ
        (fun i j ↦ (hA i).isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin j) q]
      change ⟪B.repr x q • (((∏ i, μ i (q i) : ℝ) : 𝕜) • B q), B.repr x p • B p⟫_𝕜 = 0
      simp only [inner_smul_left, inner_smul_right, B.orthonormal.2 hqp, mul_zero]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [hdiag, ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]
  exact mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ (hA i).nonneg_eigenvalues finrank_euclideanSpace_fin (p i))

end TensorHilbert

/-! ### 3. Top-Eigenvalue Sums, Decreasing Rearrangement, and Majorization -/

section SpectralMajorization

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- The sum $\sigma_k(T) := \sum_{i < k} \lambda_i(T)$ of the $k$ largest eigenvalues of a
symmetric operator `T` on a finite-dimensional inner product space. -/
noncomputable def topEigSum {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (k : ℕ) : ℝ :=
  TauCeti.prefixSum k (hT.eigenvalues hN)

theorem topEigSum_def {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (k : ℕ) :
    topEigSum hT hN k = TauCeti.prefixSum k (hT.eigenvalues hN) := by
  rfl

@[simp]
theorem topEigSum_zero {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) :
    topEigSum hT hN 0 = 0 := by
  simp [topEigSum_def]

theorem topEigSum_eq_sum_filter {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (k : ℕ) :
    topEigSum hT hN k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), hT.eigenvalues hN j := by
  simp [topEigSum_def, TauCeti.prefixSum_def]

/-- Congruence of `topEigSum` under operator equality. -/
theorem topEigSum_congr {S T : E →ₗ[𝕜] E} (hST : S = T)
    (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) (k : ℕ) :
    topEigSum hS hN k = topEigSum hT hN k := by
  subst hST
  rfl

/-- `topEigSum` is monotone in `k` when `T` is positive (`T ≥ 0`). -/
theorem topEigSum_mono_of_isPositive {T : E →ₗ[𝕜] E} (hT : T.IsPositive)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    topEigSum hT.isSymmetric hN k₁ ≤ topEigSum hT.isSymmetric hN k₂ := by
  simp only [topEigSum_eq_sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  · exact hT.nonneg_eigenvalues hN j

/-- The sum of all $N$ eigenvalues of a symmetric operator $T$ equals the real part of its
trace. -/
theorem sum_eigenvalues_eq_re_trace {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) :
    ∑ j : Fin N, hT.eigenvalues hN j = RCLike.re (LinearMap.trace 𝕜 E T) := by
  let b := hT.eigenvectorBasis hN
  rw [LinearMap.trace_eq_sum_inner T b, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show b j = hT.eigenvectorBasis hN j from rfl, hT.apply_eigenvectorBasis hN j,
    inner_smul_right, inner_self_eq_norm_sq_to_K, (hT.eigenvectorBasis hN).orthonormal.1 j]
  simp

/-- Characterization of eigenvalue majorization `TauCeti.MajorizedBy (hY.eigenvalues hN)
(hX.eigenvalues hN)` via $\sigma_k(Y) \le \sigma_k(X)$ for all $k \le N$ and trace equality. -/
theorem majorizedBy_eigenvalues_iff_topEigSum_le {X Y : E →ₗ[𝕜] E}
    (hX : X.IsSymmetric) (hY : Y.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) :
    TauCeti.MajorizedBy (hY.eigenvalues hN) (hX.eigenvalues hN) ↔
      (∀ k ≤ N, topEigSum hY hN k ≤ topEigSum hX hN k) ∧
        RCLike.re (LinearMap.trace 𝕜 E Y) = RCLike.re (LinearMap.trace 𝕜 E X) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone (hY.eigenvalues_antitone hN),
    TauCeti.decSort_eq_self_of_antitone (hX.eigenvalues_antitone hN),
    sum_eigenvalues_eq_re_trace hY hN, sum_eigenvalues_eq_re_trace hX hN]
  refine and_congr_left' ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases le_total k N with hk | hk
  · exact h k hk
  · rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k, Nat.min_eq_right hk]
    exact h N le_rfl

/-- Ky Fan's upper trace inequality in terms of `topEigSum`: for any orthonormal family
$(w_r)_{r \in \iota}$ of size $k$, $\sum_r \mathrm{Re}\langle T w_r, w_r\rangle \le
\sigma_k(T)$. -/
theorem sum_re_inner_le_topEigSum {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) {ι : Type*} [Fintype ι]
    {w : ι → E} (hw : Orthonormal 𝕜 w) :
    ∑ r : ι, RCLike.re ⟪T (w r), w r⟫_𝕜 ≤ topEigSum hT hN (Fintype.card ι) := by
  rw [topEigSum_eq_sum_filter]
  exact hT.sum_re_inner_apply_self_le_sum_eigenvalues hN hw

/-- Equality in Ky Fan's trace inequality for the leading $k$ eigenvectors of `T`. -/
theorem sum_re_inner_eigenvectorBasis_eq_topEigSum {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    {N : ℕ} (hN : Module.finrank 𝕜 E = N) {k : ℕ} (hk : k ≤ N) :
    ∑ r : Fin k,
        RCLike.re ⟪T (hT.eigenvectorBasis hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩),
          hT.eigenvectorBasis hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜 =
      topEigSum hT hN k := by
  rw [topEigSum_eq_sum_filter]
  have hterm : ∀ r : Fin k,
      RCLike.re ⟪T (hT.eigenvectorBasis hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩),
        hT.eigenvectorBasis hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩⟫_𝕜 =
      hT.eigenvalues hN ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ := by
    intro r
    rw [hT.apply_eigenvectorBasis hN, inner_smul_left, inner_self_eq_norm_sq_to_K,
      (hT.eigenvectorBasis hN).orthonormal.1]
    simp
  simp_rw [hterm]
  refine Finset.sum_bij (fun (r : Fin k) _ ↦ (⟨r.val, lt_of_lt_of_le r.isLt hk⟩ : Fin N))
    (fun r _ ↦ by simp) (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
    (fun j hj ↦ ?_) (fun r _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Diagonal operator $\sum_i c_i \ket{b_i}\bra{b_i}$ with respect to an orthonormal basis `b`. -/
noncomputable def diagOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) : E →ₗ[𝕜] E :=
  ∑ i : ι, (c i : 𝕜) • (InnerProductSpace.rankOne 𝕜 (b i) (b i)).toLinearMap

omit [FiniteDimensional 𝕜 E] in
/-- Action of `diagOp b c` on a basis vector `b j`. -/
@[simp]
theorem diagOp_apply_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) (j : ι) :
    diagOp b c (b j) = (c j : 𝕜) • b j := by
  classical
  simp only [diagOp, LinearMap.sum_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  · intro i _ hij
    rw [b.orthonormal.2 hij]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [FiniteDimensional 𝕜 E] in
/-- `diagOp b c` is symmetric. -/
theorem isSymmetric_diagOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) :
    (diagOp b c).IsSymmetric := by
  classical
  intro u v
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, diagOp_apply_basis]
  rw [sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right]
  by_cases hij : i = j
  · subst hij
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp [mul_comm]
  · rw [b.orthonormal.2 hij]
    simp

omit [FiniteDimensional 𝕜 E] in
/-- `diagOp b c` is positive whenever `c i ≥ 0` for all `i`. -/
theorem isPositive_diagOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (diagOp b c).IsPositive := by
  classical
  refine ⟨isSymmetric_diagOp b c, fun u ↦ ?_⟩
  rw [← b.sum_repr u]
  simp only [map_sum, map_smul, diagOp_apply_basis]
  rw [inner_sum, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [sum_inner]
  have hdiag :
      (∑ j : ι, ⟪b.repr u j • ((c j : 𝕜) • b j), b.repr u i • b i⟫_𝕜) =
        starRingEnd 𝕜 (b.repr u i) * (b.repr u i * (c i : 𝕜)) := by
    rw [Finset.sum_eq_single i]
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp [mul_comm, mul_left_comm]
    · intro j _ hji
      simp only [inner_smul_left, inner_smul_right, b.orthonormal.2 hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag, ← mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]
  exact mul_nonneg (sq_nonneg _) (hc i)

omit [FiniteDimensional 𝕜 E] in
/-- Real trace of `diagOp b c` equals `∑ i, c i`. -/
theorem re_trace_diagOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) :
    RCLike.re (LinearMap.trace 𝕜 E (diagOp b c)) = ∑ i : ι, c i := by
  classical
  rw [LinearMap.trace_eq_sum_inner (diagOp b c) b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

/-- Eigenvalues of a symmetric operator diagonalized by an orthonormal basis `b` with diagonal
entries `c` coincide with the decreasing rearrangement `TauCeti.decSort (c ∘ e)` for any
bijection `e : Fin N ≃ ι`. -/
theorem eigenvalues_eq_decSort_of_diag {ι : Type*} [Fintype ι] {T : E →ₗ[𝕜] E}
    (hT : T.IsSymmetric) {N : ℕ} (hN : Module.finrank 𝕜 E = N)
    (b : OrthonormalBasis ι 𝕜 E) (c : ι → ℝ) (hdiag : ∀ i, T (b i) = (c i : 𝕜) • b i)
    (e : Fin N ≃ ι) :
    hT.eigenvalues hN = TauCeti.decSort (c ∘ e) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (c ∘ e)
  let w : OrthonormalBasis (Fin N) 𝕜 E := b.reindex (e.symm.trans σ.symm)
  have hw : ∀ j : Fin N, T (w j) = ((TauCeti.decSort (c ∘ e) j : ℝ) : 𝕜) • w j := by
    intro j
    have hval : TauCeti.decSort (c ∘ e) j = c (e (σ j)) := congrFun hσ j
    rw [hval]
    simpa [w, OrthonormalBasis.reindex_apply] using hdiag (e (σ j))
  exact hT.eigenvalues_eq_of_eigenbasis hN w (TauCeti.decSort_antitone (c ∘ e)) hw

/-- Subset projector $\sum_{i \in S} \ket{b_i}\bra{b_i}$ associated to a finset `S` in an
orthonormal basis `b`. -/
noncomputable def basisSubsetProj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) : E →ₗ[𝕜] E :=
  ∑ i ∈ S, (InnerProductSpace.rankOne 𝕜 (b i) (b i)).toLinearMap

omit [FiniteDimensional 𝕜 E] in
/-- `basisSubsetProj b S` coincides with `diagOp b (Set.indicator S 1)`. -/
theorem basisSubsetProj_eq_diagOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) :
    basisSubsetProj b S = diagOp b (fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
  simp only [basisSubsetProj, diagOp]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [hi]
  · intro i _ hi
    simp [hi]

omit [FiniteDimensional 𝕜 E] in
/-- `basisSubsetProj b S` is symmetric. -/
theorem isSymmetric_basisSubsetProj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) :
    (basisSubsetProj b S).IsSymmetric := by
  classical
  rw [basisSubsetProj_eq_diagOp]
  exact isSymmetric_diagOp b _

omit [FiniteDimensional 𝕜 E] in
/-- `basisSubsetProj b S` is positive. -/
theorem isPositive_basisSubsetProj {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) :
    (basisSubsetProj b S).IsPositive := by
  classical
  rw [basisSubsetProj_eq_diagOp]
  exact isPositive_diagOp b fun i ↦ by split_ifs <;> norm_num

/-- `basisSubsetProj b S` equals the orthogonal projection onto `Submodule.span 𝕜 (b '' S)`. -/
theorem basisSubsetProj_eq_starProjection {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 E) (S : Finset ι) :
    basisSubsetProj b S =
      (Submodule.span 𝕜 (b '' (S : Set ι))).starProjection.toLinearMap := by
  classical
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (b '' (S : Set ι))
  apply b.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, basisSubsetProj_eq_diagOp, diagOp_apply_basis,
    ContinuousLinearMap.coe_coe]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, RCLike.ofReal_one, one_smul]
    have hmem : b i ∈ U := Submodule.subset_span ⟨i, hi, rfl⟩
    exact (Submodule.starProjection_eq_self_iff.mpr hmem).symm
  · simp only [hi, ↓reduceIte, RCLike.ofReal_zero, zero_smul]
    have horth : b i ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero]) (fun c x _ hx ↦ by
        rw [inner_smul_left, hx, mul_zero]) hu
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      exact b.orthonormal.2 hji
    have hzero : U.starProjection (b i) = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth]
      rfl
    exact hzero.symm

/-- Decreasing diagonal rearrangement $X^\downarrow := \sum_{j=0}^{d-1} \lambda_j(X)
\ket{e_j}\bra{e_j}$ of a symmetric operator $X$ on $\mathbb{K}^d$ in the standard basis. -/
noncomputable def sortedOp {d : ℕ}
    {X : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)} (hX : X.IsSymmetric) :
    EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  diagOp (EuclideanSpace.basisFun (Fin d) 𝕜) (hX.eigenvalues finrank_euclideanSpace_fin)

/-- Action of `sortedOp hX` on the `j`-th standard basis vector. -/
theorem sortedOp_apply_basisFun {d : ℕ}
    {X : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)} (hX : X.IsSymmetric)
    (j : Fin d) :
    sortedOp hX (EuclideanSpace.basisFun (Fin d) 𝕜 j) =
      ((hX.eigenvalues finrank_euclideanSpace_fin j : ℝ) : 𝕜) •
        EuclideanSpace.basisFun (Fin d) 𝕜 j :=
  diagOp_apply_basis (EuclideanSpace.basisFun (Fin d) 𝕜) _ j

/-- `sortedOp hX` is symmetric. -/
theorem isSymmetric_sortedOp {d : ℕ}
    {X : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)} (hX : X.IsSymmetric) :
    (sortedOp hX).IsSymmetric :=
  isSymmetric_diagOp (EuclideanSpace.basisFun (Fin d) 𝕜) _

/-- `sortedOp hX` is positive whenever `X` is positive. -/
theorem isPositive_sortedOp {d : ℕ}
    {X : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin d)} (hX : X.IsPositive) :
    (sortedOp hX.isSymmetric).IsPositive :=
  isPositive_diagOp (EuclideanSpace.basisFun (Fin d) 𝕜) fun j ↦
    hX.nonneg_eigenvalues finrank_euclideanSpace_fin j

/-- Tensor product of eigenvalue vectors $\bigotimes_{i=1}^n \lambda(A_i)$ indexed by
$p \in \prod_{i=1}^n \mathrm{Fin}(d_i)$. -/
noncomputable def tensorEigVec {n : ℕ} {d : Fin n → ℕ}
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsSymmetric)
    (p : ∀ i : Fin n, Fin (d i)) : ℝ :=
  ∏ i : Fin n, (hA i).eigenvalues finrank_euclideanSpace_fin (p i)

theorem tensorEigVec_def {n : ℕ} {d : Fin n → ℕ}
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsSymmetric)
    (p : ∀ i : Fin n, Fin (d i)) :
    tensorEigVec hA p = ∏ i : Fin n, (hA i).eigenvalues finrank_euclideanSpace_fin (p i) := by
  rfl

/-- For positive operators `A i`, the tensor-product eigenvalue map `p ↦ tensorEigVec hA p` is
antitone with respect to the coordinatewise product order on `∀ i, Fin (d i)`. -/
theorem antitone_tensorEigVec {n : ℕ} {d : Fin n → ℕ}
    {A : ∀ i : Fin n, EuclideanSpace 𝕜 (Fin (d i)) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin (d i))}
    (hA : ∀ i : Fin n, (A i).IsPositive) :
    Antitone (tensorEigVec fun i ↦ (hA i).isSymmetric) := by
  intro p q hpq
  simp only [tensorEigVec_def]
  have hle : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (hA i).isSymmetric.eigenvalues finrank_euclideanSpace_fin (q i) ≤
        ∏ i ∈ s, (hA i).isSymmetric.eigenvalues finrank_euclideanSpace_fin (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul
        ((hA a).isSymmetric.eigenvalues_antitone finrank_euclideanSpace_fin (hpq a))
        ih
        (Finset.prod_nonneg fun i _ ↦ (hA i).nonneg_eigenvalues finrank_euclideanSpace_fin (q i))
        ((hA a).nonneg_eigenvalues finrank_euclideanSpace_fin (p a))
  exact hle Finset.univ

end SpectralMajorization

end Papers.arxiv_2607_07913
