module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Jeck Lim, Skand Parvatikar,
   "Unbalancing unit vectors", arXiv:2609.31389, https://arxiv.org/abs/2609.31389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2609_31389.CubeSection
public import Papers.arxiv_2609_31389.SpectralSwitching

import PaperLib.Geometry.Convex.BorsukCovering.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Lower Bound, Unbalancing Constant, and Extremal Configurations

This module formalizes the hollow matrix lower bound (Lemma 6), the main unbalancing lower bound
for unit vectors in finite-dimensional real inner product spaces (Theorem 1), the unbalancing
constant `C(E, n)`, and the upper bound and sharpness construction for orthogonal decompositions
into an orthonormal set and centered regular simplices in even-dimensional subspaces
(Proposition 2) for Zilin Jiang, Jeck Lim, and Skand Parvatikar, *Unbalancing unit vectors*
(`arXiv:2609.31389`).

## Main declarations

* `Papers.arxiv_2609_31389.exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum`:
  existence of `ε ∈ {±1}^ι` with `ε^T M ε` at least the positive eigenvalue sum of a symmetric
  hollow matrix `M`.
* `Papers.arxiv_2609_31389.exists_mem_signCube_finrank_eigenspace_neg_one_le`:
  corollary bounding `ε^T M ε` below by the multiplicity of `-1` as an eigenvalue of `M`.
* `Papers.arxiv_2609_31389.exists_signs_norm_sum_ge`: Theorem 1 (`‖∑ ε_i v_i‖ ≥ √(2n - d)` for
  `n ≥ d` unit vectors in a `d`-dimensional real inner product space).
* `Papers.arxiv_2609_31389.unbalancingConst`: the unbalancing constant `C(E, n)`.
* `Papers.arxiv_2609_31389.IsCenteredUnitRegularSimplex`,
  `Papers.arxiv_2609_31389.IsExtremalDecompositionConfig`: centered unit-sphere regular
  simplices and orthogonal decomposition configurations.
* `Papers.arxiv_2609_31389.norm_sum_le_sqrt_two_mul_sub_of_isExtremalDecompositionConfig`:
  Proposition 2 (`‖∑ ε_i v_i‖ ≤ √(2n - d)` for every `ε ∈ {±1}^n` in an extremal configuration).
* `Papers.arxiv_2609_31389.unbalancingConst_euclidean_eq_sqrt_two_mul_sub`: exact formula
  `C(ℝ^d, n) = √(2n - d)` for `1 ≤ d ≤ n` with `2n ≤ 3d`.

## Source correspondence

* `vaaler.tex`, `\label{lem:main}` (Lemma 6, lines 163–183):
  `exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum`,
  `exists_mem_signCube_finrank_eigenspace_neg_one_le`.
* `vaaler.tex`, `\label{thm:main}` (Theorem 1, lines 102–107,
  185–190): `exists_signs_norm_sum_ge_sq`, `exists_signs_norm_sum_ge`,
  `exists_signs_norm_sum_ge_euclidean`.
* `vaaler.tex`, lines 81–91 and 122–125:
  `unbalancingConst`, `unbalancingConst_euclidean_ge`,
  `unbalancingConst_euclidean_eq_sqrt_two_mul_sub`.
* `vaaler.tex`, `\label{prop:equalities}` (Proposition 2,
  lines 111–125, 196–206): `IsCenteredUnitRegularSimplex`, `norm_sum_signed_simplex_sq_le`,
  `IsExtremalDecompositionConfig`, `norm_sum_le_sqrt_two_mul_sub_of_isExtremalDecompositionConfig`,
  `exists_isCenteredUnitRegularSimplex`,
  `exists_isExtremalDecompositionConfig_of_two_mul_le_three_mul`.
-/

public section

open Filter Matrix MeasureTheory Set Submodule WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2609_31389

/-! ### Matrix lower bound (Lemma 6) -/

/-- **Lemma 6** (`\label{lem:main}`, positive eigenvalue bound): for every symmetric hollow real
matrix `M`, there exists a sign vector `ε ∈ {±1}^ι` such that `ε^T M ε` is at least the sum of
the positive eigenvalues of `M`. -/
theorem exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hhol : ∀ i, M i i = 0) :
    ∃ ε ∈ signCube ι, posEigenvalueSum M ≤ ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) := by
  let Q : Matrix ι ι ℝ := posPart hM
  let R : Matrix ι ι ℝ := negPart hM
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range (Matrix.toEuclideanLin Q)
  obtain ⟨μ, hμ_prob, hμ_supp, hμ_psd⟩ := exists_probMeasure_unitCube_inter_secondMomentMatrix K
  have hμ_cube : μ.support ⊆ unitCube ι := hμ_supp.trans Set.inter_subset_left
  have hPQ : projMatrix K * Q = Q := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, toEuclideanLin_projMatrix]
    ext x i
    dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [K.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)]
  have hQP : Q * projMatrix K = Q := by
    have htr := congrArg Matrix.transpose hPQ
    rw [Matrix.transpose_mul, (isSymm_projMatrix K).eq, (isSymm_posPart hM).eq] at htr
    exact htr
  have htr_nonneg : 0 ≤ (Q * (secondMomentMatrix μ - projMatrix K)).trace :=
    trace_mul_nonneg_of_posSemidef (posSemidef_posPart hM) hμ_psd
  rw [Matrix.mul_sub, Matrix.trace_sub, hQP, trace_posPart hM,
    trace_mul_secondMomentMatrix hμ_cube Q] at htr_nonneg
  have htr_le : posEigenvalueSum M ≤ ∫ v, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) ∂μ := sub_nonneg.mp htr_nonneg
  let P : Set (EuclideanSpace ℝ ι) := unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι))
  have hP_compact : IsCompact P :=
    (isCompact_unitCube ι).inter_right (Submodule.isClosed_of_finiteDimensional K)
  have hP_ne : P.Nonempty := ⟨0, zero_mem_unitCube ι, K.zero_mem⟩
  let f : EuclideanSpace ℝ ι → ℝ := fun v ↦ v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)
  have hf_cont : Continuous f := by fun_prop
  obtain ⟨v₀, hv₀P, hv₀_max⟩ := hP_compact.exists_isMaxOn hP_ne hf_cont.continuousOn
  have hv₀_ge : posEigenvalueSum M ≤ f v₀ := by
    have hae : ∀ᵐ v ∂μ, f v ≤ f v₀ := by
      filter_upwards [μ.support_mem_ae] with v hv
      exact hv₀_max (hμ_supp hv)
    have hint_le : ∫ v, f v ∂μ ≤ f v₀ := by
      calc
        ∫ v, f v ∂μ ≤ ∫ _, f v₀ ∂μ :=
          integral_mono_ae (integrable_of_continuous_of_support_subset_unitCube hμ_cube hf_cont)
            (integrable_const _) hae
        _ = f v₀ := by simp
    exact htr_le.trans hint_le
  have hRv₀ : R *ᵥ v₀.ofLp = 0 := by
    have hmem_ker := range_posPart_le_ker_negPart hM hv₀P.2
    rw [LinearMap.mem_ker] at hmem_ker
    simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hmem_ker
  have hMv₀ : posEigenvalueSum M ≤ v₀.ofLp ⬝ᵥ (M *ᵥ v₀.ofLp) := by
    have h_eq : v₀.ofLp ⬝ᵥ (M *ᵥ v₀.ofLp) = f v₀ := by
      rw [← posPart_add_negPart hM, Matrix.add_mulVec, hRv₀, add_zero]
    exact h_eq ▸ hv₀_ge
  obtain ⟨ε, hεSign, hε_ge⟩ := exists_mem_signCube_dotProduct_mulVec_ge hhol hv₀P.1
  exact ⟨ε, hεSign, hMv₀.trans hε_ge⟩

/-- **Lemma 6** (`\label{lem:main}`, `-1`-eigenspace corollary): for every symmetric hollow real
matrix `M`, there exists `ε ∈ {±1}^ι` such that `ε^T M ε` is at least the multiplicity of `-1`
as an eigenvalue of `M`. -/
theorem exists_mem_signCube_finrank_eigenspace_neg_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hhol : ∀ i, M i i = 0) :
    ∃ ε ∈ signCube ι,
      (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) ≤
        ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) := by
  obtain ⟨ε, hεSign, hle⟩ := exists_mem_signCube_dotProduct_mulVec_ge_posEigenvalueSum hM hhol
  exact ⟨ε, hεSign, (finrank_eigenspace_neg_one_le_posEigenvalueSum hM hhol).trans hle⟩

/-! ### Gram matrix `-1`-eigenspace and Theorem 1 -/

/-- For any family of vectors `v : ι → E` in a real inner product space, `Matrix.gram ℝ v - 1` is
symmetric. -/
theorem isSymm_gram_sub_one
    {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    (v : ι → E) : (Matrix.gram ℝ v - 1).IsSymm :=
  (Matrix.isHermitian_gram ℝ v).isSymm.sub Matrix.isSymm_one

private lemma gram_sub_one_diag_eq_zero
    {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    {v : ι → E} (hv : ∀ i, ‖v i‖ = 1) (i : ι) :
    (Matrix.gram ℝ v - 1) i i = 0 := by
  simp [Matrix.gram_apply, hv i]

/-- The Gram quadratic form `ε^T G ε` equals `‖∑ i, ε i • v i‖ ^ 2`. -/
theorem dotProduct_gram_mulVec_eq_norm_sum_sq
    {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (v : ι → E) (ε : ι → ℝ) :
    ε ⬝ᵥ (Matrix.gram ℝ v *ᵥ ε) = ‖∑ i, ε i • v i‖ ^ 2 := by
  have h := Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v ε ε
  simpa [real_inner_self_eq_norm_sq] using h

/-- For `M = Matrix.gram ℝ v - 1`, `ε^T M ε = ‖∑ i, ε i • v i‖ ^ 2 - ∑ i, (ε i) ^ 2`. -/
theorem dotProduct_gram_sub_one_mulVec
    {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (v : ι → E) (ε : ι → ℝ) :
    ε ⬝ᵥ ((Matrix.gram ℝ v - 1) *ᵥ ε) = ‖∑ i, ε i • v i‖ ^ 2 - ∑ i, (ε i) ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_gram_mulVec_eq_norm_sum_sq, Matrix.one_mulVec]
  simp [dotProduct, sq]

/-- The `-1`-eigenspace of `Matrix.gram ℝ v - 1` has dimension at least
`Fintype.card ι - Module.finrank ℝ (Submodule.span ℝ (Set.range v))`. -/
theorem finrank_sub_finrank_span_le_finrank_eigenspace_gram_sub_one
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι] (v : ι → E) :
    Fintype.card ι - Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toEuclideanLin (Matrix.gram ℝ v - 1)) (-1)) := by
  let T : EuclideanSpace ℝ ι →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, x.ofLp i • v i
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range T ≤ Submodule.span ℝ (Set.range v) := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hker : LinearMap.ker T ≤
      Module.End.eigenspace (Matrix.toEuclideanLin (Matrix.gram ℝ v - 1)) (-1) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Module.End.mem_eigenspace_iff, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, neg_one_smul]
    have hGx : Matrix.toEuclideanLin (Matrix.gram ℝ v) x = 0 := by
      ext i
      simp only [Matrix.toLpLin_apply, ofLp_zero, Pi.zero_apply, Matrix.mulVec, dotProduct,
        Matrix.gram_apply]
      calc
        ∑ j, ⟪v i, v j⟫_ℝ * x.ofLp j
          = ∑ j, ⟪v i, x.ofLp j • v j⟫_ℝ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
        _ = ⟪v i, ∑ j, x.ofLp j • v j⟫_ℝ := (inner_sum _ _ _).symm
        _ = 0 := by rw [show ∑ j, x.ofLp j • v j = T x from rfl, hx, inner_zero_right]
    rw [hGx, zero_sub]
  have h_rn := LinearMap.finrank_range_add_finrank_ker T
  rw [finrank_euclideanSpace] at h_rn
  have h1 := Submodule.finrank_mono hrange
  have h2 := Submodule.finrank_mono hker
  omega

/-- Squared form of **Theorem 1**: for `n ≥ dim E` unit vectors in a
finite-dimensional real inner product space `E`, there exist signs `ε_i ∈ {±1}` with
`‖∑ i, ε_i v_i‖ ^ 2 ≥ 2 n - dim E`. -/
theorem exists_signs_norm_sum_ge_sq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (hd : Module.finrank ℝ E ≤ Fintype.card ι)
    {v : ι → E} (hv : ∀ i, ‖v i‖ = 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      2 * (Fintype.card ι : ℝ) - (Module.finrank ℝ E : ℝ) ≤ ‖∑ i, ε i • v i‖ ^ 2 := by
  classical
  let M : Matrix ι ι ℝ := Matrix.gram ℝ v - 1
  obtain ⟨ε₀, hε₀, hle⟩ := exists_mem_signCube_finrank_eigenspace_neg_one_le
    (isSymm_gram_sub_one v) (gram_sub_one_diag_eq_zero hv)
  refine ⟨ε₀.ofLp, mem_signCube_iff.mp hε₀, ?_⟩
  have hsum_sq : ∑ i : ι, (ε₀.ofLp i) ^ 2 = (Fintype.card ι : ℝ) := by
    simp [sq_ofLp_of_mem_signCube hε₀]
  have hquad : ε₀.ofLp ⬝ᵥ (M *ᵥ ε₀.ofLp) = ‖∑ i, ε₀.ofLp i • v i‖ ^ 2 - (Fintype.card ι : ℝ) := by
    rw [dotProduct_gram_sub_one_mulVec, hsum_sq]
  have hdim_nat : Fintype.card ι - Module.finrank ℝ E ≤
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) :=
    (Nat.sub_le_sub_left (Submodule.finrank_le _) _).trans
      (finrank_sub_finrank_span_le_finrank_eigenspace_gram_sub_one v)
  have hdim_real : (Fintype.card ι : ℝ) - (Module.finrank ℝ E : ℝ) ≤
      (Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin M) (-1)) : ℝ) := by
    rw [← Nat.cast_sub hd]
    exact Nat.cast_le.mpr hdim_nat
  linarith

/-- **Theorem 1**: for every `n ≥ dim E` unit vectors `v : ι → E` in a
finite-dimensional real inner product space `E`, there exist signs `ε : ι → {±1}` such that
`‖∑ i, ε_i v_i‖ ≥ √(2 n - dim E)`. -/
theorem exists_signs_norm_sum_ge
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (hd : Module.finrank ℝ E ≤ Fintype.card ι)
    {v : ι → E} (hv : ∀ i, ‖v i‖ = 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      Real.sqrt (2 * (Fintype.card ι : ℝ) - (Module.finrank ℝ E : ℝ)) ≤ ‖∑ i, ε i • v i‖ := by
  obtain ⟨ε, hε, hsq⟩ := exists_signs_norm_sum_ge_sq hd hv
  refine ⟨ε, hε, ?_⟩
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- **Theorem 1** (`\label{thm:main}`, Euclidean specialization): for `n ≥ d` unit vectors in
`EuclideanSpace ℝ (Fin d)`, there exist signs `ε_i ∈ {±1}` with `‖∑ i, ε_i v_i‖ ≥ √(2n - d)`. -/
theorem exists_signs_norm_sum_ge_euclidean {d n : ℕ} (hdn : d ≤ n)
    {v : Fin n → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      Real.sqrt (2 * (n : ℝ) - (d : ℝ)) ≤ ‖∑ i, ε i • v i‖ := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ Fintype.card (Fin n) := by
    simpa [finrank_euclideanSpace_fin, Fintype.card_fin] using hdn
  simpa [finrank_euclideanSpace_fin, Fintype.card_fin] using exists_signs_norm_sum_ge hd hv

/-! ### Unbalancing constant `C(E, n)` -/

/-- The unbalancing constant `C(E, n)` of a real normed space `E` for `n` unit vectors: the
supremum of all `c` such that every `n`-tuple of unit vectors in `E` admits a `±1` signed sum
of norm at least `c`. -/
noncomputable def unbalancingConst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : ℝ :=
  sSup {c : ℝ | ∀ v : Fin n → E, (∀ i, ‖v i‖ = 1) →
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ c ≤ ‖∑ i, ε i • v i‖}

private lemma zero_mem_unbalancingSet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) :
    (0 : ℝ) ∈ {c : ℝ | ∀ v : Fin n → E, (∀ i, ‖v i‖ = 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ c ≤ ‖∑ i, ε i • v i‖} :=
  fun _ _ ↦ ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, norm_nonneg _⟩

private lemma bddAbove_unbalancingSet_of_exists_unit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hunit : ∃ u : E, ‖u‖ = 1) (n : ℕ) :
    BddAbove {c : ℝ | ∀ v : Fin n → E, (∀ i, ‖v i‖ = 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ c ≤ ‖∑ i, ε i • v i‖} := by
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(n : ℝ), fun c hc ↦ ?_⟩
  obtain ⟨ε, hε, hle⟩ := hc (fun _ ↦ u) (fun _ ↦ hu)
  refine hle.trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ i : Fin n, ‖ε i • u‖ = 1 := fun i ↦ by
    rcases hε i with h | h <;> simp [h, hu]
  simp [hterm]

/-- If `E` contains a unit vector, then `C(E, n) ≤ n`. -/
theorem unbalancingConst_le_of_exists_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hunit : ∃ u : E, ‖u‖ = 1) (n : ℕ) :
    unbalancingConst E n ≤ (n : ℝ) := by
  refine csSup_le ⟨0, zero_mem_unbalancingSet E n⟩ fun c hc ↦ ?_
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨ε, hε, hle⟩ := hc (fun _ ↦ u) (fun _ ↦ hu)
  refine hle.trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ i : Fin n, ‖ε i • u‖ = 1 := fun i ↦ by
    rcases hε i with h | h <;> simp [h, hu]
  simp [hterm]

/-- Euclidean lower bound on the unbalancing constant: for `1 ≤ d` and `d ≤ n`,
`√(2n - d) ≤ C(ℝ^d, n)`. -/
theorem unbalancingConst_euclidean_ge {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    Real.sqrt (2 * (n : ℝ) - (d : ℝ)) ≤ unbalancingConst (EuclideanSpace ℝ (Fin d)) n := by
  refine le_csSup (bddAbove_unbalancingSet_of_exists_unit
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩ n) fun v hv ↦ ?_
  exact exists_signs_norm_sum_ge_euclidean hdn hv

/-! ### Centered unit regular simplices and Proposition 2 -/

/-- A family `w : κ → E` forms the vertices of a centered regular simplex inscribed in the unit
sphere of a subspace `V ≤ E` when `|κ| = dim V + 1`, each `w a ∈ V` has norm `1`, `∑ a, w a = 0`,
and distinct vertices satisfy `⟪w a, w b⟫_ℝ = -1 / dim V`. -/
def IsCenteredUnitRegularSimplex {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] (V : Submodule ℝ E) (w : κ → E) : Prop :=
  Fintype.card κ = Module.finrank ℝ V + 1 ∧
    (∀ a, w a ∈ V) ∧
    (∀ a, ‖w a‖ = 1) ∧
    ∑ a, w a = 0 ∧
    ∀ a b, a ≠ b → ⟪w a, w b⟫_ℝ = -1 / (Module.finrank ℝ V : ℝ)

theorem isCenteredUnitRegularSimplex_def {E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] (V : Submodule ℝ E) (w : κ → E) :
    IsCenteredUnitRegularSimplex V w ↔
      Fintype.card κ = Module.finrank ℝ V + 1 ∧
        (∀ a, w a ∈ V) ∧
        (∀ a, ‖w a‖ = 1) ∧
        ∑ a, w a = 0 ∧
        ∀ a b, a ≠ b → ⟪w a, w b⟫_ℝ = -1 / (Module.finrank ℝ V : ℝ) := Iff.rfl

/-- Every `±1` signed sum of the vertices of a centered unit regular simplex in a subspace `V` of
positive even dimension `k ≥ 2` has squared norm at most `k + 2`. -/
theorem norm_sum_signed_simplex_sq_le {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype κ] {V : Submodule ℝ E} {w : κ → E}
    (hw : IsCenteredUnitRegularSimplex V w)
    (heven : Even (Module.finrank ℝ V)) (hdim : 2 ≤ Module.finrank ℝ V)
    {ε : κ → ℝ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) :
    ‖∑ a, ε a • w a‖ ^ 2 ≤ (Module.finrank ℝ V : ℝ) + 2 := by
  classical
  rcases hw with ⟨hcard, _, hnorm, _, hip⟩
  set k : ℕ := Module.finrank ℝ V
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hε_sq : ∀ a : κ, (ε a) ^ 2 = 1 := fun a ↦ by rcases hε a with h | h <;> simp [h]
  have hinner_a : ∀ a : κ,
      ∑ b : κ, ε a * (ε b * ⟪w a, w b⟫_ℝ) =
        1 + 1 / (k : ℝ) - (1 / (k : ℝ)) * ε a * (∑ b : κ, ε b) := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiag : ε a * (ε a * ⟪w a, w a⟫_ℝ) = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm a, one_pow, mul_one, ← sq, hε_sq a]
    have hoff : ∑ b ∈ Finset.univ.erase a, ε a * (ε b * ⟪w a, w b⟫_ℝ) =
        (ε a * (-1 / (k : ℝ))) * ((∑ b : κ, ε b) - ε a) := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hip a b (Finset.ne_of_mem_erase hb).symm]
      ring
    rw [hdiag, hoff]
    have h_sq_a : ε a * ε a = 1 := by simpa [sq] using hε_sq a
    calc
      1 + ε a * (-1 / (k : ℝ)) * ((∑ b : κ, ε b) - ε a)
        = 1 + (ε a * ε a) * (1 / (k : ℝ)) - (1 / (k : ℝ)) * ε a * (∑ b : κ, ε b) := by ring
      _ = 1 + 1 / (k : ℝ) - (1 / (k : ℝ)) * ε a * (∑ b : κ, ε b) := by rw [h_sq_a, one_mul]
  have hnorm_sq : ‖∑ a, ε a • w a‖ ^ 2 =
      (1 / (k : ℝ)) * (((k : ℝ) + 1) ^ 2 - (∑ a : κ, ε a) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner_a]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, Nat.cast_add,
      Nat.cast_one, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
  let s : κ → ℤ := fun a ↦ if ε a = 1 then 1 else -1
  have hs_cast : ∀ a : κ, (s a : ℝ) = ε a := fun a ↦ by
    by_cases h1 : ε a = 1
    · simp [s, h1]
    · rcases hε a with h | h
      · exact absurd h h1
      · simp [s, h]; norm_num
  have hs_ne_zero : (∑ a : κ, s a) ≠ 0 := by
    have hdvd : (2 : ℤ) ∣ ∑ a : κ, (s a - 1) :=
      Finset.dvd_sum fun a _ ↦ by
        dsimp only [s]
        split_ifs <;> decide
    have hsub : ∑ a : κ, (s a - 1) = (∑ a : κ, s a) - ((k : ℤ) + 1) := by
      simp [Finset.sum_sub_distrib, hcard]
    rcases hdvd with ⟨q, hq⟩
    rcases heven with ⟨r, hr⟩
    omega
  have hsum_sq_ge : (1 : ℝ) ≤ (∑ a : κ, ε a) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |∑ a : κ, s a| := Int.one_le_abs hs_ne_zero
    have h2 : (1 : ℝ) ≤ ((|∑ a : κ, s a| : ℤ) : ℝ) := by exact_mod_cast h1
    have hcast : ((∑ a : κ, s a : ℤ) : ℝ) = ∑ a : κ, ε a := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun a _ ↦ hs_cast a
    rw [Int.cast_abs, hcast] at h2
    nlinarith [sq_abs (∑ a : κ, ε a)]
  rw [hnorm_sq]
  have hbound : (1 / (k : ℝ)) * (((k : ℝ) + 1) ^ 2 - (∑ a : κ, ε a) ^ 2) ≤
      (1 / (k : ℝ)) * (((k : ℝ) + 1) ^ 2 - 1) := by
    gcongr
  refine hbound.trans_eq ?_
  field_simp
  ring

/-- Extremal decomposition configuration of Proposition 2: an orthogonal decomposition
`ℝ^d = V_0 ⊕ V_1 ⊕ ... ⊕ V_{n - d}` with `V_1, ..., V_{n - d}` of positive even dimension,
together with a partition of `v_1, ..., v_n` into an orthonormal family in `V_0` (of cardinality
`dim V_0`) and the vertices of a centered unit regular simplex in each `V_i` (`1 ≤ i ≤ n - d`). -/
def IsExtremalDecompositionConfig (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ d ∧ d ≤ n ∧
    ∃ (V : Fin (n - d + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (e : Fin n ≃
        Fin (Module.finrank ℝ (V 0)) ⊕
          Σ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1)),
      (Pairwise fun i j ↦ V i ⟂ V j) ∧
      (⨆ i, V i = ⊤) ∧
      (∀ i : Fin (n - d), Even (Module.finrank ℝ (V i.succ)) ∧
        2 ≤ Module.finrank ℝ (V i.succ)) ∧
      Orthonormal ℝ (fun j ↦ v (e.symm (Sum.inl j))) ∧
      (∀ j, v (e.symm (Sum.inl j)) ∈ V 0) ∧
      ∀ i : Fin (n - d),
        IsCenteredUnitRegularSimplex (V i.succ) (fun a ↦ v (e.symm (Sum.inr ⟨i, a⟩)))

theorem isExtremalDecompositionConfig_def (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsExtremalDecompositionConfig d n v ↔
      1 ≤ d ∧ d ≤ n ∧
        ∃ (V : Fin (n - d + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
          (e : Fin n ≃
            Fin (Module.finrank ℝ (V 0)) ⊕
              Σ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1)),
          (Pairwise fun i j ↦ V i ⟂ V j) ∧
          (⨆ i, V i = ⊤) ∧
          (∀ i : Fin (n - d), Even (Module.finrank ℝ (V i.succ)) ∧
            2 ≤ Module.finrank ℝ (V i.succ)) ∧
          Orthonormal ℝ (fun j ↦ v (e.symm (Sum.inl j))) ∧
          (∀ j, v (e.symm (Sum.inl j)) ∈ V 0) ∧
          ∀ i : Fin (n - d),
            IsCenteredUnitRegularSimplex (V i.succ) (fun a ↦ v (e.symm (Sum.inr ⟨i, a⟩))) :=
  Iff.rfl

private lemma finrank_sum_eq_of_pairwise_isOrtho_of_iSup_eq_top
    {d m : ℕ} {V : Fin m → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hpair : Pairwise fun i j ↦ V i ⟂ V j) (hsup : ⨆ i, V i = ⊤) :
    ∑ i : Fin m, Module.finrank ℝ (V i) = d := by
  have hOF : OrthogonalFamily ℝ (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise hpair
  have hInt : DirectSum.IsInternal V :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hOF.independent hsup
  let e := hInt.isometryL2OfOrthogonalFamily hOF
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Module.finrank ℝ (PiLp 2 fun i : Fin m ↦ V i) := e.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, (WithLp.linearEquiv 2 ℝ (∀ i : Fin m, V i)).finrank_eq,
    Module.finrank_pi_fintype] at hfin
  exact hfin.symm

/-- **Proposition 2**: for every extremal decomposition configuration
`v : Fin n → EuclideanSpace ℝ (Fin d)` and every choice of signs `ε : Fin n → {±1}`,
`‖∑ k, ε_k v_k‖ ≤ √(2n - d)`. -/
theorem norm_sum_le_sqrt_two_mul_sub_of_isExtremalDecompositionConfig
    {d n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin d)}
    (hv : IsExtremalDecompositionConfig d n v)
    {ε : Fin n → ℝ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) :
    ‖∑ k, ε k • v k‖ ≤ Real.sqrt (2 * (n : ℝ) - (d : ℝ)) := by
  rcases hv with ⟨_, hdn, V, e, hpair, hsup, heven, horth, hv0, hsimp⟩
  have hOF : OrthogonalFamily ℝ (fun i ↦ V i) fun i ↦ (V i).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise hpair
  let s₀ : V 0 := ⟨∑ j : Fin (Module.finrank ℝ (V 0)),
      ε (e.symm (Sum.inl j)) • v (e.symm (Sum.inl j)),
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hv0 j)⟩
  let sRest : Fin (n - d) → Σ i : Fin (n - d), ↥(V i.succ) := fun i ↦
    ⟨i, ⟨∑ a : Fin (Module.finrank ℝ (V i.succ) + 1),
        ε (e.symm (Sum.inr ⟨i, a⟩)) • v (e.symm (Sum.inr ⟨i, a⟩)),
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ((hsimp i).2.1 a)⟩⟩
  let l : ∀ i : Fin (n - d + 1), ↥(V i) := Fin.cases s₀ (fun i ↦ (sRest i).2)
  have hsum_eq : ∑ k : Fin n, ε k • v k = ∑ i : Fin (n - d + 1), (V i).subtypeₗᵢ (l i) := by
    rw [Fin.sum_univ_succ]
    have hreidx : ∑ k : Fin n, ε k • v k =
        (∑ j : Fin (Module.finrank ℝ (V 0)),
          ε (e.symm (Sum.inl j)) • v (e.symm (Sum.inl j))) +
        ∑ i : Fin (n - d), ∑ a : Fin (Module.finrank ℝ (V i.succ) + 1),
          ε (e.symm (Sum.inr ⟨i, a⟩)) • v (e.symm (Sum.inr ⟨i, a⟩)) := by
      rw [← Equiv.sum_comp e.symm (fun k ↦ ε k • v k), Fintype.sum_sum_type,
        Fintype.sum_sigma]
    rw [hreidx]
    rfl
  have hs₀_sq : ‖s₀‖ ^ 2 = (Module.finrank ℝ (V 0) : ℝ) := by
    have hnorm0 := horth.orthogonalFamily.norm_sum
      (fun j ↦ ε (e.symm (Sum.inl j))) Finset.univ
    simp only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] at hnorm0
    change ‖∑ j : Fin (Module.finrank ℝ (V 0)),
      ε (e.symm (Sum.inl j)) • v (e.symm (Sum.inl j))‖ ^ 2 = _
    rw [hnorm0]
    have hsq1 : ∀ j : Fin (Module.finrank ℝ (V 0)), (ε (e.symm (Sum.inl j))) ^ 2 = 1 := fun j ↦ by
      rcases hε (e.symm (Sum.inl j)) with h | h <;> simp [h]
    simp [hsq1]
  have hsi_sq : ∀ i : Fin (n - d), ‖(sRest i).2‖ ^ 2 ≤ (Module.finrank ℝ (V i.succ) : ℝ) + 2 :=
    fun i ↦ norm_sum_signed_simplex_sq_le (hsimp i) (heven i).1 (heven i).2
      (fun a ↦ hε (e.symm (Sum.inr ⟨i, a⟩)))
  have htot_sq : ‖∑ k : Fin n, ε k • v k‖ ^ 2 ≤ 2 * (n : ℝ) - (d : ℝ) := by
    rw [hsum_eq, hOF.norm_sum, Fin.sum_univ_succ]
    change ‖s₀‖ ^ 2 + ∑ i : Fin (n - d), ‖(sRest i).2‖ ^ 2 ≤ _
    have hsum_le : ∑ i : Fin (n - d), ‖(sRest i).2‖ ^ 2 ≤
        ∑ i : Fin (n - d), ((Module.finrank ℝ (V i.succ) : ℝ) + 2) :=
      Finset.sum_le_sum fun i _ ↦ hsi_sq i
    have hdim_sum : (Module.finrank ℝ (V 0) : ℝ) +
        ∑ i : Fin (n - d), (Module.finrank ℝ (V i.succ) : ℝ) = (d : ℝ) := by
      have hnat := finrank_sum_eq_of_pairwise_isOrtho_of_iSup_eq_top hpair hsup
      rw [Fin.sum_univ_succ] at hnat
      exact_mod_cast hnat
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    have hnd : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hdn
    linarith
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt htot_sq

/-- Existence of a centered unit regular simplex in any subspace `V` of dimension at least `1`. -/
theorem exists_isCenteredUnitRegularSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V : Submodule ℝ E)
    (hdim : 1 ≤ Module.finrank ℝ V) :
    ∃ w : Fin (Module.finrank ℝ V + 1) → E, IsCenteredUnitRegularSimplex V w := by
  set k : ℕ := Module.finrank ℝ V
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hdim
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
  let u : Fin (k + 1) → EuclideanSpace ℝ (Fin k) :=
    PaperLib.EuclideanSpace.regularSimplexVertex k
  let ones : EuclideanSpace ℝ (Fin k) := ∑ m : Fin k, EuclideanSpace.single m 1
  have hones_apply : ∀ m : Fin k, ones.ofLp m = 1 := fun m ↦ by simp [ones]
  have hones_norm_sq : ‖ones‖ ^ 2 = (k : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hones_apply]
  set s : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hs_sq : s ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_pos.le
  set β : ℝ := (1 + (1 + s) / (k : ℝ)) / ((k : ℝ) + 1)
  let c : EuclideanSpace ℝ (Fin k) := β • ones
  have hsum_uc : ∑ i : Fin (k + 1), (u i - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fin.sum_univ_castSucc]
    have hcast_sum : ∑ m : Fin k, u m.castSucc = ones := by
      simp [u, ones, PaperLib.EuclideanSpace.regularSimplexVertex_castSucc]
    have hlast : u (Fin.last k) = ((1 + s) / (k : ℝ)) • ones := by
      simp [u, s, ones, PaperLib.EuclideanSpace.regularSimplexVertex_last]
    rw [hcast_sum, hlast, add_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, one_nsmul]
    simp only [c, smul_smul, ← add_smul]
    have hcoeff0 : 1 + (1 + s) / (k : ℝ) - ((k : ℝ) * β + β) = 0 := by
      dsimp only [β]
      field_simp
      ring
    calc
      ones + ((1 + s) / (k : ℝ)) • ones - ((k : ℝ) * β + β) • ones
        = (1 + (1 + s) / (k : ℝ) - ((k : ℝ) * β + β)) • ones := by module
      _ = 0 := by rw [hcoeff0, zero_smul]
  have hnorm_uc : ∀ i : Fin (k + 1), ‖u i - c‖ ^ 2 = (k : ℝ) / ((k : ℝ) + 1) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      have hcoeff : ((1 + s) / (k : ℝ)) - β = s / ((k : ℝ) + 1) := by
        dsimp only [β]
        field_simp
        ring
      calc
        ‖u (Fin.last k) - c‖ ^ 2
          = (((1 + s) / (k : ℝ)) - β) ^ 2 * ‖ones‖ ^ 2 := by
              have hl : u (Fin.last k) = ((1 + s) / (k : ℝ)) • ones := by
                simp [u, s, ones, PaperLib.EuclideanSpace.regularSimplexVertex_last]
              rw [hl]
              change ‖((1 + s) / (k : ℝ)) • ones - β • ones‖ ^ 2 = _
              rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        _ = (s / ((k : ℝ) + 1)) ^ 2 * (k : ℝ) := by rw [hcoeff, hones_norm_sq]
        _ = (s ^ 2 * (k : ℝ)) / ((k : ℝ) + 1) ^ 2 := by field_simp
        _ = (((k : ℝ) + 1) * (k : ℝ)) / ((k : ℝ) + 1) ^ 2 := by rw [hs_sq]
        _ = (k : ℝ) / ((k : ℝ) + 1) := by field_simp
    | cast m =>
      have hinner : ⟪(EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin k)), ones⟫_ℝ = 1 := by
        rw [EuclideanSpace.inner_single_left]
        simp [hones_apply]
      have halg : 1 - 2 * β + β ^ 2 * (k : ℝ) = (k : ℝ) / ((k : ℝ) + 1) := by
        have h1 : 1 - 2 * β + β ^ 2 * (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) =
            (s ^ 2 - ((k : ℝ) + 1)) / ((k : ℝ) * ((k : ℝ) + 1) ^ 2) := by
          dsimp only [β]
          field_simp
          ring
        rw [hs_sq, sub_self, zero_div] at h1
        linarith
      calc
        ‖u m.castSucc - c‖ ^ 2
          = ‖(EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin k)) - β • ones‖ ^ 2 := by
              simp [u, c, PaperLib.EuclideanSpace.regularSimplexVertex_castSucc]
        _ = ‖(EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ ^ 2 -
              2 * ⟪(EuclideanSpace.single m (1 : ℝ) : EuclideanSpace ℝ (Fin k)), β • ones⟫_ℝ +
              ‖β • ones‖ ^ 2 := norm_sub_sq_real _ _
        _ = 1 - 2 * β + β ^ 2 * (k : ℝ) := by
              rw [PiLp.norm_single, norm_one, one_pow, real_inner_smul_right, hinner, norm_smul,
                mul_pow, Real.norm_eq_abs, sq_abs, hones_norm_sq]
              ring
        _ = (k : ℝ) / ((k : ℝ) + 1) := halg
  set r : ℝ := Real.sqrt (((k : ℝ) + 1) / (k : ℝ))
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ((k : ℝ) + 1) / (k : ℝ) := Real.sq_sqrt (by positivity)
  let z : Fin (k + 1) → EuclideanSpace ℝ (Fin k) := fun i ↦ r • (u i - c)
  have hz_norm : ∀ i : Fin (k + 1), ‖z i‖ = 1 := fun i ↦ by
    have hsq : ‖z i‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr_sq, hnorm_uc i]
      field_simp
    nlinarith [norm_nonneg (z i)]
  have hz_sum : ∑ i : Fin (k + 1), z i = 0 := by
    simp only [z, ← Finset.smul_sum, hsum_uc, smul_zero]
  have hz_ip : ∀ i j : Fin (k + 1), i ≠ j → ⟪z i, z j⟫_ℝ = -1 / (k : ℝ) := by
    intro i j hij
    have hdist_u : ‖u i - u j‖ ^ 2 = 2 := by
      rw [← dist_eq_norm, PaperLib.EuclideanSpace.dist_regularSimplexVertex_eq_sqrt_two hdim hij]
      exact Real.sq_sqrt (by norm_num)
    have hdiff_z : ‖z i - z j‖ ^ 2 = 2 * ((k : ℝ) + 1) / (k : ℝ) := by
      have heq : z i - z j = r • (u i - u j) := by
        dsimp only [z]
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [heq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr_sq, hdist_u]
      ring
    have hpol := norm_sub_sq_real (z i) (z j)
    rw [hdiff_z, hz_norm i, hz_norm j, one_pow] at hpol
    have hstep : 2 * ⟪z i, z j⟫_ℝ = -2 / (k : ℝ) := by
      calc
        2 * ⟪z i, z j⟫_ℝ = 2 - 2 * ((k : ℝ) + 1) / (k : ℝ) := by linarith
        _ = -2 / (k : ℝ) := by field_simp; ring
    calc
      ⟪z i, z j⟫_ℝ = (2 * ⟪z i, z j⟫_ℝ) / 2 := by ring
      _ = (-2 / (k : ℝ)) / 2 := by rw [hstep]
      _ = -1 / (k : ℝ) := by ring
  let b : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let w : Fin (k + 1) → E := fun i ↦ (b.repr.symm (z i) : E)
  refine ⟨w, by simp [k], fun i ↦ (b.repr.symm (z i)).2, ?_, ?_, ?_⟩
  · intro i
    change ‖V.subtypeₗᵢ (b.repr.symm (z i))‖ = 1
    rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, hz_norm i]
  · have hsumV : ∑ i : Fin (k + 1), b.repr.symm (z i) = 0 := by
      rw [← map_sum, hz_sum, map_zero]
    simpa [w] using congrArg Subtype.val hsumV
  · intro i j hij
    change ⟪V.subtypeₗᵢ (b.repr.symm (z i)), V.subtypeₗᵢ (b.repr.symm (z j))⟫_ℝ = -1 / (k : ℝ)
    rw [LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map, hz_ip i j hij]

/-- Whenever `1 ≤ d ≤ n` and `2n ≤ 3d`, there exists an extremal decomposition configuration
`v : Fin n → EuclideanSpace ℝ (Fin d)` consisting of `n - d` mutually orthogonal equilateral
triangles and `3d - 2n` additional orthonormal vectors. -/
theorem exists_isExtremalDecompositionConfig_of_two_mul_le_three_mul
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (h2n3d : 2 * n ≤ 3 * d) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin d), IsExtremalDecompositionConfig d n v := by
  set m : ℕ := n - d
  set r : ℕ := d - 2 * m
  have hrm : r + 2 * m = d := by omega
  let coordSet : Fin (m + 1) → Finset (Fin d) :=
    Fin.cases (Finset.univ.filter fun p : Fin d ↦ p.1 < r)
      (fun i : Fin m ↦ Finset.univ.filter fun p : Fin d ↦
        p.1 = r + 2 * i.1 ∨ p.1 = r + 2 * i.1 + 1)
  have hcard0 : (coordSet 0).card = r := by
    refine (Finset.card_bij (fun (p : Fin d) _ ↦ p.1) ?_ ?_ ?_).trans (Finset.card_range r)
    · intro p hp
      simp only [coordSet, Fin.cases_zero, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_range.mpr hp
    · intro p₁ _ p₂ _ h
      exact Fin.ext h
    · intro x hx
      have hxr : x < r := Finset.mem_range.mp hx
      refine ⟨⟨x, by omega⟩, ?_, rfl⟩
      simp [coordSet, hxr]
  have hcardi : ∀ i : Fin m, (coordSet i.succ).card = 2 := by
    intro i
    let p₁ : Fin d := ⟨r + 2 * i.1, by omega⟩
    let p₂ : Fin d := ⟨r + 2 * i.1 + 1, by omega⟩
    have hpair_set : coordSet i.succ = {p₁, p₂} := by
      ext p
      simp only [coordSet, Fin.cases_succ, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p₁, p₂]
    have hp12 : p₁ ≠ p₂ := fun h ↦ by
      have := congrArg Fin.val h
      dsimp [p₁, p₂] at this
      omega
    rw [hpair_set, Finset.card_pair hp12]
  have hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (coordSet k₁) (coordSet k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    induction k₁ using Fin.cases with
    | zero =>
      induction k₂ using Fin.cases with
      | zero => exact hne rfl
      | succ j₂ =>
        simp only [coordSet, Fin.cases_zero, Fin.cases_succ, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp₁ hp₂
        omega
    | succ j₁ =>
      induction k₂ using Fin.cases with
      | zero =>
        simp only [coordSet, Fin.cases_zero, Fin.cases_succ, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp₁ hp₂
        omega
      | succ j₂ =>
        simp only [coordSet, Fin.cases_succ, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp₁ hp₂
        have hjne : j₁.1 ≠ j₂.1 := fun h ↦ hne (congrArg Fin.succ (Fin.ext h))
        omega
  let V : Fin (m + 1) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun k ↦
    Submodule.span ℝ (Set.range fun q : coordSet k ↦
      (EuclideanSpace.single q.1 (1 : ℝ) : EuclideanSpace ℝ (Fin d)))
  have hfinrankV : ∀ k : Fin (m + 1), Module.finrank ℝ (V k) = (coordSet k).card := by
    intro k
    let ek : coordSet k → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ EuclideanSpace.single q.1 (1 : ℝ)
    have horth_k : Orthonormal ℝ ek := by
      refine ⟨fun q ↦ by simp [ek], fun q₁ q₂ hq ↦ ?_⟩
      have hq' : q₁.1 ≠ q₂.1 := fun h ↦ hq (Subtype.ext h)
      simp [ek, EuclideanSpace.inner_single_left, hq'.symm]
    simpa [V, ek] using finrank_span_eq_card horth_k.linearIndependent
  have hfin0 : Module.finrank ℝ (V 0) = r := (hfinrankV 0).trans hcard0
  have hfini : ∀ i : Fin m, Module.finrank ℝ (V i.succ) = 2 :=
    fun i ↦ (hfinrankV i.succ).trans (hcardi i)
  have hV_pair : Pairwise fun k₁ k₂ ↦ V k₁ ⟂ V k₂ := by
    intro k₁ k₂ hne
    rw [Submodule.isOrtho_span]
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
    have hq_ne : q₁.1 ≠ q₂.1 := fun h ↦
      Finset.disjoint_left.mp (hdisj hne) q₁.2 (h ▸ q₂.2)
    simp [EuclideanSpace.inner_single_left, hq_ne.symm]
  have hV_sup : ⨆ k, V k = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sum : x = ∑ p : Fin d, x.ofLp p • EuclideanSpace.single p 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hpr : p.1 < r
    · have hp0 : p ∈ coordSet 0 := by simp [coordSet, hpr]
      exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span ⟨⟨p, hp0⟩, rfl⟩)
    · let i : Fin m := ⟨(p.1 - r) / 2, by omega⟩
      have hpi : p ∈ coordSet i.succ := by
        simp only [coordSet, Fin.cases_succ, Finset.mem_filter, Finset.mem_univ, true_and, i]
        omega
      exact Submodule.mem_iSup_of_mem i.succ (Submodule.subset_span ⟨⟨p, hpi⟩, rfl⟩)
  have hcard_tot : Fintype.card
      (Fin (Module.finrank ℝ (V 0)) ⊕
        Σ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1)) =
      Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hfin0, hfini]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  let e : Fin n ≃
      Fin (Module.finrank ℝ (V 0)) ⊕
        Σ i : Fin (n - d), Fin (Module.finrank ℝ (V i.succ) + 1) :=
    (Fintype.equivOfCardEq hcard_tot).symm
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ (V 0))) ℝ (V 0) :=
    stdOrthonormalBasis ℝ (V 0)
  choose w hw using fun i : Fin (n - d) ↦
    exists_isCenteredUnitRegularSimplex (V i.succ) (by rw [hfini i]; omega)
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun idx ↦
    match e idx with
    | Sum.inl j => (b₀ j : EuclideanSpace ℝ (Fin d))
    | Sum.inr ⟨i, a⟩ => w i a
  have hv_inl : ∀ j, v (e.symm (Sum.inl j)) = (b₀ j : EuclideanSpace ℝ (Fin d)) := fun j ↦ by
    simp [v]
  have hv_inr : ∀ i a, v (e.symm (Sum.inr ⟨i, a⟩)) = w i a := fun i a ↦ by
    simp [v]
  refine ⟨v, hd, hdn, V, e, hV_pair, hV_sup, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hfini i]
    exact ⟨even_two, le_rfl⟩
  · have horth0 : Orthonormal ℝ (fun j ↦ (b₀ j : EuclideanSpace ℝ (Fin d))) :=
      b₀.orthonormal.comp_linearIsometry (V 0).subtypeₗᵢ
    simpa [hv_inl] using horth0
  · intro j
    rw [hv_inl]
    exact (b₀ j).2
  · intro i
    have hfun : (fun a ↦ v (e.symm (Sum.inr ⟨i, a⟩))) = w i := funext (hv_inr i)
    rw [hfun]
    exact hw i

/-- Exact unbalancing constant in the regime `1 ≤ d ≤ n` and `2n ≤ 3d`:
`C(ℝ^d, n) = √(2n - d)`. -/
theorem unbalancingConst_euclidean_eq_sqrt_two_mul_sub
    {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (h2n3d : 2 * n ≤ 3 * d) :
    unbalancingConst (EuclideanSpace ℝ (Fin d)) n = Real.sqrt (2 * (n : ℝ) - (d : ℝ)) := by
  refine le_antisymm ?_ (unbalancingConst_euclidean_ge hd hdn)
  obtain ⟨v, hv⟩ := exists_isExtremalDecompositionConfig_of_two_mul_le_three_mul hd hdn h2n3d
  refine csSup_le ⟨0, zero_mem_unbalancingSet _ n⟩ fun c hc ↦ ?_
  have hv_unit : ∀ i : Fin n, ‖v i‖ = 1 := by
    rcases hv with ⟨_, _, V, e, _, _, _, horth, _, hsimp⟩
    intro idx
    have hidx : e.symm (e idx) = idx := e.symm_apply_apply idx
    rw [← hidx]
    cases he : e idx with
    | inl j => exact horth.1 j
    | inr p => exact (hsimp p.1).2.2.1 p.2
  obtain ⟨ε, hε, hle⟩ := hc v hv_unit
  exact hle.trans (norm_sum_le_sqrt_two_mul_sub_of_isExtremalDecompositionConfig hv hε)

end Papers.arxiv_2609_31389
