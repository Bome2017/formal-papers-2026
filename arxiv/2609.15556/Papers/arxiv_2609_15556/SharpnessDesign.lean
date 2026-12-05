module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Neumayer, Tino Ullrich, "A sharp
   bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling",
   arXiv:2609.15556, https://arxiv.org/abs/2609.15556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SubsetWidth
public import PaperLib.Analysis.Fourier.CircularConvolution2D

import TauCeti.Analysis.InnerProductSpace.Orthonormal.SpanProjection

/-!
# Fourier Sharpness Design for Subset and Kolmogorov Widths

This module formalizes the explicit sharpness family $A_\delta \subset \mathbb{C}^{m+1}$
($0 < \delta \le 1$, $m \ge n \ge 1$) constructed from the 1D unitary discrete Fourier matrix,
proving exact formulas for its Kolmogorov $n$-width, subset $m$-width, width ratio, and
$\delta \downarrow 0$ limit, together with the Gram-matrix positive definiteness and diagonal
norm bounds used to bridge to reproducing kernel Hilbert spaces.

## Main declarations

* `KernelDesign.dftOrthonormalBasis`, `KernelDesign.dftLowSubspace`: the 1D unitary DFT
  orthonormal basis on `EuclideanSpace ℂ (Fin N)` and the span of its first `k` columns.
* `KernelDesign.norm_sq_starProjection_dftLowSubspace`,
  `KernelDesign.norm_sq_starProjection_dftLowSubspace_orthogonal`,
  `KernelDesign.re_inner_starProjection_dftLowSubspace`,
  `KernelDesign.re_inner_starProjection_dftLowSubspace_orthogonal`: constant-diagonal projection
  identities for standard basis vectors onto `dftLowSubspace N k` and its orthogonal complement.
* `KernelDesign.sharpLiftOp`, `KernelDesign.sharpLiftOp_isSymmetric`,
  `KernelDesign.sharpLiftOp_comp`, `KernelDesign.sharpLiftOp_one`,
  `KernelDesign.sharpLiftOp_comp_inv`, `KernelDesign.inv_comp_sharpLiftOp`,
  `KernelDesign.sharpLiftOp_injective`: the lifting operator $T_\delta = P_{U^\perp} + \delta P_U$.
* `KernelDesign.sharpDesignVec`, `KernelDesign.sharpDesignSet`,
  `KernelDesign.isBounded_sharpDesignSet`, `KernelDesign.linearIndependent_sharpDesignVec`,
  `KernelDesign.injective_sharpDesignVec`, `KernelDesign.posDef_gram_sharpDesignVec`,
  `KernelDesign.norm_sq_sharpDesignVec`, `KernelDesign.norm_sq_sharpDesignVec_le_one`,
  `KernelDesign.norm_sharpDesignVec_le_one`: the lifted vector family $A_\delta$ and its
  linear independence, positive-definite Gram matrix, and norm bounds.
* `KernelDesign.kolmogorovWidth_sharpDesignSet`, `KernelDesign.kolmogorovWidth_sharpDesignSet_pos`,
  `KernelDesign.subsetWidth_sharpDesignSet`, `KernelDesign.ratio_sharpDesignSet`,
  `KernelDesign.tendsto_ratio_sharpDesignSet`, `KernelDesign.exists_sharpDesignSet_ratio_gt`,
  `KernelDesign.sharpDesign_proposition`: exact Kolmogorov $n$-width, subset $m$-width, width
  ratio, $\delta \downarrow 0$ limit $(m+1)/(m-n+1)$, and sharpness witness extraction.

## Source correspondence

* `main.tex` (Section 3, and Eq. `\eqref{eq:lifted-vectors}` in Section 4, proof of
  `\label{thm:main}`):
  - `\eqref{eq:constant-diagonal}`: `KernelDesign.norm_sq_starProjection_dftLowSubspace`,
    `KernelDesign.norm_sq_starProjection_dftLowSubspace_orthogonal`,
    `KernelDesign.re_inner_starProjection_dftLowSubspace`,
    `KernelDesign.re_inner_starProjection_dftLowSubspace_orthogonal`
  - `\eqref{eq:lifted-vectors}`: `KernelDesign.sharpLiftOp`, `KernelDesign.sharpDesignVec`,
    `KernelDesign.sharpDesignSet`
  - `\label{prop:sharp-index}`, `\eqref{eq:sharp-d}`, `\eqref{eq:sharp-tau}`:
    `KernelDesign.kolmogorovWidth_sharpDesignSet`, `KernelDesign.subsetWidth_sharpDesignSet`,
    `KernelDesign.ratio_sharpDesignSet`, `KernelDesign.tendsto_ratio_sharpDesignSet`,
    `KernelDesign.sharpDesign_proposition`
  - Kernel Gram positive definiteness and diagonal bound in the proof of `\label{thm:main}`:
    `KernelDesign.posDef_gram_sharpDesignVec`, `KernelDesign.norm_sq_sharpDesignVec`,
    `KernelDesign.norm_sq_sharpDesignVec_le_one`, `KernelDesign.norm_sharpDesignVec_le_one`,
    `KernelDesign.exists_sharpDesignSet_ratio_gt`

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace KernelDesign

/-! ### Unitary DFT Basis and Constant-Diagonal Subspaces -/

section DFTSubspaces

/-- The orthonormal basis of `EuclideanSpace ℂ (Fin N)` formed by the columns of the 1D unitary
DFT matrix `Matrix.unitaryDFT1D N`. -/
noncomputable def dftOrthonormalBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
  have hon : Orthonormal ℂ
      (fun ℓ : Fin N ↦ WithLp.toLp 2 (fun j : Fin N ↦ Matrix.unitaryDFT1D N j ℓ)) := by
    rw [orthonormal_iff_ite]
    intro ℓ₁ ℓ₂
    have hunit := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M ℓ₁ ℓ₂)
      (Matrix.conjTranspose_mul_unitaryDFT1D N)
    rw [Matrix.mul_apply, Matrix.one_apply] at hunit
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hunit
    rw [Matrix.conjTranspose_apply, mul_comm]
    rfl
  OrthonormalBasis.mk hon <| by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]

/-- Vector formula for the `ℓ`-th unitary DFT basis vector. -/
theorem dftOrthonormalBasis_def (N : ℕ) [NeZero N] (ℓ : Fin N) :
    dftOrthonormalBasis N ℓ = WithLp.toLp 2 (fun j ↦ Matrix.unitaryDFT1D N j ℓ) := by
  unfold dftOrthonormalBasis
  exact congrFun (OrthonormalBasis.coe_mk _ _) ℓ

/-- Coordinate evaluation of the `ℓ`-th unitary DFT basis vector at index `j`. -/
@[simp, grind =]
theorem dftOrthonormalBasis_apply (N : ℕ) [NeZero N] (ℓ j : Fin N) :
    dftOrthonormalBasis N ℓ j = Matrix.unitaryDFT1D N j ℓ := by
  rw [dftOrthonormalBasis_def]

/-- The subspace of `EuclideanSpace ℂ (Fin N)` spanned by the first `k` unitary DFT basis
vectors. -/
noncomputable def dftLowSubspace (N k : ℕ) [NeZero N] :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ ((dftOrthonormalBasis N) '' { ℓ : Fin N | (ℓ : ℕ) < k })

/-- Definitional formula for `KernelDesign.dftLowSubspace`. -/
theorem dftLowSubspace_def (N k : ℕ) [NeZero N] :
    dftLowSubspace N k =
      Submodule.span ℂ ((dftOrthonormalBasis N) '' { ℓ : Fin N | (ℓ : ℕ) < k }) :=
  rfl

private lemma dftLowSubspace_eq_spanIndices (N k : ℕ) [NeZero N] :
    dftLowSubspace N k =
      (dftOrthonormalBasis N).spanIndices
        (Finset.univ.filter (fun ℓ : Fin N ↦ (ℓ : ℕ) < k) : Set (Fin N)) := by
  rw [dftLowSubspace_def, OrthonormalBasis.spanIndices_eq_span, Finset.coe_filter]
  congr 2
  ext ℓ
  simp

private lemma finrank_dftLowSubspace (N k : ℕ) [NeZero N] (hk : k ≤ N) :
    Module.finrank ℂ (dftLowSubspace N k) = k := by
  rw [dftLowSubspace_eq_spanIndices, OrthonormalBasis.finrank_spanIndices,
    Fin.card_filter_val_lt, min_eq_right hk]

private lemma finrank_dftLowSubspace_orthogonal (N k : ℕ) [NeZero N] (hk : k ≤ N) :
    Module.finrank ℂ (dftLowSubspace N k)ᗮ = N - k := by
  have hsum := (dftLowSubspace N k).finrank_add_finrank_orthogonal
  rw [finrank_dftLowSubspace N k hk, finrank_euclideanSpace_fin] at hsum
  omega

private lemma mem_dftLowSubspace_of_lt {N k : ℕ} [NeZero N] {ℓ : Fin N} (hℓ : (ℓ : ℕ) < k) :
    dftOrthonormalBasis N ℓ ∈ dftLowSubspace N k :=
  Submodule.subset_span ⟨ℓ, hℓ, rfl⟩

private lemma mem_orthogonal_dftLowSubspace_of_le {N k : ℕ} [NeZero N] {ℓ : Fin N}
    (hℓ : k ≤ (ℓ : ℕ)) :
    dftOrthonormalBasis N ℓ ∈ (dftLowSubspace N k)ᗮ := by
  rw [dftLowSubspace_eq_spanIndices, OrthonormalBasis.orthogonal_spanIndices]
  refine OrthonormalBasis.mem_spanIndices_of_mem _ ?_
  simp [not_lt.mpr hℓ]

private lemma norm_sq_unitaryDFT1D (N : ℕ) (j ℓ : Fin N) :
    ‖Matrix.unitaryDFT1D N j ℓ‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [Matrix.unitaryDFT1D_apply]
  have hphase :
      -(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (ℓ.val : ℂ) / (N : ℂ)) =
        ((-(2 * Real.pi * (j.val : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

private lemma norm_sq_inner_dft_single (N : ℕ) [NeZero N] (ℓ j : Fin N) :
    ‖⟪dftOrthonormalBasis N ℓ, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 = (N : ℝ)⁻¹ := by
  rw [EuclideanSpace.inner_single_right, one_mul, Complex.norm_conj,
    dftOrthonormalBasis_apply, norm_sq_unitaryDFT1D]

/-- Constant-diagonal projection norm identity for standard basis vectors onto
`KernelDesign.dftLowSubspace`: `‖P_U e_j‖² = k / N` whenever `k ≤ N`. -/
theorem norm_sq_starProjection_dftLowSubspace {N k : ℕ} [NeZero N] (hk : k ≤ N) (j : Fin N) :
    ‖(dftLowSubspace N k).starProjection (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 =
      (k : ℝ) / (N : ℝ) := by
  let s : Finset (Fin N) := Finset.univ.filter (fun ℓ : Fin N ↦ (ℓ : ℕ) < k)
  have hU : Submodule.span ℂ (Set.range (dftOrthonormalBasis N ∘ ((↑) : s → Fin N))) =
      dftLowSubspace N k := by
    rw [dftLowSubspace_eq_spanIndices, OrthonormalBasis.span_range_comp_subtypeVal_eq_spanIndices]
  have horth : Orthonormal ℂ (dftOrthonormalBasis N ∘ ((↑) : s → Fin N)) :=
    (dftOrthonormalBasis N).orthonormal.comp _ Subtype.val_injective
  rw [horth.norm_starProjection_sq_eq_sum hU]
  simp only [Function.comp_apply]
  rw [Finset.sum_coe_sort s
    (fun ℓ ↦ ‖⟪dftOrthonormalBasis N ℓ, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2)]
  have hsum : ∑ ℓ ∈ s, ‖⟪dftOrthonormalBasis N ℓ, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 =
      ∑ _ℓ ∈ s, (N : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun ℓ _ ↦ norm_sq_inner_dft_single N ℓ j
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hcard : s.card = k := by
    simpa [s, Fin.card_filter_val_lt] using min_eq_right hk
  exact_mod_cast hcard

/-- Constant-diagonal projection norm identity for standard basis vectors onto the orthogonal
complement of `KernelDesign.dftLowSubspace`: `‖P_{U⊥} e_j‖² = (N - k) / N` whenever `k ≤ N`. -/
theorem norm_sq_starProjection_dftLowSubspace_orthogonal {N k : ℕ} [NeZero N] (hk : k ≤ N)
    (j : Fin N) :
    ‖(dftLowSubspace N k)ᗮ.starProjection (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 =
      ((N - k : ℕ) : ℝ) / (N : ℝ) := by
  let s : Finset (Fin N) := Finset.univ.filter (fun ℓ : Fin N ↦ (ℓ : ℕ) < k)
  have hcompl :
      ‖(dftLowSubspace N k)ᗮ.starProjection (EuclideanSpace.single j (1 : ℂ))‖ ^ 2 =
        ∑ ℓ ∈ sᶜ, ‖⟪dftOrthonormalBasis N ℓ, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 := by
    rw [dftLowSubspace_eq_spanIndices]
    exact (dftOrthonormalBasis N).norm_starProjection_orthogonal_spanIndices_sq s
      (EuclideanSpace.single j (1 : ℂ))
  rw [hcompl]
  have hsum : ∑ ℓ ∈ sᶜ, ‖⟪dftOrthonormalBasis N ℓ, EuclideanSpace.single j (1 : ℂ)⟫_ℂ‖ ^ 2 =
      ∑ _ℓ ∈ sᶜ, (N : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun ℓ _ ↦ norm_sq_inner_dft_single N ℓ j
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hcard : s.card = k := by
    simpa [s, Fin.card_filter_val_lt] using min_eq_right hk
  rw [Finset.card_compl, Fintype.card_fin, hcard]

private lemma re_inner_starProjection_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : Submodule ℂ E) [V.HasOrthogonalProjection] (x : E) :
    RCLike.re ⟪V.starProjection x, x⟫_ℂ = ‖V.starProjection x‖ ^ 2 := by
  have hinner : ⟪V.starProjection x, x⟫_ℂ = ((‖V.starProjection x‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪V.starProjection x, x⟫_ℂ
        = ⟪V.starProjection (V.starProjection x), x⟫_ℂ := by
          rw [Submodule.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)]
      _ = ⟪V.starProjection x, V.starProjection x⟫_ℂ :=
          V.inner_starProjection_left_eq_right (V.starProjection x) x
      _ = ((‖V.starProjection x‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]
          norm_cast
  rw [hinner]
  exact RCLike.ofReal_re _

/-- Constant-diagonal quadratic form identity for `KernelDesign.dftLowSubspace`:
`re ⟪P_U e_j, e_j⟫ = k / N` whenever `k ≤ N`. -/
theorem re_inner_starProjection_dftLowSubspace {N k : ℕ} [NeZero N] (hk : k ≤ N) (j : Fin N) :
    RCLike.re ⟪(dftLowSubspace N k).starProjection (EuclideanSpace.single j (1 : ℂ)),
        EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      (k : ℝ) / (N : ℝ) := by
  rw [re_inner_starProjection_eq_norm_sq, norm_sq_starProjection_dftLowSubspace hk j]

/-- Constant-diagonal quadratic form identity for the orthogonal complement of
`KernelDesign.dftLowSubspace`: `re ⟪P_{U⊥} e_j, e_j⟫ = (N - k) / N` whenever `k ≤ N`. -/
theorem re_inner_starProjection_dftLowSubspace_orthogonal {N k : ℕ} [NeZero N] (hk : k ≤ N)
    (j : Fin N) :
    RCLike.re ⟪(dftLowSubspace N k)ᗮ.starProjection (EuclideanSpace.single j (1 : ℂ)),
        EuclideanSpace.single j (1 : ℂ)⟫_ℂ =
      ((N - k : ℕ) : ℝ) / (N : ℝ) := by
  rw [re_inner_starProjection_eq_norm_sq, norm_sq_starProjection_dftLowSubspace_orthogonal hk j]

end DFTSubspaces

/-! ### Lifting Operator and Sharpness Design Family -/

section SharpLiftAndDesign

/-- The lifting operator $T_\delta = P_{U^\perp} + \delta P_U$ on $\mathbb{C}^{m+1}$, where
$U = \mathrm{dftLowSubspace}\,(m+1)\,(m - n + 1)$. -/
noncomputable def sharpLiftOp (m n : ℕ) (δ : ℝ) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
  (dftLowSubspace (m + 1) (m - n + 1))ᗮ.starProjection +
    (δ : ℂ) • (dftLowSubspace (m + 1) (m - n + 1)).starProjection

/-- Definitional formula for `KernelDesign.sharpLiftOp`. -/
theorem sharpLiftOp_def (m n : ℕ) (δ : ℝ) :
    sharpLiftOp m n δ =
      (dftLowSubspace (m + 1) (m - n + 1))ᗮ.starProjection +
        (δ : ℂ) • (dftLowSubspace (m + 1) (m - n + 1)).starProjection :=
  rfl

/-- Evaluation formula for `KernelDesign.sharpLiftOp`. -/
@[simp, grind =]
theorem sharpLiftOp_apply (m n : ℕ) (δ : ℝ) (x : EuclideanSpace ℂ (Fin (m + 1))) :
    sharpLiftOp m n δ x =
      (dftLowSubspace (m + 1) (m - n + 1))ᗮ.starProjection x +
        (δ : ℂ) • (dftLowSubspace (m + 1) (m - n + 1)).starProjection x :=
  rfl

/-- The lifting operator `KernelDesign.sharpLiftOp m n δ` is symmetric. -/
theorem sharpLiftOp_isSymmetric (m n : ℕ) (δ : ℝ) :
    (sharpLiftOp m n δ).toLinearMap.IsSymmetric := by
  let U := dftLowSubspace (m + 1) (m - n + 1)
  intro x y
  simp only [ContinuousLinearMap.coe_coe, sharpLiftOp_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Uᗮ.inner_starProjection_left_eq_right, U.inner_starProjection_left_eq_right]

private lemma starProjection_eq_zero_of_mem_orthogonal {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] {x : E} (hx : x ∈ Uᗮ) :
    U.starProjection x = 0 := by
  rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx,
    Submodule.coe_zero]

private lemma starProjection_comp_orthogonal_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection] (x : E) :
    U.starProjection (Uᗮ.starProjection x) = 0 :=
  starProjection_eq_zero_of_mem_orthogonal U (Uᗮ.starProjection_apply_mem x)

private lemma orthogonal_starProjection_comp_eq_zero {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [Uᗮ.HasOrthogonalProjection] (x : E) :
    Uᗮ.starProjection (U.starProjection x) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (U.starProjection_apply_mem x)

/-- Multiplicative composition law for `KernelDesign.sharpLiftOp`. -/
theorem sharpLiftOp_comp (m n : ℕ) (δ₁ δ₂ : ℝ) :
    sharpLiftOp m n δ₁ ∘L sharpLiftOp m n δ₂ = sharpLiftOp m n (δ₁ * δ₂) := by
  let U := dftLowSubspace (m + 1) (m - n + 1)
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, sharpLiftOp_apply, map_add, map_smul]
  rw [Submodule.starProjection_eq_self_iff.mpr (Uᗮ.starProjection_apply_mem x),
    orthogonal_starProjection_comp_eq_zero,
    starProjection_comp_orthogonal_eq_zero,
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem x),
    smul_zero, add_zero, zero_add, smul_smul, Complex.ofReal_mul]
  congr 2
  ring

/-- At `δ = 1`, `KernelDesign.sharpLiftOp` is the identity operator. -/
@[simp]
theorem sharpLiftOp_one (m n : ℕ) :
    sharpLiftOp m n 1 =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 1))) := by
  ext1 x
  simp only [sharpLiftOp_apply, Complex.ofReal_one, one_smul, ContinuousLinearMap.id_apply]
  exact (add_comm _ _).trans
    ((dftLowSubspace (m + 1) (m - n + 1)).starProjection_add_starProjection_orthogonal x)

/-- For nonzero `δ`, `KernelDesign.sharpLiftOp m n δ⁻¹` is a right inverse to
`KernelDesign.sharpLiftOp m n δ`. -/
theorem sharpLiftOp_comp_inv {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    sharpLiftOp m n δ ∘L sharpLiftOp m n δ⁻¹ =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 1))) := by
  rw [sharpLiftOp_comp, mul_inv_cancel₀ hδ, sharpLiftOp_one]

/-- For nonzero `δ`, `KernelDesign.sharpLiftOp m n δ⁻¹` is a left inverse to
`KernelDesign.sharpLiftOp m n δ`. -/
theorem inv_comp_sharpLiftOp {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    sharpLiftOp m n δ⁻¹ ∘L sharpLiftOp m n δ =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin (m + 1))) := by
  rw [sharpLiftOp_comp, inv_mul_cancel₀ hδ, sharpLiftOp_one]

/-- For nonzero `δ`, `KernelDesign.sharpLiftOp m n δ` is injective. -/
theorem sharpLiftOp_injective {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (sharpLiftOp m n δ) := by
  intro x y hxy
  have h := congrArg (sharpLiftOp m n δ⁻¹) hxy
  simpa only [← ContinuousLinearMap.comp_apply, inv_comp_sharpLiftOp hδ,
    ContinuousLinearMap.id_apply] using h

/-- The `j`-th lifted standard basis vector $\mathbf{a}_j = T_\delta \mathbf{e}_j$ in
`EuclideanSpace ℂ (Fin (m + 1))`. -/
noncomputable def sharpDesignVec (m n : ℕ) (δ : ℝ) (j : Fin (m + 1)) :
    EuclideanSpace ℂ (Fin (m + 1)) :=
  sharpLiftOp m n δ (EuclideanSpace.single j (1 : ℂ))

/-- Definitional formula for `KernelDesign.sharpDesignVec`. -/
theorem sharpDesignVec_def (m n : ℕ) (δ : ℝ) (j : Fin (m + 1)) :
    sharpDesignVec m n δ j = sharpLiftOp m n δ (EuclideanSpace.single j (1 : ℂ)) :=
  rfl

/-- The sharpness design set $A_\delta = \{\mathbf{a}_0, \dots, \mathbf{a}_m\}$ in
`EuclideanSpace ℂ (Fin (m + 1))`. -/
noncomputable def sharpDesignSet (m n : ℕ) (δ : ℝ) :
    Set (EuclideanSpace ℂ (Fin (m + 1))) :=
  Set.range (sharpDesignVec m n δ)

/-- Definitional formula for `KernelDesign.sharpDesignSet`. -/
theorem sharpDesignSet_def (m n : ℕ) (δ : ℝ) :
    sharpDesignSet m n δ = Set.range (sharpDesignVec m n δ) :=
  rfl

/-- Every sharpness design set is bounded. -/
theorem isBounded_sharpDesignSet (m n : ℕ) (δ : ℝ) :
    Bornology.IsBounded (sharpDesignSet m n δ) :=
  (Set.finite_range _).isBounded

/-- For nonzero `δ`, the vectors `KernelDesign.sharpDesignVec m n δ` are linearly independent. -/
theorem linearIndependent_sharpDesignVec {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    LinearIndependent ℂ (sharpDesignVec m n δ) := by
  have he : LinearIndependent ℂ (fun j : Fin (m + 1) ↦ EuclideanSpace.single j (1 : ℂ)) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (m + 1))).linearIndependent
  exact he.map' (sharpLiftOp m n δ).toLinearMap
    (LinearMap.ker_eq_bot.mpr (sharpLiftOp_injective hδ))

/-- For nonzero `δ`, `KernelDesign.sharpDesignVec m n δ` is injective. -/
theorem injective_sharpDesignVec {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (sharpDesignVec m n δ) :=
  (linearIndependent_sharpDesignVec hδ).injective

/-- For nonzero `δ`, the Gram matrix of `KernelDesign.sharpDesignVec m n δ` is strictly positive
definite. -/
theorem posDef_gram_sharpDesignVec {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    (Matrix.gram ℂ (sharpDesignVec m n δ)).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (linearIndependent_sharpDesignVec hδ)

/-- Exact squared norm `‖a_j‖² = n / (m + 1) + δ² (m - n + 1) / (m + 1)` when `n ≤ m`. -/
theorem norm_sq_sharpDesignVec {m n : ℕ} (hnm : n ≤ m) (δ : ℝ) (j : Fin (m + 1)) :
    ‖sharpDesignVec m n δ j‖ ^ 2 =
      (n : ℝ) / ((m + 1 : ℕ) : ℝ) +
        δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  let U := dftLowSubspace (m + 1) (m - n + 1)
  let e : EuclideanSpace ℂ (Fin (m + 1)) := EuclideanSpace.single j (1 : ℂ)
  have horth : ⟪Uᗮ.starProjection e, (δ : ℂ) • U.starProjection e⟫_ℂ = 0 := by
    have h0 : ⟪U.starProjection e, Uᗮ.starProjection e⟫_ℂ = 0 :=
      U.inner_right_of_mem_orthogonal (U.starProjection_apply_mem e)
        (Uᗮ.starProjection_apply_mem e)
    rw [inner_smul_right, inner_eq_zero_symm.mp h0, mul_zero]
  have hpyth : ‖sharpDesignVec m n δ j‖ ^ 2 =
      ‖Uᗮ.starProjection e‖ ^ 2 + ‖(δ : ℂ) • U.starProjection e‖ ^ 2 := by
    rw [sharpDesignVec_def, sharpLiftOp_apply]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hk : m - n + 1 ≤ m + 1 := by omega
  have hsub : m + 1 - (m - n + 1) = n := by omega
  rw [hpyth, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sq_starProjection_dftLowSubspace_orthogonal hk j, hsub,
    norm_sq_starProjection_dftLowSubspace hk j]

/-- Diagonal bound `‖a_j‖² ≤ 1` when `n ≤ m` and `0 ≤ δ ≤ 1`. -/
theorem norm_sq_sharpDesignVec_le_one {m n : ℕ} (hnm : n ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (j : Fin (m + 1)) :
    ‖sharpDesignVec m n δ j‖ ^ 2 ≤ 1 := by
  rw [norm_sq_sharpDesignVec hnm δ j]
  have hδsq : δ ^ 2 ≤ 1 := by nlinarith
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hk0 : (0 : ℝ) ≤ ((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  calc (n : ℝ) / ((m + 1 : ℕ) : ℝ) + δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
      ≤ (n : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        gcongr
    _ = ((n + (m - n + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; ring
    _ = ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        congr 2; omega
    _ = 1 := div_self hNpos.ne'

/-- Norm bound `‖a_j‖ ≤ 1` when `n ≤ m` and `0 ≤ δ ≤ 1`. -/
theorem norm_sharpDesignVec_le_one {m n : ℕ} (hnm : n ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (j : Fin (m + 1)) :
    ‖sharpDesignVec m n δ j‖ ≤ 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_one.mpr (norm_sq_sharpDesignVec_le_one hnm hδ0 hδ1 j)

end SharpLiftAndDesign

/-! ### Exact Widths, Ratio, and Limit -/

section SharpWidths

private lemma sharpLiftOp_eigenbasis_apply {m n : ℕ} (hnm : n ≤ m) (δ : ℝ)
    (i : Fin (m + 1)) :
    sharpLiftOp m n δ (dftOrthonormalBasis (m + 1) (Fin.rev i)) =
      if (i : ℕ) < n then dftOrthonormalBasis (m + 1) (Fin.rev i)
      else (δ : ℂ) • dftOrthonormalBasis (m + 1) (Fin.rev i) := by
  let U := dftLowSubspace (m + 1) (m - n + 1)
  let v := dftOrthonormalBasis (m + 1) (Fin.rev i)
  have hrev : (Fin.rev i : ℕ) = m - (i : ℕ) := by
    rw [Fin.val_rev]
    omega
  rw [sharpLiftOp_apply]
  split_ifs with hi
  · have hmem : v ∈ Uᗮ := mem_orthogonal_dftLowSubspace_of_le (by omega)
    have hP0 : U.starProjection v = 0 := starProjection_eq_zero_of_mem_orthogonal U hmem
    have hPperp : Uᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hmem
    rw [hPperp, hP0, smul_zero, add_zero]
  · have hmem : v ∈ U := mem_dftLowSubspace_of_lt (by omega)
    have hP : U.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hmem
    have hPperp0 : Uᗮ.starProjection v = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hmem
    rw [hPperp0, hP, zero_add]

/-- Exact Kolmogorov $n$-width of the sharpness design set $A_\delta \subset \mathbb{C}^{m+1}$
for $m \ge n \ge 1$ and $0 < \delta \le 1$. -/
theorem kolmogorovWidth_sharpDesignSet {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n =
      δ * Real.sqrt (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  let U := dftLowSubspace (m + 1) (m - n + 1)
  have hk_le : m - n + 1 ≤ m + 1 := by omega
  refine le_antisymm ?_ ((Metric.le_kolmogorovWidth_iff (isBounded_sharpDesignSet m n δ)).mpr ?_)
  · have hrank : Module.rank ℂ Uᗮ ≤ n := by
      rw [← Module.finrank_eq_rank, finrank_dftLowSubspace_orthogonal (m + 1) (m - n + 1) hk_le]
      have hsub : m + 1 - (m - n + 1) = n := by omega
      rw [hsub]
    refine Metric.kolmogorovWidth_le_of_forall_infDist_le hrank (by positivity) ?_
    rintro _ ⟨j, rfl⟩
    let e := EuclideanSpace.single j (1 : ℂ)
    have hproj : Uᗮ.starProjection (sharpDesignVec m n δ j) = Uᗮ.starProjection e := by
      rw [sharpDesignVec_def, sharpLiftOp_apply, map_add, map_smul,
        Submodule.starProjection_eq_self_iff.mpr (Uᗮ.starProjection_apply_mem e),
        orthogonal_starProjection_comp_eq_zero, smul_zero, add_zero]
    have hres : sharpDesignVec m n δ j - Uᗮ.starProjection (sharpDesignVec m n δ j) =
        (δ : ℂ) • U.starProjection e := by
      rw [hproj, sharpDesignVec_def, sharpLiftOp_apply, add_sub_cancel_left]
    rw [Metric.infDist_eq_norm_sub_starProjection, hres, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hδ0.le, ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_starProjection_dftLowSubspace hk_le j]
  · intro W hWrank
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    have hWfin : Module.finrank ℂ W ≤ n := by
      rw [← Module.finrank_eq_rank] at hWrank
      exact_mod_cast hWrank
    let T := sharpLiftOp m n δ
    let T₀ := T.toLinearMap.rangeRestrict
    let A := T₀.adjoint ∘ₗ T₀
    have hA : A.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
    let w : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1))) :=
      (dftOrthonormalBasis (m + 1)).reindex Fin.revPerm
    let μ : Fin (m + 1) → ℝ := fun i ↦ if (i : ℕ) < n then 1 else δ ^ 2
    have hμ_anti : Antitone μ := by
      intro i₁ i₂ hi
      have hδsq : δ ^ 2 ≤ 1 := by nlinarith
      by_cases h1 : (i₁ : ℕ) < n <;> by_cases h2 : (i₂ : ℕ) < n <;>
        simp only [μ, h1, h2, ↓reduceIte]
      · exact le_rfl
      · exact hδsq
      · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hi) h2) h1
      · exact le_rfl
    have hAw : ∀ i, A (w i) = (μ i : ℂ) • w i := by
      intro i
      refine ext_inner_left ℂ fun v ↦ ?_
      have hinner : ⟪v, A (w i)⟫_ℂ = ⟪T v, T (w i)⟫_ℂ := by
        simp only [A, T₀, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        rfl
      have hw_eq : w i = dftOrthonormalBasis (m + 1) (Fin.rev i) := by
        simp [w, OrthonormalBasis.reindex_apply]
      have hTw : T (w i) =
          if (i : ℕ) < n then w i else (δ : ℂ) • w i := by
        simpa only [← hw_eq] using sharpLiftOp_eigenbasis_apply hnm δ i
      rw [hinner, hTw]
      by_cases hi : (i : ℕ) < n
      · have hsym : ⟪T v, w i⟫_ℂ = ⟪v, T (w i)⟫_ℂ := sharpLiftOp_isSymmetric m n δ v (w i)
        simp only [hi, ↓reduceIte] at hsym ⊢
        rw [hsym, hTw]
        simp [μ, hi]
      · have hsym : ⟪T v, w i⟫_ℂ = ⟪v, T (w i)⟫_ℂ := sharpLiftOp_isSymmetric m n δ v (w i)
        simp only [hi, ↓reduceIte] at hsym ⊢
        rw [inner_smul_right, hsym, hTw]
        simp only [hi, ↓reduceIte, inner_smul_right, ← mul_assoc]
        dsimp only [μ]
        simp only [hi, ↓reduceIte, sq]
        push_cast
        rfl
    have heig : hA.eigenvalues hdim = μ := hA.eigenvalues_eq_of_eigenbasis hdim w hμ_anti hAw
    have htail := LinearMap.IsSymmetric.sum_eigenvalues_tail_le_sum_infDist_sq
      hdim (EuclideanSpace.basisFun (Fin (m + 1)) ℂ) T W hWfin
    have hbasis_eval : ∀ j : Fin (m + 1),
        T (EuclideanSpace.basisFun (Fin (m + 1)) ℂ j) = sharpDesignVec m n δ j := by
      intro j
      rw [EuclideanSpace.basisFun_apply]
      rfl
    simp_rw [hbasis_eval] at htail
    have htail_val :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), hA.eigenvalues hdim i =
          ((m - n + 1 : ℕ) : ℝ) * δ ^ 2 := by
      rw [heig]
      have hterm :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), μ i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)), δ ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [μ, not_lt.mpr hi]
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcompl :
          Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ)) =
            (Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) < n))ᶜ := by
        ext i
        simp [not_lt]
      rw [hcompl, Finset.card_compl, Fintype.card_fin, Fin.card_filter_val_lt,
        min_eq_right (by omega : n ≤ m + 1)]
      have hcard : m + 1 - n = m - n + 1 := by omega
      exact_mod_cast hcard
    have hsum_ge : ((m - n + 1 : ℕ) : ℝ) * δ ^ 2 ≤
        ∑ j : Fin (m + 1), Metric.infDist (sharpDesignVec m n δ j) (W : Set _) ^ 2 :=
      htail_val ▸ htail
    have hex : ∃ j : Fin (m + 1),
        δ * Real.sqrt (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
          Metric.infDist (sharpDesignVec m n δ j) (W : Set _) := by
      by_contra hnot
      push Not at hnot
      have hsq_lt (j : Fin (m + 1)) :
          Metric.infDist (sharpDesignVec m n δ j) (W : Set _) ^ 2 <
            δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have hrhs : δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            (δ * Real.sqrt (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hrhs]
        exact pow_lt_pow_left₀ (hnot j) Metric.infDist_nonneg two_ne_zero
      have hsum_lt :
          ∑ j : Fin (m + 1), Metric.infDist (sharpDesignVec m n δ j) (W : Set _) ^ 2 <
            ∑ _j : Fin (m + 1), δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hsq_lt j
      have hrhs_sum :
          ∑ _j : Fin (m + 1), δ ^ 2 * (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            ((m - n + 1 : ℕ) : ℝ) * δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hN]
      linarith
    obtain ⟨j, hj⟩ := hex
    exact hj.trans (Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded (isBounded_sharpDesignSet m n δ) W)
      ⟨j, rfl⟩)

/-- Positivity of the Kolmogorov $n$-width of $A_\delta$ for $m \ge n \ge 1$ and
$0 < \delta \le 1$. -/
theorem kolmogorovWidth_sharpDesignSet_pos {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n := by
  rw [kolmogorovWidth_sharpDesignSet hn hnm hδ0 hδ1]
  positivity

private lemma inner_sharpDesignVec_dual {m n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (ℓ j : Fin (m + 1)) :
    ⟪sharpDesignVec m n δ ℓ, sharpDesignVec m n δ⁻¹ j⟫_ℂ = if ℓ = j then 1 else 0 := by
  rw [sharpDesignVec_def, sharpDesignVec_def]
  calc ⟪sharpLiftOp m n δ (EuclideanSpace.single ℓ (1 : ℂ)),
          sharpLiftOp m n δ⁻¹ (EuclideanSpace.single j (1 : ℂ))⟫_ℂ
      = ⟪EuclideanSpace.single ℓ (1 : ℂ),
          sharpLiftOp m n δ (sharpLiftOp m n δ⁻¹ (EuclideanSpace.single j (1 : ℂ)))⟫_ℂ :=
        sharpLiftOp_isSymmetric m n δ _ _
    _ = ⟪EuclideanSpace.single ℓ (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ := by
        have hid := congrArg (fun f : _ →L[ℂ] _ ↦ f (EuclideanSpace.single j (1 : ℂ)))
          (sharpLiftOp_comp_inv (m := m) (n := n) hδ)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
        rw [hid]
    _ = if ℓ = j then 1 else 0 := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, eq_comm]

private lemma inv_norm_dual_eq {m n : ℕ} (hnm : n ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (j : Fin (m + 1)) :
    ‖sharpDesignVec m n δ⁻¹ j‖⁻¹ =
      δ * Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) := by
  have hsq : ‖sharpDesignVec m n δ⁻¹ j‖ ^ 2 =
      (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2) / (((m + 1 : ℕ) : ℝ) * δ ^ 2) := by
    rw [norm_sq_sharpDesignVec hnm δ⁻¹ j]
    have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hδne : δ ≠ 0 := hδ0.ne'
    field_simp [hN, hδne]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div (by positivity), inv_div,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hδ0.le, mul_comm _ δ, mul_div_assoc,
    ← Real.sqrt_div (by positivity)]

/-- Exact subset $m$-width of the sharpness design set $A_\delta \subset \mathbb{C}^{m+1}$ for all
$m \ge n \ge 1$ and $\delta > 0$. -/
theorem subsetWidth_sharpDesignSet {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) :
    Metric.subsetWidth ℂ (sharpDesignSet m n δ) m =
      δ * Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) := by
  refine le_antisymm ?_ ((Metric.le_subsetWidth_iff (isBounded_sharpDesignSet m n δ)).mpr ?_)
  · let T : Finset (EuclideanSpace ℂ (Fin (m + 1))) :=
      (Finset.univ.erase (0 : Fin (m + 1))).image (sharpDesignVec m n δ)
    have hTS : (T : Set _) ⊆ sharpDesignSet m n δ := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨ℓ, -, rfl⟩
      exact ⟨ℓ, rfl⟩
    have hTcard : T.card ≤ m := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    let S₀ : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1))) := Submodule.span ℂ (T : Set _)
    refine Metric.subsetWidth_le_of_forall_infDist_le hTS hTcard (by positivity) ?_
    rintro _ ⟨ℓ, rfl⟩
    by_cases hℓ : ℓ = 0
    · subst hℓ
      let z : EuclideanSpace ℂ (Fin (m + 1)) := sharpDesignVec m n δ⁻¹ 0
      have hz_pos : 0 < ‖z‖ := by
        rw [norm_pos_iff]
        exact (linearIndependent_sharpDesignVec (inv_ne_zero hδ0.ne')).ne_zero 0
      let c : ℂ := RCLike.ofReal (‖z‖ ^ 2)⁻¹
      let v₀ : EuclideanSpace ℂ (Fin (m + 1)) := sharpDesignVec m n δ 0 - c • z
      have hv₀_mem : v₀ ∈ S₀ := by
        let u : EuclideanSpace ℂ (Fin (m + 1)) := sharpLiftOp m n δ⁻¹ v₀
        have hu0 : u 0 = 0 := by
          have h0 : u 0 = ⟪EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ), u⟫_ℂ := by
            rw [EuclideanSpace.inner_single_left, map_one, one_mul]
          rw [h0]
          calc ⟪EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℂ), sharpLiftOp m n δ⁻¹ v₀⟫_ℂ
              = ⟪z, v₀⟫_ℂ := (sharpLiftOp_isSymmetric m n δ⁻¹ _ _).symm
            _ = (starRingEnd ℂ) ⟪v₀, z⟫_ℂ := by rw [inner_conj_symm]
            _ = 0 := by
              have hinner : ⟪v₀, z⟫_ℂ = 0 := by
                rw [inner_sub_left, inner_smul_left, inner_sharpDesignVec_dual hδ0.ne' 0 0,
                  inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
                simp only [↓reduceIte, c, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
                  inv_mul_cancel₀ (pow_ne_zero 2 hz_pos.ne'), RCLike.ofReal_one, sub_self]
              rw [hinner, map_zero]
        have hu_sum : u = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            u j • EuclideanSpace.single j (1 : ℂ) := by
          have hfull : u = ∑ j : Fin (m + 1), u j • EuclideanSpace.single j (1 : ℂ) := by
            simpa only [EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_apply_apply,
              EuclideanSpace.inner_single_left, map_one, one_mul] using
              ((EuclideanSpace.basisFun (Fin (m + 1)) ℂ).sum_repr u).symm
          rw [← Finset.add_sum_erase Finset.univ
            (fun j : Fin (m + 1) ↦ u j • EuclideanSpace.single j (1 : ℂ)) (Finset.mem_univ 0),
            hu0, zero_smul, zero_add] at hfull
          exact hfull
        have hv₀_eq : v₀ = ∑ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
            u j • sharpDesignVec m n δ j := by
          have hid := congrArg (sharpLiftOp m n δ) hu_sum
          have hlhs : sharpLiftOp m n δ u = v₀ := by
            have hcomp := congrArg (fun f : _ →L[ℂ] _ ↦ f v₀)
              (sharpLiftOp_comp_inv (m := m) (n := n) hδ0.ne')
            simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hcomp
          rw [hlhs, map_sum] at hid
          simpa [sharpDesignVec_def] using hid
        rw [hv₀_eq]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Finset.mem_coe]
        exact Finset.mem_image_of_mem _ hj
      refine (Metric.infDist_le_dist_of_mem (SetLike.mem_coe.mpr hv₀_mem)).trans_eq ?_
      rw [dist_eq_norm, show sharpDesignVec m n δ 0 - v₀ = c • z by simp [v₀], norm_smul]
      dsimp only [c]
      rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
        show (‖z‖ ^ 2)⁻¹ * ‖z‖ = ‖z‖⁻¹ by field_simp [hz_pos.ne']]
      exact inv_norm_dual_eq hnm hδ0 0
    · have hmem : sharpDesignVec m n δ ℓ ∈ (S₀ : Set _) := by
        refine SetLike.mem_coe.mpr (Submodule.subset_span ?_)
        rw [Finset.mem_coe]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ _⟩)
      rw [Metric.infDist_zero_of_mem hmem]
      positivity
  · intro T hTS hTcard
    let S₀ : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1))) := Submodule.span ℂ (T : Set _)
    have hmiss : ∃ j : Fin (m + 1), sharpDesignVec m n δ j ∉ T := by
      by_contra hfull
      push Not at hfull
      have hsub : Finset.univ.image (sharpDesignVec m n δ) ⊆ T := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨j, -, rfl⟩
        exact hfull j
      have hle : m + 1 ≤ T.card := by
        calc m + 1 = Fintype.card (Fin (m + 1)) := (Fintype.card_fin _).symm
          _ = (Finset.univ.image (sharpDesignVec m n δ)).card :=
            (Finset.card_image_of_injective _ (injective_sharpDesignVec hδ0.ne')).symm
          _ ≤ T.card := Finset.card_le_card hsub
      omega
    obtain ⟨j, hj_notMem⟩ := hmiss
    let z : EuclideanSpace ℂ (Fin (m + 1)) := sharpDesignVec m n δ⁻¹ j
    have hz_pos : 0 < ‖z‖ := by
      rw [norm_pos_iff]
      exact (linearIndependent_sharpDesignVec (inv_ne_zero hδ0.ne')).ne_zero j
    have hspan_orth : ∀ v ∈ S₀, ⟪v, z⟫_ℂ = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨ℓ, hℓ⟩ := hTS hx
        have hne : ℓ ≠ j := by
          rintro rfl
          exact hj_notMem (hℓ ▸ hx)
        rw [← hℓ, inner_sharpDesignVec_dual hδ0.ne' ℓ j]
        simp [hne]
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    have hdist : ‖z‖⁻¹ ≤ Metric.infDist (sharpDesignVec m n δ j) (S₀ : Set _) := by
      refine (Metric.le_infDist ⟨0, S₀.zero_mem⟩).mpr fun v hv ↦ ?_
      have hcs : (1 : ℝ) ≤ ‖sharpDesignVec m n δ j - v‖ * ‖z‖ := by
        have h1 : ⟪sharpDesignVec m n δ j - v, z⟫_ℂ = 1 := by
          rw [inner_sub_left, inner_sharpDesignVec_dual hδ0.ne' j j,
            hspan_orth v (SetLike.mem_coe.mp hv)]
          simp
        have hnorm := norm_inner_le_norm (𝕜 := ℂ) (sharpDesignVec m n δ j - v) z
        rwa [h1, norm_one] at hnorm
      rw [dist_eq_norm]
      exact (inv_le_iff_one_le_mul₀ hz_pos).mpr hcs
    rw [inv_norm_dual_eq hnm hδ0 j] at hdist
    exact hdist.trans (Metric.infDist_le_worstApproxError
      (Metric.bddAbove_image_infDist_of_isBounded (isBounded_sharpDesignSet m n δ) S₀) ⟨j, rfl⟩)

/-- Exact width ratio $\tau_m(A_\delta) / d_n(A_\delta)$ for $m \ge n \ge 1$ and
$0 < \delta \le 1$. -/
theorem ratio_sharpDesignSet {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Metric.subsetWidth ℂ (sharpDesignSet m n δ) m /
        Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n =
      ((m + 1 : ℕ) : ℝ) /
        Real.sqrt (((m - n + 1 : ℕ) : ℝ) * (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) := by
  rw [subsetWidth_sharpDesignSet hn hnm hδ0, kolmogorovWidth_sharpDesignSet hn hnm hδ0 hδ1,
    mul_div_mul_left _ _ hδ0.ne',
    ← Real.sqrt_div (by positivity), div_div_div_eq]
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkpos : (0 : ℝ) < ((m - n + 1 : ℕ) : ℝ) := by positivity
  rw [← sq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hNpos.le,
    mul_comm (((m - n + 1 : ℕ) : ℝ) + _)]

/-- As $\delta \downarrow 0$, for $m \ge n \ge 1$, the ratio $\tau_m(A_\delta) / d_n(A_\delta)$
converges to $(m + 1) / (m - n + 1)$. -/
theorem tendsto_ratio_sharpDesignSet {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        Metric.subsetWidth ℂ (sharpDesignSet m n δ) m /
          Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ))) := by
  let g : ℝ → ℝ := fun δ ↦
    ((m + 1 : ℕ) : ℝ) /
      Real.sqrt (((m - n + 1 : ℕ) : ℝ) * (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2))
  have hg_cont : ContinuousAt g 0 := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · refine ContinuousAt.sqrt ?_
      fun_prop
    · have hkpos : (0 : ℝ) < ((m - n + 1 : ℕ) : ℝ) := by positivity
      simpa [mul_zero, add_zero] using (Real.sqrt_pos.mpr (mul_pos hkpos hkpos)).ne'
  have hg0 : g 0 = ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) := by
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      ← sq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((m - n + 1 : ℕ) : ℝ))]
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ))) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hδ0 hδ1
  exact (ratio_sharpDesignSet hn hnm hδ0 hδ1.le).symm

/-- For every constant `C < (m + 1) / (m - n + 1)` with `1 ≤ n ≤ m`, there exists `δ ∈ (0, 1]`
such that `C * d_n(A_δ) < τ_m(A_δ)`. -/
theorem exists_sharpDesignSet_ratio_gt {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {C : ℝ} (hC : C < ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      C * Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n <
        Metric.subsetWidth ℂ (sharpDesignSet m n δ) m := by
  have hgt : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      C < Metric.subsetWidth ℂ (sharpDesignSet m n δ) m /
        Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n :=
    (tendsto_ratio_sharpDesignSet hn hnm).eventually (eventually_gt_nhds hC)
  have hIoc : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hδ0 hδ1
    exact ⟨hδ0, hδ1.le⟩
  obtain ⟨δ, hδ_ratio, hδ0, hδ1⟩ := (hgt.and hIoc).exists
  have hdn_pos : 0 < Metric.kolmogorovWidth ℂ (sharpDesignSet m n δ) n :=
    kolmogorovWidth_sharpDesignSet_pos hn hnm hδ0 hδ1
  exact ⟨δ, hδ0, hδ1, (lt_div_iff₀ hdn_pos).mp hδ_ratio⟩

/-- For every $m \ge n \ge 1$ and $0 < \delta \le 1$, there exists a linearly independent
$(m+1)$-element family in `EuclideanSpace ℂ (Fin (m + 1))` realizing the sharpness formulas for
Kolmogorov $n$-width, subset $m$-width, and their ratio. -/
theorem sharpDesign_proposition {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ A : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)),
      LinearIndependent ℂ A ∧
      Metric.kolmogorovWidth ℂ (Set.range A) n =
        δ * Real.sqrt (((m - n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ∧
      Metric.subsetWidth ℂ (Set.range A) m =
        δ * Real.sqrt (((m + 1 : ℕ) : ℝ) / (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) ∧
      Metric.subsetWidth ℂ (Set.range A) m / Metric.kolmogorovWidth ℂ (Set.range A) n =
        ((m + 1 : ℕ) : ℝ) /
          Real.sqrt (((m - n + 1 : ℕ) : ℝ) * (((m - n + 1 : ℕ) : ℝ) + (n : ℝ) * δ ^ 2)) :=
  ⟨sharpDesignVec m n δ, linearIndependent_sharpDesignVec hδ0.ne',
    kolmogorovWidth_sharpDesignSet hn hnm hδ0 hδ1,
    subsetWidth_sharpDesignSet hn hnm hδ0,
    ratio_sharpDesignSet hn hnm hδ0 hδ1⟩

end SharpWidths

end KernelDesign

end
