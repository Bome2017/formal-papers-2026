module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler, "Sven: Singular Value
Descent as a Computationally Efficient Natural Gradient Method", arXiv:2604.01279 (v2),
https://arxiv.org/abs/2604.01279. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Sven Rank-`k` and Relative-Tolerance Truncated SVD Pseudoinverse

Formalization of Algorithm 1 and Section 2.3–2.4 of Bright-Thonney, Harvey, Lukas, and Thaler,
*Sven: Singular Value Descent as a Computationally Efficient Natural Gradient Method*
(`iclr2027_conference.tex`, `arXiv:2604.01279v2`):

1. **Sven truncated Jacobian and pseudoinverse**: `svenTruncMatrix`,
   `svenTruncPinv`, and `svenUpdate` via
   `(M.truncatedSVD k).truncSvdTol (rtol * (toEuclideanLin M).singularValues 0)` and its
   Moore–Penrose pseudoinverse, with zero-matrix, zero-rank, and nonpositive-`rtol` identities.
2. **Spectrum of `Matrix.truncatedSVD` and Algorithm 1 SVD formulas**:
   `singularValues_truncatedSVD`, `posSingularValueSet_truncatedSVD`,
   `exists_compact_ordered_svd`, `svenTruncMatrix_eq_of_ordered_svd`,
   `svenTruncPinv_eq_of_ordered_svd`, and unconditional
   `exists_compact_ordered_svd_svenTrunc`.
3. **Moore–Penrose equations, projector symmetry, optimality, stability, and `pinv` recovery**:
   all four Penrose equations, outer-inverse relation, projector symmetry, unique minimum-norm
   least-squares optimality, rank and spectral norm bounds, and exact `M` / `M.pinv` recovery.
4. **Non-degenerate rectangular witnesses**:
   `Fin 3 × Fin 2` and `Fin 2 × Fin 3` witnesses separating `k`-truncation (`k = 1 < 2`),
   `rtol`-filtering (`rtol = 3 / 4`), and exact `M.pinv` recovery (`k = 2`, `rtol = 1 / 4`).

## Main declarations

- `svenTruncMatrix`, `svenTruncPinv`, `svenUpdate`,
  `singularValues_truncatedSVD`, `posSingularValueSet_truncatedSVD`
- `exists_compact_ordered_svd`, `svenTruncMatrix_eq_of_ordered_svd`,
  `svenTruncPinv_eq_of_ordered_svd`, `exists_compact_ordered_svd_svenTrunc`
- `isMoorePenroseInverse_svenTruncMatrix_svenTruncPinv`,
  `svenTruncPinv_eq_pinv_svenTruncMatrix`,
  `svenTruncPinv_mul_self_mul_svenTruncPinv`, `mul_svenTruncPinv_eq`,
  `isSymm_mul_svenTruncPinv`, `isSymm_svenTruncPinv_mul`
- `isLeastSquaresSol_svenTruncPinv`,
  `existsUnique_isLeastSquaresSol_svenTruncMatrix`,
  `isLeastSquaresSol_svenUpdate_sub`, `rank_svenTruncMatrix_le`,
  `rank_svenTruncPinv_le`, `l2_opNorm_svenTruncPinv_le`,
  `l2_opNorm_sub_svenTruncMatrix_le`, `norm_svenUpdate_sub_le`
- `truncatedSVD_eq_self_of_rank_le`, `svenTruncMatrix_eq_self_of_rank_le`,
  `svenTruncPinv_eq_pinv_of_rank_le`, `svenTrunc_witness_fin_three_two`,
  `svenTrunc_witness_fin_two_three`

## Source correspondence

- Algorithm 1 (`\label{alg:update}`, lines 139–150) & Section 2.3 (`\label{sec:meth}`):
  `svenTruncMatrix`, `svenTruncPinv`, `svenUpdate`,
  `svenTruncMatrix_eq_of_ordered_svd`, `svenTruncPinv_eq_of_ordered_svd`,
  `exists_compact_ordered_svd_svenTrunc`.
- Section 2.1 & Section 2.3–2.4 (`\label{eqn:update}`): Moore–Penrose equations, projector symmetry,
  least-squares optimality, norm bounds, and `M.pinv` recovery.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_01279

/-! ### 1. Sven truncated Jacobian and Moore–Penrose pseudoinverse -/

section Defs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Sven's rank-`k` and relative-tolerance `rtol` truncated SVD approximation of `M`, retaining at
most `k` positive singular values `≥ rtol * (toEuclideanLin M).singularValues 0`. -/
noncomputable def svenTruncMatrix (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) : Matrix m n ℝ :=
  (M.truncatedSVD k).truncSvdTol (rtol * (toEuclideanLin M).singularValues 0)

/-- Definitional formula for `svenTruncMatrix`. -/
theorem svenTruncMatrix_def (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    svenTruncMatrix M k rtol =
      (M.truncatedSVD k).truncSvdTol (rtol * (toEuclideanLin M).singularValues 0) := rfl

/-- Sven's rank-`k` and relative-tolerance `rtol` truncated SVD Moore–Penrose pseudoinverse of
`M`, inverting retained positive singular values of `M.truncatedSVD k` at or above
`rtol * (toEuclideanLin M).singularValues 0`. -/
noncomputable def svenTruncPinv (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) : Matrix n m ℝ :=
  (M.truncatedSVD k).truncSvdPinv (rtol * (toEuclideanLin M).singularValues 0)

/-- Definitional formula for `svenTruncPinv`. -/
theorem svenTruncPinv_def (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    svenTruncPinv M k rtol =
      (M.truncatedSVD k).truncSvdPinv (rtol * (toEuclideanLin M).singularValues 0) := rfl

private lemma truncatedSVD_zero_matrix (k : ℕ) : (0 : Matrix m n ℝ).truncatedSVD k = 0 := by
  refine toEuclideanLin.injective ?_
  rw [truncatedSVD_def, map_zero, toEuclideanLin.apply_symm_apply]; simp

/-- Sven's truncated Jacobian of the zero matrix is `0`. -/
@[simp, grind =]
theorem svenTruncMatrix_zero_matrix (k : ℕ) (rtol : ℝ) :
    svenTruncMatrix (0 : Matrix m n ℝ) k rtol = 0 := by
  rw [svenTruncMatrix_def, truncatedSVD_zero_matrix, truncSvdTol_zero]

/-- Sven's truncated pseudoinverse of the zero matrix is `0`. -/
@[simp, grind =]
theorem svenTruncPinv_zero_matrix (k : ℕ) (rtol : ℝ) :
    svenTruncPinv (0 : Matrix m n ℝ) k rtol = 0 := by
  rw [svenTruncPinv_def, truncatedSVD_zero_matrix, truncSvdPinv_zero]

/-- At rank cap `k = 0`, Sven's truncated Jacobian is `0`. -/
@[simp, grind =]
theorem svenTruncMatrix_zero_rank (M : Matrix m n ℝ) (rtol : ℝ) :
    svenTruncMatrix M 0 rtol = 0 := by
  rw [svenTruncMatrix_def, truncatedSVD_zero, truncSvdTol_zero]

/-- At rank cap `k = 0`, Sven's truncated pseudoinverse is `0`. -/
@[simp, grind =]
theorem svenTruncPinv_zero_rank (M : Matrix m n ℝ) (rtol : ℝ) :
    svenTruncPinv M 0 rtol = 0 := by
  rw [svenTruncPinv_def, truncatedSVD_zero, truncSvdPinv_zero]

/-- For `rtol ≤ 0`, `svenTruncMatrix M k rtol = M.truncatedSVD k`. -/
@[simp, grind =]
theorem svenTruncMatrix_of_nonpos_rtol (M : Matrix m n ℝ) (k : ℕ) {rtol : ℝ} (hrtol : rtol ≤ 0) :
    svenTruncMatrix M k rtol = M.truncatedSVD k := by
  rw [svenTruncMatrix_def]
  exact truncSvdTol_eq_self_of_nonpos _
    (mul_nonpos_of_nonpos_of_nonneg hrtol ((toEuclideanLin M).singularValues_nonneg 0))

/-- For `rtol ≤ 0`, `svenTruncPinv M k rtol = (M.truncatedSVD k).pinv`. -/
@[simp, grind =]
theorem svenTruncPinv_of_nonpos_rtol (M : Matrix m n ℝ) (k : ℕ) {rtol : ℝ} (hrtol : rtol ≤ 0) :
    svenTruncPinv M k rtol = (M.truncatedSVD k).pinv := by
  rw [svenTruncPinv_def]
  exact truncSvdPinv_eq_pinv_of_nonpos _
    (mul_nonpos_of_nonpos_of_nonneg hrtol ((toEuclideanLin M).singularValues_nonneg 0))

/-- Sven parameter update `θ - η • (svenTruncPinv M k rtol).toEuclideanLin R`. -/
noncomputable def svenUpdate [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol η : ℝ)
    (θ : EuclideanSpace ℝ n) (R : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  θ - η • (svenTruncPinv M k rtol).toEuclideanLin R

/-- Definitional formula for `svenUpdate`. -/
theorem svenUpdate_def [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol η : ℝ)
    (θ : EuclideanSpace ℝ n) (R : EuclideanSpace ℝ m) :
    svenUpdate M k rtol η θ R = θ - η • (svenTruncPinv M k rtol).toEuclideanLin R := rfl

end Defs

/-! ### 2. Singular values of `Matrix.truncatedSVD` and Algorithm 1 SVD formula -/

section SVDSpectrum

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Singular values of `Matrix.truncatedSVD`.** For any `M : Matrix m n ℝ` and `k i : ℕ`, the
`i`-th singular value of `M.truncatedSVD k` equals `(toEuclideanLin M).singularValues i` when
`i < k`, and `0` when `k ≤ i`. -/
theorem singularValues_truncatedSVD (M : Matrix m n ℝ) (k i : ℕ) :
    (toEuclideanLin (M.truncatedSVD k)).singularValues i =
      if i < k then (toEuclideanLin M).singularValues i else 0 := by
  classical
  let L := toEuclideanLin M
  let v := L.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < k}
  let P : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := V.starProjection
  have hT : toEuclideanLin (M.truncatedSVD k) =
      L ∘ₗ (P : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) := by
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  let μ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) → ℝ :=
    fun j ↦ if (j : ℕ) < k then L.singularValues j ^ 2 else 0
  have hμ : Antitone μ := fun a b hab ↦ by
    dsimp [μ]
    by_cases hb : (b : ℕ) < k
    · have ha : (a : ℕ) < k := lt_of_le_of_lt hab hb
      simp only [ha, ↓reduceIte, hb]; exact L.sq_singularValues_antitone hab
    · simp only [hb, ↓reduceIte]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have he : ∀ j, (LinearMap.adjoint (toEuclideanLin (M.truncatedSVD k)) ∘ₗ
      toEuclideanLin (M.truncatedSVD k)) (v j) = (μ j : ℝ) • v j := fun j ↦ by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hT, LinearMap.comp_apply,
      LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    by_cases hj : (j : ℕ) < k
    · have hvj : P (v j) = v j :=
        Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hj)
      have horth : ⟪u - P u, v j⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal V (u - P u)).mp
          (Submodule.sub_starProjection_mem_orthogonal u) (v j) (v.mem_spanIndices_of_mem hj)
      have hinner : ⟪P u, v j⟫_ℝ = ⟪u, v j⟫_ℝ := by
        rw [inner_sub_left, sub_eq_zero] at horth; exact horth.symm
      rw [hvj, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
        L.adjoint_comp_self_rightSingularBasis j, inner_smul_right, hinner, ← inner_smul_right]
      simp [μ, hj]
    · have hvj : P (v j) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff V).mpr
          (v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj)
      simp [μ, hj, hvj]
  have hsq :=
    (toEuclideanLin (M.truncatedSVD k)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis v hμ he
  by_cases hi : i < Module.finrank ℝ (EuclideanSpace ℝ n)
  · have hsqi := hsq ⟨i, hi⟩
    dsimp [μ] at hsqi
    split_ifs with hik
    · simp only [hik, ↓reduceIte] at hsqi
      exact (sq_eq_sq₀ ((toEuclideanLin (M.truncatedSVD k)).singularValues_nonneg i)
        (L.singularValues_nonneg i)).mp hsqi
    · simp only [hik, ↓reduceIte] at hsqi
      exact sq_eq_zero_iff.mp hsqi
  · have hle : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ i := not_lt.mp hi
    rw [(toEuclideanLin (M.truncatedSVD k)).singularValues_of_finrank_le hle,
      L.singularValues_of_finrank_le hle]
    split_ifs <;> rfl

/-- Characterization of the positive singular-value set `(M.truncatedSVD k).posSingularValueSet`:
`s` is a positive singular value of `M.truncatedSVD k` if and only if `0 < s` and
`(toEuclideanLin M).singularValues i = s` for some `i < k`. -/
theorem posSingularValueSet_truncatedSVD (M : Matrix m n ℝ) (k : ℕ) (s : ℝ) :
    s ∈ (M.truncatedSVD k).posSingularValueSet ↔
      0 < s ∧ ∃ i : ℕ, i < k ∧ (toEuclideanLin M).singularValues i = s := by
  rw [mem_posSingularValueSet_iff]
  refine and_congr_right fun hs ↦ ?_
  simp_rw [singularValues_truncatedSVD]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hik
    · exact ⟨i, hik, hi⟩
    · exact absurd hi.symm hs.ne'
  · rintro ⟨i, hik, hi⟩
    exact ⟨i, by simp [hik, hi]⟩

private lemma transpose_mul_self_eq_one_of_orthonormal {p : Type*} [Fintype p] {q : ℕ}
    {f : Fin q → EuclideanSpace ℝ p} (hf : Orthonormal ℝ f) :
    (Matrix.of fun i j ↦ f j i)ᵀ * (Matrix.of fun i j ↦ f j i) = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply]
  have hinner : ⟪f j₁, f j₂⟫_ℝ = if j₁ = j₂ then 1 else 0 := orthonormal_iff_ite.mp hf j₁ j₂
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hinner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

/-- **Existence of an ordered compact orthonormal SVD.** For any `M : Matrix m n ℝ` with
`r = min (Fintype.card m) (Fintype.card n)`, there exist `U : Matrix m (Fin r) ℝ`,
`V : Matrix n (Fin r) ℝ`, and `σ : Fin r → ℝ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`,
`∀ i, 0 ≤ σ i`, `Antitone σ`, `∀ i, σ i = (toEuclideanLin M).singularValues i`, and
`M = U * diagonal σ * Vᵀ`. -/
theorem exists_compact_ordered_svd (M : Matrix m n ℝ) :
    let r := min (Fintype.card m) (Fintype.card n)
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (σ : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        (∀ i, σ i = (toEuclideanLin M).singularValues i) ∧
        M = U * diagonal σ * Vᵀ := by
  classical
  let L := toEuclideanLin M
  let r := min (Fintype.card m) (Fintype.card n)
  obtain ⟨v₀, w₀, hv₀, hw₀, hL⟩ := L.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  have hr : min (Module.finrank ℝ (EuclideanSpace ℝ n))
      (Module.finrank ℝ (EuclideanSpace ℝ m)) = r := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Nat.min_comm]
  let eCast : Fin r ≃ Fin (min (Module.finrank ℝ (EuclideanSpace ℝ n))
      (Module.finrank ℝ (EuclideanSpace ℝ m))) := (finCongr hr).symm
  let v : Fin r → EuclideanSpace ℝ n := v₀ ∘ eCast
  let w : Fin r → EuclideanSpace ℝ m := w₀ ∘ eCast
  have hv : Orthonormal ℝ v := hv₀.comp eCast eCast.injective
  have hw : Orthonormal ℝ w := hw₀.comp eCast eCast.injective
  let U : Matrix m (Fin r) ℝ := Matrix.of fun i j ↦ w j i
  let V : Matrix n (Fin r) ℝ := Matrix.of fun i j ↦ v j i
  let σ : Fin r → ℝ := fun i ↦ L.singularValues i
  refine ⟨U, V, σ, transpose_mul_self_eq_one_of_orthonormal hw,
    transpose_mul_self_eq_one_of_orthonormal hv, fun i ↦ L.singularValues_nonneg i,
    fun _ _ hij ↦ L.singularValues_antitone hij, fun _ ↦ rfl, ?_⟩
  ext a b
  rw [show M a b = (L (EuclideanSpace.single b (1 : ℝ))) a by
    simp [L, toLpLin_apply, EuclideanSpace.single], hL, LinearMap.sum_apply]
  have hsum_ofLp : ∀ (f : Fin (min (Module.finrank ℝ (EuclideanSpace ℝ n))
      (Module.finrank ℝ (EuclideanSpace ℝ m))) → EuclideanSpace ℝ m),
      (∑ i, f i).ofLp a = ∑ i, (f i).ofLp a := fun f ↦ by simp
  rw [hsum_ofLp]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Equiv.sum_comp eCast (fun i ↦ L.singularValues ↑i *
    (⟪v₀ i, EuclideanSpace.single b (1 : ℝ)⟫_ℝ * (w₀ i).ofLp a)), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ⟪v₀ (eCast i), EuclideanSpace.single b (1 : ℝ)⟫_ℝ = v₀ (eCast i) b := by
    rw [PiLp.inner_apply]; simp [EuclideanSpace.single, RCLike.inner_apply]
  rw [hinner]
  simp only [U, V, σ, v, w, Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
  have hval : (eCast i : ℕ) = (i : ℕ) := rfl
  simp only [diagonal_apply, ↓reduceIte, hval]
  ring

private lemma singularValues_eq_of_ordered_svd {r : ℕ}
    {M : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hM : M = U * diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) (i : ℕ) :
    (toEuclideanLin M).singularValues i = if h : i < r then σ ⟨i, h⟩ else 0 := by
  classical
  let N := Module.finrank ℝ (EuclideanSpace ℝ n)
  have hrN : r ≤ N := by
    dsimp [N]; rw [finrank_euclideanSpace]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).rank := (Matrix.rank_one (R := ℝ) (n := Fin r)).symm
      _ = (Vᵀ * V).rank := by rw [hV]
      _ ≤ V.rank := Matrix.rank_mul_le_right Vᵀ V
      _ ≤ Fintype.card n := V.rank_le_card_height
  let vCol : Fin r → EuclideanSpace ℝ n := fun j ↦ WithLp.toLp 2 (V.col j)
  have hvCol : Orthonormal ℝ vCol := by
    refine orthonormal_iff_ite.mpr fun j₁ j₂ ↦ ?_
    have hVij := congr_fun₂ hV j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hVij
    rw [PiLp.inner_apply, ← hVij]
    simp only [vCol, RCLike.inner_apply, Matrix.transpose_apply, Matrix.col_apply]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let u0 : Fin N → EuclideanSpace ℝ n := fun j ↦ if h : (j : ℕ) < r then vCol ⟨j, h⟩ else 0
  let s0 : Set (Fin N) := {j : Fin N | (j : ℕ) < r}
  have hu0 : s0.domRestrict u0 = vCol ∘ fun j : s0 ↦ ⟨j.1, j.2⟩ := by
    funext j; simp only [Set.domRestrict_apply, u0, Function.comp_apply]
    split_ifs with h <;> [rfl; exact absurd j.2 h]
  have hs0 : Orthonormal ℝ (s0.domRestrict u0) :=
    hu0 ▸ hvCol.comp _ fun a b h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h))
  obtain ⟨e, he⟩ := hs0.exists_orthonormalBasis_extension_of_card_eq (by simp [N])
  have he_lt : ∀ j : Fin r, e (Fin.castLE hrN j) = vCol j := fun j ↦ by
    rw [he _ (j.2 : Fin.castLE hrN j ∈ s0)]; simp [u0, j.2]
  let μ : Fin N → ℝ := fun j ↦ if h : (j : ℕ) < r then σ ⟨j, h⟩ ^ 2 else 0
  have hμ : Antitone μ := fun a b hab ↦ by
    dsimp [μ]
    by_cases hb : (b : ℕ) < r
    · have ha : (a : ℕ) < r := lt_of_le_of_lt hab hb
      simp only [ha, ↓reduceDIte, hb]; exact pow_le_pow_left₀ (hσ _) (hanti hab) 2
    · simp only [hb, ↓reduceDIte]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hgram : Mᵀ * M = V * diagonal (fun j ↦ σ j ^ 2) * Vᵀ := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
    exact congrArg (fun d ↦ V * diagonal d * Vᵀ) (funext fun j ↦ (sq (σ j)).symm)
  have heig : ∀ j : Fin N,
      (LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M) (e j) = (μ j : ℝ) • e j := by
    intro j
    rw [show LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M =
        toEuclideanLin (Mᵀ * M) by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      exact (toLpLin_mul_same 2 Mᵀ M).symm, hgram]
    have hV_dot : ∀ l : Fin r, (Vᵀ *ᵥ (e j).ofLp) l = ⟪vCol l, e j⟫_ℝ := fun l ↦ by
      rw [mulVec, dotProduct, PiLp.inner_apply]; simp [vCol, RCLike.inner_apply, mul_comm]
    ext a
    rw [toLpLin_apply, ← Matrix.mulVec_mulVec]
    change ((V * diagonal (fun l ↦ σ l ^ 2)) *ᵥ (Vᵀ *ᵥ (e j).ofLp)) a = (μ j : ℝ) * (e j).ofLp a
    by_cases hj : (j : ℕ) < r
    · have hej : e j = vCol ⟨j, hj⟩ := by rw [← he_lt ⟨j, hj⟩]; congr 1
      have hVt : Vᵀ *ᵥ (e j).ofLp = Pi.single ⟨j, hj⟩ 1 := by
        ext l; rw [hV_dot, hej, orthonormal_iff_ite.mp hvCol l ⟨j, hj⟩, Pi.single_apply, eq_comm]
      rw [hVt, mulVec_single_one]
      simp only [col_apply, Matrix.mul_apply, diagonal_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp [μ, hj, hej, vCol, mul_comm]
    · have hVt : Vᵀ *ᵥ (e j).ofLp = 0 := by
        ext l; rw [hV_dot, ← he_lt l]
        have hne : Fin.castLE hrN l ≠ j := fun h ↦ hj (h ▸ l.2)
        simp [orthonormal_iff_ite.mp e.orthonormal (Fin.castLE hrN l) j, hne]
      simp [hVt, μ, hj]
  have hsq := (toEuclideanLin M).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ heig
  by_cases hi : i < r
  · have hsqi := hsq (Fin.castLE hrN ⟨i, hi⟩)
    simp only [Fin.val_castLE, μ, hi, ↓reduceDIte] at hsqi
    simp only [hi, ↓reduceDIte]
    exact (sq_eq_sq₀ ((toEuclideanLin M).singularValues_nonneg i) (hσ ⟨i, hi⟩)).mp hsqi
  · simp only [hi, ↓reduceDIte]
    by_cases hiN : i < N
    · have hsqi := hsq ⟨i, hiN⟩
      simp only [μ, hi, ↓reduceDIte] at hsqi
      exact sq_eq_zero_iff.mp hsqi
    · exact (toEuclideanLin M).singularValues_of_finrank_le (not_lt.mp hiN)

private lemma truncatedSVD_eq_self_of_singularValues_eq_zero {M : Matrix m n ℝ} {k : ℕ}
    (hk : (toEuclideanLin M).singularValues k = 0) :
    M.truncatedSVD k = M := by
  classical
  let L := toEuclideanLin M
  let v := L.rightSingularBasis
  let V := v.spanIndices {j | (j : ℕ) < k}
  refine toEuclideanLin.injective ?_
  rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply]
  refine v.toBasis.ext fun j ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  by_cases hj : (j : ℕ) < k
  · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hj)]
  · have horth : v j ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hj
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]
    have hσj : L.singularValues j = 0 :=
      le_antisymm (hk ▸ L.singularValues_antitone (not_lt.mp hj)) (L.singularValues_nonneg j)
    exact (L.apply_rightSingularBasis_eq_zero_iff.mpr hσj).symm

omit [DecidableEq n] in
private lemma pinv_svd_diagonal {r : ℕ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (d : Fin r → ℝ) :
    (U * diagonal d * Vᵀ).pinv = V * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  classical
  symm; refine IsMoorePenroseInverse.eq_pinv ?_; rw [isMoorePenroseInverse_iff]
  have hmul1 : (U * diagonal d * Vᵀ) * (V * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) =
      U * diagonal (fun i ↦ d i * (d i)⁻¹) * Uᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vᵀ V, hV, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  have hmul2 : (V * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * diagonal d * Vᵀ) =
      V * diagonal (fun i ↦ (d i)⁻¹ * d i) * Vᵀ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul1]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
    exact congrArg (fun f ↦ U * diagonal f * Vᵀ)
      (funext fun i ↦ by by_cases h : d i = 0 <;> simp [h])
  · rw [hmul2]; simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vᵀ V, hV, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
    exact congrArg (fun f ↦ V * diagonal f * Uᵀ)
      (funext fun i ↦ by by_cases h : d i = 0 <;> simp [h])
  · rw [hmul1, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · rw [hmul2, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

private lemma truncSvdTol_eq_of_real_svd {r : ℕ}
    {A : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hA : A = U * diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) (tol : ℝ) :
    A.truncSvdTol tol = U * diagonal (fun i ↦ if 0 < σ i ∧ tol ≤ σ i then σ i else 0) * Vᵀ := by
  have h := truncSvdTol_eq_of_svd (𝕜 := ℝ) (U := U) (V := V) hA hU hV hσ tol
  rw [conjTranspose_eq_transpose_of_trivial] at h
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h

/-- **Unconditional existence of a rank-and-tolerance ordered compact orthonormal SVD.** For
every `M : Matrix m n ℝ`, `k : ℕ`, and `rtol : ℝ`, with `r = min (Fintype.card m) (Fintype.card n)`,
there exist `U : Matrix m (Fin r) ℝ`, `V : Matrix n (Fin r) ℝ`, and `σ : Fin r → ℝ` with
`Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ`, `Antitone σ`, `σᵢ = (toEuclideanLin M).singularValues i`,
`M = U * diagonal σ * Vᵀ`, and closed-form diagonal formulas for `svenTruncMatrix M k rtol` and
`svenTruncPinv M k rtol`. -/
theorem exists_compact_ordered_svd_svenTrunc (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    let r := min (Fintype.card m) (Fintype.card n)
    ∃ (U : Matrix m (Fin r) ℝ) (V : Matrix n (Fin r) ℝ) (σ : Fin r → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
        (∀ i, σ i = (toEuclideanLin M).singularValues i) ∧
        M = U * diagonal σ * Vᵀ ∧
        svenTruncMatrix M k rtol =
          U * diagonal (fun i : Fin r ↦
            if (i : ℕ) < k ∧ 0 < σ i ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σ i
            then σ i else 0) * Vᵀ ∧
        svenTruncPinv M k rtol =
          V * diagonal (fun i : Fin r ↦
            if (i : ℕ) < k ∧ 0 < σ i ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σ i
            then (σ i)⁻¹ else 0) * Uᵀ := by
  classical
  let L := toEuclideanLin M
  let v := L.rightSingularBasis
  obtain ⟨w, hw⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  let r := min (Fintype.card m) (Fintype.card n)
  have hrm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := m)).symm ▸ min_le_left _ _
  have hrn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)).symm ▸ min_le_right _ _
  let U : Matrix m (Fin r) ℝ := Matrix.of fun a i ↦ w (Fin.castLE hrm i) a
  let V : Matrix n (Fin r) ℝ := Matrix.of fun b i ↦ v (Fin.castLE hrn i) b
  let σ : Fin r → ℝ := fun i ↦ L.singularValues i
  have hU : Uᵀ * U = 1 :=
    transpose_mul_self_eq_one_of_orthonormal (w.orthonormal.comp _ (Fin.castLE_injective hrm))
  have hV : Vᵀ * V = 1 :=
    transpose_mul_self_eq_one_of_orthonormal (v.orthonormal.comp _ (Fin.castLE_injective hrn))
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ L.singularValues_nonneg i
  have hanti : Antitone σ := fun _ _ hij ↦ L.singularValues_antitone hij
  have hmul_basis : ∀ (d : Fin r → ℝ) (j : Fin (Module.finrank ℝ (EuclideanSpace ℝ n))),
      toEuclideanLin (U * diagonal d * Vᵀ) (v j) =
        if hj : (j : ℕ) < r then d ⟨j, hj⟩ • w (Fin.castLE hrm ⟨j, hj⟩) else 0 := by
    intro d j
    have hV_dot : ∀ i : Fin r, (Vᵀ *ᵥ (v j).ofLp) i =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := fun i ↦ by
      rw [mulVec, dotProduct]
      simpa [V, PiLp.inner_apply, Fin.ext_iff, mul_comm, eq_comm] using
        orthonormal_iff_ite.mp v.orthonormal (Fin.castLE hrn i) j
    ext a
    rw [toLpLin_apply, ← Matrix.mulVec_mulVec]
    change ((U * diagonal d) *ᵥ (Vᵀ *ᵥ (v j).ofLp)) a = _
    by_cases hj : (j : ℕ) < r
    · have hVt : Vᵀ *ᵥ (v j).ofLp = Pi.single ⟨j, hj⟩ 1 := by
        ext i; rw [hV_dot, Pi.single_apply]
        by_cases h : i = ⟨j, hj⟩
        · subst h; simp
        · have hne : (i : ℕ) ≠ (j : ℕ) := fun heq ↦ h (Fin.ext heq)
          simp [h, hne]
      rw [hVt, mulVec_single_one]
      simp only [col_apply, Matrix.mul_apply, diagonal_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩ (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp [U, hj, mul_comm]
    · have hVt : Vᵀ *ᵥ (v j).ofLp = 0 := by
        ext i; rw [hV_dot]
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (h ▸ i.2); simp [hne]
      simp [hVt, hj]
  have hM : M = U * diagonal σ * Vᵀ := by
    refine toEuclideanLin.injective (v.toBasis.ext fun j ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hmul_basis σ j, L.apply_rightSingularBasis j]
    by_cases hj : (j : ℕ) < r
    · simp only [hj, ↓reduceDIte]
      by_cases h0 : L.singularValues j = 0
      · simp [σ, h0]
      · rw [hw j (Fin.castLE hrm ⟨j, hj⟩) rfl h0]; simp [σ]
    · simp only [hj, ↓reduceDIte]
      have hfm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
      have hfn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
      have h0 : L.singularValues j = 0 := by
        rcases min_cases (Fintype.card m) (Fintype.card n) with ⟨_, hm⟩ | ⟨_, hn⟩
        · exact L.singularValues_of_finrank_le_right (by omega)
        · exact L.singularValues_of_finrank_le (by omega)
      simp [h0]
  obtain ⟨σk, hσk_pos, hσk_neg⟩ : ∃ σk : Fin r → ℝ,
      (∀ i : Fin r, (i : ℕ) < k → σk i = σ i) ∧
      (∀ i : Fin r, ¬ ((i : ℕ) < k) → σk i = 0) :=
    ⟨fun i ↦ if (i : ℕ) < k then σ i else 0, fun i h ↦ by simp [h], fun i h ↦ by simp [h]⟩
  have hσk : ∀ i, 0 ≤ σk i := fun i ↦ by
    by_cases hik : (i : ℕ) < k
    · rw [hσk_pos i hik]; exact hσ i
    · rw [hσk_neg i hik]
  have htr : M.truncatedSVD k = U * diagonal σk * Vᵀ := by
    refine toEuclideanLin.injective (v.toBasis.ext fun j ↦ ?_)
    simp only [OrthonormalBasis.coe_toBasis]
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, hmul_basis]
    by_cases hjk : (j : ℕ) < k
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hjk)]
      have hMj := LinearMap.congr_fun (congrArg toEuclideanLin hM) (v j)
      rw [hmul_basis σ j] at hMj; rw [hMj]
      by_cases hjr : (j : ℕ) < r <;> simp [hσk_pos, hjk, hjr]
    · have horth : v j ∈ (v.spanIndices {i | (i : ℕ) < k})ᗮ :=
        (v.orthogonal_spanIndices _).symm ▸ v.mem_spanIndices_of_mem hjk
      rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr horth, map_zero]
      split_ifs with hjr <;> [simp [hσk_neg ⟨j, hjr⟩ hjk]; rfl]
  let tol := rtol * L.singularValues 0
  have hsvenM : svenTruncMatrix M k rtol =
      U * diagonal (fun i : Fin r ↦
        if (i : ℕ) < k ∧ 0 < σ i ∧ tol ≤ σ i then σ i else 0) * Vᵀ := by
    rw [svenTruncMatrix_def, truncSvdTol_eq_of_real_svd htr hU hV hσk tol]
    refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
    by_cases hik : (i : ℕ) < k <;> [simp [hσk_pos i hik, hik]; simp [hσk_neg i hik, hik]]
  have hsvenP : svenTruncPinv M k rtol =
      V * diagonal (fun i : Fin r ↦
        if (i : ℕ) < k ∧ 0 < σ i ∧ tol ≤ σ i then (σ i)⁻¹ else 0) * Uᵀ := by
    rw [svenTruncPinv_def, truncSvdPinv_eq_pinv_truncSvdTol, ← svenTruncMatrix_def, hsvenM,
      pinv_svd_diagonal hU hV]
    exact congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ by split_ifs <;> simp)
  exact ⟨U, V, σ, hU, hV, hσ, hanti, fun _ ↦ rfl, hM, hsvenM, hsvenP⟩

private lemma svenTruncMatrix_eq_truncSvdTol_of_lt {M : Matrix m n ℝ} {k : ℕ} {rtol : ℝ}
    (hk : (toEuclideanLin M).singularValues k < rtol * (toEuclideanLin M).singularValues 0) :
    svenTruncMatrix M k rtol =
      M.truncSvdTol (rtol * (toEuclideanLin M).singularValues 0) := by
  obtain ⟨U, V, σ, hU, hV, hσ, _, hσ_eq, hM, hsvenM, -⟩ :=
    exists_compact_ordered_svd_svenTrunc M k rtol
  let tol := rtol * (toEuclideanLin M).singularValues 0
  rw [hsvenM, truncSvdTol_eq_of_real_svd hM hU hV hσ tol]
  refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
  by_cases hik : (i : ℕ) < k
  · simp [hik, tol]
  · have hlt : σ i < tol :=
      lt_of_le_of_lt (hσ_eq i ▸ (toEuclideanLin M).singularValues_antitone (not_lt.mp hik)) hk
    simp [hik, not_le_of_gt hlt, tol]

/-- **Decomposition-independent rank-and-tolerance formula for `svenTruncMatrix`.** Given
an ordered compact orthonormal SVD `M = U * diagonal σ * Vᵀ` satisfying the spectral-gap or cutoff
condition at rank `k`, `svenTruncMatrix M k rtol` retains those `σᵢ` with
`(i : ℕ) < k ∧ 0 < σᵢ ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σᵢ`. -/
theorem svenTruncMatrix_eq_of_ordered_svd {r : ℕ}
    {M : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hM : M = U * diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) (k : ℕ) (rtol : ℝ)
    (hgap : (toEuclideanLin M).singularValues k = 0 ∨
      (toEuclideanLin M).singularValues k < rtol * (toEuclideanLin M).singularValues 0 ∨
      ∀ i : ℕ, i < k → (toEuclideanLin M).singularValues k < (toEuclideanLin M).singularValues i) :
    svenTruncMatrix M k rtol =
      U * diagonal (fun i : Fin r ↦
        if (i : ℕ) < k ∧ 0 < σ i ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σ i
        then σ i else 0) * Vᵀ := by
  let L := toEuclideanLin M
  let tol := rtol * L.singularValues 0
  have hσ_eq : ∀ i : Fin r, L.singularValues i = σ i := fun i ↦ by
    simpa [i.2] using singularValues_eq_of_ordered_svd hM hU hV hσ hanti i
  have h_of_eq_tol : svenTruncMatrix M k rtol = M.truncSvdTol tol →
      (∀ i : Fin r, ¬ ((i : ℕ) < k) → σ i = 0 ∨ σ i < tol) →
      svenTruncMatrix M k rtol = U * diagonal (fun i : Fin r ↦
        if (i : ℕ) < k ∧ 0 < σ i ∧ tol ≤ σ i then σ i else 0) * Vᵀ := by
    intro h_eq h_drop
    rw [h_eq, truncSvdTol_eq_of_real_svd hM hU hV hσ tol]
    refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
    by_cases hik : (i : ℕ) < k
    · simp [hik]
    · rcases h_drop i hik with h0 | hlt <;> [simp [hik, h0]; simp [hik, not_le_of_gt hlt]]
  rcases hgap with hk0 | hk_tol | hk_gap
  · refine h_of_eq_tol
      (by rw [svenTruncMatrix_def, truncatedSVD_eq_self_of_singularValues_eq_zero hk0])
      fun i hik ↦ Or.inl (le_antisymm
        (hk0 ▸ hσ_eq i ▸ L.singularValues_antitone (not_lt.mp hik)) (hσ i))
  · refine h_of_eq_tol (svenTruncMatrix_eq_truncSvdTol_of_lt hk_tol) fun i hik ↦
      Or.inr (lt_of_le_of_lt (hσ_eq i ▸ L.singularValues_antitone (not_lt.mp hik)) hk_tol)
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hlt_k : L.singularValues k < L.singularValues (k - 1) :=
        hk_gap (k - 1) (Nat.sub_lt hk_pos Nat.one_pos)
      let tolMid := (L.singularValues (k - 1) + L.singularValues k) / 2
      have hmid_le : tolMid ≤ L.singularValues (k - 1) := by dsimp [tolMid]; linarith
      have hlo : ∀ i : ℕ, i < k → tolMid ≤ L.singularValues i := fun i hi ↦
        hmid_le.trans (L.singularValues_antitone (Nat.le_pred_of_lt hi))
      have hhi : L.singularValues k < tolMid := by dsimp [tolMid]; linarith
      obtain ⟨σk, hσk_pos, hσk_neg⟩ : ∃ σk : Fin r → ℝ,
          (∀ i : Fin r, (i : ℕ) < k → σk i = σ i) ∧
          (∀ i : Fin r, ¬ ((i : ℕ) < k) → σk i = 0) :=
        ⟨fun i ↦ if (i : ℕ) < k then σ i else 0, fun i h ↦ by simp [h], fun i h ↦ by simp [h]⟩
      have hσk : ∀ i, 0 ≤ σk i := fun i ↦ by
        by_cases hik : (i : ℕ) < k
        · rw [hσk_pos i hik]; exact hσ i
        · rw [hσk_neg i hik]
      have htr_svd : M.truncatedSVD k = U * diagonal σk * Vᵀ := by
        rw [(truncSvdTol_eq_truncatedSVD M hlo hhi).symm,
          truncSvdTol_eq_of_real_svd hM hU hV hσ tolMid]
        refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
        by_cases hik : (i : ℕ) < k
        · have hpos : 0 < σ i :=
            lt_of_le_of_lt (L.singularValues_nonneg k) (hσ_eq i ▸ hk_gap i hik)
          have hle : tolMid ≤ σ i := hσ_eq i ▸ hlo i hik
          simp [hσk_pos i hik, hpos, hle]
        · have hlt : σ i < tolMid :=
            lt_of_le_of_lt (hσ_eq i ▸ L.singularValues_antitone (not_lt.mp hik)) hhi
          simp [hσk_neg i hik, not_le_of_gt hlt]
      rw [svenTruncMatrix_def, truncSvdTol_eq_of_real_svd htr_svd hU hV hσk tol]
      refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
      by_cases hik : (i : ℕ) < k
      · simp [hσk_pos i hik, hik, tol, L]
      · simp [hσk_neg i hik, hik]

/-- **Decomposition-independent rank-and-tolerance formula for `svenTruncPinv`.** Given
an ordered compact orthonormal SVD `M = U * diagonal σ * Vᵀ` satisfying the spectral-gap or cutoff
condition at rank `k`, `svenTruncPinv M k rtol` inverts those `σᵢ` with
`(i : ℕ) < k ∧ 0 < σᵢ ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σᵢ`. -/
theorem svenTruncPinv_eq_of_ordered_svd {r : ℕ}
    {M : Matrix m n ℝ} {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {σ : Fin r → ℝ}
    (hM : M = U * diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hanti : Antitone σ) (k : ℕ) (rtol : ℝ)
    (hgap : (toEuclideanLin M).singularValues k = 0 ∨
      (toEuclideanLin M).singularValues k < rtol * (toEuclideanLin M).singularValues 0 ∨
      ∀ i : ℕ, i < k → (toEuclideanLin M).singularValues k < (toEuclideanLin M).singularValues i) :
    svenTruncPinv M k rtol =
      V * diagonal (fun i : Fin r ↦
        if (i : ℕ) < k ∧ 0 < σ i ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σ i
        then (σ i)⁻¹ else 0) * Uᵀ := by
  rw [svenTruncPinv_def, truncSvdPinv_eq_pinv_truncSvdTol, ← svenTruncMatrix_def,
    svenTruncMatrix_eq_of_ordered_svd hM hU hV hσ hanti k rtol hgap, pinv_svd_diagonal hU hV]
  refine congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ ?_)
  split_ifs <;> simp

end SVDSpectrum

/-! ### 3. Moore–Penrose equations, projector symmetry, optimality, stability, and `pinv` -/

section AlgebraicAndOptimality

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Moore–Penrose characterization of `svenTruncPinv`.** `svenTruncPinv M k rtol` is the
Moore–Penrose `{1,2,3,4}`-inverse of `svenTruncMatrix M k rtol`. -/
theorem isMoorePenroseInverse_svenTruncMatrix_svenTruncPinv
    (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    (svenTruncMatrix M k rtol).IsMoorePenroseInverse (svenTruncPinv M k rtol) := by
  rw [svenTruncMatrix_def, svenTruncPinv_def]
  exact isMoorePenroseInverse_truncSvdTol_truncSvdPinv _ _

/-- `svenTruncPinv M k rtol` equals `(svenTruncMatrix M k rtol).pinv`. -/
theorem svenTruncPinv_eq_pinv_svenTruncMatrix (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    svenTruncPinv M k rtol = (svenTruncMatrix M k rtol).pinv := by
  rw [svenTruncMatrix_def, svenTruncPinv_def]; exact truncSvdPinv_eq_pinv_truncSvdTol _ _

/-- **Outer-inverse relation against `M`.**
`svenTruncPinv M k rtol * M * svenTruncPinv M k rtol = svenTruncPinv M k rtol`. -/
theorem svenTruncPinv_mul_self_mul_svenTruncPinv (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    svenTruncPinv M k rtol * M * svenTruncPinv M k rtol = svenTruncPinv M k rtol := by
  obtain ⟨U, V, σ, hU, hV, _, _, _, hM, _, hsvenP⟩ :=
    exists_compact_ordered_svd_svenTrunc M k rtol
  rw [hsvenP]; conv_lhs => enter [1, 2]; rw [hM]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one, Matrix.mul_assoc _ Vᵀ V, hV, Matrix.mul_one,
    Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal,
    Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  refine congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ ?_)
  split_ifs with h <;> [simp [h.2.1.ne']; simp]

/-- **Left projector equivalence.**
`M * svenTruncPinv M k rtol = svenTruncMatrix M k rtol * svenTruncPinv M k rtol`. -/
theorem mul_svenTruncPinv_eq (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    M * svenTruncPinv M k rtol = svenTruncMatrix M k rtol * svenTruncPinv M k rtol := by
  obtain ⟨U, V, σ, _, hV, _, _, _, hM, hsvenM, hsvenP⟩ :=
    exists_compact_ordered_svd_svenTrunc M k rtol
  rw [hsvenM, hsvenP]; conv_lhs => enter [1]; rw [hM]
  simp only [← Matrix.mul_assoc]
  simp_rw [Matrix.mul_assoc _ Vᵀ V, hV, Matrix.mul_one]
  rw [Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal,
    Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  refine congrArg (fun d ↦ U * diagonal d * Uᵀ) (funext fun i ↦ ?_)
  split_ifs <;> simp

/-- **Symmetry of the range projector `M * svenTruncPinv M k rtol`.** -/
theorem isSymm_mul_svenTruncPinv (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    (M * svenTruncPinv M k rtol).IsSymm := by
  rw [mul_svenTruncPinv_eq]
  have hH := (isMoorePenroseInverse_svenTruncMatrix_svenTruncPinv M k rtol).isHermitian_mul_left
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hH

/-- **Symmetry of the parameter-space projector `svenTruncPinv M k rtol * M`.** -/
theorem isSymm_svenTruncPinv_mul (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    (svenTruncPinv M k rtol * M).IsSymm := by
  obtain ⟨U, V, σ, hU, _, _, _, _, hM, _, hsvenP⟩ :=
    exists_compact_ordered_svd_svenTrunc M k rtol
  have hmul : svenTruncPinv M k rtol * M =
      V * diagonal (fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
        (if (i : ℕ) < k ∧ 0 < σ i ∧ rtol * (toEuclideanLin M).singularValues 0 ≤ σ i
          then (σ i)⁻¹ else 0) * σ i) * Vᵀ := by
    rw [hsvenP]; conv_lhs => enter [2]; rw [hM]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Uᵀ U, hU, Matrix.mul_one,
      Matrix.mul_assoc _ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  rw [hmul, IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- **Least-squares optimality of `svenTruncPinv`.**
`(svenTruncPinv M k rtol).toEuclideanLin b` is a least-squares solution to
`(svenTruncMatrix M k rtol).toEuclideanLin x = b`. -/
theorem isLeastSquaresSol_svenTruncPinv [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ)
    (b : EuclideanSpace ℝ m) :
    (svenTruncMatrix M k rtol).IsLeastSquaresSol b
      ((svenTruncPinv M k rtol).toEuclideanLin b) := by
  rw [svenTruncMatrix_def, svenTruncPinv_def]; exact isLeastSquaresSol_truncSvdPinv _ _ b

/-- **Unique minimum-norm least-squares solution for `svenTruncMatrix`.** For every
`b : EuclideanSpace ℝ m`, `(svenTruncMatrix M k rtol).toEuclideanLin x = b` has a unique
minimum-norm least-squares solution. -/
theorem existsUnique_isLeastSquaresSol_svenTruncMatrix (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ)
    (b : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n,
      (svenTruncMatrix M k rtol).IsLeastSquaresSol b x ∧
        ∀ y : EuclideanSpace ℝ n, (svenTruncMatrix M k rtol).IsLeastSquaresSol b y → ‖x‖ ≤ ‖y‖ := by
  rw [svenTruncMatrix_def]; exact existsUnique_isLeastSquaresSol_truncSvdTol _ _ b

/-- **Least-squares optimality of the Sven update direction.** For `η ≠ 0`,
`η⁻¹ • (svenUpdate M k rtol η θ R - θ)` solves the least-squares problem for
`svenTruncMatrix M k rtol` with right-hand side `-R`. -/
theorem isLeastSquaresSol_svenUpdate_sub [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ)
    {η : ℝ} (hη : η ≠ 0) (θ : EuclideanSpace ℝ n) (R : EuclideanSpace ℝ m) :
    (svenTruncMatrix M k rtol).IsLeastSquaresSol (-R)
      (η⁻¹ • (svenUpdate M k rtol η θ R - θ)) := by
  rw [show η⁻¹ • (svenUpdate M k rtol η θ R - θ) = (svenTruncPinv M k rtol).toEuclideanLin (-R) by
    rw [svenUpdate_def, sub_sub_cancel_left, smul_neg, smul_smul, inv_mul_cancel₀ hη, one_smul,
      map_neg]]
  exact isLeastSquaresSol_svenTruncPinv M k rtol (-R)

/-- **Rank bound for `svenTruncMatrix`.** `(svenTruncMatrix M k rtol).rank ≤ k`. -/
theorem rank_svenTruncMatrix_le (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    (svenTruncMatrix M k rtol).rank ≤ k := by
  rw [svenTruncMatrix_def, truncSvdTol_def]
  exact (Matrix.rank_mul_le_left _ _).trans (M.rank_truncatedSVD_le k)

/-- **Rank bound for `svenTruncPinv`.** `(svenTruncPinv M k rtol).rank ≤ k`. -/
theorem rank_svenTruncPinv_le (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    (svenTruncPinv M k rtol).rank ≤ k := by
  rw [svenTruncPinv_eq_pinv_svenTruncMatrix, rank_pinv]; exact rank_svenTruncMatrix_le M k rtol

open scoped Matrix.Norms.L2Operator in
/-- **Spectral operator-norm stability bound for `svenTruncPinv`.** When
`0 < rtol * (toEuclideanLin M).singularValues 0`,
`‖svenTruncPinv M k rtol‖ ≤ (rtol * (toEuclideanLin M).singularValues 0)⁻¹`. -/
theorem l2_opNorm_svenTruncPinv_le [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ)
    (htol : 0 < rtol * (toEuclideanLin M).singularValues 0) :
    ‖svenTruncPinv M k rtol‖ ≤ (rtol * (toEuclideanLin M).singularValues 0)⁻¹ := by
  rw [svenTruncPinv_def]; exact l2_opNorm_truncSvdPinv_le (M.truncatedSVD k) htol

open scoped Matrix.Norms.L2Operator in
/-- **Spectral approximation error bound for `svenTruncMatrix`.**
`‖M - svenTruncMatrix M k rtol‖` is at most
`(toEuclideanLin M).singularValues k + max (rtol * (toEuclideanLin M).singularValues 0) 0`. -/
theorem l2_opNorm_sub_svenTruncMatrix_le (M : Matrix m n ℝ) (k : ℕ) (rtol : ℝ) :
    ‖M - svenTruncMatrix M k rtol‖ ≤
      (toEuclideanLin M).singularValues k +
        max (rtol * (toEuclideanLin M).singularValues 0) 0 := by
  rw [← sub_add_sub_cancel M (M.truncatedSVD k) (svenTruncMatrix M k rtol)]
  refine (norm_add_le _ _).trans (add_le_add (l2_opNorm_sub_truncatedSVD M k).le ?_)
  rw [svenTruncMatrix_def]; exact l2_opNorm_sub_truncSvdTol_le (M.truncatedSVD k) _

/-- **Step-size stability bound for `svenUpdate`.** When
`0 < rtol * (toEuclideanLin M).singularValues 0`,
`‖svenUpdate M k rtol η θ R - θ‖ ≤ |η| * (rtol * (toEuclideanLin M).singularValues 0)⁻¹ * ‖R‖`. -/
theorem norm_svenUpdate_sub_le [DecidableEq m] (M : Matrix m n ℝ) (k : ℕ) (rtol η : ℝ)
    (htol : 0 < rtol * (toEuclideanLin M).singularValues 0)
    (θ : EuclideanSpace ℝ n) (R : EuclideanSpace ℝ m) :
    ‖svenUpdate M k rtol η θ R - θ‖ ≤
      |η| * (rtol * (toEuclideanLin M).singularValues 0)⁻¹ * ‖R‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [svenUpdate_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  have hmat : ‖(svenTruncPinv M k rtol).toEuclideanLin R‖ ≤ ‖svenTruncPinv M k rtol‖ * ‖R‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (svenTruncPinv M k rtol)).le_opNorm R
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hmat.trans (mul_le_mul_of_nonneg_right (l2_opNorm_svenTruncPinv_le M k rtol htol)
      (norm_nonneg R)))
    (abs_nonneg η)

/-- When `M.rank ≤ k`, `M.truncatedSVD k = M`. -/
theorem truncatedSVD_eq_self_of_rank_le {M : Matrix m n ℝ} {k : ℕ} (hk : M.rank ≤ k) :
    M.truncatedSVD k = M := by
  refine truncatedSVD_eq_self_of_singularValues_eq_zero ?_
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range, ← rank_eq_finrank_range_toEuclideanLin]
  exact hk

/-- **Exact Jacobian recovery.** When `M.rank ≤ k` and `rtol * (toEuclideanLin M).singularValues 0`
lies at or below every positive singular value of `M`, `svenTruncMatrix M k rtol = M`. -/
theorem svenTruncMatrix_eq_self_of_rank_le {M : Matrix m n ℝ} {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet, rtol * (toEuclideanLin M).singularValues 0 ≤ s) :
    svenTruncMatrix M k rtol = M := by
  rw [svenTruncMatrix_def, truncatedSVD_eq_self_of_rank_le hk]
  exact truncSvdTol_eq_self_of_forall_ge hrtol

/-- **Exact Moore–Penrose pseudoinverse recovery.** When `M.rank ≤ k` and
`rtol * (toEuclideanLin M).singularValues 0` lies at or below every positive singular value of `M`,
`svenTruncPinv M k rtol = M.pinv`. -/
theorem svenTruncPinv_eq_pinv_of_rank_le {M : Matrix m n ℝ} {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k)
    (hrtol : ∀ s ∈ M.posSingularValueSet, rtol * (toEuclideanLin M).singularValues 0 ≤ s) :
    svenTruncPinv M k rtol = M.pinv := by
  rw [svenTruncPinv_eq_pinv_svenTruncMatrix, svenTruncMatrix_eq_self_of_rank_le hk hrtol]

/-- Exact Jacobian recovery for `rtol ≤ 0` when `M.rank ≤ k`. -/
theorem svenTruncMatrix_eq_self_of_rank_le_of_nonpos {M : Matrix m n ℝ} {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) :
    svenTruncMatrix M k rtol = M := by
  rw [svenTruncMatrix_of_nonpos_rtol M k hrtol, truncatedSVD_eq_self_of_rank_le hk]

/-- Exact Moore–Penrose pseudoinverse recovery for `rtol ≤ 0` when `M.rank ≤ k`. -/
theorem svenTruncPinv_eq_pinv_of_rank_le_of_nonpos {M : Matrix m n ℝ} {k : ℕ} {rtol : ℝ}
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) :
    svenTruncPinv M k rtol = M.pinv := by
  rw [svenTruncPinv_of_nonpos_rtol M k hrtol, truncatedSVD_eq_self_of_rank_le hk]

end AlgebraicAndOptimality

/-! ### 4. Non-degenerate rectangular witnesses (`Fin 3 × Fin 2` and `Fin 2 × Fin 3`) -/

section RectangularWitnesses

private lemma two_one_svd_eval {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {U : Matrix m (Fin 2) ℝ} {V : Matrix n (Fin 2) ℝ}
    (hM : M = U * diagonal (![2, 1] : Fin 2 → ℝ) * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (toEuclideanLin M).singularValues 0 = 2 ∧
      (toEuclideanLin M).singularValues 1 = 1 ∧
      (toEuclideanLin M).singularValues 2 = 0 ∧
      svenTruncMatrix M 1 (1 / 4) = U * diagonal (![2, 0] : Fin 2 → ℝ) * Vᵀ ∧
      svenTruncPinv M 1 (1 / 4) = V * diagonal (![2⁻¹, 0] : Fin 2 → ℝ) * Uᵀ ∧
      svenTruncMatrix M 2 (3 / 4) = U * diagonal (![2, 0] : Fin 2 → ℝ) * Vᵀ ∧
      svenTruncPinv M 2 (3 / 4) = V * diagonal (![2⁻¹, 0] : Fin 2 → ℝ) * Uᵀ ∧
      svenTruncMatrix M 2 (1 / 4) = M ∧
      svenTruncPinv M 2 (1 / 4) = V * diagonal (![2⁻¹, 1] : Fin 2 → ℝ) * Uᵀ := by
  have hσ : ∀ i : Fin 2, 0 ≤ (![2, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hanti : Antitone (![2, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  have hs := singularValues_eq_of_ordered_svd hM hU hV hσ hanti
  have hs0 : (toEuclideanLin M).singularValues 0 = 2 := by simpa using hs 0
  have hs1 : (toEuclideanLin M).singularValues 1 = 1 := by simpa using hs 1
  have hs2 : (toEuclideanLin M).singularValues 2 = 0 := by simpa using hs 2
  have hgap1 : ∀ i : ℕ, i < 1 →
      (toEuclideanLin M).singularValues 1 < (toEuclideanLin M).singularValues i := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    linarith
  refine ⟨hs0, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [svenTruncMatrix_eq_of_ordered_svd hM hU hV hσ hanti 1 (1 / 4) (Or.inr (Or.inr hgap1))]
    refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
    fin_cases i
    · simp [hs0]; norm_num
    · simp
  · rw [svenTruncPinv_eq_of_ordered_svd hM hU hV hσ hanti 1 (1 / 4) (Or.inr (Or.inr hgap1))]
    refine congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ ?_)
    fin_cases i
    · simp [hs0]; norm_num
    · simp
  · rw [svenTruncMatrix_eq_of_ordered_svd hM hU hV hσ hanti 2 (3 / 4) (Or.inl hs2)]
    refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
    fin_cases i <;> (simp [hs0]; norm_num)
  · rw [svenTruncPinv_eq_of_ordered_svd hM hU hV hσ hanti 2 (3 / 4) (Or.inl hs2)]
    refine congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ ?_)
    fin_cases i <;> (simp [hs0]; norm_num)
  · have hdiag : svenTruncMatrix M 2 (1 / 4) = U * diagonal (![2, 1] : Fin 2 → ℝ) * Vᵀ := by
      rw [svenTruncMatrix_eq_of_ordered_svd hM hU hV hσ hanti 2 (1 / 4) (Or.inl hs2)]
      refine congrArg (fun d ↦ U * diagonal d * Vᵀ) (funext fun i ↦ ?_)
      fin_cases i <;> (simp [hs0]; norm_num)
    exact hdiag.trans hM.symm
  · rw [svenTruncPinv_eq_of_ordered_svd hM hU hV hσ hanti 2 (1 / 4) (Or.inl hs2)]
    refine congrArg (fun d ↦ V * diagonal d * Uᵀ) (funext fun i ↦ ?_)
    fin_cases i <;> (simp [hs0]; norm_num)

/-- **Tall rectangular witness (`Fin 3 × Fin 2`).** For `M = !![2, 0; 0, 1; 0, 0]`, Sven's
truncation separates rank-`1` truncation (`k = 1`, `rtol = 1 / 4`), relative-tolerance filtering
(`k = 2`, `rtol = 3 / 4`), and exact `M.pinv` recovery (`k = 2`, `rtol = 1 / 4`). -/
theorem svenTrunc_witness_fin_three_two :
    let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    M.pinv = Matrix.of ![![2⁻¹, 0, 0], ![0, 1, 0]] ∧
      svenTruncMatrix M 1 (1 / 4) = Matrix.of ![![2, 0], ![0, 0], ![0, 0]] ∧
      svenTruncPinv M 1 (1 / 4) = Matrix.of ![![2⁻¹, 0, 0], ![0, 0, 0]] ∧
      svenTruncPinv M 1 (1 / 4) ≠ M.pinv ∧
      svenTruncMatrix M 2 (3 / 4) = Matrix.of ![![2, 0], ![0, 0], ![0, 0]] ∧
      svenTruncPinv M 2 (3 / 4) = Matrix.of ![![2⁻¹, 0, 0], ![0, 0, 0]] ∧
      svenTruncMatrix M 2 (1 / 4) = M ∧
      svenTruncPinv M 2 (1 / 4) = M.pinv := by
  intro M
  let U : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : Vᵀ * V = 1 := by simp [V]
  have h1 : ∀ d : Fin 2 → ℝ, U * diagonal d * Vᵀ = Matrix.of ![![d 0, 0], ![0, d 1], ![0, 0]] :=
    fun d ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]
  have h2 : ∀ d : Fin 2 → ℝ,
      V * diagonal d * Uᵀ = Matrix.of ![![d 0, 0, 0], ![0, d 1, 0]] := fun d ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : M = U * diagonal (![2, 1] : Fin 2 → ℝ) * Vᵀ := (h1 ![2, 1]).symm
  have hpinv : M.pinv = Matrix.of ![![2⁻¹, 0, 0], ![0, 1, 0]] := by
    rw [hM, pinv_svd_diagonal hU hV, h2]; simp
  obtain ⟨_, _, _, hm1, hp1, hm2, hp2, hm3, hp3⟩ := two_one_svd_eval hM hU hV
  refine ⟨hpinv, by rw [hm1, h1]; rfl, by rw [hp1, h2]; rfl, ?_, by rw [hm2, h1]; rfl,
    by rw [hp2, h2]; rfl, hm3, by rw [hp3, hpinv, h2]; simp⟩
  rw [hp1, h2, hpinv]; intro h; have h11 := congr_fun₂ h 1 1; simp at h11

/-- **Wide rectangular witness (`Fin 2 × Fin 3`).** For `M = !![2, 0, 0; 0, 1, 0]`, Sven's
truncation separates rank-`1` truncation (`k = 1`, `rtol = 1 / 4`), relative-tolerance filtering
(`k = 2`, `rtol = 3 / 4`), and exact `M.pinv` recovery (`k = 2`, `rtol = 1 / 4`). -/
theorem svenTrunc_witness_fin_two_three :
    let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]
    M.pinv = Matrix.of ![![2⁻¹, 0], ![0, 1], ![0, 0]] ∧
      svenTruncMatrix M 1 (1 / 4) = Matrix.of ![![2, 0, 0], ![0, 0, 0]] ∧
      svenTruncPinv M 1 (1 / 4) = Matrix.of ![![2⁻¹, 0], ![0, 0], ![0, 0]] ∧
      svenTruncPinv M 1 (1 / 4) ≠ M.pinv ∧
      svenTruncMatrix M 2 (3 / 4) = Matrix.of ![![2, 0, 0], ![0, 0, 0]] ∧
      svenTruncPinv M 2 (3 / 4) = Matrix.of ![![2⁻¹, 0], ![0, 0], ![0, 0]] ∧
      svenTruncMatrix M 2 (1 / 4) = M ∧
      svenTruncPinv M 2 (1 / 4) = M.pinv := by
  intro M
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  have hU : Uᵀ * U = 1 := by simp [U]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : ∀ d : Fin 2 → ℝ,
      U * diagonal d * Vᵀ = Matrix.of ![![d 0, 0, 0], ![0, d 1, 0]] := fun d ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : ∀ d : Fin 2 → ℝ, V * diagonal d * Uᵀ = Matrix.of ![![d 0, 0], ![0, d 1], ![0, 0]] :=
    fun d ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal]
  have hM : M = U * diagonal (![2, 1] : Fin 2 → ℝ) * Vᵀ := (h1 ![2, 1]).symm
  have hpinv : M.pinv = Matrix.of ![![2⁻¹, 0], ![0, 1], ![0, 0]] := by
    rw [hM, pinv_svd_diagonal hU hV, h2]; simp
  obtain ⟨_, _, _, hm1, hp1, hm2, hp2, hm3, hp3⟩ := two_one_svd_eval hM hU hV
  refine ⟨hpinv, by rw [hm1, h1]; rfl, by rw [hp1, h2]; rfl, ?_, by rw [hm2, h1]; rfl,
    by rw [hp2, h2]; rfl, hm3, by rw [hp3, hpinv, h2]; simp⟩
  rw [hp1, h2, hpinv]; intro h; have h11 := congr_fun₂ h 1 1; simp at h11

end RectangularWitnesses

end Papers.arxiv_2604_01279
