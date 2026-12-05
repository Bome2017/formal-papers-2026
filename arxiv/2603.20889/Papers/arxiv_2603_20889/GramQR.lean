module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Thies, Melven Röhrig-Zöllner,
   "Implementation of QR factorization of tall and very skinny matrices on current GPUs",
   arXiv:2603.20889 (v1), https://arxiv.org/abs/2603.20889v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Gramian-Based Tall-and-Skinny QR Factorizations (Q-less CholQR2, SVQB2, and Least Squares)

This module formalizes the Gramian-based tall-and-skinny QR algorithms and linear-algebraic
identities from Sections 1–3 of Jonas Thies and Melven Röhrig-Zöllner,
*Implementation of QR factorization of tall and very skinny matrices on current GPUs*
(`arXiv:2603.20889v1`), working over standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Q-less QR characterization, rank deficiency, least squares, and SVQB-to-QZ/SVD**:
   - `IsQlessQRFactor` and `isQlessQRFactor_iff_transpose_mul_self_eq`, proving that for `n ≤ m`,
     an upper-triangular `R : Matrix (Fin n) (Fin n) ℝ` is a Q-less QR factor of
     `X : Matrix (Fin m) (Fin n) ℝ` if and only if `Xᵀ * X = Rᵀ * R`, and when `R` is invertible
     the orthonormal factor `Q = X * R⁻¹` is uniquely determined.
   - `exists_diag_eq_zero_of_rank_lt`, proving that when `X = Q * R` with `Q.IsUnitaryCols`,
     `R.IsUpperTriangular`, and `X.rank < n`, `R` has at least one zero diagonal entry.
   - `leastSquares_of_augmented_qr`, proving the Pythagorean residual decomposition and single-pass
     least-squares solution via the Q-less QR factorization of the augmented matrix `[A | b]`.
   - `svqb_to_qz_and_svd`, converting an SVQB factorization `X * B = Q` (`Qᵀ * Q = 1`,
     `IsUnit B.det`) into the QZ factorization `X = Q * B⁻¹` and thin singular value decomposition
     `X = (Q * U₁) * diagonal σ * U₂ᵀ`.
2. **Gram condition-number squaring and full-column-rank equivalence**:
   - `gram_l2CondNumber_eq_sq` and `gram_l2CondNumber_eq_sq_of_rank_eq`, establishing
     `(Xᵀ * X).l2CondNumber = X.l2CondNumber ^ 2` for square `X` and
     `(Xᵀ * X).l2CondNumber = (‖X‖ * ‖X.pinv‖) ^ 2` for full-column-rank tall-and-skinny `X`.
   - `posDef_transpose_mul_self_iff_rank_eq`, proving `(Xᵀ * X).PosDef ↔ X.rank = n`.
3. **Algorithm 1: Q-less Cholesky-QR2 (`cholQR1R`, `cholQR2Step`, `cholQR2R`)**:
   - Well-posedness of Pass 2 (`posDef_second_gram_of_isUnit`), upper-triangularity and diagonal
     positivity (`cholQR2R_isUpperTriangular`, `cholQR2R_diag_pos`, `cholQR2R_isUnit`), exact
     orthonormality of `X * R⁻¹` (`cholQR2R_orthonormal_cols`), two-pass stabilization from any
     invertible upper-triangular Pass-1 factor (`cholQR2Step_twoPass_correct`), and exact-arithmetic
     coincidence with single-pass Cholesky-QR (`cholQR2R_eq_cholQR1R`).
4. **SVQB, SVQB2, and truncated rank-deficient SVQB (`svqbFactor`, `svqb2Factor`,
   `svqbTruncatedFactor`)**:
   - Single-pass Gram whitening (`svqbFactor_transpose_mul_mul`), two-pass SVQB2 factorization
     (`svqb2Factor_orthonormal_cols`, `svqb2Factor_isUnit_det`, `svqb2Factor_eq_mul_inv`), and
     thresholded spectral truncation (`svqbTruncatedFactor_transpose_mul_mul`).
5. **Non-vacuity witnesses**:
   - Explicit `Fin 4 × Fin 2` witnesses for `cholQR2R`, `svqb2Factor`,
     `exists_diag_eq_zero_of_rank_lt`, and `svqbTruncatedFactor`.

## Main declarations

- `Papers.arxiv_2603_20889.IsQlessQRFactor`,
  `Papers.arxiv_2603_20889.isQlessQRFactor_iff_transpose_mul_self_eq`,
  `Papers.arxiv_2603_20889.exists_diag_eq_zero_of_rank_lt`,
  `Papers.arxiv_2603_20889.leastSquares_of_augmented_qr`,
  `Papers.arxiv_2603_20889.svqb_to_qz_and_svd`.
- `Papers.arxiv_2603_20889.gram_l2CondNumber_eq_sq`,
  `Papers.arxiv_2603_20889.gram_l2CondNumber_eq_sq_of_rank_eq`,
  `Papers.arxiv_2603_20889.posDef_transpose_mul_self_iff_rank_eq`.
- `Papers.arxiv_2603_20889.cholQR1R`, `Papers.arxiv_2603_20889.cholQR2Step`,
  `Papers.arxiv_2603_20889.posDef_second_gram_of_isUnit`,
  `Papers.arxiv_2603_20889.cholQR2R`, `Papers.arxiv_2603_20889.cholQR2R_orthonormal_cols`,
  `Papers.arxiv_2603_20889.cholQR2Step_twoPass_correct`,
  `Papers.arxiv_2603_20889.cholQR2R_eq_cholQR1R`.
- `Papers.arxiv_2603_20889.svqbFactor`, `Papers.arxiv_2603_20889.svqbFactor_transpose_mul_mul`,
  `Papers.arxiv_2603_20889.svqb2Factor`, `Papers.arxiv_2603_20889.svqb2Factor_orthonormal_cols`,
  `Papers.arxiv_2603_20889.svqbTruncatedFactor`,
  `Papers.arxiv_2603_20889.svqbTruncatedFactor_transpose_mul_mul`.

## Source correspondence

- `introduction_EP.tex` (lines 6–13, 22):
  `IsQlessQRFactor`, `isQlessQRFactor_iff_transpose_mul_self_eq`, `eq_mul_inv_of_isQlessQRFactor`,
  `exists_diag_eq_zero_of_rank_lt`, `leastSquares_of_augmented_qr`, `svqb_to_qz_and_svd`.
- `related_work_EP.tex` (line 27) and
  `methodology_EP.tex` (line 22):
  `gram_l2CondNumber_eq_sq`, `gram_l2CondNumber_eq_sq_of_rank_eq`,
  `posDef_transpose_mul_self_iff_rank_eq`.
- `methodology_EP.tex` (lines 24–40, Algorithm 1):
  `cholQR1R`, `cholQR2Step`, `posDef_second_gram_of_isUnit`, `cholQR2R`,
  `cholQR2R_isUpperTriangular`, `cholQR2R_diag_pos`, `cholQR2R_isUnit`,
  `cholQR2R_orthonormal_cols`, `cholQR2Step_twoPass_correct`, `cholQR2R_eq_cholQR1R`.
- `methodology_EP.tex` (lines 52–58):
  `svqbFactor`, `svqbFactor_transpose_mul_mul`, `svqb2Factor`,
  `svqb2Factor_orthonormal_cols`, `svqb2Factor_isUnit_det`, `svqb2Factor_eq_mul_inv`,
  `svqbTruncatedFactor`, `svqbTruncatedFactor_transpose_mul_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

namespace Papers.arxiv_2603_20889

/-! ### 1. Q-less QR Factorization, Rank Deficiency, Least Squares, and SVQB-to-QZ/SVD -/

section QlessQR

/-- A square upper-triangular matrix `R : Matrix (Fin n) (Fin n) ℝ` is a *Q-less QR factor*
of `X : Matrix (Fin m) (Fin n) ℝ` if `R` is upper triangular and there exists a matrix
`Q : Matrix (Fin m) (Fin n) ℝ` with orthonormal columns (`Qᵀ * Q = 1`) such that `X = Q * R`. -/
def IsQlessQRFactor {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  R.IsUpperTriangular ∧ ∃ Q : Matrix (Fin m) (Fin n) ℝ, Q.IsUnitaryCols ∧ X = Q * R

/-- Definitional unfolding of `IsQlessQRFactor`. -/
theorem isQlessQRFactor_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    IsQlessQRFactor X R ↔
      R.IsUpperTriangular ∧ ∃ Q : Matrix (Fin m) (Fin n) ℝ, Q.IsUnitaryCols ∧ X = Q * R :=
  Iff.rfl

/-- Simplification characterization of `IsQlessQRFactor`. -/
@[simp, grind =]
theorem isQlessQRFactor_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} :
    IsQlessQRFactor X R ↔
      R.IsUpperTriangular ∧ ∃ Q : Matrix (Fin m) (Fin n) ℝ, Q.IsUnitaryCols ∧ X = Q * R :=
  Iff.rfl

/-- Helper: if `Q : Matrix (Fin m) (Fin n) ℝ` satisfies `Q.IsUnitaryCols`, then `Qᵀ * Q = 1`. -/
private lemma transpose_mul_self_of_isUnitaryCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

/-- Helper: Euclidean squared norm `∑ i, (A *ᵥ x) i ^ 2` equals `x ⬝ᵥ ((Aᵀ * A) *ᵥ x)`. -/
private lemma sum_mulVec_sq_eq_dotProduct_transpose_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin m, (A *ᵥ x) i ^ 2) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  simp only [sq, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Helper: orthogonal projection onto `Mᗮ` vanishes on any vector `v ∈ M`. -/
private lemma starProjection_orthogonal_eq_zero_of_mem {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Submodule ℝ E) {v : E} (hv : v ∈ M) : Mᗮ.starProjection v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  have h1 : ⟪v, Mᗮ.starProjection v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hv (Submodule.starProjection_apply_mem Mᗮ v)
  have h2 : ⟪Mᗮ.starProjection v, v - Mᗮ.starProjection v⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem Mᗮ v) (Submodule.sub_starProjection_mem_orthogonal v)
  rw [inner_sub_right, real_inner_comm] at h2
  linarith

/-- Helper: any two square real matrices `R₀, R : Matrix (Fin n) (Fin n) ℝ` with the same Gram
matrix `R₀ᵀ * R₀ = Rᵀ * R` are related by an orthogonal matrix `M` (`Mᵀ * M = 1` and
`M * R = R₀`). -/
private lemma exists_orthogonal_mul_eq_of_transpose_mul_self_eq {n : ℕ}
    {R₀ R : Matrix (Fin n) (Fin n) ℝ} (hgram : R₀ᵀ * R₀ = Rᵀ * R) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ * M = 1 ∧ M * R = R₀ := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let f : E →ₗ[ℝ] E := R.toEuclideanLin
  let g : E →ₗ[ℝ] E := R₀.toEuclideanLin
  have hnorm_eq : ∀ x : E, ‖g x‖ = ‖f x‖ := fun x ↦ by
    have hsq : ‖g x‖ ^ 2 = ‖f x‖ ^ 2 := by
      have h1 : ‖g x‖ ^ 2 = x.ofLp ⬝ᵥ ((R₀ᵀ * R₀) *ᵥ x.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        have hg_entry : ∀ i : Fin n, ‖(g x).ofLp i‖ ^ 2 = (R₀ *ᵥ x.ofLp) i ^ 2 := fun i ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          rfl
        simp_rw [hg_entry]
        exact sum_mulVec_sq_eq_dotProduct_transpose_mul R₀ x.ofLp
      have h2 : ‖f x‖ ^ 2 = x.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ x.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        have hf_entry : ∀ i : Fin n, ‖(f x).ofLp i‖ ^ 2 = (R *ᵥ x.ofLp) i ^ 2 := fun i ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          rfl
        simp_rw [hf_entry]
        exact sum_mulVec_sq_eq_dotProduct_transpose_mul R x.ofLp
      rw [h1, h2, hgram]
    nlinarith [norm_nonneg (g x), norm_nonneg (f x)]
  let K : Submodule ℝ E := LinearMap.ker f
  have hker_eq : LinearMap.ker g = K := by
    ext x
    simp only [LinearMap.mem_ker, K]
    rw [← norm_eq_zero, hnorm_eq, norm_eq_zero]
  let S : Submodule ℝ E := Kᗮ
  have hf_inj : Function.Injective (f.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hxS⟩ hx0
    have hxK : x ∈ K := LinearMap.mem_ker.mpr hx0
    have hx0' : x = 0 := Submodule.disjoint_def.mp K.orthogonal_disjoint x hxK hxS
    exact Subtype.ext hx0'
  have hg_inj : Function.Injective (g.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, hxS⟩ hx0
    have hxK : x ∈ K := hker_eq ▸ LinearMap.mem_ker.mpr hx0
    have hx0' : x = 0 := Submodule.disjoint_def.mp K.orthogonal_disjoint x hxK hxS
    exact Subtype.ext hx0'
  let eF : S ≃ₗ[ℝ] LinearMap.range f :=
    (LinearEquiv.ofInjective (f.domRestrict S) hf_inj).trans
      (LinearEquiv.ofEq _ _ (by
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, exists_prop]
        refine ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩, fun ⟨x, hxy⟩ ↦ ?_⟩
        refine ⟨x - K.starProjection x,
          Submodule.sub_starProjection_mem_orthogonal x, ?_⟩
        have hproj : f (K.starProjection x) = 0 :=
          LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
        rw [map_sub, hproj, sub_zero, hxy]))
  let eG : S ≃ₗ[ℝ] LinearMap.range g :=
    (LinearEquiv.ofInjective (g.domRestrict S) hg_inj).trans
      (LinearEquiv.ofEq _ _ (by
        ext y
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists, exists_prop]
        refine ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩, fun ⟨x, hxy⟩ ↦ ?_⟩
        refine ⟨x - K.starProjection x,
          Submodule.sub_starProjection_mem_orthogonal x, ?_⟩
        have hproj : g (K.starProjection x) = 0 :=
          LinearMap.mem_ker.mp (hker_eq ▸ Submodule.starProjection_apply_mem K x)
        rw [map_sub, hproj, sub_zero, hxy]))
  let isoRng : LinearMap.range f ≃ₗᵢ[ℝ] LinearMap.range g :=
    { eF.symm.trans eG with
      norm_map' := fun y ↦ by
        obtain ⟨x, hx⟩ := y.property
        have hy_eq : y = eF ⟨x - K.starProjection x,
            Submodule.sub_starProjection_mem_orthogonal x⟩ := by
          ext
          have hproj : f (K.starProjection x) = 0 :=
            LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
          simp [eF, LinearEquiv.ofInjective_apply, map_sub, hproj, hx]
        rw [hy_eq]
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        change ‖g (x - K.starProjection x)‖ = ‖f (x - K.starProjection x)‖
        exact hnorm_eq _ }
  have hdim_orth :
      Module.finrank ℝ (LinearMap.range f)ᗮ = Module.finrank ℝ (LinearMap.range g)ᗮ := by
    have h1 := (LinearMap.range f).finrank_add_finrank_orthogonal
    have h2 := (LinearMap.range g).finrank_add_finrank_orthogonal
    have h12 : Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ (LinearMap.range g) :=
      isoRng.toLinearEquiv.finrank_eq
    omega
  let isoOrth : (LinearMap.range f)ᗮ ≃ₗᵢ[ℝ] (LinearMap.range g)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.range f)ᗮ).equiv
      (stdOrthonormalBasis ℝ (LinearMap.range g)ᗮ)
      (Fintype.equivOfCardEq (by simp [hdim_orth]))
  let RF := LinearMap.range f
  let pRF : E →ₗ[ℝ] RF :=
    (RF.starProjection.codRestrict RF (Submodule.starProjection_apply_mem RF)).toLinearMap
  let pRF_orth : E →ₗ[ℝ] RFᗮ :=
    (RFᗮ.starProjection.codRestrict RFᗮ (Submodule.starProjection_apply_mem RFᗮ)).toLinearMap
  let W_lin : E →ₗ[ℝ] E :=
    (Submodule.subtypeL (LinearMap.range g)).toLinearMap.comp (isoRng.toLinearMap.comp pRF) +
      (Submodule.subtypeL (LinearMap.range g)ᗮ).toLinearMap.comp (isoOrth.toLinearMap.comp pRF_orth)
  have hW_iso : ∀ y : E, ‖W_lin y‖ = ‖y‖ := fun y ↦ by
    have horth_im :
        ⟪(isoRng (pRF y) : E), (isoOrth (pRF_orth y) : E)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.coe_mem _) (Submodule.coe_mem _)
    have hsq1 : ‖W_lin y‖ ^ 2 = ‖isoRng (pRF y)‖ ^ 2 + ‖isoOrth (pRF_orth y)‖ ^ 2 := by
      change ‖(isoRng (pRF y) : E) + (isoOrth (pRF_orth y) : E)‖ ^ 2 = _
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth_im,
        ← sq, ← sq]
      rfl
    have hsq2 : ‖y‖ ^ 2 = ‖RF.starProjection y‖ ^ 2 + ‖RFᗮ.starProjection y‖ ^ 2 := by
      have hy_split : RF.starProjection y + RFᗮ.starProjection y = y :=
        RF.starProjection_add_starProjection_orthogonal y
      have horth_y : ⟪RF.starProjection y, RFᗮ.starProjection y⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.starProjection_apply_mem RF y) (Submodule.starProjection_apply_mem RFᗮ y)
      conv_lhs => rw [← hy_split]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth_y,
        ← sq, ← sq]
    rw [isoRng.norm_map, isoOrth.norm_map] at hsq1
    have hp_norm1 : ‖pRF y‖ = ‖RF.starProjection y‖ := rfl
    have hp_norm2 : ‖pRF_orth y‖ = ‖RFᗮ.starProjection y‖ := rfl
    rw [hp_norm1, hp_norm2] at hsq1
    nlinarith [norm_nonneg (W_lin y), norm_nonneg y]
  have hW_apply : ∀ x : E, W_lin (f x) = g x := fun x ↦ by
    have hmem : f x ∈ RF := ⟨x, rfl⟩
    have hp1 : pRF (f x) = ⟨f x, hmem⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
    have hp2 : pRF_orth (f x) = 0 :=
      Subtype.ext (starProjection_orthogonal_eq_zero_of_mem RF hmem)
    simp only [W_lin, LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtypeL, Submodule.coe_subtype, hp1, hp2, map_zero, add_zero]
    have hx_decomp : x - K.starProjection x ∈ S := Submodule.sub_starProjection_mem_orthogonal x
    have hproj_f : f (K.starProjection x) = 0 :=
      LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
    have hproj_g : g (K.starProjection x) = 0 :=
      LinearMap.mem_ker.mp (hker_eq ▸ Submodule.starProjection_apply_mem K x)
    have hfx_eq : (⟨f x, hmem⟩ : RF) = eF ⟨x - K.starProjection x, hx_decomp⟩ := by
      ext
      simp [eF, LinearEquiv.ofInjective_apply, map_sub, hproj_f]
    rw [hfx_eq]
    have hiso_val : (isoRng.toLinearEquiv (eF ⟨x - K.starProjection x, hx_decomp⟩) : E) =
        g (x - K.starProjection x) := by
      simp [isoRng, eG, LinearEquiv.ofInjective_apply]
    simp only [LinearEquiv.coe_coe]
    rw [hiso_val, map_sub, hproj_g, sub_zero]
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis W_lin
  have hM_col : ∀ j : Fin n, W_lin (b j) = WithLp.toLp 2 (fun k ↦ M k j) := fun j ↦ by
    apply WithLp.ofLp_injective 2
    ext k
    simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hM_diag : ∀ j : Fin n, ∑ k : Fin n, M k j ^ 2 = 1 := fun j ↦ by
    have h1 : ‖W_lin (b j)‖ ^ 2 = ‖b j‖ ^ 2 := by rw [hW_iso]
    rw [hM_col j, EuclideanSpace.norm_sq_eq] at h1
    have hb_norm : ‖b j‖ = 1 := b.orthonormal.1 j
    simp only [Real.norm_eq_abs, sq_abs, hb_norm, one_pow] at h1
    exact h1
  have hM_orth : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq]
      simpa only [sq] using hM_diag i
    · rw [Matrix.one_apply_ne hij]
      have hsum : ‖W_lin (b i + b j)‖ ^ 2 = ‖b i + b j‖ ^ 2 := by rw [hW_iso]
      have hlin_add : W_lin (b i + b j) =
          WithLp.toLp 2 (fun k ↦ M k i + M k j) := by
        rw [map_add, hM_col i, hM_col j]
        rfl
      have hL : ‖W_lin (b i + b j)‖ ^ 2 =
          ∑ k : Fin n, (M k i ^ 2 + 2 * (M k i * M k j) + M k j ^ 2) := by
        rw [hlin_add, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have horth_ij : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
      have hR : ‖b i + b j‖ ^ 2 = 2 := by
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth_ij,
          b.orthonormal.1 i, b.orthonormal.1 j]
        norm_num
      rw [hL, hR, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hM_diag i, hM_diag j] at hsum
      linarith
  have hMR : M * R = R₀ := by
    have hcomp : W_lin.comp f = g := LinearMap.ext hW_apply
    have hmat := congrArg (LinearMap.toMatrix b.toBasis b.toBasis) hcomp
    simpa only [M, f, g, b, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, LinearMap.toMatrix_toLin] using hmat
  exact ⟨M, hM_orth, hMR⟩

/-- **Gram characterization of Q-less QR factorization**: when `n ≤ m`, an upper-triangular
matrix `R : Matrix (Fin n) (Fin n) ℝ` is a Q-less QR factor of `X : Matrix (Fin m) (Fin n) ℝ`
if and only if `Xᵀ * X = Rᵀ * R`. Thus `R` alone encodes the exact QR factorization without
storing `Q`. -/
theorem isQlessQRFactor_iff_transpose_mul_self_eq {m n : ℕ} (hmn : n ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsQlessQRFactor X R ↔ R.IsUpperTriangular ∧ Xᵀ * X = Rᵀ * R := by
  refine ⟨fun ⟨hR, Q, hQ, hX⟩ ↦ ⟨hR, ?_⟩, fun ⟨hR, hgram⟩ ↦ ⟨hR, ?_⟩⟩
  · calc Xᵀ * X = (Q * R)ᵀ * (Q * R) := by rw [hX]
      _ = Rᵀ * ((Qᵀ * Q) * R) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [transpose_mul_self_of_isUnitaryCols hQ, Matrix.one_mul]
  · obtain ⟨Q₀, R₀, hQ₀, _, _, hX₀, _⟩ := Matrix.exists_thin_qr_factorization (𝕜 := ℝ) hmn X
    have hR₀R : R₀ᵀ * R₀ = Rᵀ * R := by
      calc R₀ᵀ * R₀ = R₀ᵀ * ((Q₀ᵀ * Q₀) * R₀) := by
            rw [transpose_mul_self_of_isUnitaryCols hQ₀, Matrix.one_mul]
        _ = (Q₀ * R₀)ᵀ * (Q₀ * R₀) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Xᵀ * X := by rw [← hX₀]
        _ = Rᵀ * R := hgram
    obtain ⟨M, hM_orth, hMR⟩ := exists_orthogonal_mul_eq_of_transpose_mul_self_eq hR₀R
    refine ⟨Q₀ * M, ?_, ?_⟩
    · rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      calc (Q₀ * M)ᵀ * (Q₀ * M) = Mᵀ * ((Q₀ᵀ * Q₀) * M) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Mᵀ * M := by rw [transpose_mul_self_of_isUnitaryCols hQ₀, Matrix.one_mul]
        _ = 1 := hM_orth
    · calc X = Q₀ * R₀ := hX₀
        _ = Q₀ * (M * R) := by rw [hMR]
        _ = (Q₀ * M) * R := (Matrix.mul_assoc Q₀ M R).symm

/-- **Unique recovery of `Q` from a nonsingular Q-less QR factor**: if `X = Q * R` with
`Q.IsUnitaryCols` and `IsUnit R.det`, then `Q = X * R⁻¹`. -/
theorem eq_mul_inv_of_isQlessQRFactor {m n : ℕ} {X Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hX : X = Q * R) (hR : IsUnit R.det) :
    Q = X * R⁻¹ := by
  calc Q = Q * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hR, Matrix.mul_one]
    _ = X * R⁻¹ := by rw [← Matrix.mul_assoc, ← hX]

/-- **Rank-deficiency diagonal zero property** (`introduction_EP.tex`, Section 1): if `X = Q * R`
with `Q.IsUnitaryCols`, `R.IsUpperTriangular`, and `X.rank < n`, then `R` has at least one zero
diagonal entry. -/
theorem exists_diag_eq_zero_of_rank_lt {m n : ℕ} {X Q : Matrix (Fin m) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hX : X = Q * R) (hrank : X.rank < n) : ∃ j : Fin n, R j j = 0 := by
  by_contra hno
  push Not at hno
  have hunitR : IsUnit R := hR.isUnit_of_diag_ne_zero hno
  have hdetR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hunitR
  have hQ_eq : Q = X * R⁻¹ := eq_mul_inv_of_isQlessQRFactor hX hdetR
  have hQ_rank : Q.rank = n := by simpa using hQ.rank_eq_card
  have hle : Q.rank ≤ X.rank := hQ_eq ▸ Matrix.rank_mul_le_left X R⁻¹
  omega

/-- **Q-less QR rank-deficiency diagonal zero corollary**: if `IsQlessQRFactor X R` and
`X.rank < n`, then `R` has at least one zero diagonal entry. -/
theorem IsQlessQRFactor.exists_diag_eq_zero_of_rank_lt {m n : ℕ}
    {X : Matrix (Fin m) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hQR : IsQlessQRFactor X R) (hrank : X.rank < n) : ∃ j : Fin n, R j j = 0 := by
  obtain ⟨hR, Q, hQ, hX⟩ := hQR
  exact Papers.arxiv_2603_20889.exists_diag_eq_zero_of_rank_lt hQ hR hX hrank

/-- Column-augmented matrix `[A | b] : Matrix (Fin m) (Fin (n + 1)) ℝ` formed by appending
right-hand side `b : Fin m → ℝ` as the last column of `A : Matrix (Fin m) (Fin n) ℝ`. -/
def augMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (b i) (fun j' ↦ A i j') j

/-- Top-left `n × n` block `R₁₁` of an `(n + 1) × (n + 1)` matrix `R_aug`. -/
def augUpperLeft {n : ℕ} (R_aug : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ R_aug i.castSucc j.castSucc

/-- Top-right `n`-vector `r₁₂` of an `(n + 1) × (n + 1)` matrix `R_aug`. -/
def augUpperRight {n : ℕ} (R_aug : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i ↦ R_aug i.castSucc (Fin.last n)

/-- Bottom-right scalar `ρ` of an `(n + 1) × (n + 1)` matrix `R_aug`. -/
def augLowerRight {n : ℕ} (R_aug : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  R_aug (Fin.last n) (Fin.last n)

/-- **Single-pass QR least-squares theorem** (`introduction_EP.tex`, Section 1): given
`A : Matrix (Fin m) (Fin n) ℝ` and `b : Fin m → ℝ`, let `X_aug = [A | b]`. If
`X_aug = Q_aug * R_aug` with `Q_aug.IsUnitaryCols` and `R_aug.IsUpperTriangular`, decompose
`R_aug` into top-left `R₁₁`, top-right `r₁₂`, and bottom-right `ρ`. Then:
1. For every `x : Fin n → ℝ`,
   `‖A x - b‖₂² = ‖R₁₁ x - r₁₂‖₂² + ρ²`.
2. Any solution `x` to `R₁₁ *ᵥ x = r₁₂` is a Euclidean least-squares minimizer
   (`A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x)`) with residual norm `|ρ|`.
3. Whenever `∀ j, R₁₁ j j ≠ 0` (which holds whenever `A.rank = n`), `x* = R₁₁⁻¹ *ᵥ r₁₂` is the
   unique Euclidean least-squares minimizer. -/
theorem leastSquares_of_augmented_qr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q_aug : Matrix (Fin m) (Fin (n + 1)) ℝ} {R_aug : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : Q_aug.IsUnitaryCols) (hR : R_aug.IsUpperTriangular)
    (hXR : augMatrix A b = Q_aug * R_aug) :
    let R₁₁ := augUpperLeft R_aug
    let r₁₂ := augUpperRight R_aug
    let ρ := augLowerRight R_aug
    (∀ x : Fin n → ℝ,
      ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 =
        ‖R₁₁.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 r₁₂‖ ^ 2 + ρ ^ 2) ∧
    (∀ x : Fin n → ℝ, R₁₁ *ᵥ x = r₁₂ →
      A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) ∧
        ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ = |ρ|) ∧
    ((A.rank = n → ∀ j : Fin n, R₁₁ j j ≠ 0) ∧
      ((∀ j : Fin n, R₁₁ j j ≠ 0) →
        ∃! x_sol : EuclideanSpace ℝ (Fin n),
          A.IsLeastSquaresSol (WithLp.toLp 2 b) x_sol ∧ x_sol = WithLp.toLp 2 (R₁₁⁻¹ *ᵥ r₁₂))) := by
  dsimp only
  set R₁₁ := augUpperLeft R_aug
  set r₁₂ := augUpperRight R_aug
  set ρ := augLowerRight R_aug
  have hQ_orth : Q_augᵀ * Q_aug = 1 := transpose_mul_self_of_isUnitaryCols hQ
  have hQ_norm : ∀ y : Fin (n + 1) → ℝ,
      ‖(WithLp.toLp 2 (Q_aug *ᵥ y) : EuclideanSpace ℝ (Fin m))‖ ^ 2 =
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hlhs_entry : ∀ i : Fin m,
        ‖(WithLp.toLp 2 (Q_aug *ᵥ y) : EuclideanSpace ℝ (Fin m)).ofLp i‖ ^ 2 =
          (Q_aug *ᵥ y) i ^ 2 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
    have hrhs_entry : ∀ j : Fin (n + 1),
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (n + 1))).ofLp j‖ ^ 2 = y j ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hlhs_entry, hrhs_entry]
    rw [sum_mulVec_sq_eq_dotProduct_transpose_mul Q_aug y, hQ_orth, Matrix.one_mulVec]
    simp only [dotProduct, sq]
  have hpyth : ∀ x : Fin n → ℝ,
      ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 =
        ‖R₁₁.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 r₁₂‖ ^ 2 + ρ ^ 2 := fun x ↦ by
    let x_aug : Fin (n + 1) → ℝ := Fin.lastCases (-1 : ℝ) x
    have hX_mul : augMatrix A b *ᵥ x_aug = A *ᵥ x - b := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x_aug, Fin.lastCases_castSucc,
        Fin.lastCases_last, augMatrix, Matrix.of_apply, Pi.sub_apply]
      ring
    have hR_cast : ∀ i : Fin n, (R_aug *ᵥ x_aug) i.castSucc = (R₁₁ *ᵥ x - r₁₂) i := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x_aug, Fin.lastCases_castSucc,
        Fin.lastCases_last, R₁₁, augUpperLeft, Matrix.of_apply, r₁₂, augUpperRight, Pi.sub_apply]
      ring
    have hR_last : (R_aug *ᵥ x_aug) (Fin.last n) = -ρ := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, x_aug, Fin.lastCases_castSucc,
        Fin.lastCases_last, ρ, augLowerRight]
      have hzero : ∀ j : Fin n, R_aug (Fin.last n) j.castSucc = 0 := fun j ↦
        hR (by simp : (j.castSucc : ℕ) < (Fin.last n : ℕ))
      simp [hzero]
    have hLHS_vec : A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b =
        WithLp.toLp 2 (Q_aug *ᵥ (R_aug *ᵥ x_aug)) := by
      apply WithLp.ofLp_injective 2
      change A *ᵥ x - b = Q_aug *ᵥ (R_aug *ᵥ x_aug)
      rw [Matrix.mulVec_mulVec, ← hXR, hX_mul]
    rw [hLHS_vec, hQ_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      EuclideanSpace.norm_sq_eq]
    simp only [hR_cast, hR_last, Real.norm_eq_abs, sq_abs, neg_sq]
    rfl
  have hsol_of_eq : ∀ x : Fin n → ℝ, R₁₁ *ᵥ x = r₁₂ →
      A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 x) ∧
        ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ = |ρ| := fun x hx ↦ by
    have hres_sq : ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ ^ 2 = ρ ^ 2 := by
      rw [hpyth x]
      have h0 : R₁₁.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 r₁₂ = 0 := by
        apply WithLp.ofLp_injective 2
        change R₁₁ *ᵥ x - r₁₂ = 0
        exact sub_eq_zero.mpr hx
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_add]
    have hres_abs : ‖A.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 b‖ = |ρ| := by
      have hsqrt := congrArg Real.sqrt hres_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsqrt
    refine ⟨fun y ↦ ?_, hres_abs⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hy_eq : y = WithLp.toLp 2 y.ofLp := rfl
    rw [hres_sq, hy_eq, hpyth y.ofLp]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hrank_imp : A.rank = n → ∀ j : Fin n, R₁₁ j j ≠ 0 := fun hrank ↦ by
    let Q₁₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ Q_aug i j.castSucc
    have hQ₁₁ : Q₁₁.IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hij := congrFun (congrFun hQ_orth i.castSucc) j.castSucc
      simpa [Q₁₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hij
    have hR₁₁_tri : R₁₁.IsUpperTriangular := fun i j hij ↦
      hR (by simpa using hij : (j.castSucc : ℕ) < (i.castSucc : ℕ))
    have hA_fac : A = Q₁₁ * R₁₁ := by
      ext i j
      have hA_entry : augMatrix A b i j.castSucc = A i j := by simp [augMatrix]
      rw [← hA_entry, hXR, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hlast0 : R_aug (Fin.last n) j.castSucc = 0 :=
        hR (by simp : (j.castSucc : ℕ) < (Fin.last n : ℕ))
      simp [Q₁₁, R₁₁, augUpperLeft, hlast0, Matrix.mul_apply]
    intro j hj0
    have hdet0 : R₁₁.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular hR₁₁_tri]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    have hnot_unit : ¬ IsUnit R₁₁ := fun hu ↦
      ((Matrix.isUnit_iff_isUnit_det R₁₁).mp hu).ne_zero hdet0
    have hnot_surj : ¬ R₁₁.mulVec.Surjective := fun hs ↦
      hnot_unit (Matrix.mulVec_surjective_iff_isUnit.mp hs)
    have hnot_card : R₁₁.rank ≠ Fintype.card (Fin n) := fun hc ↦
      hnot_surj (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hc)
    have hR₁₁_lt : R₁₁.rank < n :=
      lt_of_le_of_ne (by simpa using R₁₁.rank_le_card_width) (by simpa using hnot_card)
    have hAle : A.rank ≤ R₁₁.rank := hA_fac ▸ Matrix.rank_mul_le_right Q₁₁ R₁₁
    omega
  refine ⟨hpyth, hsol_of_eq, hrank_imp, fun hdiag ↦ ?_⟩
  have hR₁₁_tri : R₁₁.IsUpperTriangular := fun i j hij ↦
    hR (by simpa using hij : (j.castSucc : ℕ) < (i.castSucc : ℕ))
  have hunitR₁₁ : IsUnit R₁₁ := hR₁₁_tri.isUnit_of_diag_ne_zero hdiag
  have hdetR₁₁ : IsUnit R₁₁.det := (Matrix.isUnit_iff_isUnit_det R₁₁).mp hunitR₁₁
  let x_star : Fin n → ℝ := R₁₁⁻¹ *ᵥ r₁₂
  have hx_star_eq : R₁₁ *ᵥ x_star = r₁₂ := by
    simp only [x_star, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R₁₁ hdetR₁₁, Matrix.one_mulVec]
  refine ⟨WithLp.toLp 2 x_star, ⟨(hsol_of_eq x_star hx_star_eq).1, rfl⟩, ?_⟩
  rintro y ⟨hy_sol, _⟩
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hy_sol (WithLp.toLp 2 x_star))
  have hy_eq : y = WithLp.toLp 2 y.ofLp := rfl
  rw [hy_eq, hpyth y.ofLp, hpyth x_star] at hle
  have hx0 : R₁₁.toEuclideanLin (WithLp.toLp 2 x_star) - WithLp.toLp 2 r₁₂ = 0 := by
    apply WithLp.ofLp_injective 2
    change R₁₁ *ᵥ x_star - r₁₂ = 0
    exact sub_eq_zero.mpr hx_star_eq
  rw [hx0, norm_zero, zero_pow two_ne_zero, zero_add] at hle
  have hy0 : R₁₁.toEuclideanLin (WithLp.toLp 2 y.ofLp) - WithLp.toLp 2 r₁₂ = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (R₁₁.toEuclideanLin (WithLp.toLp 2 y.ofLp) - WithLp.toLp 2 r₁₂)]
  have hy_mul : R₁₁ *ᵥ y.ofLp = r₁₂ := sub_eq_zero.mp (congrArg WithLp.ofLp hy0)
  have hy_vec : y.ofLp = x_star := by
    calc y.ofLp = (R₁₁⁻¹ * R₁₁) *ᵥ y.ofLp := by
          rw [Matrix.nonsing_inv_mul R₁₁ hdetR₁₁, Matrix.one_mulVec]
      _ = R₁₁⁻¹ *ᵥ (R₁₁ *ᵥ y.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = x_star := by rw [hy_mul]
  exact WithLp.ofLp_injective 2 hy_vec

/-- **SVQB-to-QZ and thin SVD transformation** (`introduction_EP.tex`, Section 1): if
`X * B = Q` with `Q.IsUnitaryCols` and `IsUnit B.det`, then `Z := B⁻¹` satisfies `X = Q * Z`,
and any orthogonal singular value decomposition `Z = U₁ * diagonal σ * U₂ᵀ` yields the thin
singular value decomposition `X = (Q * U₁) * diagonal σ * U₂ᵀ` with `(Q * U₁).IsUnitaryCols`. -/
theorem svqb_to_qz_and_svd {m n : ℕ} {X Q : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hXB : X * B = Q) (hQ : Q.IsUnitaryCols)
    (hB : IsUnit B.det) :
    let Z := B⁻¹
    X = Q * Z ∧
      ∀ {U₁ U₂ : Matrix.orthogonalGroup (Fin n) ℝ} {σ : Fin n → ℝ},
        Z = (U₁ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
          (U₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ →
          (Q * (U₁ : Matrix (Fin n) (Fin n) ℝ)).IsUnitaryCols ∧
            X = (Q * (U₁ : Matrix (Fin n) (Fin n) ℝ)) *
              Matrix.diagonal σ * (U₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  dsimp only
  have hQZ : X = Q * B⁻¹ := by
    calc X = X * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hB, Matrix.mul_one]
      _ = Q * B⁻¹ := by rw [← Matrix.mul_assoc, hXB]
  refine ⟨hQZ, fun {U₁ U₂ σ} hZ ↦ ⟨?_, ?_⟩⟩
  · have hU₁ : (U₁ : Matrix (Fin n) (Fin n) ℝ).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mp U₁.property
    exact hQ.mul hU₁
  · calc X = Q * B⁻¹ := hQZ
      _ = Q * ((U₁ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σ *
            (U₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by rw [hZ]
      _ = (Q * (U₁ : Matrix (Fin n) (Fin n) ℝ)) * Matrix.diagonal σ *
            (U₂ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by simp only [Matrix.mul_assoc]

end QlessQR

/-! ### 2. Gram Condition-Number Squaring and Full-Column-Rank Equivalence -/

section GramConditioning

/-- **Gram condition-number squaring (square case)** (`related_work_EP.tex`, Section 2;
`methodology_EP.tex`, Section 3.1): forming the Gram matrix `C = Xᵀ * X` squares the Euclidean
spectral condition number: `(Xᵀ * X).l2CondNumber = X.l2CondNumber ^ 2`. -/
theorem gram_l2CondNumber_eq_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    (Xᵀ * X).l2CondNumber = X.l2CondNumber ^ 2 :=
  Matrix.l2CondNumber_transpose_mul_self X

/-- **Gram condition-number squaring (tall-and-skinny full-column-rank case)**: when a rectangular
matrix `X : Matrix (Fin m) (Fin n) ℝ` has full column rank `X.rank = n`, forming the Gram matrix
`C = Xᵀ * X` squares the rectangular Euclidean condition number `‖X‖ * ‖X.pinv‖`. -/
theorem gram_l2CondNumber_eq_sq_of_rank_eq {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X.rank = n) :
    (Xᵀ * X).l2CondNumber = (‖X‖ * ‖X.pinv‖) ^ 2 := by
  have hcard : X.rank = Fintype.card (Fin n) := hX.trans (Fintype.card_fin n).symm
  have hinj : Function.Injective X.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective X).mp hcard
  have hpinv : X.pinv = (Xᵀ * X)⁻¹ * Xᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hinj
  have hunit : IsUnit (Xᵀ * X) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card X).mpr hcard
  have hdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hnorm1 : ‖Xᵀ * X‖ = ‖X‖ ^ 2 := by
    rw [sq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self X
  have hinv_symm : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpinv_mul : X.pinv * X.pinvᵀ = (Xᵀ * X)⁻¹ := by
    calc X.pinv * X.pinvᵀ
        = ((Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹ᵀ) := by
            rw [hpinv, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (Xᵀ * X)⁻¹ * ((Xᵀ * X) * (Xᵀ * X)⁻¹) := by
            rw [hinv_symm]; simp only [Matrix.mul_assoc]
      _ = (Xᵀ * X)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hpinvT : ‖X.pinvᵀ‖ = ‖X.pinv‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose X.pinv
  have hnorm2 : ‖(Xᵀ * X)⁻¹‖ = ‖X.pinv‖ ^ 2 := by
    rw [← hpinv_mul, sq, ← hpinvT]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.l2_opNorm_conjTranspose_mul_self X.pinvᵀ
  rw [Matrix.l2CondNumber_def, hnorm1, hnorm2, mul_pow]

/-- **Full-column-rank Gram positive-definiteness equivalence**: the Gram matrix `Xᵀ * X` of
`X : Matrix (Fin m) (Fin n) ℝ` is positive definite if and only if `X` has full column rank
`X.rank = n`. -/
theorem posDef_transpose_mul_self_iff_rank_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    (Xᵀ * X).PosDef ↔ X.rank = n := by
  have hcard : X.rank = n ↔ Function.Injective X.mulVec := by
    convert Matrix.rank_eq_card_iff_mulVec_injective X
    exact (Fintype.card_fin n).symm
  rw [hcard]
  refine ⟨fun hPD x y hxy ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < (x - y) ⬝ᵥ ((Xᵀ * X) *ᵥ (x - y)) := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        star_trivial] using hPD.dotProduct_mulVec_pos hsub
    have hmul0 : X *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hzero : (x - y) ⬝ᵥ ((Xᵀ * X) *ᵥ (x - y)) = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := Fin m) (R := ℝ)).conjTranspose_mul_mul_same hinj

end GramConditioning

/-! ### 3. Algorithm 1: Q-less Cholesky-QR2 -/

section CholQR2

/-- Pass-1 upper-triangular Cholesky factor `R₁ = chol(Xᵀ * X)` in Algorithm 1 (`cholQR1R`). -/
noncomputable def cholQR1R {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  hX.choleskyUpper

/-- Definitional unfolding of `cholQR1R`. -/
theorem cholQR1R_def {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hX : (Xᵀ * X).PosDef) :
    cholQR1R hX = hX.choleskyUpper :=
  rfl

/-- Pass-2 update `R = chol((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)) * R₁` of Q-less Cholesky-QR2
(`methodology_EP.tex`, Algorithm 1, lines 3–5). -/
noncomputable def cholQR2Step {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin n) (Fin n) ℝ)
    (hC₂ : ((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  hC₂.choleskyUpper * R₁

/-- Definitional unfolding of `cholQR2Step`. -/
theorem cholQR2Step_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (R₁ : Matrix (Fin n) (Fin n) ℝ) (hC₂ : ((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)).PosDef) :
    cholQR2Step X R₁ hC₂ = hC₂.choleskyUpper * R₁ :=
  rfl

/-- **Well-posedness of Pass 2 in Q-less Cholesky-QR2**: if `Xᵀ * X` is positive definite and
`R₁ : Matrix (Fin n) (Fin n) ℝ` is invertible (`IsUnit R₁.det`), then the second Gram matrix
`(X * R₁⁻¹)ᵀ * (X * R₁⁻¹)` is again positive definite. -/
theorem posDef_second_gram_of_isUnit {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) {R₁ : Matrix (Fin n) (Fin n) ℝ} (hR₁ : IsUnit R₁.det) :
    ((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)).PosDef := by
  have hX_inj : Function.Injective X.mulVec := by
    have hcard : X.rank = Fintype.card (Fin n) :=
      ((posDef_transpose_mul_self_iff_rank_eq X).mp hX).trans (Fintype.card_fin n).symm
    exact (Matrix.rank_eq_card_iff_mulVec_injective X).mp hcard
  have hR₁_inv_unit : IsUnit R₁⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det R₁⁻¹).mpr (Matrix.isUnit_nonsing_inv_det R₁ hR₁)
  have hR₁_inv_inj : Function.Injective R₁⁻¹.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hR₁_inv_unit
  have hcomp_inj : Function.Injective (X * R₁⁻¹).mulVec := by
    intro u v huv
    apply hR₁_inv_inj
    apply hX_inj
    simpa only [Matrix.mulVec_mulVec] using huv
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)).conjTranspose_mul_mul_same hcomp_inj

/-- Complete two-pass **Q-less Cholesky-QR2** factor `R = R₂ * R₁` of `X`
(`methodology_EP.tex`, Algorithm 1). -/
noncomputable def cholQR2R {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  let R₁ := cholQR1R hX
  have hR₁ : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp hX.isUnit_choleskyUpper
  cholQR2Step X R₁ (posDef_second_gram_of_isUnit hX hR₁)

/-- Definitional unfolding of `cholQR2R`. -/
theorem cholQR2R_def {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hX : (Xᵀ * X).PosDef) :
    cholQR2R hX =
      cholQR2Step X (cholQR1R hX)
        (posDef_second_gram_of_isUnit hX
          ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit_choleskyUpper)) :=
  rfl

/-- `cholQR2R hX` is upper triangular. -/
theorem cholQR2R_isUpperTriangular {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : (cholQR2R hX).IsUpperTriangular := by
  rw [cholQR2R_def, cholQR2Step_def]
  exact Matrix.BlockTriangular.mul
    (Matrix.PosDef.isUpperTriangular_choleskyUpper _)
    hX.isUpperTriangular_choleskyUpper

/-- Every diagonal entry of `cholQR2R hX` is strictly positive. -/
theorem cholQR2R_diag_pos {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) (j : Fin n) : 0 < (cholQR2R hX) j j := by
  dsimp only [cholQR2R, cholQR2Step, cholQR1R]
  rw [Matrix.mul_apply_diag_of_isUpperTriangular
    (Matrix.PosDef.isUpperTriangular_choleskyUpper _)
    hX.isUpperTriangular_choleskyUpper j]
  exact mul_pos (Matrix.PosDef.choleskyUpper_diag_pos _ j) (hX.choleskyUpper_diag_pos j)

/-- `cholQR2R hX` is invertible (`IsUnit`). -/
theorem cholQR2R_isUnit {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : IsUnit (cholQR2R hX) :=
  (cholQR2R_isUpperTriangular hX).isUnit_of_diag_ne_zero fun j ↦ (cholQR2R_diag_pos hX j).ne'

/-- **Two-pass stabilization correctness for `cholQR2Step`**: for ANY invertible upper-triangular
Pass-1 factor `R₁` whose whitened Gram matrix `(X * R₁⁻¹)ᵀ * (X * R₁⁻¹)` is positive definite,
`R := cholQR2Step X R₁ hC₂` is upper triangular, invertible, and satisfies `(X * R⁻¹).IsUnitaryCols`
and `X = (X * R⁻¹) * R`. -/
theorem cholQR2Step_twoPass_correct {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (hR₁_tri : R₁.IsUpperTriangular)
    (hR₁_det : IsUnit R₁.det) (hC₂ : ((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)).PosDef) :
    let R := cholQR2Step X R₁ hC₂
    R.IsUpperTriangular ∧ IsUnit R.det ∧
      (X * R⁻¹).IsUnitaryCols ∧ X = (X * R⁻¹) * R := by
  dsimp only
  set R₂ := hC₂.choleskyUpper
  set R := R₂ * R₁
  have hR_tri : R.IsUpperTriangular :=
    Matrix.BlockTriangular.mul hC₂.isUpperTriangular_choleskyUpper hR₁_tri
  have hR₂_det : IsUnit R₂.det :=
    (Matrix.isUnit_iff_isUnit_det R₂).mp hC₂.isUnit_choleskyUpper
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_mul]
    exact hR₂_det.mul hR₁_det
  have hR_inv : R⁻¹ = R₁⁻¹ * R₂⁻¹ := Matrix.mul_inv_rev R₂ R₁
  have hXR_inv : X * R⁻¹ = (X * R₁⁻¹) * R₂⁻¹ := by
    rw [hR_inv, Matrix.mul_assoc]
  have horth : (X * R⁻¹).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial, hXR_inv]
    have hR₂_inv_left : (R₂⁻¹)ᵀ * R₂ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv R₂ hR₂_det, Matrix.transpose_one]
    calc ((X * R₁⁻¹) * R₂⁻¹)ᵀ * ((X * R₁⁻¹) * R₂⁻¹)
        = (R₂⁻¹)ᵀ * (((X * R₁⁻¹)ᵀ * (X * R₁⁻¹)) * R₂⁻¹) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (R₂⁻¹)ᵀ * ((R₂ᵀ * R₂) * R₂⁻¹) := by
            rw [hC₂.transpose_choleskyUpper_mul_self]
      _ = ((R₂⁻¹)ᵀ * R₂ᵀ) * (R₂ * R₂⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hR₂_inv_left, Matrix.mul_nonsing_inv R₂ hR₂_det, Matrix.one_mul]
  have hfac : X = (X * R⁻¹) * R := by
    calc X = X * (R⁻¹ * R) := by rw [Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
      _ = (X * R⁻¹) * R := (Matrix.mul_assoc X R⁻¹ R).symm
  exact ⟨hR_tri, hR_det, horth, hfac⟩

/-- **Exact Ensure property of Algorithm 1 (`alg:Qless_CholQR2`)**: for `R = cholQR2R hX`,
`X * R⁻¹` has orthonormal columns (`(X * R⁻¹).IsUnitaryCols`) and `X = (X * R⁻¹) * R`. -/
theorem cholQR2R_orthonormal_cols {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) :
    (X * (cholQR2R hX)⁻¹).IsUnitaryCols ∧ X = (X * (cholQR2R hX)⁻¹) * cholQR2R hX := by
  have hR₁_det : IsUnit (cholQR1R hX).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit_choleskyUpper
  obtain ⟨_, _, horth, hfac⟩ :=
    cholQR2Step_twoPass_correct hX.isUpperTriangular_choleskyUpper hR₁_det
      (posDef_second_gram_of_isUnit hX hR₁_det)
  exact ⟨horth, hfac⟩

/-- **Exact-arithmetic coincidence of CholQR2 and CholQR1**: in exact real arithmetic,
`cholQR2R hX = cholQR1R hX`. -/
theorem cholQR2R_eq_cholQR1R {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : cholQR2R hX = cholQR1R hX := by
  obtain ⟨horth, hfac⟩ := cholQR2R_orthonormal_cols hX
  have hgram : (cholQR2R hX)ᵀ * cholQR2R hX = Xᵀ * X := by
    calc (cholQR2R hX)ᵀ * cholQR2R hX
        = (cholQR2R hX)ᵀ * (((X * (cholQR2R hX)⁻¹)ᵀ * (X * (cholQR2R hX)⁻¹)) * cholQR2R hX) := by
            rw [transpose_mul_self_of_isUnitaryCols horth, Matrix.one_mul]
      _ = ((X * (cholQR2R hX)⁻¹) * cholQR2R hX)ᵀ * ((X * (cholQR2R hX)⁻¹) * cholQR2R hX) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Xᵀ * X := by rw [← hfac]
  exact hX.eq_choleskyUpper_of_isUpperTriangular
    (cholQR2R_isUpperTriangular hX) (cholQR2R_diag_pos hX) hgram

end CholQR2

/-! ### 4. SVQB, SVQB2, and Rank-Deficient Truncated SVQB -/

section SVQB2

/-- Single-pass **SVQB** whitening factor `D = U * diagonal (fun i ↦ Real.sqrt (lam i)⁻¹)`
associated to an orthogonal eigendecomposition `C = U * diagonal lam * Uᵀ` (`methodology_EP.tex`,
Section 3.1). -/
noncomputable def svqbFactor {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)⁻¹)

/-- Definitional unfolding of `svqbFactor`. -/
theorem svqbFactor_def {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) :
    svqbFactor U lam =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (lam i)⁻¹) :=
  rfl

/-- **SVQB Gram whitening and invertibility**: if `C = U * diagonal lam * Uᵀ` with
`U : Matrix.orthogonalGroup (Fin n) ℝ` and `∀ i, 0 < lam i`, then `D := svqbFactor U lam`
satisfies `Dᵀ * C * D = 1` and `IsUnit D.det`. -/
theorem svqbFactor_transpose_mul_mul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix.orthogonalGroup (Fin n) ℝ} {lam : Fin n → ℝ}
    (hC : C = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hlam : ∀ i, 0 < lam i) :
    (svqbFactor U lam)ᵀ * C * svqbFactor U lam = 1 ∧ IsUnit (svqbFactor U lam).det := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := U
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (lam i)⁻¹
  have hU_orth : U₀ᵀ * U₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp U.property
  have hS_diag : S * Matrix.diagonal lam * S = 1 := by
    simp only [S, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have hi_pos : 0 < lam i := hlam i
    have hi_nonneg : 0 ≤ (lam i)⁻¹ := inv_nonneg.mpr hi_pos.le
    calc Real.sqrt (lam i)⁻¹ * lam i * Real.sqrt (lam i)⁻¹
        = (Real.sqrt (lam i)⁻¹ * Real.sqrt (lam i)⁻¹) * lam i := by ring
      _ = (lam i)⁻¹ * lam i := by rw [Real.mul_self_sqrt hi_nonneg]
      _ = 1 := inv_mul_cancel₀ hi_pos.ne'
  refine ⟨?_, ?_⟩
  · calc (svqbFactor U lam)ᵀ * C * svqbFactor U lam
        = (S * U₀ᵀ) * (U₀ * Matrix.diagonal lam * U₀ᵀ) * (U₀ * S) := by
            simp only [svqbFactor_def, hC, U₀, S, Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = S * (U₀ᵀ * U₀) * Matrix.diagonal lam * (U₀ᵀ * U₀) * S := by
            simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal lam * S := by rw [hU_orth, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hS_diag
  · rw [svqbFactor_def, Matrix.det_mul]
    have hU_det : IsUnit U₀.det := by
      have hsq : U₀.det * U₀.det = 1 := by
        calc U₀.det * U₀.det = U₀ᵀ.det * U₀.det := by rw [Matrix.det_transpose]
          _ = (U₀ᵀ * U₀).det := (Matrix.det_mul _ _).symm
          _ = 1 := by rw [hU_orth, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hsq
    have hS_det : IsUnit S.det := by
      rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (Real.sqrt_pos.mpr (inv_pos.mpr (hlam i))).ne'
    exact hU_det.mul hS_det

/-- Pass-1 SVQB factor `D₁` extracted from the spectral decomposition of `Xᵀ * X`. -/
noncomputable def svqb1Factor {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  svqbFactor hX.exists_orthogonal_mul_diagonal_mul_transpose.choose
    hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose

/-- Helper: if `Xᵀ * X` is positive definite and `D₁` is invertible (`IsUnit D₁.det`), then the
Pass-2 Gram matrix `(X * D₁)ᵀ * (X * D₁)` is again positive definite. -/
theorem posDef_svqb_second_gram_of_isUnit {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) {D₁ : Matrix (Fin n) (Fin n) ℝ} (hD₁ : IsUnit D₁.det) :
    ((X * D₁)ᵀ * (X * D₁)).PosDef := by
  have hX_inj : Function.Injective X.mulVec := by
    have hcard : X.rank = Fintype.card (Fin n) :=
      ((posDef_transpose_mul_self_iff_rank_eq X).mp hX).trans (Fintype.card_fin n).symm
    exact (Matrix.rank_eq_card_iff_mulVec_injective X).mp hcard
  have hD₁_unit : IsUnit D₁ := (Matrix.isUnit_iff_isUnit_det D₁).mpr hD₁
  have hD₁_inj : Function.Injective D₁.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hD₁_unit
  have hcomp_inj : Function.Injective (X * D₁).mulVec := fun u v huv ↦
    hD₁_inj (hX_inj (by simpa only [Matrix.mulVec_mulVec] using huv))
  simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)).conjTranspose_mul_mul_same hcomp_inj

/-- Two-pass **SVQB2** right transformation `B = D₁ * D₂` (`methodology_EP.tex`, Section 3.1). -/
noncomputable def svqb2Factor {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  let D₁ := svqb1Factor hX
  have hD₁ : IsUnit D₁.det :=
    (svqbFactor_transpose_mul_mul
      hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.2
      hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.1).2
  let hC₂ := posDef_svqb_second_gram_of_isUnit hX hD₁
  D₁ * svqb1Factor hC₂

/-- **SVQB2 orthonormal-column property**: `X * svqb2Factor hX` has orthonormal columns. -/
theorem svqb2Factor_orthonormal_cols {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : (X * svqb2Factor hX).IsUnitaryCols := by
  have h1 := svqbFactor_transpose_mul_mul
    hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.2
    hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.1
  let hC₂ := posDef_svqb_second_gram_of_isUnit hX h1.2
  have h2 := svqbFactor_transpose_mul_mul
    hC₂.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.2
    hC₂.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.1
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  change (X * (svqb1Factor hX * svqb1Factor hC₂))ᵀ * (X * (svqb1Factor hX * svqb1Factor hC₂)) = 1
  calc (X * (svqb1Factor hX * svqb1Factor hC₂))ᵀ * (X * (svqb1Factor hX * svqb1Factor hC₂))
      = (svqb1Factor hC₂)ᵀ * ((X * svqb1Factor hX)ᵀ * (X * svqb1Factor hX)) * svqb1Factor hC₂ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := h2.1

/-- **SVQB2 invertibility**: `IsUnit (svqb2Factor hX).det`. -/
theorem svqb2Factor_isUnit_det {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) : IsUnit (svqb2Factor hX).det := by
  have h1 := svqbFactor_transpose_mul_mul
    hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.2
    hX.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.1
  let hC₂ := posDef_svqb_second_gram_of_isUnit hX h1.2
  have h2 := svqbFactor_transpose_mul_mul
    hC₂.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.2
    hC₂.exists_orthogonal_mul_diagonal_mul_transpose.choose_spec.choose_spec.1
  change IsUnit (svqb1Factor hX * svqb1Factor hC₂).det
  rw [Matrix.det_mul]
  exact h1.2.mul h2.2

/-- **SVQB2 QZ reconstruction**: `X = (X * svqb2Factor hX) * (svqb2Factor hX)⁻¹`. -/
theorem svqb2Factor_eq_mul_inv {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : (Xᵀ * X).PosDef) :
    X = (X * svqb2Factor hX) * (svqb2Factor hX)⁻¹ :=
  (svqb_to_qz_and_svd rfl (svqb2Factor_orthonormal_cols hX) (svqb2Factor_isUnit_det hX)).1

/-- **Truncated / rank-deficient SVQB factor** (`methodology_EP.tex`, Section 3.1): replaces
diagonal entries of `Λ⁻¹/²` corresponding to eigenvalues `lam i ≤ tau` by `0`. -/
noncomputable def svqbTruncatedFactor {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (tau : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i ↦ if tau < lam i then Real.sqrt (lam i)⁻¹ else 0)

/-- Definitional unfolding of `svqbTruncatedFactor`. -/
theorem svqbTruncatedFactor_def {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (tau : ℝ) :
    svqbTruncatedFactor U lam tau =
      (U : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ if tau < lam i then Real.sqrt (lam i)⁻¹ else 0) :=
  rfl

/-- **Truncated SVQB orthogonal projection property**: for `C = U * diagonal lam * Uᵀ` and any
nonnegative truncation threshold `0 ≤ tau`, `D_τ := svqbTruncatedFactor U lam tau` satisfies
`D_τᵀ * C * D_τ = diagonal (fun i ↦ if tau < lam i then (1 : ℝ) else 0)`. -/
theorem svqbTruncatedFactor_transpose_mul_mul {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix.orthogonalGroup (Fin n) ℝ} {lam : Fin n → ℝ} {tau : ℝ} (htau : 0 ≤ tau)
    (hC : C = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
      (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    (svqbTruncatedFactor U lam tau)ᵀ * C * svqbTruncatedFactor U lam tau =
      Matrix.diagonal (fun i ↦ if tau < lam i then (1 : ℝ) else 0) := by
  let U₀ : Matrix (Fin n) (Fin n) ℝ := U
  let S : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i ↦ if tau < lam i then Real.sqrt (lam i)⁻¹ else 0
  have hU_orth : U₀ᵀ * U₀ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp U.property
  calc (svqbTruncatedFactor U lam tau)ᵀ * C * svqbTruncatedFactor U lam tau
      = (S * U₀ᵀ) * (U₀ * Matrix.diagonal lam * U₀ᵀ) * (U₀ * S) := by
          simp only [svqbTruncatedFactor_def, hC, U₀, S, Matrix.transpose_mul,
            Matrix.diagonal_transpose]
    _ = S * (U₀ᵀ * U₀) * Matrix.diagonal lam * (U₀ᵀ * U₀) * S := by
          simp only [Matrix.mul_assoc]
    _ = S * Matrix.diagonal lam * S := by rw [hU_orth, Matrix.mul_one, Matrix.mul_one]
    _ = Matrix.diagonal (fun i ↦ if tau < lam i then (1 : ℝ) else 0) := by
          simp only [S, Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          split_ifs with hgt
          · have hi_pos : 0 < lam i := lt_of_le_of_lt htau hgt
            have hi_nonneg : 0 ≤ (lam i)⁻¹ := inv_nonneg.mpr hi_pos.le
            calc Real.sqrt (lam i)⁻¹ * lam i * Real.sqrt (lam i)⁻¹
                = (Real.sqrt (lam i)⁻¹ * Real.sqrt (lam i)⁻¹) * lam i := by ring
              _ = (lam i)⁻¹ * lam i := by rw [Real.mul_self_sqrt hi_nonneg]
              _ = 1 := inv_mul_cancel₀ hi_pos.ne'
          · simp

end SVQB2

/-! ### 5. Concrete Non-Vacuity Witnesses on `Fin 4 × Fin 2` -/

section Witnesses

/-- **Non-vacuity witness for Q-less CholQR2 and SVQB2 on `Fin 4 × Fin 2`**: for the tall matrix
`X` with top `2 × 2` block `R = [[2, 1], [0, 2]]` and zero bottom rows, `(Xᵀ * X).PosDef`,
`X.rank = 2`, `cholQR2R hX = R`, `IsQlessQRFactor X R`, `(X * svqb2Factor hX).IsUnitaryCols`, and
`X = (X * svqb2Factor hX) * (svqb2Factor hX)⁻¹`. -/
theorem tall_skinny_cholQR2_svqb2_witness_fin_four_two :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 0, 2]
    let X : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if h : (i : ℕ) < 2 then R ⟨i, h⟩ j else 0
    ∃ hX : (Xᵀ * X).PosDef,
      X.rank = 2 ∧
      cholQR2R hX = R ∧
      IsQlessQRFactor X R ∧
      (X * svqb2Factor hX).IsUnitaryCols ∧
      X = (X * svqb2Factor hX) * (svqb2Factor hX)⁻¹ := by
  dsimp only
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 0, 2]
  let X : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if h : (i : ℕ) < 2 then R ⟨i, h⟩ j else 0
  have hR_tri : R.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_pos : ∀ i : Fin 2, 0 < R i i := by
    intro i
    fin_cases i <;> simp [R]
  have hgram : Xᵀ * X = Rᵀ * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, R, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hX : (Xᵀ * X).PosDef := by
    rw [hgram]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      (hR_tri.isUnit_of_diag_ne_zero fun i ↦ (hR_pos i).ne')
    simpa only [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same hinj
  have hchol1 : cholQR1R hX = R := by
    rw [cholQR1R_def]
    exact (hX.eq_choleskyUpper_of_isUpperTriangular hR_tri hR_pos hgram.symm).symm
  have hchol2 : cholQR2R hX = R := (cholQR2R_eq_cholQR1R hX).trans hchol1
  have hqless : IsQlessQRFactor X R :=
    (isQlessQRFactor_iff_transpose_mul_self_eq (by decide : 2 ≤ 4) X R).mpr ⟨hR_tri, hgram⟩
  exact ⟨hX, (posDef_transpose_mul_self_iff_rank_eq X).mp hX, hchol2, hqless,
    svqb2Factor_orthonormal_cols hX, svqb2Factor_eq_mul_inv hX⟩

end Witnesses

end Papers.arxiv_2603_20889
