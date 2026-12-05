module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import Papers.arxiv_2607_13382.GramConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Retained Whitened Interior-Block Conditioning and Weight-Normalization Invariance

Formalizes the scalar and system whitened weighted interior collocation blocks, deterministic and
high-probability spectral condition-number and singular-value ratio bounds, weight-normalization
invariance of the interior-block condition number, and a concrete anisotropic two-feature
non-vacuity witness of Linghu and Wang (2026) under standard Lean axioms.

## Main declarations

- Whitened interior blocks: `whitenedInteriorBlock`, `whitenedInteriorBlock_def`,
  `whitenedInteriorBlock_apply`, `whitenedInteriorBlock_eq_interiorBlock_mul_whiteningMatrix`,
  `transpose_mul_whitenedInteriorBlock_eq`, `systemWhitenedInteriorBlock`,
  `systemWhitenedInteriorBlock_def`, `systemWhitenedInteriorBlock_apply`,
  `transpose_mul_systemWhitenedInteriorBlock_eq`.
- Deterministic & probabilistic conditioning:
  `eigenvalue_bounds_of_loewner_sandwich`, `pinv_mul_transpose_pinv_eq_inv_of_mulVec_injective`,
  `cor_cond_deterministic`, `cor_cond_scalar`, `cor_cond_system`,
  `cor_cond_finitePool_scalar`, `cor_cond_finitePool_system`.
- Weight-normalization invariance:
  `whitenedInteriorBlock_normalizedWeights_eq_smul`,
  `whitenedInteriorBlock_normalizedWeights_cond`,
  `systemWhitenedInteriorBlock_normalizedWeights_eq_smul`,
  `systemWhitenedInteriorBlock_normalizedWeights_cond`.
- Non-vacuity witness: `conditioning_witness_fin_two`.

## Source correspondence

Section 4.1 (`\label{sec:analysis}`, lines 644–675) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\label{cor:cond}` (`\eqref{eq:retained-block-conditioning}`) and
`\label{rem:conditioning-scope}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Scalar and System Whitened Weighted Interior Blocks -/

section WhitenedInteriorBlock

variable {d s M N r : ℕ}

/-- Scalar whitened weighted interior block `A^⊥ ∈ ℝ^{N × r}` with row `i` equal to
`√(ω i) * ψ^⊥(x_i)^⊤`. -/
noncomputable def whitenedInteriorBlock (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (ω i) * whitenedResidual G r ψ (xPts i) j

theorem whitenedInteriorBlock_def (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    whitenedInteriorBlock G r ψ xPts ω =
      Matrix.of fun i j ↦ Real.sqrt (ω i) * whitenedResidual G r ψ (xPts i) j := by rfl

@[simp, grind =]
theorem whitenedInteriorBlock_apply (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    whitenedInteriorBlock G r ψ xPts ω i j =
      Real.sqrt (ω i) * whitenedResidual G r ψ (xPts i) j := by rfl

/-- Factorization through the unwhitened interior collocation block: when `ψ = residualVector L φ`,
`whitenedInteriorBlock G r ψ xPts ω = interiorBlock L φ xPts ω * whiteningMatrix G r`. -/
theorem whitenedInteriorBlock_eq_interiorBlock_mul_whiteningMatrix
    (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (φ : Fin M → (EuclideanSpace ℝ (Fin d) → ℝ))
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    whitenedInteriorBlock G r (residualVector L φ) xPts ω =
      interiorBlock L φ xPts ω * whiteningMatrix G r := by
  ext i j; rw [whitenedInteriorBlock_apply, Matrix.mul_apply]
  simp only [interiorBlock_apply, residualVector_apply, whitenedResidual_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exact Gram factorization `(A^⊥)ᵀ * A^⊥ = empiricalWhitenedGram G r ψ xPts ω` for nonnegative
weights `ω_i ≥ 0`. -/
theorem transpose_mul_whitenedInteriorBlock_eq (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (whitenedInteriorBlock G r ψ xPts ω)ᵀ * whitenedInteriorBlock G r ψ xPts ω =
      empiricalWhitenedGram G r ψ xPts ω := by
  ext j k; rw [Matrix.mul_apply, empiricalWhitenedGram_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, whitenedInteriorBlock_apply]
  calc
    Real.sqrt (ω i) * whitenedResidual G r ψ (xPts i) j *
        (Real.sqrt (ω i) * whitenedResidual G r ψ (xPts i) k) =
        (Real.sqrt (ω i) * Real.sqrt (ω i)) *
          (whitenedResidual G r ψ (xPts i) j * whitenedResidual G r ψ (xPts i) k) := by ring
    _ = ω i * (whitenedResidual G r ψ (xPts i) j * whitenedResidual G r ψ (xPts i) k) := by
      rw [Real.mul_self_sqrt (hω i)]

/-- System whitened weighted interior block `A_sys^⊥ ∈ ℝ^{(N × s) × r}` stacking the `s` rows
`√(ω i) * (Ψ(x_i) T_r)_{a,:}` from each sampled point block `i`. -/
noncomputable def systemWhitenedInteriorBlock (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    Matrix (Fin N × Fin s) (Fin r) ℝ :=
  Matrix.of fun p j ↦ Real.sqrt (ω p.1) * (Ψ (xPts p.1) * whiteningMatrix G r) p.2 j

theorem systemWhitenedInteriorBlock_def (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) :
    systemWhitenedInteriorBlock G r Ψ xPts ω =
      Matrix.of fun p j ↦ Real.sqrt (ω p.1) * (Ψ (xPts p.1) * whiteningMatrix G r) p.2 j := by
  rfl

@[simp, grind =]
theorem systemWhitenedInteriorBlock_apply (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ) (p : Fin N × Fin s) (j : Fin r) :
    systemWhitenedInteriorBlock G r Ψ xPts ω p j =
      Real.sqrt (ω p.1) * (Ψ (xPts p.1) * whiteningMatrix G r) p.2 j := by rfl

/-- Exact system Gram factorization
`(A_sys^⊥)ᵀ * A_sys^⊥ = systemEmpiricalWhitenedGram G r Ψ xPts ω` for nonnegative weights
`ω_i ≥ 0`. -/
theorem transpose_mul_systemWhitenedInteriorBlock_eq (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) {ω : Fin N → ℝ} (hω : ∀ i, 0 ≤ ω i) :
    (systemWhitenedInteriorBlock G r Ψ xPts ω)ᵀ * systemWhitenedInteriorBlock G r Ψ xPts ω =
      systemEmpiricalWhitenedGram G r Ψ xPts ω := by
  ext j k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, systemEmpiricalWhitenedGram_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  have hmat : ((whiteningMatrix G r)ᵀ * (Ψ (xPts i))ᵀ * Ψ (xPts i) * whiteningMatrix G r) j k =
      ((Ψ (xPts i) * whiteningMatrix G r)ᵀ * (Ψ (xPts i) * whiteningMatrix G r)) j k := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmat, Matrix.mul_apply]
  calc
    ∑ a : Fin s, (systemWhitenedInteriorBlock G r Ψ xPts ω)ᵀ j (i, a) *
        systemWhitenedInteriorBlock G r Ψ xPts ω (i, a) k =
        ∑ a : Fin s, (Real.sqrt (ω i) * Real.sqrt (ω i)) *
          ((Ψ (xPts i) * whiteningMatrix G r)ᵀ j a *
            (Ψ (xPts i) * whiteningMatrix G r) a k) :=
      Finset.sum_congr rfl fun a _ ↦ by
        simp only [Matrix.transpose_apply, systemWhitenedInteriorBlock_apply]; ring
    _ = ω i * ∑ a : Fin s, (Ψ (xPts i) * whiteningMatrix G r)ᵀ j a *
          (Ψ (xPts i) * whiteningMatrix G r) a k := by
      rw [← Finset.mul_sum, Real.mul_self_sqrt (hω i)]

end WhitenedInteriorBlock

/-! ### 2. Deterministic and Probabilistic Conditioning of the Retained Interior Block -/

section DeterministicConditioning

open scoped Matrix.Norms.L2Operator

/-- If a real Hermitian matrix `G : Matrix (Fin r) (Fin r) ℝ` (`1 ≤ r`) satisfies
`a • 1 ≤ G ≤ b • 1`, then `a ≤ λ_min(G)` and `λ_max(G) ≤ b`. -/
theorem eigenvalue_bounds_of_loewner_sandwich {r : ℕ} (hr1 : 1 ≤ r)
    {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.IsHermitian) {a b : ℝ}
    (hlo : a • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ G)
    (hhi : G ≤ b • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    a ≤ hG.minEigenvalue ∧ hG.maxEigenvalue ≤ b := by
  have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
  have hpt (i : Fin r) : a ≤ hG.eigenvalues i ∧ hG.eigenvalues i ≤ b := by
    let v := hG.eigenvectorBasis i
    have hv_norm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v
      rw [EuclideanSpace.inner_eq_star_dotProduct, hG.eigenvectorBasis.norm_eq_one i] at hi
      simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial, dotProduct_comm] using hi
    have hv_eig : G *ᵥ v.ofLp = hG.eigenvalues i • v.ofLp := by
      simpa only [RCLike.real_smul_eq_coe_smul] using hG.mulVec_eigenvectorBasis i
    have h1 := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg v.ofLp
    have h2 := (Matrix.le_iff.mp hhi).re_dotProduct_nonneg v.ofLp
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hv_eig] at h1 h2
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_norm,
      mul_one, mul_one, sub_nonneg] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨iMin, hiMin⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨iMax, hiMax⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  exact ⟨hiMin ▸ (hpt iMin).1, hiMax ▸ (hpt iMax).2⟩

/-- For a full-column-rank real matrix `A : Matrix m n ℝ`,
`A.pinv * (A.pinv)ᵀ = (Aᵀ * A)⁻¹` and `‖A.pinv‖ ^ 2 = ‖(Aᵀ * A)⁻¹‖`. -/
theorem pinv_mul_transpose_pinv_eq_inv_of_mulVec_injective {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) :
    A.pinv * (A.pinv)ᵀ = (Aᵀ * A)⁻¹ ∧ ‖A.pinv‖ ^ 2 = ‖(Aᵀ * A)⁻¹‖ := by
  have hunit : IsUnit (Aᵀ * A) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsymm : ((Aᵀ * A)⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hA
  have hprod : A.pinv * (A.pinv)ᵀ = (Aᵀ * A)⁻¹ := by
    calc
      A.pinv * (A.pinv)ᵀ = ((Aᵀ * A)⁻¹ * Aᵀ) * ((Aᵀ * A)⁻¹ * Aᵀ)ᵀ := by rw [hpinv]
      _ = (Aᵀ * A)⁻¹ * (Aᵀ * A) * ((Aᵀ * A)⁻¹)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = (Aᵀ * A)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, hsymm]
  have hnorm : ‖A.pinv‖ ^ 2 = ‖(Aᵀ * A)⁻¹‖ := by
    calc
      ‖A.pinv‖ ^ 2 = ‖(A.pinv)ᴴ‖ * ‖(A.pinv)ᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose, sq]
      _ = ‖(A.pinv)ᴴᴴ * (A.pinv)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self (A.pinv)ᴴ).symm
      _ = ‖A.pinv * (A.pinv)ᵀ‖ := by
        rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ‖(Aᵀ * A)⁻¹‖ := by rw [hprod]
  exact ⟨hprod, hnorm⟩

private lemma singularValues_sq_eq_eigenvalues₀ {m : Type*} [Fintype m] {r : ℕ}
    (A : Matrix m (Fin r) ℝ) (k : Fin (Fintype.card (Fin r))) (hG : (Aᵀ * A).IsHermitian) :
    A.toEuclideanLin.singularValues k ^ 2 = hG.eigenvalues₀ k := by
  classical
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = Fintype.card (Fin r) :=
    finrank_euclideanSpace
  rw [A.toEuclideanLin.sq_singularValues_fin hfin k]
  have hadj : LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin = (Aᵀ * A).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hadj
    A.toEuclideanLin.isSymmetric_adjoint_comp_self (Matrix.isSymmetric_toEuclideanLin_iff.mpr hG)
    hfin) k

/-- Deterministic interior-block conditioning: for any matrix `A : Matrix m (Fin r) ℝ` with
`1 ≤ r` and `0 ≤ ε < 1`, if `(1 - ε) • I_r ≤ Aᵀ A ≤ (1 + ε) • I_r`, then `Aᵀ A` is positive
definite, `A.toEuclideanLin` is injective (`A.rank = r`), `‖A‖ ≤ √(1 + ε)`,
`‖A⁺‖ ≤ (√(1 - ε))⁻¹`, `‖A‖ * ‖A⁺‖ ≤ √((1 + ε) / (1 - ε))`, the `r`-th singular value
`σ_r(A)` is strictly positive, and the singular-value ratio `σ₁(A) / σ_r(A)` is at most
`√((1 + ε) / (1 - ε))`. -/
theorem cor_cond_deterministic {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ} (hr1 : 1 ≤ r)
    (A : Matrix m (Fin r) ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ Aᵀ * A)
    (hhi : Aᵀ * A ≤ (1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    (Aᵀ * A).PosDef ∧ Function.Injective A.toEuclideanLin ∧ A.rank = r ∧
      ‖A‖ ≤ Real.sqrt (1 + ε) ∧ ‖A.pinv‖ ≤ (Real.sqrt (1 - ε))⁻¹ ∧
      ‖A‖ * ‖A.pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
      0 < A.toEuclideanLin.singularValues (r - 1) ∧
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (r - 1) ≤
        Real.sqrt ((1 + ε) / (1 - ε)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pε : 0 ≤ 1 + ε := by linarith
  have hGpsd : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hGH : (Aᵀ * A).IsHermitian := hGpsd.isHermitian
  obtain ⟨hmin_ge, hmax_le⟩ := eigenvalue_bounds_of_loewner_sandwich hr1 hGH hlo hhi
  have hGpd : (Aᵀ * A).PosDef := hGH.posDef_iff_minEigenvalue_pos.mpr (h1mε.trans_le hmin_ge)
  have hunit : IsUnit (Aᵀ * A) := hGpd.isUnit
  have hinj_mv : Function.Injective A.mulVec := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hunit
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mp hunit
  have hinj_lin : Function.Injective A.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hinj_mv (congrArg WithLp.ofLp hxy))
  have hrank : A.rank = r := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hunit
    simpa only [Fintype.card_fin] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card A).mp hunit
  have hnormA : ‖A‖ ≤ Real.sqrt (1 + ε) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, hGpsd.l2_opNorm_eq_maxEigenvalue]
    exact hmax_le
  have hnormPinv : ‖A.pinv‖ ≤ (Real.sqrt (1 - ε))⁻¹ := by
    rw [← Real.sqrt_inv]
    refine Real.le_sqrt_of_sq_le ?_
    rw [(pinv_mul_transpose_pinv_eq_inv_of_mulVec_injective hinj_mv).2,
      hGpd.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ h1mε hmin_ge
  have hcond : ‖A‖ * ‖A.pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) := by
    calc ‖A‖ * ‖A.pinv‖ ≤ Real.sqrt (1 + ε) * (Real.sqrt (1 - ε))⁻¹ :=
          mul_le_mul hnormA hnormPinv (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + ε) / Real.sqrt (1 - ε) := by rw [div_eq_mul_inv]
      _ = Real.sqrt ((1 + ε) / (1 - ε)) := (Real.sqrt_div h1pε _).symm
  have hsv0_le : A.toEuclideanLin.singularValues 0 ≤ Real.sqrt (1 + ε) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq := singularValues_sq_eq_eigenvalues₀ A ⟨0, Fintype.card_pos⟩ hGH
    change A.toEuclideanLin.singularValues 0 ^ 2 = _ at hsq
    rw [hsq, ← hGH.maxEigenvalue_def]; exact hmax_le
  have hsvr_ge : Real.sqrt (1 - ε) ≤ A.toEuclideanLin.singularValues (r - 1) := by
    have hsq := singularValues_sq_eq_eigenvalues₀ A
      ⟨Fintype.card (Fin r) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ hGH
    have hidx : (⟨Fintype.card (Fin r) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
        Fin (Fintype.card (Fin r))).1 = r - 1 := by simp [Fintype.card_fin]
    rw [hidx, ← hGH.minEigenvalue_eq_eigenvalues₀_last] at hsq
    exact (Real.sqrt_le_iff).mpr ⟨A.toEuclideanLin.singularValues_nonneg _, hsq.symm ▸ hmin_ge⟩
  have hsvr_pos : 0 < A.toEuclideanLin.singularValues (r - 1) :=
    (Real.sqrt_pos.mpr h1mε).trans_le hsvr_ge
  have hsv_cond :
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (r - 1) ≤
        Real.sqrt ((1 + ε) / (1 - ε)) :=
    (div_le_div₀ (Real.sqrt_nonneg _) hsv0_le (Real.sqrt_pos.mpr h1mε) hsvr_ge).trans_eq
      (Real.sqrt_div h1pε _).symm
  exact ⟨hGpd, hinj_lin, hrank, hnormA, hnormPinv, hcond, hsvr_pos, hsv_cond⟩

/-- Scalar population conditioning of the retained whitened interior block: under
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)`, with `christoffelSampleMeasure`-probability at least
`1 - δ`, `whitenedInteriorBlock` has full column rank `r`, injective `toEuclideanLin`, strictly
positive `r`-th singular value, and spectral condition number
`‖A^⊥‖ * ‖(A^⊥)⁺‖ ≤ √((1 + ε) / (1 - ε))` as well as singular-value ratio
`σ₁(A^⊥) / σ_r(A^⊥) ≤ √((1 + ε) / (1 - ε))`. -/
theorem cor_cond_scalar {d M r N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := residualGram ψ μ
    let A := fun pts ↦ whitenedInteriorBlock G r ψ pts (fun i ↦ christoffelWeight G r ψ N (pts i))
    (christoffelSampleMeasure G r ψ μ N).real
      {pts | Function.Injective (A pts).toEuclideanLin ∧ (A pts).rank = r ∧
        ‖A pts‖ * ‖(A pts).pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
        0 < (A pts).toEuclideanLin.singularValues (r - 1) ∧
        (A pts).toEuclideanLin.singularValues 0 /
            (A pts).toEuclideanLin.singularValues (r - 1) ≤
          Real.sqrt ((1 + ε) / (1 - ε))} ≥ 1 - δ := by
  intro G A
  have := isProbabilityMeasure_christoffelSampleMeasure hψ hr1 hrM hpos (N := N)
  refine (thm_sc_scalar hψ hr1 hrM hpos hε0 hε1 hδ0 hδ1 hN).trans (measureReal_mono ?_)
  intro pts ⟨_, hlo, hhi⟩
  have hgram : (A pts)ᵀ * A pts =
      empiricalWhitenedGram G r ψ pts (fun i ↦ christoffelWeight G r ψ N (pts i)) :=
    transpose_mul_whitenedInteriorBlock_eq G r ψ pts
      fun i ↦ christoffelWeight_nonneg G r ψ N (pts i)
  have hdet := cor_cond_deterministic hr1 (A pts) hε0.le hε1 (hgram ▸ hlo) (hgram ▸ hhi)
  exact ⟨hdet.2.1, hdet.2.2.1, hdet.2.2.2.2.2.1, hdet.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2⟩

/-- System population conditioning of the retained whitened interior block: under
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)`, with `systemChristoffelSampleMeasure`-probability at
least `1 - δ`, `systemWhitenedInteriorBlock` has full column rank `r`, injective `toEuclideanLin`,
strictly positive `r`-th singular value, and spectral condition number and singular-value ratio at
most `√((1 + ε) / (1 - ε))`. -/
theorem cor_cond_system {d s M r N : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := systemGram Ψ μ
    let A := fun pts ↦
      systemWhitenedInteriorBlock G r Ψ pts (fun i ↦ systemChristoffelWeight G r Ψ N (pts i))
    (systemChristoffelSampleMeasure G r Ψ μ N).real
      {pts | Function.Injective (A pts).toEuclideanLin ∧ (A pts).rank = r ∧
        ‖A pts‖ * ‖(A pts).pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
        0 < (A pts).toEuclideanLin.singularValues (r - 1) ∧
        (A pts).toEuclideanLin.singularValues 0 /
            (A pts).toEuclideanLin.singularValues (r - 1) ≤
          Real.sqrt ((1 + ε) / (1 - ε))} ≥ 1 - δ := by
  intro G A
  have := isProbabilityMeasure_systemChristoffelSampleMeasure hΨ hr1 hrM hpos (N := N)
  refine (thm_sc_system hΨ hr1 hrM hpos hε0 hε1 hδ0 hδ1 hN).trans (measureReal_mono ?_)
  intro pts ⟨_, hlo, hhi⟩
  have hgram : (A pts)ᵀ * A pts =
      systemEmpiricalWhitenedGram G r Ψ pts (fun i ↦ systemChristoffelWeight G r Ψ N (pts i)) :=
    transpose_mul_systemWhitenedInteriorBlock_eq G r Ψ pts
      fun i ↦ systemChristoffelWeight_nonneg G r Ψ N (pts i)
  have hdet := cor_cond_deterministic hr1 (A pts) hε0.le hε1 (hgram ▸ hlo) (hgram ▸ hhi)
  exact ⟨hdet.2.1, hdet.2.2.1, hdet.2.2.2.2.2.1, hdet.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2⟩

/-- Scalar finite-candidate conditioning of the retained whitened interior block: conditional on
`(xQ, wQ)` used to construct `G_Q = quadratureGram xQ wQ ψ`, with
`finitePoolSampleMeasure`-probability at least `1 - δ`, `whitenedInteriorBlock` has full column
rank `r`, strictly positive `r`-th singular value, and spectral condition number and
singular-value ratio at most `√((1 + ε) / (1 - ε))`. -/
theorem cor_cond_finitePool_scalar {d M Q r N : ℕ}
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hpos : 0 < eigenval0 (posSemidef_quadratureGram xQ hwQ ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := quadratureGram xQ wQ ψ
    let hSP : 0 < candidateScoreSum wQ xQ (residualChristoffel G r ψ) := by
      rw [(candidateGram_quadrature_eq_one xQ hwQ hr1 hrM ψ hpos).2]
      exact Nat.cast_pos.mpr hr1
    let A := fun idx : Fin N → Fin Q ↦ whitenedInteriorBlock G r ψ (fun i ↦ xQ (idx i))
      (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i))
    (finitePoolSampleMeasure wQ xQ (residualChristoffel G r ψ) hwQ
      (fun q ↦ residualChristoffel_nonneg G r ψ (xQ q)) hSP N).real
      {idx | Function.Injective (A idx).toEuclideanLin ∧ (A idx).rank = r ∧
        ‖A idx‖ * ‖(A idx).pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
        0 < (A idx).toEuclideanLin.singularValues (r - 1) ∧
        (A idx).toEuclideanLin.singularValues 0 /
            (A idx).toEuclideanLin.singularValues (r - 1) ≤
          Real.sqrt ((1 + ε) / (1 - ε))} ≥ 1 - δ := by
  intro G hSP A
  refine (thm_sc_finitePool_scalar xQ hwQ hr1 hrM ψ hpos hε0 hε1 hδ0 hδ1 hN).trans
    (measureReal_mono ?_)
  intro idx ⟨_, hlo, hhi⟩
  have hgram : (A idx)ᵀ * A idx =
      empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i))
        (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i)) :=
    transpose_mul_whitenedInteriorBlock_eq G r ψ (fun i ↦ xQ (idx i)) fun i ↦
      finitePoolWeight_nonneg hwQ xQ (fun q ↦ residualChristoffel_nonneg G r ψ (xQ q)) N (idx i)
  have hdet := cor_cond_deterministic hr1 (A idx) hε0.le hε1 (hgram ▸ hlo) (hgram ▸ hhi)
  exact ⟨hdet.2.1, hdet.2.2.1, hdet.2.2.2.2.2.1, hdet.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2⟩

/-- System finite-candidate conditioning of the retained whitened interior block: conditional on
`(xQ, wQ)` used to construct `G_Q = systemQuadratureGram xQ wQ Ψ`, with
`finitePoolSampleMeasure`-probability at least `1 - δ`, `systemWhitenedInteriorBlock` has full
column rank `r`, strictly positive `r`-th singular value, and spectral condition number and
singular-value ratio at most `√((1 + ε) / (1 - ε))`. -/
theorem cor_cond_finitePool_system {d s M Q r N : ℕ}
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hpos : 0 < eigenval0 (posSemidef_systemQuadratureGram xQ hwQ Ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := systemQuadratureGram xQ wQ Ψ
    let hSP : 0 < candidateScoreSum wQ xQ (systemChristoffel G r Ψ) := by
      rw [(systemCandidateGram_quadrature_eq_one xQ hwQ hr1 hrM Ψ hpos).2]
      exact Nat.cast_pos.mpr hr1
    let A := fun idx : Fin N → Fin Q ↦ systemWhitenedInteriorBlock G r Ψ (fun i ↦ xQ (idx i))
      (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i))
    (finitePoolSampleMeasure wQ xQ (systemChristoffel G r Ψ) hwQ
      (fun q ↦ systemChristoffel_nonneg G r Ψ (xQ q)) hSP N).real
      {idx | Function.Injective (A idx).toEuclideanLin ∧ (A idx).rank = r ∧
        ‖A idx‖ * ‖(A idx).pinv‖ ≤ Real.sqrt ((1 + ε) / (1 - ε)) ∧
        0 < (A idx).toEuclideanLin.singularValues (r - 1) ∧
        (A idx).toEuclideanLin.singularValues 0 /
            (A idx).toEuclideanLin.singularValues (r - 1) ≤
          Real.sqrt ((1 + ε) / (1 - ε))} ≥ 1 - δ := by
  intro G hSP A
  refine (thm_sc_finitePool_system xQ hwQ hr1 hrM Ψ hpos hε0 hε1 hδ0 hδ1 hN).trans
    (measureReal_mono ?_)
  intro idx ⟨_, hlo, hhi⟩
  have hgram : (A idx)ᵀ * A idx =
      systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
        (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i)) :=
    transpose_mul_systemWhitenedInteriorBlock_eq G r Ψ (fun i ↦ xQ (idx i)) fun i ↦
      finitePoolWeight_nonneg hwQ xQ (fun q ↦ systemChristoffel_nonneg G r Ψ (xQ q)) N (idx i)
  have hdet := cor_cond_deterministic hr1 (A idx) hε0.le hε1 (hgram ▸ hlo) (hgram ▸ hhi)
  exact ⟨hdet.2.1, hdet.2.2.1, hdet.2.2.2.2.2.1, hdet.2.2.2.2.2.2.1, hdet.2.2.2.2.2.2.2⟩

end DeterministicConditioning

/-! ### 3. Weight-Normalization Invariance -/

section WeightNormalizationInvariance

open scoped Matrix.Norms.L2Operator

variable {d s M N : ℕ}

private lemma l2_opNorm_mul_l2_opNorm_pinv_smul_general {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {c : ℝ} (hc : c ≠ 0) :
    ‖c • A‖ * ‖(c • A).pinv‖ = ‖A‖ * ‖A.pinv‖ := by
  have hpinv : (c • A).pinv = c⁻¹ • A.pinv := by
    refine (Matrix.pinv_eq_iff_isMoorePenroseInverse (A := c • A) (G := c⁻¹ • A.pinv)).mpr ?_
    have hmp := Matrix.isMoorePenroseInverse_pinv A
    rw [Matrix.isMoorePenroseInverse_iff] at hmp ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [show c * (c⁻¹ * c) = c by field_simp, hmp.1]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [show c⁻¹ * (c * c⁻¹) = c⁻¹ by field_simp, hmp.2.1]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
        hmp.2.2.1]
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        hmp.2.2.2]
  rw [hpinv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  calc (|c| * ‖A‖) * (|c|⁻¹ * ‖A.pinv‖) = (|c| * |c|⁻¹) * (‖A‖ * ‖A.pinv‖) := by ring
    _ = ‖A‖ * ‖A.pinv‖ := by rw [mul_inv_cancel₀ habs, one_mul]

/-- Weight normalization rescales `whitenedInteriorBlock` by `(∑ j, ω_j)^{-1/2}` when
`0 ≤ ∑ j, ω_j`. -/
theorem whitenedInteriorBlock_normalizedWeights_eq_smul
    (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (hsum : 0 ≤ ∑ j : Fin N, ω j) :
    whitenedInteriorBlock G r ψ xPts (normalizedWeights ω) =
      (Real.sqrt (∑ j : Fin N, ω j))⁻¹ • whitenedInteriorBlock G r ψ xPts ω := by
  ext i j
  rw [whitenedInteriorBlock_apply, Matrix.smul_apply, whitenedInteriorBlock_apply,
    normalizedWeights_def, Real.sqrt_div' _ hsum, smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- Normalizing positive weights preserves the spectral condition number `‖A^⊥‖ * ‖(A^⊥)⁺‖`. -/
theorem whitenedInteriorBlock_normalizedWeights_cond
    (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (hsum : 0 < ∑ j : Fin N, ω j) :
    ‖whitenedInteriorBlock G r ψ xPts (normalizedWeights ω)‖ *
        ‖(whitenedInteriorBlock G r ψ xPts (normalizedWeights ω)).pinv‖ =
      ‖whitenedInteriorBlock G r ψ xPts ω‖ *
        ‖(whitenedInteriorBlock G r ψ xPts ω).pinv‖ := by
  rw [whitenedInteriorBlock_normalizedWeights_eq_smul G r ψ xPts ω hsum.le]
  exact l2_opNorm_mul_l2_opNorm_pinv_smul (whitenedInteriorBlock G r ψ xPts ω)
    (inv_ne_zero (Real.sqrt_pos.mpr hsum).ne')

/-- Weight normalization rescales `systemWhitenedInteriorBlock` by `(∑ j, ω_j)^{-1/2}` when
`0 ≤ ∑ j, ω_j`. -/
theorem systemWhitenedInteriorBlock_normalizedWeights_eq_smul
    (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (hsum : 0 ≤ ∑ j : Fin N, ω j) :
    systemWhitenedInteriorBlock G r Ψ xPts (normalizedWeights ω) =
      (Real.sqrt (∑ j : Fin N, ω j))⁻¹ • systemWhitenedInteriorBlock G r Ψ xPts ω := by
  ext p j
  rw [systemWhitenedInteriorBlock_apply, Matrix.smul_apply, systemWhitenedInteriorBlock_apply,
    normalizedWeights_def, Real.sqrt_div' _ hsum, smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- Normalizing positive weights preserves the system interior-block condition number
`‖A_sys^⊥‖ * ‖(A_sys^⊥)⁺‖`. -/
theorem systemWhitenedInteriorBlock_normalizedWeights_cond
    (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (xPts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (hsum : 0 < ∑ j : Fin N, ω j) :
    ‖systemWhitenedInteriorBlock G r Ψ xPts (normalizedWeights ω)‖ *
        ‖(systemWhitenedInteriorBlock G r Ψ xPts (normalizedWeights ω)).pinv‖ =
      ‖systemWhitenedInteriorBlock G r Ψ xPts ω‖ *
        ‖(systemWhitenedInteriorBlock G r Ψ xPts ω).pinv‖ := by
  rw [systemWhitenedInteriorBlock_normalizedWeights_eq_smul G r Ψ xPts ω hsum.le]
  exact l2_opNorm_mul_l2_opNorm_pinv_smul_general (systemWhitenedInteriorBlock G r Ψ xPts ω)
    (inv_ne_zero (Real.sqrt_pos.mpr hsum).ne')

end WeightNormalizationInvariance

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `M = 2, r = 2` non-vacuity witness on an anisotropic two-feature orthogonal family
(`G = diag(2, 1/2)`, population condition ratio `4`), instantiating `thm_sc_scalar` and
`cor_cond_scalar` jointly at `ε = 1 / 2`, `δ = 1 / 2`, `N = 60`. -/
theorem conditioning_witness_fin_two :
    let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let xQ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun q ↦ if q = 0 then 0 else p₁
    let wQ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := weightedDiracMeasure xQ wQ
    let ψ : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ :=
      fun x m ↦ if m = 0 then (if x 0 = 0 then 2 else 0) else (if x 0 = 0 then 0 else 1)
    let G := residualGram ψ μ
    let A := fun pts ↦ whitenedInteriorBlock G 2 ψ pts (fun i ↦ christoffelWeight G 2 ψ 60 (pts i))
    G = Matrix.diagonal ![(2 : ℝ), 1 / 2] ∧
      (christoffelSampleMeasure G 2 ψ μ 60).real
        {pts | ‖empiricalWhitenedGram G 2 ψ pts (fun i ↦ christoffelWeight G 2 ψ 60 (pts i)) - 1‖ ≤
              (1 / 2 : ℝ) ∧
            (1 - (1 / 2 : ℝ)) • 1 ≤
              empiricalWhitenedGram G 2 ψ pts (fun i ↦ christoffelWeight G 2 ψ 60 (pts i)) ∧
            empiricalWhitenedGram G 2 ψ pts (fun i ↦ christoffelWeight G 2 ψ 60 (pts i)) ≤
              (1 + (1 / 2 : ℝ)) • 1} ≥ 1 / 2 ∧
      (christoffelSampleMeasure G 2 ψ μ 60).real
        {pts | Function.Injective (A pts).toEuclideanLin ∧ (A pts).rank = 2 ∧
          ‖A pts‖ * ‖(A pts).pinv‖ ≤
            Real.sqrt ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ))) ∧
          0 < (A pts).toEuclideanLin.singularValues 1 ∧
          (A pts).toEuclideanLin.singularValues 0 /
              (A pts).toEuclideanLin.singularValues 1 ≤
            Real.sqrt ((1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)))} ≥ 1 / 2 := by
  intro p₁ xQ wQ μ ψ G A
  have hwQ : ∀ q, 0 ≤ wQ q := fun _ ↦ by norm_num
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_weightedDiracMeasure xQ hwQ (by simp [wQ])
  have hψ : ∀ m : Fin 2, MemLp (fun x ↦ ψ x m) 2 μ := fun m ↦ by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ψ x m) := by
      have h0 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      by_cases hm0 : m = 0
      · simp only [ψ, hm0, ↓reduceIte]
        exact Measurable.ite (h0 (measurableSet_singleton 0)) measurable_const measurable_const
      · simp only [ψ, hm0, ↓reduceIte]
        exact Measurable.ite (h0 (measurableSet_singleton 0)) measurable_const measurable_const
    exact MemLp.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
      fin_cases m <;> dsimp only [ψ] <;> split_ifs <;> norm_num)
  have hG : G = Matrix.diagonal ![(2 : ℝ), 1 / 2] := by
    have hq := quadratureGram_eq_residualGram xQ hwQ ψ
    change residualGram ψ (weightedDiracMeasure xQ wQ) = _
    rw [← hq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadratureGram_def, ψ, xQ, p₁, wQ, Matrix.vecMulVec_apply, Fin.sum_univ_two]
  have hGunit : IsUnit G := by
    rw [Matrix.isUnit_iff_isUnit_det, hG, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hGpos : 0 < eigenval0 (posSemidef_residualGram hψ) ⟨1, by norm_num⟩ := by
    rw [eigenval0_pos_iff_lt_rank]
    have hrk : G.rank = 2 := le_antisymm
      (G.rank_le_card_height.trans_eq (Fintype.card_fin 2)) (by
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = G * G⁻¹ :=
          (Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hGunit)).symm
        calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
          _ = (G * G⁻¹).rank := congrArg Matrix.rank h1
          _ ≤ G.rank := Matrix.rank_mul_le_left G G⁻¹)
    change 1 < G.rank; omega
  have hN : (3 / (1 / 2 : ℝ) ^ 2) * (2 : ℝ) * Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) ≤ (60 : ℝ) := by
    have hlog8 : Real.log (2 * (2 : ℝ) / (1 / 2 : ℝ)) = 3 * Real.log 2 := by
      rw [show 2 * (2 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [hlog8]; linarith [Real.log_two_lt_d9]
  refine ⟨hG, ?_, ?_⟩
  · simpa only [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num] using
      thm_sc_scalar hψ (by norm_num) (le_refl 2) hGpos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hN
  · simpa only [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num] using
      cor_cond_scalar hψ (by norm_num) (le_refl 2) hGpos (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hN

end Witnesses

end Papers.arxiv_2607_13382
