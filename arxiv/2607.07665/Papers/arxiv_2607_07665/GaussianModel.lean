module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, "Guidance Breaks the Fitted
   Operator: A Terminal-Fitted Repair for Classifier-Free Guidance", arXiv:2607.07665 (v1),
   https://arxiv.org/abs/2607.07665v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2607_07665.Defs
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Commuting Class--Marginal Gaussian Model and Spectral Coordinate Decoupling

Formalizes the commuting class--marginal multivariate Gaussian calibration model, simultaneous
orthonormal diagonalization, exact linear Gaussian posterior-mean denoiser, Tweedie positive
semidefinite residual-exponent cap, and coordinate-wise decoupling of the guided velocity field,
frozen DDIM+CFG step, and guided fitted step for Shiheng Zhang, *Guidance Breaks the Fitted
Operator: A Terminal-Fitted Repair for Classifier-Free Guidance* (`arXiv:2607.07665v1`).

## Main declarations

* `Papers.arxiv_2607_07665.classLaw`, `marginalLaw`, `IsCommutingClassMarginalPair`:
  centered Gaussian laws $\mathcal{N}(0, C_{\mathrm c})$ and $\mathcal{N}(0, C_{\mathrm u})$ and
  commuting class-subset covariance structure.
* `Papers.arxiv_2607_07665.IsCommutingClassMarginalPair.exists_shared_eigenbasis`,
  `isCommutingClassMarginalPair_of_shared_eigenbasis`: spectral equivalence between commuting
  Loewner-ordered positive semidefinite covariances and a shared orthonormal eigenbasis with
  $0 \le a_i \le b_i$.
* `Papers.arxiv_2607_07665.gaussianDenoiser`: linear Gaussian posterior-mean denoiser
  $C(C + \sigma^2 I)^{-1} x$.
* `Papers.arxiv_2607_07665.residual_eigenvalue_le_one_of_psd_jacobian`: for any linear denoiser
  with positive semidefinite Jacobian $J_D \succeq 0$, every eigenvalue of the residual operator
  $I - J_D$ is at most $1$.
* `Papers.arxiv_2607_07665.inner_guidedVelocity_gaussianDenoiser`,
  `inner_cfgFrozenStep_gaussianDenoiser`, `inner_guidedFittedStep_gaussianDenoiser`: coordinate
  decoupling of the guided velocity and discrete operators along any shared orthonormal eigenbasis.

## Source correspondence

* `guided_sections_2_3.tex:96-104`: `residual_eigenvalue_le_one_of_psd_jacobian` (quantitative
  residual-exponent cap $\le 1$ from $J_D \succeq 0$).
* `guided_sections_2_3.tex:116-145` (`hyp:commuting`, `eq:AB`, `eq:mu`):
  `classLaw`, `marginalLaw`, `IsCommutingClassMarginalPair`, `exists_shared_eigenbasis`,
  `isCommutingClassMarginalPair_of_shared_eigenbasis`, `gaussianDenoiser`,
  `inner_normalizedResidual_gaussianDenoiser`, `inner_guidedVelocity_gaussianDenoiser`.
* `guided_sections_2_3.tex:247-251` (`eq:Gcfg`): `inner_cfgFrozenStep_gaussianDenoiser`.
* `guided_sections_2_3.tex:422-427` (`eq:gfit-decomp`): `inner_guidedFittedStep_gaussianDenoiser`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07665

open scoped InnerProductSpace Matrix

/-! ### Tweedie positive-semidefinite Jacobian cap on residual exponents -/

section TweedieCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For any linear denoiser operator $J_D$ whose quadratic form is nonnegative (as holds for any
posterior-mean denoiser via Tweedie's covariance identity $J_D = \mathrm{Cov}(X_0 \mid x)/\sigma^2
\succeq 0$), every eigenvalue $\mu$ of the residual operator $I - J_D$ satisfies $\mu \le 1$. -/
theorem residual_eigenvalue_le_one_of_psd_jacobian (JD : E →ₗ[ℝ] E)
    (hpsd : ∀ v : E, 0 ≤ ⟪v, JD v⟫_ℝ) {v : E} (hv : v ≠ 0) {μ : ℝ}
    (heig : ((1 : E →ₗ[ℝ] E) - JD) v = μ • v) :
    μ ≤ 1 := by
  have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hJDv : JD v = (1 - μ) • v := by
    have h1 : v - JD v = μ • v := by simpa [LinearMap.sub_apply] using heig
    calc
      JD v = v - (v - JD v) := by abel
      _ = v - μ • v := by rw [h1]
      _ = (1 - μ) • v := by rw [sub_smul, one_smul]
  have hnonneg : 0 ≤ (1 - μ) * ‖v‖ ^ 2 := by
    have h0 := hpsd v
    rwa [hJDv, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
  linarith [nonneg_of_mul_nonneg_left hnonneg hv2]

end TweedieCap

/-! ### Commuting class--marginal Gaussian model and eigen-coordinate decoupling -/

section CommutingGaussianModel

variable {ι : Type*} [Fintype ι]

/-- Centered multivariate Gaussian class distribution $\mathcal{N}(0, C_{\mathrm c})$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def classLaw [DecidableEq ι] (Cc : Matrix ι ι ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian 0 Cc

theorem classLaw_eq [DecidableEq ι] (Cc : Matrix ι ι ℝ) :
    classLaw Cc = ProbabilityTheory.multivariateGaussian 0 Cc := by
  rfl

/-- Centered multivariate Gaussian marginal distribution $\mathcal{N}(0, C_{\mathrm u})$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def marginalLaw [DecidableEq ι] (Cu : Matrix ι ι ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian 0 Cu

theorem marginalLaw_eq [DecidableEq ι] (Cu : Matrix ι ι ℝ) :
    marginalLaw Cu = ProbabilityTheory.multivariateGaussian 0 Cu := by
  rfl

/-- Commuting class--marginal covariance structure: positive semidefinite class and marginal
covariances $(C_{\mathrm c}, C_{\mathrm u})$ satisfying $[C_{\mathrm c}, C_{\mathrm u}] = 0$ and
the class-subset Loewner ordering $C_{\mathrm c} \preceq C_{\mathrm u}$. -/
structure IsCommutingClassMarginalPair (Cc Cu : Matrix ι ι ℝ) : Prop where
  /-- The class covariance $C_{\mathrm c}$ is positive semidefinite. -/
  posSemidef_class : Cc.PosSemidef
  /-- The marginal covariance $C_{\mathrm u}$ is positive semidefinite. -/
  posSemidef_marginal : Cu.PosSemidef
  /-- The covariance matrices commute: $[C_{\mathrm c}, C_{\mathrm u}] = 0$. -/
  commute : Commute Cc Cu
  /-- Class-subset ordering: $C_{\mathrm u} - C_{\mathrm c}$ is positive semidefinite. -/
  class_le_marginal : (Cu - Cc).PosSemidef

private theorem inner_toEuclideanLin_eq_dotProduct [DecidableEq ι] (M : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = star v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- On any nonzero joint eigenvector of $(C_{\mathrm c}, C_{\mathrm u})$ under
`IsCommutingClassMarginalPair`, the eigenvalues satisfy $0 \le a \le b$. -/
theorem IsCommutingClassMarginalPair.eigenvalue_bounds_of_eigenvector [DecidableEq ι]
    {Cc Cu : Matrix ι ι ℝ} (h : IsCommutingClassMarginalPair Cc Cu)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) {a b : ℝ}
    (ha : Cc.toEuclideanLin v = a • v) (hb : Cu.toEuclideanLin v = b • v) :
    0 ≤ a ∧ a ≤ b := by
  have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hinner_self : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have ha_nonneg : 0 ≤ ⟪v, Cc.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact h.posSemidef_class.dotProduct_mulVec_nonneg v.ofLp
  rw [ha, real_inner_smul_right, hinner_self] at ha_nonneg
  have hba_nonneg : 0 ≤ ⟪v, (Cu - Cc).toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    exact h.class_le_marginal.dotProduct_mulVec_nonneg v.ofLp
  rw [map_sub, LinearMap.sub_apply, hb, ha, ← sub_smul, real_inner_smul_right,
    hinner_self] at hba_nonneg
  exact ⟨nonneg_of_mul_nonneg_left ha_nonneg hvnorm,
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hba_nonneg hvnorm)⟩

/-- Simultaneous orthonormal diagonalization: any commuting class--marginal covariance pair admits
an orthonormal eigenbasis of `EuclideanSpace ℝ ι` with joint eigenvalues $0 \le a_i \le b_i$. -/
theorem IsCommutingClassMarginalPair.exists_shared_eigenbasis [DecidableEq ι]
    {Cc Cu : Matrix ι ι ℝ} (h : IsCommutingClassMarginalPair Cc Cu) :
    ∃ (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ),
      (∀ i, Cc.toEuclideanLin (e i) = a i • e i) ∧
      (∀ i, Cu.toEuclideanLin (e i) = b i • e i) ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b i) := by
  classical
  let Tc : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Cc.toEuclideanLin
  let Tu : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Cu.toEuclideanLin
  have hTc : Tc.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr h.posSemidef_class.1
  have hTu : Tu.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr h.posSemidef_marginal.1
  have hcomm : Commute Tc Tu := by
    rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    ext x j
    change (Cc *ᵥ (Cu *ᵥ x.ofLp)) j = (Cu *ᵥ (Cc *ᵥ x.ofLp)) j
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h.commute.eq]
  let V : ℝ × ℝ → Submodule ℝ (EuclideanSpace ℝ ι) :=
    fun p ↦ Module.End.eigenspace Tc p.2 ⊓ Module.End.eigenspace Tu p.1
  have hInt : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hTc hTu hcomm
  have hOrth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hTc hTu
  let J := {p : ℝ × ℝ // V p ≠ ⊥}
  let _ : Fintype J := hInt.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hIntJ : DirectSum.IsInternal (fun p : J ↦ V p.1) :=
    DirectSum.isInternal_ne_bot_iff.mpr hInt
  have hOrthJ := hOrth.comp (Subtype.val_injective (p := fun p : ℝ × ℝ ↦ V p ≠ ⊥))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  let b0 := hIntJ.subordinateOrthonormalBasis hdim hOrthJ
  let idx : Fin (Fintype.card ι) → J :=
    fun j ↦ hIntJ.subordinateOrthonormalBasisIndex hdim j hOrthJ
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := b0.reindex eqv.symm
  let a : ι → ℝ := fun i ↦ (idx (eqv i)).1.2
  let b : ι → ℝ := fun i ↦ (idx (eqv i)).1.1
  have hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i := by
    intro i
    have hmem := hIntJ.subordinateOrthonormalBasis_subordinate hdim (eqv i) hOrthJ
    have hmem_c : b0 (eqv i) ∈ Module.End.eigenspace Tc (a i) := hmem.1
    simpa [e, Tc, OrthonormalBasis.reindex_apply] using Module.End.mem_eigenspace_iff.mp hmem_c
  have heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i := by
    intro i
    have hmem := hIntJ.subordinateOrthonormalBasis_subordinate hdim (eqv i) hOrthJ
    have hmem_u : b0 (eqv i) ∈ Module.End.eigenspace Tu (b i) := hmem.2
    simpa [e, Tu, OrthonormalBasis.reindex_apply] using Module.End.mem_eigenspace_iff.mp hmem_u
  refine ⟨e, a, b, hec, heu, fun i ↦ ?_⟩
  exact h.eigenvalue_bounds_of_eigenvector (e.orthonormal.ne_zero i) (hec i) (heu i)

/-- Converse spectral characterization: any pair of symmetric matrices simultaneously diagonalized
by an orthonormal eigenbasis with eigenvalues $0 \le a_i \le b_i$ forms a commuting class--marginal
pair. -/
theorem isCommutingClassMarginalPair_of_shared_eigenbasis [DecidableEq ι]
    {Cc Cu : Matrix ι ι ℝ} (hCc : Cc.IsHermitian) (hCu : Cu.IsHermitian)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (hab : ∀ i, 0 ≤ a i ∧ a i ≤ b i) :
    IsCommutingClassMarginalPair Cc Cu := by
  have quad_nonneg :
      ∀ (M : Matrix ι ι ℝ) (c : ι → ℝ),
        (∀ i, M.toEuclideanLin (e i) = c i • e i) → (∀ i, 0 ≤ c i) →
        ∀ x : ι → ℝ, 0 ≤ star x ⬝ᵥ M *ᵥ x := by
    intro M c hMe hc x
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hv_sum : v = ∑ i, ⟪e i, v⟫_ℝ • e i := (e.sum_repr' v).symm
    have hMv : M.toEuclideanLin v = ∑ i, (c i * ⟪e i, v⟫_ℝ) • e i := by
      conv_lhs => rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.map_smul, hMe i, smul_smul, mul_comm]
    have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = ∑ i, c i * ⟪e i, v⟫_ℝ ^ 2 := by
      rw [hMv, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm]
      ring
    have hdot : star x ⬝ᵥ M *ᵥ x = ⟪v, M.toEuclideanLin v⟫_ℝ :=
      (inner_toEuclideanLin_eq_dotProduct M v).symm
    rw [hdot, hinner]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have hCc_psd : Cc.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hCc (quad_nonneg Cc a hec fun i ↦ (hab i).1)
  have hCu_psd : Cu.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hCu
      (quad_nonneg Cu b heu fun i ↦ le_trans (hab i).1 (hab i).2)
  have hdiff_psd : (Cu - Cc).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hCu.sub hCc)
      (quad_nonneg (Cu - Cc) (fun i ↦ b i - a i) (fun i ↦ ?_) (fun i ↦ ?_))
    · rw [map_sub, LinearMap.sub_apply, heu i, hec i, sub_smul]
    · exact sub_nonneg.mpr (hab i).2
  have hcomm : Commute Cc Cu := by
    rw [commute_iff_eq]
    apply Matrix.toEuclideanLin.injective
    apply e.toBasis.ext
    intro i
    have hmul : ∀ (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι),
        (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
      intro A B v
      ext j
      change ((A * B) *ᵥ v.ofLp) j = (A *ᵥ (B *ᵥ v.ofLp)) j
      rw [Matrix.mulVec_mulVec]
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hmul, hmul, heu i, LinearMap.map_smul, hec i, LinearMap.map_smul, heu i,
      smul_smul, smul_smul, mul_comm]
  exact ⟨hCc_psd, hCu_psd, hcomm, hdiff_psd⟩

variable [DecidableEq ι]

/-- Exact linear Gaussian posterior-mean denoiser
$D(x, \sigma) = C(C + \sigma^2 I)^{-1} x$ for a centered Gaussian prior of covariance $C$ under
additive isotropic Gaussian noise of standard deviation $\sigma$. -/
noncomputable def gaussianDenoiser (C : Matrix ι ι ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (C * (C + (σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin x

theorem gaussianDenoiser_eq (C : Matrix ι ι ℝ) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    gaussianDenoiser C σ x =
      (C * (C + (σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin x := by
  rfl

private theorem isUnit_det_add_sq_smul_one {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsUnit (C + (σ ^ 2) • (1 : Matrix ι ι ℝ)).det := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hpos : (C + (σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hσ2)
  exact (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit

/-- Action of `gaussianDenoiser` on an eigenvector $C v = c v$:
$D(v, \sigma) = (1 - A(\sigma)) v = (c / (c + \sigma^2)) v$. -/
theorem gaussianDenoiser_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ : ℝ} (hσ : σ ≠ 0) {v : EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 ≤ c)
    (hv : C.toEuclideanLin v = c • v) :
    gaussianDenoiser C σ v = (1 - residualFactor c σ) • v := by
  have hunit : IsUnit (C + (σ ^ 2) • (1 : Matrix ι ι ℝ)).det :=
    isUnit_det_add_sq_smul_one hC hσ
  have hden_pos : 0 < c + σ ^ 2 := add_pos_of_nonneg_of_pos hc (sq_pos_of_ne_zero hσ)
  let M : Matrix ι ι ℝ := C + (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hv' : C *ᵥ v.ofLp = c • v.ofLp := congrArg WithLp.ofLp hv
  have hMv : M *ᵥ v.ofLp = (c + σ ^ 2) • v.ofLp := by
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, hv', add_smul]
  have hMinv : M⁻¹ *ᵥ v.ofLp = (c + σ ^ 2)⁻¹ • v.ofLp := by
    have h1 : M⁻¹ *ᵥ (M *ᵥ v.ofLp) = v.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hMv, Matrix.mulVec_smul] at h1
    calc
      M⁻¹ *ᵥ v.ofLp = (c + σ ^ 2)⁻¹ • ((c + σ ^ 2) • (M⁻¹ *ᵥ v.ofLp)) := by
        rw [smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul]
      _ = (c + σ ^ 2)⁻¹ • v.ofLp := by rw [h1]
  have hCMinv : (C * M⁻¹) *ᵥ v.ofLp = (c / (c + σ ^ 2)) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, hMinv, Matrix.mulVec_smul, hv', smul_smul,
      mul_comm, ← div_eq_mul_inv]
  rw [gaussianDenoiser, one_sub_residualFactor hden_pos.ne']
  ext j
  exact congrFun hCMinv j

/-- Coordinate projection of `gaussianDenoiser` along an orthonormal eigenbasis:
$\langle e_i, D(x, \sigma)\rangle = (1 - A_i(\sigma)) \langle e_i, x\rangle$. -/
theorem inner_gaussianDenoiser_eigenbasis {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ : ℝ} (hσ : σ ≠ 0) (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ)
    (he : ∀ i, C.toEuclideanLin (e i) = c i • e i) (hc : ∀ i, 0 ≤ c i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, gaussianDenoiser C σ x⟫_ℝ = (1 - residualFactor (c i) σ) * ⟪e i, x⟫_ℝ := by
  have hx : x = ∑ j, ⟪e j, x⟫_ℝ • e j := (e.sum_repr' x).symm
  have hlin : gaussianDenoiser C σ x =
      ∑ j, ⟪e j, x⟫_ℝ • gaussianDenoiser C σ (e j) := by
    unfold gaussianDenoiser
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ LinearMap.map_smul _ _ _
  rw [hlin, inner_sum, Finset.sum_eq_single i]
  · rw [gaussianDenoiser_eigenvector hC hσ (hc i) (he i), smul_smul,
      real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i]
    ring
  · intro j _ hji
    rw [gaussianDenoiser_eigenvector hC hσ (hc j) (he j), smul_smul,
      real_inner_smul_right, e.orthonormal.2 hji.symm, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Coordinate projection of the normalized residual along an orthonormal eigenbasis:
$\langle e_i, \eta(x, \sigma)\rangle = A_i(\sigma) \langle e_i, x\rangle / \sigma$. -/
theorem inner_normalizedResidual_gaussianDenoiser {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {σ : ℝ} (hσ : σ ≠ 0) (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (c : ι → ℝ)
    (he : ∀ i, C.toEuclideanLin (e i) = c i • e i) (hc : ∀ i, 0 ≤ c i)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, normalizedResidual σ x (gaussianDenoiser C σ x)⟫_ℝ =
      residualFactor (c i) σ * (⟪e i, x⟫_ℝ / σ) := by
  rw [normalizedResidual_eq, real_inner_smul_right, inner_sub_right,
    inner_gaussianDenoiser_eigenbasis hC hσ e c he hc x i]
  ring

/-- Coordinate decoupling of the guided velocity field along any shared orthonormal eigenbasis:
$\langle e_i, \eta_w(x, \sigma)\rangle =
\mu_w(a_i, b_i, w, \sigma) \langle e_i, x\rangle / \sigma$. -/
theorem inner_guidedVelocity_gaussianDenoiser {Cc Cu : Matrix ι ι ℝ}
    (hCc : Cc.PosSemidef) (hCu : Cu.PosSemidef) {σ : ℝ} (hσ : σ ≠ 0)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (w : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, guidedVelocity w σ x (gaussianDenoiser Cc σ x) (gaussianDenoiser Cu σ x)⟫_ℝ =
      guidedExponent (a i) (b i) w σ * (⟪e i, x⟫_ℝ / σ) := by
  rw [guidedVelocity_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_normalizedResidual_gaussianDenoiser hCc hσ e a hec ha x i,
    inner_normalizedResidual_gaussianDenoiser hCu hσ e b heu hb x i, guidedExponent_eq]
  ring

/-- Coordinate contraction identity for the frozen DDIM+CFG step on the commuting Gaussian
model. -/
theorem inner_cfgFrozenStep_gaussianDenoiser {Cc Cu : Matrix ι ι ℝ}
    (hCc : Cc.PosSemidef) (hCu : Cu.PosSemidef) {σn : ℝ} (hσ : σn ≠ 0)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (w σn1 : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, cfgFrozenStep w σn σn1 x (gaussianDenoiser Cc σn x) (gaussianDenoiser Cu σn x)⟫_ℝ =
      cfgCoordFactor (residualFactor (a i) σn) (residualFactor (b i) σn) w (σn1 / σn) *
        ⟪e i, x⟫_ℝ := by
  rw [cfgFrozenStep_eq, inner_add_right, real_inner_smul_right,
    inner_guidedVelocity_gaussianDenoiser hCc hCu hσ e a b hec heu ha hb w x i,
    cfgCoordFactor_eq, guidedExponent_eq]
  have h1 : (σn1 - σn) * (⟪e i, x⟫_ℝ / σn) = (σn1 / σn - 1) * ⟪e i, x⟫_ℝ := by
    have hinv : σn * σn⁻¹ = 1 := mul_inv_cancel₀ hσ
    calc
      (σn1 - σn) * (⟪e i, x⟫_ℝ / σn) =
          (σn1 * σn⁻¹ - σn * σn⁻¹) * ⟪e i, x⟫_ℝ := by
        rw [div_eq_mul_inv]
        ring
      _ = (σn1 / σn - 1) * ⟪e i, x⟫_ℝ := by
        rw [hinv, div_eq_mul_inv]
  calc
    ⟪e i, x⟫_ℝ + (σn1 - σn) *
        (((1 + w) * residualFactor (a i) σn - w * residualFactor (b i) σn) *
          (⟪e i, x⟫_ℝ / σn))
      = ⟪e i, x⟫_ℝ + ((1 + w) * residualFactor (a i) σn - w * residualFactor (b i) σn) *
          ((σn1 - σn) * (⟪e i, x⟫_ℝ / σn)) := by ring
    _ = ⟪e i, x⟫_ℝ + ((1 + w) * residualFactor (a i) σn - w * residualFactor (b i) σn) *
          ((σn1 / σn - 1) * ⟪e i, x⟫_ℝ) := by rw [h1]
    _ = (1 - (1 - σn1 / σn) * ((1 + w) * residualFactor (a i) σn -
          w * residualFactor (b i) σn)) * ⟪e i, x⟫_ℝ := by ring

/-- Coordinate contraction identity for the guided fitted step on the commuting Gaussian model. -/
theorem inner_guidedFittedStep_gaussianDenoiser {Cc Cu : Matrix ι ι ℝ}
    (hCc : Cc.PosSemidef) (hCu : Cu.PosSemidef) {σn : ℝ} (hσ : σn ≠ 0)
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (a b : ι → ℝ)
    (hec : ∀ i, Cc.toEuclideanLin (e i) = a i • e i)
    (heu : ∀ i, Cu.toEuclideanLin (e i) = b i • e i)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (w r : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    ⟪e i, guidedFittedStep w r x (gaussianDenoiser Cc σn x) (gaussianDenoiser Cu σn x)⟫_ℝ =
      fittedCoordFactor (residualFactor (a i) σn) (residualFactor (b i) σn) w r *
        ⟪e i, x⟫_ℝ := by
  rw [guidedFittedStep_eq, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_sub_right, inner_sub_right,
    inner_gaussianDenoiser_eigenbasis hCc hσ e a hec ha x i,
    inner_gaussianDenoiser_eigenbasis hCu hσ e b heu hb x i, fittedCoordFactor_eq]
  ring

end CommutingGaussianModel

end Papers.arxiv_2607_07665
