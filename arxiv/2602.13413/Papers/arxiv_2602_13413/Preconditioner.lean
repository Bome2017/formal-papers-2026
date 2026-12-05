module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2602_13413.Defs
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Positive-Definite Preconditioner Spectral, Loewner, and Adaptedness Properties

This module establishes matrix square-root (`CFC.sqrt`) quadratic-form identities, spectral and
Loewner-interval operator-norm bounds, the strengthening relation from uniform boundedness
(`IsUniformBoundedPrecond`) to bounded condition number (`IsBoundedCondPrecond`), and filtration
measurability of the normalized SPSGD momentum and iterate trajectories for `arXiv:2602.13413v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_13413.inner_toEuclideanLin_eq_norm_sqrt_sq`,
  `Papers.arxiv_2602_13413.inner_toEuclideanLin_eq_inner_sqrt`,
  `Papers.arxiv_2602_13413.sqrt_toEuclideanLin_sqrt`: `CFC.sqrt D` quadratic-form and
  composition identities.
* `Papers.arxiv_2602_13413.PosDef.sqrt_minEigenvalue_mul_norm_le`,
  `Papers.arxiv_2602_13413.PosDef.norm_sqrt_le_sqrt_maxEigenvalue_mul`,
  `Papers.arxiv_2602_13413.PosDef.norm_toEuclideanLin_le_sqrt_maxEigenvalue_mul_sqrt`,
  `Papers.arxiv_2602_13413.PosDef.maxEigenvalue_div_minEigenvalue_eq_l2CondNumber`:
  extreme-eigenvalue and spectral condition-number inequalities.
* `Papers.arxiv_2602_13413.posDef_and_eigenvalue_bounds_of_loewner`,
  `Papers.arxiv_2602_13413.loewner_sqrt_and_norm_bounds`,
  `Papers.arxiv_2602_13413.IsUniformBoundedPrecond.to_isBoundedCondPrecond`:
  Loewner-sandwich spectral bounds and Assumption 5 strengthening Assumption 4.
* `Papers.arxiv_2602_13413.aestronglyMeasurable_norm_sqrt_toEuclideanLin`,
  `Papers.arxiv_2602_13413.stronglyMeasurable_spsgdMomentum_of_le`,
  `Papers.arxiv_2602_13413.stronglyMeasurable_spsgdNormStep`,
  `Papers.arxiv_2602_13413.stronglyMeasurable_spsgdIterates`: measurability and predictability
  of preconditioned norms and Algorithm 1 trajectories.

## Source correspondence

* `sec/3_algo_design.tex` (`arXiv:2602.13413v1`): `\label{alg:nsgdm}`, `\label{assumption4}`.
* `sec/4_analysis.tex` (`arXiv:2602.13413v1`): `\label{assumption5}` (and line 29 noting that
  Assumption 5 strengthens Assumption 4).
* `sec/appendix_B.tex` (`arXiv:2602.13413v1`): `CFC.sqrt D` bounds used in `\label{lemma:append1}`.
* `sec/appendix_C.tex` (`arXiv:2602.13413v1`): `CFC.sqrt D` and Loewner bounds used across
  `\label{append_D}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Positive-definite preconditioner spectral, Loewner, and square-root API -/

section PreconditionerMatrixAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic-form representation via the positive-semidefinite matrix square root `CFC.sqrt D`:
`⟪x, D x⟫ = ‖D^{1/2} x‖ ^ 2`. -/
theorem inner_toEuclideanLin_eq_norm_sqrt_sq {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, D.toEuclideanLin x⟫_ℝ = ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 := by
  have hsym : (CFC.sqrt D).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).isHermitian
  have hsq : (CFC.sqrt D)ᴴ * (1 : Matrix ι ι ℝ) * CFC.sqrt D = D := by
    rw [Matrix.mul_one, hsym.eq, CFC.sqrt_mul_sqrt_self D hD.nonneg]
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt D) (1 : Matrix ι ι ℝ) x
  rw [hsq] at hq
  have hone : (1 : Matrix ι ι ℝ).toEuclideanLin ((CFC.sqrt D).toEuclideanLin x) =
      (CFC.sqrt D).toEuclideanLin x := by
    simp [Matrix.toEuclideanLin]
  rw [hone, real_inner_self_eq_norm_sq] at hq
  exact hq.symm

/-- Bilinear polarization via `CFC.sqrt D`: `⟪x, D y⟫ = ⟪D^{1/2} x, D^{1/2} y⟫`. -/
theorem inner_toEuclideanLin_eq_inner_sqrt {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, D.toEuclideanLin y⟫_ℝ =
      ⟪(CFC.sqrt D).toEuclideanLin x, (CFC.sqrt D).toEuclideanLin y⟫_ℝ := by
  have hsym : (CFC.sqrt D).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg D)).isHermitian
  have hsq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  symm
  rw [← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint (CFC.sqrt D), hsym.eq]
  conv_rhs => rw [← hsq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Composing `(CFC.sqrt D).toEuclideanLin` with itself recovers `D.toEuclideanLin`. -/
theorem sqrt_toEuclideanLin_sqrt {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    (CFC.sqrt D).toEuclideanLin ((CFC.sqrt D).toEuclideanLin x) = D.toEuclideanLin x := by
  have hsq : CFC.sqrt D * CFC.sqrt D = D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  conv_rhs => rw [← hsq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma norm_sqrt_toEuclideanLin_eq {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt D).toEuclideanLin x‖ = Real.sqrt ⟪x, D.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_norm_sqrt_sq hD x, Real.sqrt_sq (norm_nonneg _)]

/-- Strong measurability of `ω ↦ ‖(CFC.sqrt (D ω)).toEuclideanLin (v ω)‖` from measurability of
`D` and `v` when `D ω` is positive semidefinite pointwise. -/
theorem aestronglyMeasurable_norm_sqrt_toEuclideanLin {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {D : Ω → Matrix ι ι ℝ} {v : Ω → EuclideanSpace ℝ ι}
    (hD_psd : ∀ ω, (D ω).PosSemidef) (hD_meas : AEStronglyMeasurable D μ)
    (hv_meas : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun ω ↦ ‖(CFC.sqrt (D ω)).toEuclideanLin (v ω)‖) μ := by
  have hclm : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      toEuclideanCLM (𝕜 := ℝ) p.1 p.2) :=
    continuous_uncurry_toEuclideanCLM
  have hDv : AEStronglyMeasurable (fun ω ↦ (D ω).toEuclideanLin (v ω)) μ := by
    have h1 := hclm.comp_aestronglyMeasurable (hD_meas.prodMk hv_meas)
    simpa only [Function.comp_def, toEuclideanCLM_apply] using h1
  have hinner : AEStronglyMeasurable (fun ω ↦ ⟪v ω, (D ω).toEuclideanLin (v ω)⟫_ℝ) μ :=
    hv_meas.inner hDv
  refine (Real.continuous_sqrt.comp_aestronglyMeasurable hinner).congr (.of_forall fun ω ↦ ?_)
  exact (norm_sqrt_toEuclideanLin_eq (hD_psd ω) (v ω)).symm

variable [Nonempty ι]

/-- Lower eigenvalue bound for `CFC.sqrt D`: `√(λ_min(D)) * ‖x‖ ≤ ‖D^{1/2} x‖`. -/
theorem PosDef.sqrt_minEigenvalue_mul_norm_le {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Real.sqrt hD.isHermitian.minEigenvalue * ‖x‖ ≤ ‖(CFC.sqrt D).toEuclideanLin x‖ := by
  have hm : 0 ≤ hD.isHermitian.minEigenvalue := hD.minEigenvalue_pos.le
  have hq := hD.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
  rw [RCLike.re_to_real, inner_toEuclideanLin_eq_norm_sqrt_sq hD.posSemidef] at hq
  have hsq := Real.sqrt_le_sqrt hq
  rwa [Real.sqrt_mul hm, Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Upper eigenvalue bound for `CFC.sqrt D`: `‖D^{1/2} x‖ ≤ √(λ_max(D)) * ‖x‖`. -/
theorem PosDef.norm_sqrt_le_sqrt_maxEigenvalue_mul {D : Matrix ι ι ℝ} (hD : D.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt D).toEuclideanLin x‖ ≤ Real.sqrt hD.isHermitian.maxEigenvalue * ‖x‖ := by
  have hM : 0 ≤ hD.isHermitian.maxEigenvalue :=
    hD.minEigenvalue_pos.le.trans hD.isHermitian.minEigenvalue_le_maxEigenvalue
  have hq := hD.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x
  rw [RCLike.re_to_real, inner_toEuclideanLin_eq_norm_sqrt_sq hD.posSemidef] at hq
  have hsq := Real.sqrt_le_sqrt hq
  rwa [Real.sqrt_mul hM, Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Action bound `‖D x‖ ≤ √(λ_max(D)) * ‖D^{1/2} x‖` for positive-definite `D`. -/
theorem PosDef.norm_toEuclideanLin_le_sqrt_maxEigenvalue_mul_sqrt {D : Matrix ι ι ℝ}
    (hD : D.PosDef) (x : EuclideanSpace ℝ ι) :
    ‖D.toEuclideanLin x‖ ≤
      Real.sqrt hD.isHermitian.maxEigenvalue * ‖(CFC.sqrt D).toEuclideanLin x‖ := by
  rw [← sqrt_toEuclideanLin_sqrt hD.posSemidef x]
  exact PosDef.norm_sqrt_le_sqrt_maxEigenvalue_mul hD ((CFC.sqrt D).toEuclideanLin x)

/-- Spectral condition-number identity `λ_max(D) / λ_min(D) = D.l2CondNumber`. -/
theorem PosDef.maxEigenvalue_div_minEigenvalue_eq_l2CondNumber {D : Matrix ι ι ℝ}
    (hD : D.PosDef) :
    hD.isHermitian.maxEigenvalue / hD.isHermitian.minEigenvalue = D.l2CondNumber := by
  rw [Matrix.l2CondNumber_def, hD.l2_opNorm_mul_l2_opNorm_inv]

/-- A matrix `D` satisfying `0 < m_D` and `m_D • 1 ≤ D ≤ M_D • 1` in the Loewner order is
symmetric positive definite, with `m_D ≤ λ_min(D) ≤ λ_max(D) ≤ M_D`. -/
theorem posDef_and_eigenvalue_bounds_of_loewner {D : Matrix ι ι ℝ} {m_D M_D : ℝ}
    (hm : 0 < m_D) (hlo : m_D • (1 : Matrix ι ι ℝ) ≤ D) (hhi : D ≤ M_D • (1 : Matrix ι ι ℝ)) :
    D.PosDef ∧ m_D ≤ M_D ∧
      ∀ hH : D.IsHermitian, m_D ≤ hH.minEigenvalue ∧ hH.maxEigenvalue ≤ M_D := by
  have hdiff : (D - m_D • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hlo
  have hH : D.IsHermitian := by
    have hsub := hdiff.isHermitian
    have hone : (m_D • (1 : Matrix ι ι ℝ)).IsHermitian := by
      simp [Matrix.IsHermitian]
    simpa only [sub_add_cancel] using hsub.add hone
  have hspec_lo := (hH.smul_one_le_iff_le_spectrum m_D).mp hlo
  have hspec_hi := (hH.le_smul_one_iff_spectrum_le M_D).mp hhi
  have hmin_mem : hH.minEigenvalue ∈ spectrum ℝ D := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact hH.isLeast_range_eigenvalues_minEigenvalue.1
  have hmax_mem : hH.maxEigenvalue ∈ spectrum ℝ D := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hm_le : m_D ≤ hH.minEigenvalue := hspec_lo _ hmin_mem
  have hM_ge : hH.maxEigenvalue ≤ M_D := hspec_hi _ hmax_mem
  have hPD : D.PosDef := hH.posDef_iff_minEigenvalue_pos.mpr (hm.trans_le hm_le)
  refine ⟨hPD, hm_le.trans (hH.minEigenvalue_le_maxEigenvalue.trans hM_ge), fun hH' ↦ ?_⟩
  rw [hH'.minEigenvalue_congr rfl hH]
  have hmax_eq : hH'.maxEigenvalue = hH.maxEigenvalue := by rfl
  exact ⟨hm_le, hmax_eq ▸ hM_ge⟩

/-- Quadratic-form and operator-norm bounds under Loewner sandwich `m_D • 1 ≤ D ≤ M_D • 1`. -/
theorem loewner_sqrt_and_norm_bounds {D : Matrix ι ι ℝ} {m_D M_D : ℝ}
    (hm : 0 < m_D) (hlo : m_D • (1 : Matrix ι ι ℝ) ≤ D) (hhi : D ≤ M_D • (1 : Matrix ι ι ℝ))
    (x : EuclideanSpace ℝ ι) :
    m_D * ‖x‖ ^ 2 ≤ ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 ∧
      ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 ≤ M_D * ‖x‖ ^ 2 ∧
      Real.sqrt m_D * ‖x‖ ≤ ‖(CFC.sqrt D).toEuclideanLin x‖ ∧
      ‖(CFC.sqrt D).toEuclideanLin x‖ ≤ Real.sqrt M_D * ‖x‖ ∧
      ‖D.toEuclideanLin x‖ ≤ Real.sqrt M_D * ‖(CFC.sqrt D).toEuclideanLin x‖ ∧
      Real.sqrt m_D * ‖(CFC.sqrt D).toEuclideanLin x‖ ≤ ‖D.toEuclideanLin x‖ ∧
      m_D * ‖x‖ ≤ ‖D.toEuclideanLin x‖ ∧
      ‖D.toEuclideanLin x‖ ≤ M_D * ‖x‖ := by
  obtain ⟨hPD, hmM, heig⟩ := posDef_and_eigenvalue_bounds_of_loewner hm hlo hhi
  obtain ⟨hmin, hmax⟩ := heig hPD.isHermitian
  have hM_pos : 0 < M_D := hm.trans_le hmM
  have hsq_lo : m_D * ‖x‖ ^ 2 ≤ ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 := by
    calc
      m_D * ‖x‖ ^ 2 ≤ hPD.isHermitian.minEigenvalue * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
      _ ≤ ⟪x, D.toEuclideanLin x⟫_ℝ := by
        simpa only [RCLike.re_to_real] using hPD.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
      _ = ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 :=
        inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef x
  have hsq_hi : ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 ≤ M_D * ‖x‖ ^ 2 := by
    calc
      ‖(CFC.sqrt D).toEuclideanLin x‖ ^ 2 = ⟪x, D.toEuclideanLin x⟫_ℝ :=
        (inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef x).symm
      _ ≤ hPD.isHermitian.maxEigenvalue * ‖x‖ ^ 2 := by
        simpa only [RCLike.re_to_real] using hPD.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x
      _ ≤ M_D * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
  have hsqrt_lo : Real.sqrt m_D * ‖x‖ ≤ ‖(CFC.sqrt D).toEuclideanLin x‖ :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) (norm_nonneg x)).trans
      (PosDef.sqrt_minEigenvalue_mul_norm_le hPD x)
  have hsqrt_hi : ‖(CFC.sqrt D).toEuclideanLin x‖ ≤ Real.sqrt M_D * ‖x‖ :=
    (PosDef.norm_sqrt_le_sqrt_maxEigenvalue_mul hPD x).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmax) (norm_nonneg x))
  have hD_le_sqrt : ‖D.toEuclideanLin x‖ ≤ Real.sqrt M_D * ‖(CFC.sqrt D).toEuclideanLin x‖ :=
    (PosDef.norm_toEuclideanLin_le_sqrt_maxEigenvalue_mul_sqrt hPD x).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmax) (norm_nonneg _))
  have hsqrt_le_D : Real.sqrt m_D * ‖(CFC.sqrt D).toEuclideanLin x‖ ≤ ‖D.toEuclideanLin x‖ := by
    rw [← sqrt_toEuclideanLin_sqrt hPD.posSemidef x]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmin) (norm_nonneg _)).trans
      (PosDef.sqrt_minEigenvalue_mul_norm_le hPD ((CFC.sqrt D).toEuclideanLin x))
  have hD_lo : m_D * ‖x‖ ≤ ‖D.toEuclideanLin x‖ := by
    calc
      m_D * ‖x‖ = Real.sqrt m_D * (Real.sqrt m_D * ‖x‖) := by
        rw [← mul_assoc, Real.mul_self_sqrt hm.le]
      _ ≤ Real.sqrt m_D * ‖(CFC.sqrt D).toEuclideanLin x‖ :=
        mul_le_mul_of_nonneg_left hsqrt_lo (Real.sqrt_nonneg _)
      _ ≤ ‖D.toEuclideanLin x‖ := hsqrt_le_D
  have hD_hi : ‖D.toEuclideanLin x‖ ≤ M_D * ‖x‖ := by
    calc
      ‖D.toEuclideanLin x‖ ≤ Real.sqrt M_D * ‖(CFC.sqrt D).toEuclideanLin x‖ := hD_le_sqrt
      _ ≤ Real.sqrt M_D * (Real.sqrt M_D * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsqrt_hi (Real.sqrt_nonneg _)
      _ = M_D * ‖x‖ := by rw [← mul_assoc, Real.mul_self_sqrt hM_pos.le]
  exact ⟨hsq_lo, hsq_hi, hsqrt_lo, hsqrt_hi, hD_le_sqrt, hsqrt_le_D, hD_lo, hD_hi⟩

/-- Uniform boundedness `m_D • I ≼ D_k ≼ M_D • I` (`IsUniformBoundedPrecond`) implies bounded
condition number `κ(D_k) ≤ M_D / m_D` (`IsBoundedCondPrecond`). -/
theorem IsUniformBoundedPrecond.to_isBoundedCondPrecond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → Matrix ι ι ℝ} {m_D M_D : ℝ} {T : ℕ}
    (h : IsUniformBoundedPrecond ℱ D m_D M_D T) :
    IsBoundedCondPrecond ℱ D (M_D / m_D) T := by
  rw [isUniformBoundedPrecond_iff] at h
  rw [isBoundedCondPrecond_iff]
  obtain ⟨hm, _, hk⟩ := h
  refine fun k hmem ↦ ⟨(hk k hmem).1, fun ω ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := (hk k hmem).2 ω
  obtain ⟨hPD, _, heig⟩ := posDef_and_eigenvalue_bounds_of_loewner hm hlo hhi
  obtain ⟨hmin, hmax⟩ := heig hPD.isHermitian
  refine ⟨hPD, ?_⟩
  rw [← PosDef.maxEigenvalue_div_minEigenvalue_eq_l2CondNumber hPD]
  calc
    hPD.isHermitian.maxEigenvalue / hPD.isHermitian.minEigenvalue
      ≤ M_D / hPD.isHermitian.minEigenvalue :=
        div_le_div_of_nonneg_right hmax hPD.minEigenvalue_pos.le
    _ ≤ M_D / m_D :=
        div_le_div_of_nonneg_left (hm.le.trans (hmin.trans
          (hPD.isHermitian.minEigenvalue_le_maxEigenvalue.trans hmax))) hm hmin

end PreconditionerMatrixAPI

/-! ### Filtration measurability and predictability of Algorithm 1 trajectories -/

section MomentumMeasurability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι]

/-- Adaptedness of `spsgdMomentum`: when `gBar j` is `ℱ j`-measurable for `1 ≤ j ≤ k`,
`spsgdMomentum θ gBar k` is `ℱ k`-measurable. -/
theorem stronglyMeasurable_spsgdMomentum_of_le {ℱ : Filtration ℕ mΩ}
    {gBar : ℕ → Ω → EuclideanSpace ℝ ι} (θ : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hg : ∀ j, 1 ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (gBar j)) :
    StronglyMeasurable[ℱ k] (spsgdMomentum θ gBar k) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simpa only [show (fun ω ↦ spsgdMomentum θ gBar 1 ω) = gBar 1 from
        funext (spsgdMomentum_one θ gBar)] using hg 1 le_rfl le_rfl
    | succ m =>
      have hm1 : StronglyMeasurable[ℱ (m + 1)] (spsgdMomentum θ gBar (m + 1)) :=
        ih (Nat.succ_pos m) (fun j hj1 hjm ↦ hg j hj1 (Nat.le_succ_of_le hjm))
      have hm2 : StronglyMeasurable[ℱ (m + 2)] (spsgdMomentum θ gBar (m + 1)) :=
        hm1.mono (ℱ.mono (Nat.le_succ (m + 1)))
      have hg2 : StronglyMeasurable[ℱ (m + 2)] (gBar (m + 2)) :=
        hg (m + 2) (by omega) le_rfl
      have heq : spsgdMomentum θ gBar (m + 2) =
          θ • spsgdMomentum θ gBar (m + 1) + (1 - θ) • gBar (m + 2) :=
        funext (spsgdMomentum_succ θ gBar (m + 1))
      simpa only [heq] using (hm2.const_smul θ).add (hg2.const_smul (1 - θ))

end MomentumMeasurability

section TrajectoryPredictability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]

/-- Strong measurability of `spsgdNormStep` composed with strongly measurable arguments. -/
theorem stronglyMeasurable_spsgdNormStep {m : MeasurableSpace Ω} {η : ℝ}
    {X : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ} {M : Ω → EuclideanSpace ℝ ι}
    (hX : StronglyMeasurable[m] X) (hD : StronglyMeasurable[m] D)
    (hM : StronglyMeasurable[m] M) :
    StronglyMeasurable[m] (fun ω ↦ spsgdNormStep η (X ω) (D ω) (M ω)) := by
  have hclm : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      toEuclideanCLM (𝕜 := ℝ) p.1 p.2) :=
    continuous_uncurry_toEuclideanCLM
  have hDm : StronglyMeasurable[m] (fun ω ↦ (D ω).toEuclideanLin (M ω)) := by
    have h1 := hclm.comp_stronglyMeasurable (hD.prodMk hM)
    simpa only [Function.comp_def, toEuclideanCLM_apply] using h1
  have hscale : StronglyMeasurable[m] (fun ω ↦ η / ‖(D ω).toEuclideanLin (M ω)‖) :=
    (measurable_const.div hDm.norm.measurable).stronglyMeasurable
  have heq : (fun ω ↦ spsgdNormStep η (X ω) (D ω) (M ω)) =
      X - (fun ω ↦ η / ‖(D ω).toEuclideanLin (M ω)‖) •
        fun ω ↦ (D ω).toEuclideanLin (M ω) :=
    funext fun ω ↦ spsgdNormStep_def η (X ω) (D ω) (M ω)
  simpa only [heq] using hX.sub (hscale.smul hDm)

/-- Predictability of `spsgdIterates`: if `gBar j` and `D j` are `ℱ j`-measurable for
`1 ≤ j ≤ k`, then `spsgdIterates x₁ θ η gBar D (k + 1)` is `ℱ k`-measurable. -/
theorem stronglyMeasurable_spsgdIterates {ℱ : Filtration ℕ mΩ}
    (x₁ : EuclideanSpace ℝ ι) (θ η : ℝ) {gBar : ℕ → Ω → EuclideanSpace ℝ ι}
    {D : ℕ → Ω → Matrix ι ι ℝ} {k : ℕ}
    (hg : ∀ j, 1 ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (gBar j))
    (hD : ∀ j, 1 ≤ j → j ≤ k → StronglyMeasurable[ℱ j] (D j)) :
    StronglyMeasurable[ℱ k] (spsgdIterates x₁ θ η gBar D (k + 1)) := by
  induction k with
  | zero =>
    simpa only [show spsgdIterates x₁ θ η gBar D 1 = fun _ ↦ x₁ from
      funext (spsgdIterates_one x₁ θ η gBar D)] using stronglyMeasurable_const
  | succ n ih =>
    have hx : StronglyMeasurable[ℱ (n + 1)] (spsgdIterates x₁ θ η gBar D (n + 1)) :=
      (ih (fun j hj1 hjn ↦ hg j hj1 (Nat.le_succ_of_le hjn))
        (fun j hj1 hjn ↦ hD j hj1 (Nat.le_succ_of_le hjn))).mono (ℱ.mono (Nat.le_succ n))
    have hm : StronglyMeasurable[ℱ (n + 1)] (spsgdMomentum θ gBar (n + 1)) :=
      stronglyMeasurable_spsgdMomentum_of_le θ (Nat.succ_pos n) hg
    have hDn : StronglyMeasurable[ℱ (n + 1)] (D (n + 1)) :=
      hD (n + 1) (Nat.succ_pos n) le_rfl
    have heq : spsgdIterates x₁ θ η gBar D (n + 2) = fun ω ↦
        spsgdNormStep η (spsgdIterates x₁ θ η gBar D (n + 1) ω)
          (D (n + 1) ω) (spsgdMomentum θ gBar (n + 1) ω) :=
      funext (spsgdIterates_succ_of_pos x₁ θ η gBar D (Nat.succ_pos n))
    rw [heq]
    exact stronglyMeasurable_spsgdNormStep hx hDn hm

end TrajectoryPredictability

end Papers.arxiv_2602_13413

end
