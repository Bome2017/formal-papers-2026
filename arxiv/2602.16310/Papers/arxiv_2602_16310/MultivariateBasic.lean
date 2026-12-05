module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhexiao Lin, Peter J. Bickel, Peng Ding,
   "Introducing the b-value: combining unbiased and biased estimators from a sensitivity
   analysis perspective", arXiv:2602.16310 (v1), https://arxiv.org/abs/2602.16310v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16310.MultivariateSetup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Multivariate Precision-Weighted and Pretest Confidence Regions, and Efron–Morris Reduction

This module formalizes the multivariate precision-weighted confidence ellipsoid (`prop:CI_multi`),
the multivariate pretest confidence ellipsoid (`prop:CI_multi_PT`, `eq:P_multi_PT`), and the
isotropic proportional-covariance reductions to univariate soft-thresholding and James–Stein
shrinkage (Appendix `sec:efron--morris`) of `arXiv:2602.16310v1`. All multivariate setup definitions
and orthogonal-decomposition lemmas from `MultivariateSetup.lean` are re-exported.

## Main declarations

- `multiPWMaxNoncentrality`, `sup_quad_hyperrectangle_eq_vertices`, `multiPWRadius`,
  `prop_CI_multi_exact_coverage`, `prop_CI_multi_valid`, `prop_CI_multi_minimal`,
  `multiPWRadius_zero`, `isMonotoneMultiCI_multiPW`: exact characterization, minimality, and
  monotonicity of the precision-weighted confidence ellipsoid (`prop:CI_multi`).
- `coverage_ge_union_bound`: uniform tail union bound for estimators whose errors lie in the
  convex hull of $\hat\tau_{\rm PW} - \tau$ and $\hat\tau_0 - \tau$.
- `multiPTCoverageProb`, `measureReal_multiPTEstimator_eq`, `continuous_multiPTCoverageProb`,
  `strictMonoOn_multiPTCoverageProb_left`, `multiPTRadius`, `prop_CI_multi_PT`: explicit coverage
  formula (`eq:P_multi_PT`) and unique defining equation for the minimal valid multivariate pretest
  confidence ellipsoid (`prop:CI_multi_PT`).
- `multiPWWeight_isotropic`, `norm_sq_inv_sqrt_add_isotropic`, `multiSTEstimator_eq_univariate`,
  `multiSTEstimator_james_stein_le`, `multiSTEstimator_james_stein_gt`,
  `multiSTEstimator_zero_zero`: univariate and James–Stein reductions under proportional isotropic
  covariances (Appendix `sec:efron--morris`).

## Source correspondence

Corresponds to Section 4.3 (`prop:CI_multi`, `prop:CI_multi_PT`, `eq:P_multi_PT`), their proofs in
the Appendix, and Appendix `sec:efron--morris` of `arXiv:2602.16310v1`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_16310

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

variable {d : ℕ}

/-! ### Precision-Weighted Multivariate Confidence Ellipsoid (`prop:CI_multi`) -/

/-- Worst-case noncentrality parameter over the $2^d$ hyperrectangle vertices (Theorem
`prop:CI_multi`). -/
noncomputable def multiPWMaxNoncentrality (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ≥0 :=
  Finset.univ.sup fun s : Fin d → Bool ↦
    ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
      (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2

/-- Defining equation for `multiPWMaxNoncentrality`. -/
theorem multiPWMaxNoncentrality_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    multiPWMaxNoncentrality S₀ S₁ S b =
      Finset.univ.sup fun s : Fin d → Bool ↦
        ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
            (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2 := by rfl

/-- Convexity on a hyperrectangle: for any linear map $A$, every point $u$ with $|u_j| \le b_j$
has $\|A u\|^2$ bounded by $\|A v\|^2$ at some vertex $v_j = \pm b_j$. -/
theorem exists_sign_norm_sq_ge (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ j, |u j| ≤ b j) :
    ∃ s : Fin d → Bool,
      ‖A u‖ ^ 2 ≤ ‖A (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)‖ ^ 2 := by
  classical
  have hmain : ∀ T : Finset (Fin d), ∀ v : EuclideanSpace ℝ (Fin d),
      (∀ j, |v j| ≤ b j) → (∀ j ∉ T, v j = b j ∨ v j = -b j) →
      ∃ w : EuclideanSpace ℝ (Fin d), (∀ j, w j = b j ∨ w j = -b j) ∧ ‖A v‖ ^ 2 ≤ ‖A w‖ ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro v _ hfix
      exact ⟨v, fun j ↦ hfix j (Finset.notMem_empty j), le_rfl⟩
    | @insert i T' hi ih =>
      intro v hv hfix
      by_cases hbi : b i = 0
      · refine ih v hv fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji
          have hvi : v j = 0 := abs_eq_zero.mp (le_antisymm (hbi ▸ hv j) (abs_nonneg _))
          exact Or.inl (by rw [hvi, hbi])
        · exact hfix j (by simp [hji, hj])
      · have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i) (Ne.symm hbi)
        let vPos : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 fun j ↦ if j = i then b i else v j
        let vNeg : EuclideanSpace ℝ (Fin d) :=
          WithLp.toLp 2 fun j ↦ if j = i then -b i else v j
        let θ : ℝ := (b i + v i) / (2 * b i)
        have hvi_le : -b i ≤ v i ∧ v i ≤ b i := abs_le.mp (hv i)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
        have hθ1 : θ ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        have hv_comb : v = θ • vPos + (1 - θ) • vNeg := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vPos, vNeg, ↓reduceIte, θ]
            field_simp
            ring
          · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vPos, vNeg, hji, ↓reduceIte]
            ring
        have hnorm_le : ‖A v‖ ≤ max ‖A vPos‖ ‖A vNeg‖ := by
          rw [hv_comb, map_add, map_smul, map_smul]
          calc
            ‖θ • A vPos + (1 - θ) • A vNeg‖
              ≤ ‖θ • A vPos‖ + ‖(1 - θ) • A vNeg‖ := norm_add_le _ _
            _ = θ * ‖A vPos‖ + (1 - θ) * ‖A vNeg‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ0,
                Real.norm_of_nonneg (sub_nonneg.mpr hθ1)]
            _ ≤ θ * max ‖A vPos‖ ‖A vNeg‖ + (1 - θ) * max ‖A vPos‖ ‖A vNeg‖ := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
            _ = max ‖A vPos‖ ‖A vNeg‖ := by ring
        have hsq_le : ‖A v‖ ^ 2 ≤ ‖A vPos‖ ^ 2 ∨ ‖A v‖ ^ 2 ≤ ‖A vNeg‖ ^ 2 := by
          rcases le_total ‖A vPos‖ ‖A vNeg‖ with hle | hle
          · rw [max_eq_right hle] at hnorm_le
            exact Or.inr (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
          · rw [max_eq_left hle] at hnorm_le
            exact Or.inl (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
        have hvPos_box : ∀ j, |vPos j| ≤ b j := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [vPos, abs_of_nonneg (hb j)]
          · simpa [vPos, hji] using hv j
        have hvNeg_box : ∀ j, |vNeg j| ≤ b j := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [vNeg, abs_of_nonneg (hb j)]
          · simpa [vNeg, hji] using hv j
        have hvPos_fix : ∀ j ∉ T', vPos j = b j ∨ vPos j = -b j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact Or.inl (by simp [vPos])
          · simpa [vPos, hji] using hfix j (by simp [hji, hj])
        have hvNeg_fix : ∀ j ∉ T', vNeg j = b j ∨ vNeg j = -b j := fun j hj ↦ by
          by_cases hji : j = i
          · subst hji; exact Or.inr (by simp [vNeg])
          · simpa [vNeg, hji] using hfix j (by simp [hji, hj])
        rcases hsq_le with hpos | hneg
        · rcases ih vPos hvPos_box hvPos_fix with ⟨w, hw, hle⟩
          exact ⟨w, hw, hpos.trans hle⟩
        · rcases ih vNeg hvNeg_box hvNeg_fix with ⟨w, hw, hle⟩
          exact ⟨w, hw, hneg.trans hle⟩
  rcases hmain Finset.univ u hu (fun j hj ↦ absurd (Finset.mem_univ j) hj) with ⟨w, hw, hle⟩
  refine ⟨fun j ↦ decide (w j = b j), ?_⟩
  have hw_eq : w = WithLp.toLp 2 fun j ↦ b j * if decide (w j = b j) then (1 : ℝ) else -1 := by
    ext j
    rcases hw j with hj | hj
    · simp [hj]
    · by_cases hEq : w j = b j
      · simp [hEq]
      · simp [hj]
  rwa [← hw_eq]

/-- Supremum of a convex quadratic form $\|A u\|^2$ over the hyperrectangle $|u_j| \le b_j$ equals
the supremum over the $2^d$ vertices $b \odot s$, $s \in \{\pm 1\}^d$. -/
theorem sup_quad_hyperrectangle_eq_vertices
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) :
    sSup {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d), (∀ j, |u j| ≤ b j) ∧ r = ‖A u‖ ^ 2} =
      sSup {r : ℝ | ∃ s : Fin d → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧
        r = ‖A (WithLp.toLp 2 fun j ↦ b j * s j)‖ ^ 2} := by
  let S₁ : Set ℝ :=
    {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin d), (∀ j, |u j| ≤ b j) ∧ r = ‖A u‖ ^ 2}
  let S₂ : Set ℝ :=
    {r : ℝ | ∃ s : Fin d → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧
      r = ‖A (WithLp.toLp 2 fun j ↦ b j * s j)‖ ^ 2}
  have hS₂_ne : S₂.Nonempty := ⟨_, fun _ ↦ 1, fun _ ↦ Or.inl rfl, rfl⟩
  have hS₁_ne : S₁.Nonempty := ⟨_, 0, fun j ↦ by simpa using hb j, rfl⟩
  let f : (Fin d → Bool) → ℝ≥0 := fun s ↦
    ‖A (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)‖₊ ^ 2
  have hS₂_sub : S₂ ⊆ S₁ := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨WithLp.toLp 2 fun j ↦ b j * s j, fun j ↦ ?_, rfl⟩
    rcases hs j with hj | hj <;> simp [hj, abs_of_nonneg (hb j)]
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨(Finset.univ.sup f : ℝ≥0), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases exists_sign_norm_sq_ge A hb hu with ⟨s, hs⟩
    refine hs.trans ?_
    have hle : (f s : ℝ) ≤ (Finset.univ.sup f : ℝ≥0) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ s))
    simpa [f] using hle
  have hS₂_bdd : BddAbove S₂ := hS₁_bdd.mono hS₂_sub
  refine le_antisymm ?_ (csSup_le_csSup hS₁_bdd hS₂_ne hS₂_sub)
  refine csSup_le hS₁_ne ?_
  rintro _ ⟨u, hu, rfl⟩
  rcases exists_sign_norm_sq_ge A hb hu with ⟨s, hs⟩
  refine hs.trans (le_csSup hS₂_bdd ?_)
  exact ⟨fun j ↦ if s j then (1 : ℝ) else -1, fun j ↦ by cases h : s j <;> simp [h], rfl⟩

/-- Every $\Delta$ in `inBiasBox S b` has precision-weighted noncentrality bounded by
`multiPWMaxNoncentrality S₀ S₁ S b`. -/
theorem norm_sq_pw_le_multiPWMaxNoncentrality {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j)
    {Δ : EuclideanSpace ℝ (Fin d)} (hΔ : inBiasBox S b Δ) :
    ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖ ^ 2 ≤
      (multiPWMaxNoncentrality S₀ S₁ S b : ℝ) := by
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((CFC.sqrt (precisionSum S₀ S₁))⁻¹ * S₁⁻¹ * CFC.sqrt S).toEuclideanLin
  rcases exists_sign_norm_sq_ge A hb (inBiasBox_def _ _ _ ▸ hΔ) with ⟨s, hs⟩
  have h1 : A ((CFC.sqrt S)⁻¹.toEuclideanLin Δ) =
      (CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ) := by
    simp only [A, toEuclideanLin_mul_apply, sqrt_toEuclideanLin_inv_sqrt hS]
  have h2 : A (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1) =
      (CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin
        ((CFC.sqrt S).toEuclideanLin
          (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1))) := by
    simp only [A, toEuclideanLin_mul_apply]
  rw [h1, h2] at hs
  let f : (Fin d → Bool) → ℝ≥0 := fun s ↦
    ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
      (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
        (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2
  refine hs.trans ?_
  have hle : (f s : ℝ) ≤ (Finset.univ.sup f : ℝ≥0) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ s))
  simpa [f, multiPWMaxNoncentrality] using hle

/-- `multiPWMaxNoncentrality` equals the supremum of the precision-weighted noncentrality over the
entire bias box `inBiasBox S b`. -/
theorem multiPWMaxNoncentrality_eq_sSup {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) :
    (multiPWMaxNoncentrality S₀ S₁ S b : ℝ) =
      sSup {r : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        r = ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖ ^ 2} := by
  let E : Set ℝ := {r : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
    r = ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖ ^ 2}
  have hE_ne : E.Nonempty := ⟨_, 0, inBiasBox_zero hb, rfl⟩
  have hle : ∀ r ∈ E, r ≤ (multiPWMaxNoncentrality S₀ S₁ S b : ℝ) := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    exact norm_sq_pw_le_multiPWMaxNoncentrality hS hb hΔ
  rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun s : Fin d → Bool ↦
      ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
          (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2) with ⟨s₀, _, hs₀⟩
  have hmem : (multiPWMaxNoncentrality S₀ S₁ S b : ℝ) ∈ E := by
    let u₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ b j * if s₀ j then (1 : ℝ) else -1
    refine ⟨(CFC.sqrt S).toEuclideanLin u₀, ?_, ?_⟩
    · rw [inBiasBox_sqrt_iff hS]
      intro j
      cases h : s₀ j <;> simp [u₀, h, abs_of_nonneg (hb j)]
    · rw [multiPWMaxNoncentrality, hs₀]
      simp [u₀]
  exact le_antisymm (le_csSup ⟨_, hle⟩ hmem) (csSup_le hE_ne hle)

/-- `multiPWMaxNoncentrality` is coordinatewise monotone in $b \ge 0$. -/
theorem multiPWMaxNoncentrality_mono_b {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {b b' : EuclideanSpace ℝ (Fin d)}
    (hb : ∀ j, 0 ≤ b j) (hbb' : ∀ j, b j ≤ b' j) :
    multiPWMaxNoncentrality S₀ S₁ S b ≤ multiPWMaxNoncentrality S₀ S₁ S b' := by
  have hb' : ∀ j, 0 ≤ b' j := fun j ↦ (hb j).trans (hbb' j)
  rw [← NNReal.coe_le_coe, multiPWMaxNoncentrality_eq_sSup hS hb,
    multiPWMaxNoncentrality_eq_sSup hS hb']
  refine csSup_le_csSup ?_ ⟨_, 0, inBiasBox_zero hb, rfl⟩ ?_
  · exact ⟨_, fun _ ⟨Δ, hΔ, h⟩ ↦ h ▸ norm_sq_pw_le_multiPWMaxNoncentrality hS hb' hΔ⟩
  · rintro r ⟨Δ, hΔ, rfl⟩
    exact ⟨Δ, inBiasBox_mono hbb' hΔ, rfl⟩

/-- At zero bias bound $b = 0$, `multiPWMaxNoncentrality` vanishes. -/
@[simp]
theorem multiPWMaxNoncentrality_zero (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) :
    multiPWMaxNoncentrality S₀ S₁ S 0 = 0 := by
  unfold multiPWMaxNoncentrality
  have hzero : (fun s : Fin d → Bool ↦
      ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
          (WithLp.toLp 2 fun j ↦
            (0 : EuclideanSpace ℝ (Fin d)) j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2) =
      fun _ ↦ (0 : ℝ≥0) := by
    funext s
    have hv : (WithLp.toLp 2 fun j ↦ (0 : EuclideanSpace ℝ (Fin d)) j *
        if s j then (1 : ℝ) else -1) = (0 : EuclideanSpace ℝ (Fin d)) := by
      ext j; simp
    rw [hv, map_zero, map_zero, map_zero]
    simp
  rw [hzero]
  exact Finset.sup_const Finset.univ_nonempty (0 : ℝ≥0)

/-- Precision-weighted confidence ellipsoid radius $\hat{M}_{\rm PW}$ (Theorem `prop:CI_multi`). -/
noncomputable def multiPWRadius (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) : ℝ :=
  (TauCeti.Probability.noncentralChiSquaredMeasure d
    (multiPWMaxNoncentrality S₀ S₁ S b)).quantile (1 - ζ)

/-- Defining equation for `multiPWRadius`. -/
theorem multiPWRadius_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    multiPWRadius S₀ S₁ S b ζ =
      (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)).quantile (1 - ζ) := by rfl

/-- Special case $b = 0$: $\hat{M}_{\rm PW} = \chi^2_{d, 1 - \zeta}$ (`Combine.tex:762`). -/
theorem multiPWRadius_zero (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (ζ : ℝ) :
    multiPWRadius S₀ S₁ S 0 ζ = (TauCeti.Probability.chiSquaredMeasure d).quantile (1 - ζ) := by
  simp [multiPWRadius, TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality]

/-- $\hat{M}_{\rm PW} > 0$ for $d > 0$ and $\zeta \in (0, 1)$. -/
theorem multiPWRadius_pos {d : ℕ} (hd : 0 < d) (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    0 < multiPWRadius S₀ S₁ S b ζ := by
  refine TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (Nat.cast_nonneg d)
    ⟨by linarith, by linarith⟩ ?_
  simp [Nat.cast_ne_zero.mpr hd.ne', sub_pos.mpr hζ1]

/-- Exact coverage probability of the precision-weighted ellipsoid at a fixed bias $\Delta$. -/
theorem measureReal_multiPWEstimator_eq {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (M : ℝ) :
    (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤ M} =
      noncentralChiSqCdf d M
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖ ^ 2) := by
  have hlaw := hasLaw_multiPWQuadForm (τ := τ) (Δ := Δ) h₀ h₁
  have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure d
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖₊ ^ 2)) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg d) _
  have hnn : (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
      (S₁⁻¹.toEuclideanLin Δ)‖ ^ 2).toNNReal =
      ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)‖₊ ^ 2 := by
    apply NNReal.coe_injective
    simp
  have hset : {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤ M} =
      (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ)) ⁻¹' Iic M := rfl
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
    hlaw.map_eq, ← measureReal_def, ← cdf_eq_real, noncentralChiSqCdf_def, hnn]

/-- Exact worst-case coverage of the precision-weighted ellipsoid over `inBiasBox S b`. -/
theorem sInf_coverage_multiPWEstimator_eq {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) (M : ℝ) :
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤ M}} =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) M := by
  let E : Set ℝ := {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
    p = (multiBivariateLaw τ Δ S₀ S₁).real
      {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤ M}}
  have hE_ne : E.Nonempty := ⟨_, 0, inBiasBox_zero hb, rfl⟩
  have hlb : ∀ p ∈ E,
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) M ≤ p := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    rw [measureReal_multiPWEstimator_eq h₀ h₁ M, noncentralChiSqCdf_def]
    refine TauCeti.Probability.cdf_noncentralChiSquaredMeasure_le (Nat.cast_nonneg d) le_rfl ?_ M
    exact Real.toNNReal_le_iff_le_coe.mpr (norm_sq_pw_le_multiPWMaxNoncentrality hS hb hΔ)
  rcases Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun s : Fin d → Bool ↦
      ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin
          (WithLp.toLp 2 fun j ↦ b j * if s j then (1 : ℝ) else -1)))‖₊ ^ 2) with ⟨s₀, _, hs₀⟩
  have hmem : cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
      (multiPWMaxNoncentrality S₀ S₁ S b)) M ∈ E := by
    let u₀ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j ↦ b j * if s₀ j then (1 : ℝ) else -1
    refine ⟨(CFC.sqrt S).toEuclideanLin u₀, ?_, ?_⟩
    · rw [inBiasBox_sqrt_iff hS]
      intro j
      cases h : s₀ j <;> simp [u₀, h, abs_of_nonneg (hb j)]
    · rw [measureReal_multiPWEstimator_eq h₀ h₁ M, noncentralChiSqCdf_def,
        multiPWMaxNoncentrality, hs₀]
      congr 3
      apply NNReal.coe_injective
      simp [u₀]
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf hE_ne hlb)

/-- Theorem `prop:CI_multi` (exact worst-case coverage): the precision-weighted ellipsoid with
radius $\hat{M}_{\rm PW}$ attains exact worst-case coverage $1 - \zeta$. -/
theorem prop_CI_multi_exact_coverage {d : ℕ} (hd : 0 < d) {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤
            multiPWRadius S₀ S₁ S b ζ}} = 1 - ζ := by
  rw [sInf_coverage_multiPWEstimator_eq h₀ h₁ hS hb, multiPWRadius]
  refine TauCeti.Probability.cdf_quantile_noncentralChiSquaredMeasure (Nat.cast_nonneg d)
    ⟨by linarith, by linarith⟩ ?_
  simp [Nat.cast_ne_zero.mpr hd.ne', sub_pos.mpr hζ1]

/-- Theorem `prop:CI_multi` (validity): the precision-weighted ellipsoid with radius
$\hat{M}_{\rm PW}$ satisfies Definition `def:CI_multi` (`eq:coverage_multi`). -/
theorem prop_CI_multi_valid {d : ℕ} (hd : 0 < d) {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    IsValidMultiCI τ S₀ S₁ S b ζ
      (fun t₀ t₁ ↦ multiPWEstimator t₀ t₁ S₀ S₁)
      (fun b' ζ' _ _ ↦ {h : EuclideanSpace ℝ (Fin d) |
        quadForm (precisionSum S₀ S₁) h ≤ multiPWRadius S₀ S₁ S b' ζ'}) := by
  rw [IsValidMultiCI_def]
  simp only [mem_ofPred_eq]
  rw [prop_CI_multi_exact_coverage hd h₀ h₁ hS hb hζ0 hζ1]

/-- Theorem `prop:CI_multi` (minimality): $\hat{M}_{\rm PW}$ is the minimal radius $M$ such that
the precision-weighted ellipsoid $\{v : v^\top (\Sigma_0^{-1} + \Sigma_1^{-1}) v \le M\}$ is
valid. -/
theorem prop_CI_multi_minimal {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    {M : ℝ}
    (hval : IsValidMultiCI τ S₀ S₁ S b ζ
      (fun t₀ t₁ ↦ multiPWEstimator t₀ t₁ S₀ S₁)
      (fun _ _ _ _ ↦ {h : EuclideanSpace ℝ (Fin d) | quadForm (precisionSum S₀ S₁) h ≤ M})) :
    multiPWRadius S₀ S₁ S b ζ ≤ M := by
  rw [IsValidMultiCI_def] at hval
  simp only [mem_ofPred_eq] at hval
  rw [sInf_coverage_multiPWEstimator_eq h₀ h₁ hS hb] at hval
  have := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
    (Nat.cast_nonneg d) (multiPWMaxNoncentrality S₀ S₁ S b)
  exact (Measure.quantile_le_iff _ (by linarith) (by linarith)).mpr hval

/-- Monotonicity of $\hat{M}_{\rm PW}$ in the bias bound vector $b$ (`Combine.tex:762`). -/
theorem multiPWRadius_mono_b {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {b b' : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) (hbb' : ∀ j, b j ≤ b' j)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    multiPWRadius S₀ S₁ S b ζ ≤ multiPWRadius S₀ S₁ S b' ζ :=
  TauCeti.Probability.quantile_noncentralChiSquaredMeasure_le (Nat.cast_nonneg d) le_rfl
    (multiPWMaxNoncentrality_mono_b hS hb hbb') ⟨by linarith, by linarith⟩

/-- Monotonicity of the precision-weighted ellipsoid family in $(b, \zeta)$
(Assumption `asp:monotonicity_multi`). -/
theorem isMonotoneMultiCI_multiPW {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsMonotoneMultiCI (fun b ζ _ _ ↦ {h : EuclideanSpace ℝ (Fin d) |
      quadForm (precisionSum S₀ S₁) h ≤ multiPWRadius S₀ S₁ S b ζ}) := by
  have hq_one : ∀ l : ℝ≥0,
      (TauCeti.Probability.noncentralChiSquaredMeasure d l).quantile 1 = 0 := fun l ↦ by
    by_cases h0 : (d : ℝ) = 0 ∧ l = 0
    · rcases h0 with ⟨hd0, rfl⟩
      rw [hd0, TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
        TauCeti.Probability.chiSquaredMeasure_zero, Measure.quantile_dirac 0 zero_lt_one le_rfl]
    · have hempty : {x : ℝ | 1 ≤ cdf (TauCeti.Probability.noncentralChiSquaredMeasure d l) x} =
          ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        not_lt_of_ge hx
          (TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one (Nat.cast_nonneg d)
            (not_and_or.mp h0) x)
      rw [Measure.quantile_def, hempty, Real.sInf_empty]
  rw [IsMonotoneMultiCI_def]
  refine ⟨fun _ _ ζ b b' hb hbb' h hh ↦ ?_, fun _ _ b ζ ζ' _ hζ'ζ _ h hh ↦ ?_⟩
  · by_cases hζ : 0 < ζ ∧ ζ < 1
    · exact hh.trans (multiPWRadius_mono_b hS hb hbb' hζ.1 hζ.2)
    · rcases le_or_gt 1 ζ with hge1 | hlt1
      · have h1 : 1 - ζ ≤ 0 := by linarith
        simp only [mem_ofPred_eq, multiPWRadius, Measure.quantile_of_nonpos _ h1] at hh ⊢
        exact hh
      · have hle0 : ζ ≤ 0 := by
          by_contra hpos; push Not at hpos; exact hζ ⟨hpos, hlt1⟩
        rcases hle0.eq_or_lt with rfl | hneg
        · simp only [mem_ofPred_eq, multiPWRadius, sub_zero, hq_one] at hh ⊢; exact hh
        · have hgt1 : 1 < 1 - ζ := by linarith
          simp only [mem_ofPred_eq, multiPWRadius, Measure.quantile_of_one_lt _ hgt1] at hh ⊢
          exact hh
  · have := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (Nat.cast_nonneg d) (multiPWMaxNoncentrality S₀ S₁ S b)
    have hq_le : multiPWRadius S₀ S₁ S b ζ ≤ multiPWRadius S₀ S₁ S b ζ' := by
      rw [multiPWRadius_def, multiPWRadius_def,
        Measure.quantile_le_iff _ (by linarith) (by linarith)]
      exact (by linarith : 1 - ζ ≤ 1 - ζ').trans
        (Measure.le_cdf_quantile _ (by linarith))
    simp only [mem_ofPred_eq] at hh ⊢
    exact hh.trans hq_le

/-! ### Uniform Tail Union Bound (Shared with `MultivariateST.lean`) -/

/-- Uniform tail union bound for any estimator whose error lies in the convex hull of
$\hat\tau_{\rm PW} - \tau$ and $\hat\tau_0 - \tau$. -/
theorem coverage_ge_union_bound {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) (hΔ : inBiasBox S b Δ)
    {est : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hbound : ∀ t₀ t₁,
      quadForm (precisionSum S₀ S₁) (est t₀ t₁ - τ) ≤
        max (quadForm (precisionSum S₀ S₁) (multiPWEstimator t₀ t₁ S₀ S₁ - τ))
          (quadForm (precisionSum S₀ S₁) (t₀ - τ))) (M : ℝ) :
    cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) M +
      cdf ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀).map
        (quadForm (precisionSum S₀ S₁))) M - 1 ≤
      (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (est x.1 x.2 - τ) ≤ M} := by
  let μ := multiBivariateLaw τ Δ S₀ S₁
  let E : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {x | quadForm (precisionSum S₀ S₁) (est x.1 x.2 - τ) ≤ M}
  let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {x | quadForm (precisionSum S₀ S₁) (multiPWEstimator x.1 x.2 S₀ S₁ - τ) ≤ M}
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {x | quadForm (precisionSum S₀ S₁) (x.1 - τ) ≤ M}
  have hsub : A ∩ B ⊆ E := fun x ⟨hxA, hxB⟩ ↦
    (hbound x.1 x.2).trans (max_le hxA hxB)
  have hB_meas : MeasurableSet B :=
    measurableSet_le ((continuous_quadForm (precisionSum S₀ S₁)).measurable.comp (by fun_prop))
      measurable_const
  have hAB : μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
    have hunion := measureReal_union_add_inter (μ := μ) (s := A) (t := B) hB_meas
    have hle1 : μ.real (A ∪ B) ≤ 1 := by
      rw [measureReal_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A ∪ B))
    linarith
  have hAE : μ.real (A ∩ B) ≤ μ.real E := measureReal_mono hsub
  have hA_ge : cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
      (multiPWMaxNoncentrality S₀ S₁ S b)) M ≤ μ.real A := by
    rw [← sInf_coverage_multiPWEstimator_eq (τ := τ) h₀ h₁ hS hb M]
    refine csInf_le ?_ ⟨Δ, hΔ, rfl⟩
    exact ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ measureReal_nonneg⟩
  have hB_eq : μ.real B =
      cdf ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀).map
        (quadForm (precisionSum S₀ S₁))) M := by
    have hfst : HasLaw (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ x.1 - τ)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀) μ := by
      have h1 : HasLaw Prod.fst (multivariateGaussian τ S₀) μ := by
        dsimp only [μ]
        rw [multiBivariateLaw_def]
        exact MeasureTheory.measurePreserving_fst.hasLaw
      have h2 : (multivariateGaussian τ S₀).map (fun v ↦ v - τ) =
          multivariateGaussian 0 S₀ := by
        simpa [sub_eq_add_neg] using
          TauCeti.Probability.map_affine_multivariateGaussian τ h₀.posSemidef 1 (-τ)
      exact (HasLaw.mk (by fun_prop) h2).fun_comp h1
    have hq_meas : Measurable (quadForm (precisionSum S₀ S₁)) :=
      (continuous_quadForm (precisionSum S₀ S₁)).measurable
    have hB_pre : B = (fun x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        quadForm (precisionSum S₀ S₁) (x.1 - τ)) ⁻¹' Iic M := rfl
    have hlaw_q := (HasLaw.mk hq_meas.aemeasurable rfl).fun_comp hfst
    have : IsProbabilityMeasure
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀).map
          (quadForm (precisionSum S₀ S₁))) :=
      (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).mpr inferInstance
    rw [hB_pre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw_q.aemeasurable
      measurableSet_Iic, hlaw_q.map_eq, ← measureReal_def, ← cdf_eq_real]
  linarith

/-! ### Multivariate Pretest Confidence Ellipsoid (`prop:CI_multi_PT`, `eq:P_multi_PT`) -/

/-- Explicit coverage probability formula for the multivariate pretest estimator
(Theorem `prop:CI_multi_PT`, equation `eq:P_multi_PT`, `Combine.tex:796-797`). -/
noncomputable def multiPTCoverageProb (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q M : ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
    noncentralChiSqCdf d q
      (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) +
  ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
    noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin
          ((CFC.sqrt S).toEuclideanLin t - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
    TauCeti.Probability.multivariateGaussianPDFReal
      ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u

/-- Defining equation for `multiPTCoverageProb`. -/
theorem multiPTCoverageProb_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (q M : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multiPTCoverageProb S₀ S₁ S q M t =
      noncentralChiSqCdf d M
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
        noncentralChiSqCdf d q
          (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) +
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
        noncentralChiSqCdf d M
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin t - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)) 1 u := by rfl

/-- Exact coverage probability identity (`eq:P_multi_PT`): under `multiBivariateLaw τ Δ S₀ S₁`,
the coverage probability of the pretest ellipsoid equals
`multiPTCoverageProb S₀ S₁ S q M ((CFC.sqrt S)⁻¹.toEuclideanLin Δ)`. -/
theorem measureReal_multiPTEstimator_eq {τ Δ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    (q M : ℝ) :
    (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - τ) ≤ M} =
      multiPTCoverageProb S₀ S₁ S q M ((CFC.sqrt S)⁻¹.toEuclideanLin Δ) := by
  set P := precisionSum S₀ S₁
  set Q := S₀ + S₁
  have hP : P.PosDef := posDef_precisionSum h₀ h₁
  have hQ : Q.PosDef := posDef_add_cov h₀ h₁
  let Ψ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ ((CFC.sqrt P).toEuclideanLin (multiPWEstimator p.1 p.2 S₀ S₁ - τ),
      (CFC.sqrt Q)⁻¹.toEuclideanLin (p.2 - p.1))
  let mZ : EuclideanSpace ℝ (Fin d) := (CFC.sqrt P)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin Δ)
  let mU : EuclideanSpace ℝ (Fin d) := (CFC.sqrt Q)⁻¹.toEuclideanLin Δ
  let shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (CFC.sqrt P)⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin ((CFC.sqrt Q).toEuclideanLin u))
  have hlaw : HasLaw Ψ
      ((multivariateGaussian mZ 1).prod (multivariateGaussian mU 1))
      (multiBivariateLaw τ Δ S₀ S₁) :=
    hasLaw_multiStdPW_diff_pair h₀ h₁
  let A₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | ‖z‖ ^ 2 ≤ M} ×ˢ {u | ‖u‖ ^ 2 ≤ q}
  let A₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | q < ‖p.2‖ ^ 2 ∧ ‖p.1 - shift p.2‖ ^ 2 ≤ M}
  have hA₁ : MeasurableSet A₁ :=
    (measurableSet_le (by fun_prop) measurable_const).prod
      (measurableSet_le (by fun_prop) measurable_const)
  have hA₂ : MeasurableSet A₂ :=
    (measurableSet_lt
      (f := fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ q)
      (g := fun p ↦ ‖p.2‖ ^ 2) measurable_const (by fun_prop)).inter
      (measurableSet_le
        (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - shift p.2‖ ^ 2)
        (g := fun _ ↦ M) (by unfold shift; fun_prop) measurable_const)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p hp1 hp2 ↦
    not_lt_of_ge hp1.2 hp2.1
  have hpre : {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      quadForm P (multiPTEstimator x.1 x.2 S₀ S₁ q - τ) ≤ M} = Ψ ⁻¹' (A₁ ∪ A₂) := by
    ext ⟨t₀, t₁⟩
    simp only [mem_ofPred_eq, mem_preimage, mem_union, A₁, A₂, mem_prod, Ψ,
      quadForm_eq_norm_sq_sqrt hP.posSemidef, multiPTEstimator_eq_pw_sub]
    change ‖(CFC.sqrt P).toEuclideanLin
          (multiPWEstimator t₀ t₁ S₀ S₁ -
            (if ‖(CFC.sqrt Q)⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q then 0
              else (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)) - τ)‖ ^ 2 ≤ M ↔ _
    by_cases hq : ‖(CFC.sqrt Q)⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 ≤ q
    · simp only [hq, ↓reduceIte, sub_zero, not_lt.mpr hq, false_and, or_false, and_true]
    · have hlt : q < ‖(CFC.sqrt Q)⁻¹.toEuclideanLin (t₁ - t₀)‖ ^ 2 := lt_of_not_ge hq
      have hshift_eq : (CFC.sqrt P).toEuclideanLin
            ((multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀)) =
          shift ((CFC.sqrt Q)⁻¹.toEuclideanLin (t₁ - t₀)) := by
        dsimp only [shift]
        rw [sqrt_toEuclideanLin_inv_sqrt hQ, multiPWWeight_def, ← toEuclideanLin_mul_apply,
          ← Matrix.mul_assoc, ← toEuclideanLin_mul_apply, ← show P = precisionSum S₀ S₁ from rfl,
          sqrt_mul_inv hP]
      have hsub : multiPWEstimator t₀ t₁ S₀ S₁ - (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) -
          τ = (multiPWEstimator t₀ t₁ S₀ S₁ - τ) - (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) :=
        by abel
      rw [ite_eq_right hq, hsub, map_sub, hshift_eq]
      simp only [hq, hlt, true_and, and_false, false_or]
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hA₁.union hA₂),
    hlaw.map_eq, ← measureReal_def, measureReal_union hdisj hA₂]
  have h1 : ((multivariateGaussian mZ (1 : Matrix (Fin d) (Fin d) ℝ)).prod
      (multivariateGaussian mU (1 : Matrix (Fin d) (Fin d) ℝ))).real A₁ =
      noncentralChiSqCdf d M (‖mZ‖ ^ 2) * noncentralChiSqCdf d q (‖mU‖ ^ 2) := by
    rw [measureReal_prod_prod, measureReal_stdGaussian_norm_sq_le,
      measureReal_stdGaussian_norm_sq_le]
  have h2 : ((multivariateGaussian mZ (1 : Matrix (Fin d) (Fin d) ℝ)).prod
      (multivariateGaussian mU (1 : Matrix (Fin d) (Fin d) ℝ))).real A₂ =
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
        noncentralChiSqCdf d M (‖mZ - shift u‖ ^ 2) *
          TauCeti.Probability.multivariateGaussianPDFReal mU 1 u :=
    measureReal_prod_stdGaussian_shift_sq_le mZ mU
      (measurableSet_lt (f := fun _ : EuclideanSpace ℝ (Fin d) ↦ q)
        (g := fun u ↦ ‖u‖ ^ 2) measurable_const (by fun_prop))
      (show Measurable shift by unfold shift; fun_prop) M
  rw [h1, h2, multiPTCoverageProb, sqrt_toEuclideanLin_inv_sqrt hS]
  congr 1
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop)) fun u _ ↦ ?_
  have hdiff : mZ - shift u =
      (CFC.sqrt P)⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin (Δ - (CFC.sqrt Q).toEuclideanLin u)) := by
    simp only [mZ, shift, map_sub]
  rw [hdiff]

/-- Joint continuity of `multiPTCoverageProb S₀ S₁ S q` in `(M, t)`. -/
theorem continuous_multiPTCoverageProb {d : ℕ} (hd : 0 < d)
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (q : ℝ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      multiPTCoverageProb S₀ S₁ S q p.1 p.2) := by
  have hterm1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      noncentralChiSqCdf d p.1
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2))‖ ^ 2) *
        noncentralChiSqCdf d q
          (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)‖ ^ 2)) := by
    have hA : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2))‖ ^ 2) := by fun_prop
    have hB : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)‖ ^ 2) := by
      fun_prop
    exact ((continuous_noncentralChiSqCdf hd).comp (continuous_fst.prodMk hA)).mul
      ((continuous_noncentralChiSqCdf hd).comp (continuous_const.prodMk hB))
  have hterm2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ u in {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2},
        noncentralChiSqCdf d p.1
          (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin p.2 - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
    rw [continuous_iff_continuousAt]
    intro ⟨M₀, t₀⟩
    let B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (((CFC.sqrt (S₀ + S₁))⁻¹ * CFC.sqrt S).toEuclideanLin).toContinuousLinearMap
    have hB_apply : ∀ t, B t =
        (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t) := fun t ↦ by
      simp [B]
    set R : ℝ := ‖B t₀‖ + ‖B‖ + 1
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (R ^ 2 / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) u
    have h2pos : ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul two_pos
    have hbound_int : IntegrableOn bound {u : EuclideanSpace ℝ (Fin d) | q < ‖u‖ ^ 2} volume :=
      ((integrable_multivariateGaussianPDFReal 0 h2pos).const_mul _).integrableOn
    have hF_cont : ∀ u : EuclideanSpace ℝ (Fin d),
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          noncentralChiSqCdf d p.1
            (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
              (S₁⁻¹.toEuclideanLin
                ((CFC.sqrt S).toEuclideanLin p.2 - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
          TauCeti.Probability.multivariateGaussianPDFReal
            ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
      intro u
      have harg : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
            (S₁⁻¹.toEuclideanLin
              ((CFC.sqrt S).toEuclideanLin p.2 - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) := by
        fun_prop
      have hpdf : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.Probability.multivariateGaussianPDFReal
            ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
        simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
        fun_prop
      exact ((continuous_noncentralChiSqCdf hd).comp (continuous_fst.prodMk harg)).mul hpdf
    refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun p ↦ ?_
      have hmeas_u : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          noncentralChiSqCdf d p.1
            (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
              (S₁⁻¹.toEuclideanLin
                ((CFC.sqrt S).toEuclideanLin p.2 - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
          TauCeti.Probability.multivariateGaussianPDFReal
            ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
        have harg : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
            ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
              (S₁⁻¹.toEuclideanLin
                ((CFC.sqrt S).toEuclideanLin p.2 -
                  (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) := by
          fun_prop
        have hpdf : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
            TauCeti.Probability.multivariateGaussianPDFReal
              ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin p.2)) 1 u) := by
          simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
          fun_prop
        exact ((continuous_noncentralChiSqCdf hd).comp (continuous_const.prodMk harg)).mul hpdf
      exact hmeas_u.aestronglyMeasurable
    · have hnhds : (univ : Set ℝ) ×ˢ Metric.ball t₀ 1 ∈ 𝓝 (M₀, t₀) :=
        (isOpen_univ.prod Metric.isOpen_ball).mem_nhds ⟨trivial, Metric.mem_ball_self zero_lt_one⟩
      filter_upwards [hnhds] with p hp
      refine ae_of_all _ fun u ↦ ?_
      have hBt : ‖B p.2‖ ≤ R := by
        have h1 : ‖p.2 - t₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
        calc
          ‖B p.2‖ = ‖B t₀ + B (p.2 - t₀)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖B t₀‖ + ‖B (p.2 - t₀)‖ := norm_add_le _ _
          _ ≤ ‖B t₀‖ + ‖B‖ * ‖p.2 - t₀‖ := by gcongr; exact B.le_opNorm _
          _ ≤ ‖B t₀‖ + ‖B‖ * 1 := by gcongr
          _ ≤ R := by dsimp only [R]; linarith
      set lam : ℝ :=
        ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin
            ((CFC.sqrt S).toEuclideanLin p.2 - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2
      have hnn : 0 ≤ noncentralChiSqCdf d p.1 lam *
          TauCeti.Probability.multivariateGaussianPDFReal (B p.2) 1 u :=
        mul_nonneg (noncentralChiSqCdf_nonneg _ _ _)
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      rw [← hB_apply p.2, Real.norm_of_nonneg hnn]
      calc
        noncentralChiSqCdf d p.1 lam *
            TauCeti.Probability.multivariateGaussianPDFReal (B p.2) 1 u
          ≤ 1 * TauCeti.Probability.multivariateGaussianPDFReal (B p.2) 1 u :=
            mul_le_mul_of_nonneg_right (noncentralChiSqCdf_le_one _ _ _)
              (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
        _ ≤ bound u := by
            rw [one_mul]
            exact multivariateGaussianPDFReal_le_of_norm_le hBt u
    · exact ae_of_all _ fun u ↦ (hF_cont u).continuousAt
  exact hterm1.add hterm2

/-- At $M = 0$ and $d > 0$, `multiPTCoverageProb` vanishes. -/
@[simp]
theorem multiPTCoverageProb_zero_left {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    multiPTCoverageProb S₀ S₁ S q 0 t = 0 := by
  simp [multiPTCoverageProb, noncentralChiSqCdf_zero_left hd]

/-- For $d > 0$, $M \mapsto \text{multiPTCoverageProb } S_0\ S_1\ S\ q\ M\ t$ is strictly increasing
on $[0, \infty)$. -/
theorem strictMonoOn_multiPTCoverageProb_left {d : ℕ} (hd : 0 < d)
    (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ) (q : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    StrictMonoOn (fun M ↦ multiPTCoverageProb S₀ S₁ S q M t) (Ici 0) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  unfold multiPTCoverageProb
  have h1 : noncentralChiSqCdf d M₁
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
      noncentralChiSqCdf d q
        (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) ≤
      noncentralChiSqCdf d M₂
        (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
          (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t))‖ ^ 2) *
      noncentralChiSqCdf d q
        (‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (strictMonoOn_noncentralChiSqCdf_left hd _ hM₁ hM₂ hlt).le
      (noncentralChiSqCdf_nonneg _ _ _)
  set E : Set (EuclideanSpace ℝ (Fin d)) := {u | q < ‖u‖ ^ 2}
  set mU : EuclideanSpace ℝ (Fin d) :=
    (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t)
  let f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun M u ↦
    noncentralChiSqCdf d M
      (‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
        (S₁⁻¹.toEuclideanLin
          ((CFC.sqrt S).toEuclideanLin t - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) *
    TauCeti.Probability.multivariateGaussianPDFReal mU 1 u
  have hf_int : ∀ M, IntegrableOn (f M) E volume := fun M ↦ by
    refine Integrable.mono'
      (integrable_multivariateGaussianPDFReal mU Matrix.PosDef.one).integrableOn ?_ ?_
    · have hcont : Continuous (f M) := by
        unfold f
        have harg : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
            ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
              (S₁⁻¹.toEuclideanLin
                ((CFC.sqrt S).toEuclideanLin t - (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2) := by
          fun_prop
        have hpdf : Continuous (TauCeti.Probability.multivariateGaussianPDFReal mU 1) := by
          simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
          fun_prop
        exact ((continuous_noncentralChiSqCdf hd).comp (continuous_const.prodMk harg)).mul hpdf
      exact hcont.aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      have hnn : 0 ≤ f M u := mul_nonneg (noncentralChiSqCdf_nonneg _ _ _)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
      rw [Real.norm_of_nonneg hnn]
      calc
        f M u ≤ 1 * TauCeti.Probability.multivariateGaussianPDFReal mU 1 u :=
          mul_le_mul_of_nonneg_right (noncentralChiSqCdf_le_one _ _ _)
            (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
        _ = TauCeti.Probability.multivariateGaussianPDFReal mU 1 u := one_mul _
  have hdiff_pos : ∀ u, 0 < f M₂ u - f M₁ u := fun u ↦ by
    set l := ‖(CFC.sqrt (precisionSum S₀ S₁))⁻¹.toEuclideanLin
      (S₁⁻¹.toEuclideanLin ((CFC.sqrt S).toEuclideanLin t -
        (CFC.sqrt (S₀ + S₁)).toEuclideanLin u))‖ ^ 2
    have hcdf : noncentralChiSqCdf d M₁ l < noncentralChiSqCdf d M₂ l :=
      strictMonoOn_noncentralChiSqCdf_left hd l hM₁ hM₂ hlt
    have hpdf : 0 < TauCeti.Probability.multivariateGaussianPDFReal mU 1 u :=
      TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) mU u
    have : f M₁ u < f M₂ u := mul_lt_mul_of_pos_right hcdf hpdf
    linarith
  have hE_open : IsOpen E := isOpen_lt continuous_const (by fun_prop)
  have hE_ne : E.Nonempty := by
    let u₀ : EuclideanSpace ℝ (Fin d) :=
      (√(max q 0) + 1) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    refine ⟨u₀, ?_⟩
    have hnorm : ‖u₀‖ = √(max q 0) + 1 := by
      simp [u₀, norm_smul, abs_of_pos (show 0 < √(max q 0) + 1 by positivity)]
    have hsq : q < (√(max q 0) + 1) ^ 2 := by
      have h1 : max q 0 = (√(max q 0)) ^ 2 := (Real.sq_sqrt (le_max_right q 0)).symm
      nlinarith [le_max_left q 0, Real.sqrt_nonneg (max q 0)]
    simpa [E, hnorm] using hsq
  have hE_pos : 0 < volume E := hE_open.measure_pos volume hE_ne
  have hsupp : Function.support (fun u ↦ f M₂ u - f M₁ u) ∩ E = E := by
    ext u
    simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro _
    exact (hdiff_pos u).ne'
  have hint_pos : 0 < ∫ u in E, (f M₂ u - f M₁ u) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun u ↦ (hdiff_pos u).le) ((hf_int M₂).sub (hf_int M₁)), hsupp]
    exact hE_pos
  have h2 : ∫ u in E, f M₁ u < ∫ u in E, f M₂ u := by
    rw [integral_sub (hf_int M₂) (hf_int M₁)] at hint_pos
    linarith
  exact add_lt_add_of_le_of_lt h1 h2

/-- Minimal valid ellipsoidal radius $\hat{M}_{\rm PT}$ for the multivariate pretest estimator
(`Combine.tex:784`). -/
noncomputable def multiPTRadius (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (q ζ : ℝ) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw 0 Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q) ≤ M}}}

/-- Defining equation for `multiPTRadius`. -/
theorem multiPTRadius_def (S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (q ζ : ℝ) :
    multiPTRadius S₀ S₁ S b q ζ =
      sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤
        sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
          p = (multiBivariateLaw 0 Δ S₀ S₁).real
            {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q) ≤ M}}} := by rfl

/-- Worst-case pretest coverage equals the infimum of `multiPTCoverageProb` over the standardized
hyperrectangle $|t_j| \le b_j$, independently of $\tau$. -/
theorem sInf_coverage_multiPTEstimator_eq {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    (b : EuclideanSpace ℝ (Fin d)) (q M : ℝ) :
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - τ) ≤ M}} =
      sInf {p : ℝ | ∃ t : EuclideanSpace ℝ (Fin d), (∀ j, |t j| ≤ b j) ∧
        p = multiPTCoverageProb S₀ S₁ S q M t} := by
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    exact ⟨(CFC.sqrt S)⁻¹.toEuclideanLin Δ, inBiasBox_def _ _ _ ▸ hΔ,
      measureReal_multiPTEstimator_eq h₀ h₁ hS q M⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(CFC.sqrt S).toEuclideanLin t, (inBiasBox_sqrt_iff hS b t).mpr ht, ?_⟩
    rw [measureReal_multiPTEstimator_eq h₀ h₁ hS q M, inv_sqrt_toEuclideanLin_sqrt hS]

/-- Theorem `prop:CI_multi_PT`: $\hat{M}_{\rm PT}$ is the unique nonnegative solution to the
worst-case coverage equation $\inf_{|\Sigma^{-1/2}\Delta| \le b} \mathrm{P}_\Delta((\hat\tau_{\rm
PT} - \tau)^\top (\Sigma_0^{-1} + \Sigma_1^{-1}) (\hat\tau_{\rm PT} - \tau) \le M) = 1 - \zeta$,
and yields the minimal valid ellipsoidal confidence region. -/
theorem prop_CI_multi_PT {d : ℕ} (hd : 0 < d) {τ : EuclideanSpace ℝ (Fin d)}
    {S₀ S₁ S : Matrix (Fin d) (Fin d) ℝ} (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (hS : S.PosDef)
    {b : EuclideanSpace ℝ (Fin d)} (hb : ∀ j, 0 ≤ b j) (q : ℝ)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    0 < multiPTRadius S₀ S₁ S b q ζ ∧
    sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
      p = (multiBivariateLaw τ Δ S₀ S₁).real
        {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - τ) ≤
            multiPTRadius S₀ S₁ S b q ζ}} = 1 - ζ ∧
    (∀ M : ℝ, (0 ≤ M ∧
      sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        p = (multiBivariateLaw τ Δ S₀ S₁).real
          {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - τ) ≤ M}} = 1 - ζ) ↔
      M = multiPTRadius S₀ S₁ S b q ζ) ∧
    (∀ M : ℝ,
      IsValidMultiCI τ S₀ S₁ S b ζ
        (fun t₀ t₁ ↦ multiPTEstimator t₀ t₁ S₀ S₁ q)
        (fun _ _ _ _ ↦ {h : EuclideanSpace ℝ (Fin d) | quadForm (precisionSum S₀ S₁) h ≤ M}) ↔
      multiPTRadius S₀ S₁ S b q ζ ≤ M) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := {t | ∀ j, |t j| ≤ b j}
  have hK : IsCompact K := isCompact_stdBiasBox b
  have hKne : K.Nonempty := ⟨0, fun j ↦ by simpa using hb j⟩
  let g : ℝ → ℝ := fun M ↦ sInf {p : ℝ | ∃ t ∈ K, p = multiPTCoverageProb S₀ S₁ S q M t}
  have hg_eq : ∀ (τ' : EuclideanSpace ℝ (Fin d)) (M : ℝ),
      sInf {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
        p = (multiBivariateLaw τ' Δ S₀ S₁).real
          {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - τ') ≤ M}} = g M :=
    fun τ' M ↦ sInf_coverage_multiPTEstimator_eq h₀ h₁ hS b q M
  have hrad_eq : multiPTRadius S₀ S₁ S b q ζ = sInf {M : ℝ | 0 ≤ M ∧ 1 - ζ ≤ g M} := by
    unfold multiPTRadius
    congr 1
    ext M
    have h0 := hg_eq 0 M
    simp only [sub_zero] at h0
    simp only [mem_ofPred_eq, h0]
  have hg_cont : Continuous g :=
    continuous_sInf_compact hK hKne (continuous_multiPTCoverageProb hd q)
  have hg0 : g 0 = 0 := by
    have hset : {p : ℝ | ∃ t ∈ K, p = multiPTCoverageProb S₀ S₁ S q 0 t} = {0} := by
      ext p
      simp only [mem_ofPred_eq, mem_singleton_iff, multiPTCoverageProb_zero_left hd]
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, fun j ↦ by simpa using hb j, h⟩⟩
    rw [show g 0 = sInf _ from rfl, hset, csInf_singleton]
  have hg_mono : StrictMonoOn g (Ici 0) := by
    intro M₁ hM₁ M₂ hM₂ hlt
    have hcont₂ : ContinuousOn (multiPTCoverageProb S₀ S₁ S q M₂) K :=
      ((continuous_multiPTCoverageProb hd q).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    rcases hK.exists_isMinOn hKne hcont₂ with ⟨t₂, ht₂, hmin₂⟩
    have hgM₂ : g M₂ = multiPTCoverageProb S₀ S₁ S q M₂ t₂ := by
      refine le_antisymm (csInf_le ⟨multiPTCoverageProb S₀ S₁ S q M₂ t₂, ?_⟩ ⟨t₂, ht₂, rfl⟩)
        (le_csInf ⟨_, t₂, ht₂, rfl⟩ ?_)
      · rintro _ ⟨u, hu, rfl⟩; exact hmin₂ hu
      · rintro _ ⟨u, hu, rfl⟩; exact hmin₂ hu
    have hcont₁ : ContinuousOn (multiPTCoverageProb S₀ S₁ S q M₁) K :=
      ((continuous_multiPTCoverageProb hd q).comp
        (continuous_const.prodMk continuous_id)).continuousOn
    rcases hK.exists_isMinOn hKne hcont₁ with ⟨t₁, _, hmin₁⟩
    have hle₁ : g M₁ ≤ multiPTCoverageProb S₀ S₁ S q M₁ t₂ := by
      refine csInf_le ⟨multiPTCoverageProb S₀ S₁ S q M₁ t₁, ?_⟩ ⟨t₂, ht₂, rfl⟩
      rintro _ ⟨u, hu, rfl⟩; exact hmin₁ hu
    exact hle₁.trans_lt (hgM₂ ▸ strictMonoOn_multiPTCoverageProb_left hd S₀ S₁ S q t₂ hM₁ hM₂ hlt)
  have hg_top : Tendsto g atTop (𝓝 1) := by
    let ν : Measure ℝ :=
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S₀).map
        (quadForm (precisionSum S₀ S₁))
    have hq_meas : Measurable (quadForm (precisionSum S₀ S₁)) :=
      (continuous_quadForm (precisionSum S₀ S₁)).measurable
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hq_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) :=
      TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (Nat.cast_nonneg d) _
    let lb : ℝ → ℝ := fun M ↦
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
        (multiPWMaxNoncentrality S₀ S₁ S b)) M + cdf ν M - 1
    have hlb_tendsto : Tendsto lb atTop (𝓝 1) := by
      have h1 := tendsto_cdf_atTop
        (TauCeti.Probability.noncentralChiSquaredMeasure d (multiPWMaxNoncentrality S₀ S₁ S b))
      have h2 := tendsto_cdf_atTop ν
      have h3 : Tendsto (fun M ↦
          cdf (TauCeti.Probability.noncentralChiSquaredMeasure d
            (multiPWMaxNoncentrality S₀ S₁ S b)) M + cdf ν M - (1 : ℝ))
          atTop (𝓝 (1 + 1 - 1)) :=
        (h1.add h2).sub tendsto_const_nhds
      simpa only [lb, show (1 : ℝ) + 1 - 1 = 1 by norm_num] using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlb_tendsto tendsto_const_nhds ?_ ?_
    · intro M
      rw [← hg_eq 0 M]
      refine le_csInf ⟨_, 0, inBiasBox_zero hb, rfl⟩ ?_
      rintro _ ⟨Δ, hΔ, rfl⟩
      dsimp only [lb, ν]
      refine coverage_ge_union_bound (τ := 0)
        (est := fun t₀ t₁ ↦ multiPTEstimator t₀ t₁ S₀ S₁ q) h₀ h₁ hS hb hΔ (fun t₀ t₁ ↦ ?_) M
      rw [multiPTEstimator_def, multiPWEstimator_def]
      split_ifs
      · exact le_max_left _ _
      · simpa only [add_zero] using le_max_right
          (quadForm (precisionSum S₀ S₁)
            (t₀ + (multiPWWeight S₀ S₁).toEuclideanLin (t₁ - t₀) - 0))
          (quadForm (precisionSum S₀ S₁) (t₀ - 0))
    · intro M
      rw [← hg_eq 0 M]
      have hbdd : BddBelow {p : ℝ | ∃ Δ : EuclideanSpace ℝ (Fin d), inBiasBox S b Δ ∧
          p = (multiBivariateLaw 0 Δ S₀ S₁).real
            {x : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              quadForm (precisionSum S₀ S₁) (multiPTEstimator x.1 x.2 S₀ S₁ q - 0) ≤ M}} := by
        refine ⟨0, ?_⟩
        rintro _ ⟨_, _, rfl⟩
        exact measureReal_nonneg
      refine (csInf_le hbdd ⟨0, inBiasBox_zero hb, rfl⟩).trans ?_
      rw [measureReal_def]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := multiBivariateLaw 0 0 S₀ S₁))
  rcases sInf_Ici_eq_unique_root hg_cont hg_mono hg0 hg_top (sub_pos.mpr hζ1) (by linarith) with
    ⟨hpos, heq, huniq, hge_iff⟩
  rw [← hrad_eq] at hpos heq huniq hge_iff
  refine ⟨hpos, ?_, ?_, ?_⟩
  · rw [hg_eq τ]; exact heq
  · intro M; rw [hg_eq τ]; exact huniq M
  · intro M
    rw [IsValidMultiCI_def]
    simp only [mem_ofPred_eq]
    rw [hg_eq τ]
    constructor
    · intro hle
      by_cases hM0 : 0 ≤ M
      · exact (hge_iff M).mp ⟨hM0, hle⟩
      · exfalso
        push Not at hM0
        have hzero : g M = 0 := by
          have hset : {p : ℝ | ∃ t ∈ K, p = multiPTCoverageProb S₀ S₁ S q M t} = {0} := by
            ext p
            simp only [mem_ofPred_eq, mem_singleton_iff]
            have hneg : ∀ t, multiPTCoverageProb S₀ S₁ S q M t = 0 := fun t ↦ by
              simp [multiPTCoverageProb, noncentralChiSqCdf_def,
                TauCeti.Probability.cdf_noncentralChiSquaredMeasure_of_neg _ hM0]
            simp only [hneg]
            exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, fun j ↦ by simpa using hb j, h⟩⟩
          rw [show g M = sInf _ from rfl, hset, csInf_singleton]
        linarith
    · intro hle
      exact ((hge_iff M).mpr hle).2

/-! ### Appendix `sec:efron--morris`: Isotropic Covariance Reductions -/

/-- Under proportional isotropic covariances $\Sigma_0 = \sigma_0^2 I_d$ and
$\Sigma_1 = (\sigma_0^2 / \gamma) I_d$, the precision weight matrix is
$\frac{\gamma}{1 + \gamma} I_d$. -/
theorem multiPWWeight_isotropic {σ₀ γ : ℝ} (h₀ : 0 < σ₀) (hγ : 0 < γ) :
    multiPWWeight (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ((σ₀ ^ 2 / γ) • 1) =
      (γ / (1 + γ)) • 1 := by
  have hσ₀ : σ₀ ^ 2 ≠ 0 := by positivity
  have hσ₁ : σ₀ ^ 2 / γ ≠ 0 := by positivity
  have hsum : (σ₀ ^ 2)⁻¹ + (σ₀ ^ 2 / γ)⁻¹ = (1 + γ) / σ₀ ^ 2 := by
    field_simp
  have hsum_ne : (1 + γ) / σ₀ ^ 2 ≠ 0 := by positivity
  rw [multiPWWeight_def, precisionSum_def, inv_smul_one hσ₀, inv_smul_one hσ₁, ← add_smul, hsum,
    inv_smul_one hsum_ne, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  field_simp

/-- Under proportional isotropic covariances $\Sigma_0 = \sigma_0^2 I_d$ and
$\Sigma_1 = (\sigma_0^2 / \gamma) I_d$, the pretest test statistic simplifies to
$\|\hat\tau_1 - \hat\tau_0\|_2^2 / (\sigma_0^2 + \sigma_0^2 / \gamma)$. -/
theorem norm_sq_inv_sqrt_add_isotropic {σ₀ γ : ℝ} (h₀ : 0 < σ₀) (hγ : 0 < γ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) + (σ₀ ^ 2 / γ) • 1))⁻¹.toEuclideanLin
        v‖ ^ 2 =
      ‖v‖ ^ 2 / (σ₀ ^ 2 + σ₀ ^ 2 / γ) := by
  have hpos : 0 < σ₀ ^ 2 + σ₀ ^ 2 / γ := by positivity
  have hsqrt_ne : √(σ₀ ^ 2 + σ₀ ^ 2 / γ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [← add_smul, sqrt_smul_one hpos.le, inv_smul_one hsqrt_ne, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div]

/-- Appendix `sec:efron--morris` (univariate reduction): for $d = 1$, $q = c_{\alpha/2}^2$, and
$h_q^*(r) = \sqrt{q / r}$, the multivariate soft-thresholding estimator reduces identically to
the univariate soft-thresholding estimator `stEstimator`. -/
theorem multiSTEstimator_eq_univariate {σ₀ σ₁ α : ℝ} (h₀ : 0 < σ₀) (h₁ : 0 < σ₁)
    (hα0 : 0 < α) (hα1 : α < 1) (t₀ t₁ : EuclideanSpace ℝ (Fin 1)) :
    (multiSTEstimator t₀ t₁ (σ₀ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (σ₁ ^ 2 • 1)
        (stdNormalUpperQuantile (α / 2) ^ 2)
        (fun r ↦ √(stdNormalUpperQuantile (α / 2) ^ 2 / r))) 0 =
      stEstimator (t₀ 0) (t₁ 0) σ₀ σ₁ α := by
  set γ := varianceRatio σ₀ σ₁
  have hγ : 0 < γ := varianceRatio_pos h₀ h₁
  have hσ₁_eq : σ₁ ^ 2 = σ₀ ^ 2 / γ := by
    rw [show γ = σ₀ ^ 2 / σ₁ ^ 2 from varianceRatio_def σ₀ σ₁]
    field_simp
  have hW := multiPWWeight_isotropic (d := 1) h₀ hγ
  have hstat := norm_sq_inv_sqrt_add_isotropic (d := 1) h₀ hγ (t₁ - t₀)
  rw [← hσ₁_eq] at hW hstat
  have hnorm_sq : ‖t₁ - t₀‖ ^ 2 = (t₁ 0 - t₀ 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  have hc : 0 < stdNormalUpperQuantile (α / 2) := stdNormalUpperQuantile_half_pos hα0 hα1
  have hσ : 0 < diffStd σ₀ σ₁ := diffStd_pos h₀ h₁
  have hσ_sq : diffStd σ₀ σ₁ ^ 2 = σ₀ ^ 2 + σ₁ ^ 2 := by
    rw [diffStd_def, Real.sq_sqrt (by positivity)]
  have hiff : (t₁ 0 - t₀ 0) ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2) ≤ stdNormalUpperQuantile (α / 2) ^ 2 ↔
      |t₁ 0 - t₀ 0| ≤ diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) := by
    rw [div_le_iff₀ (by positivity), ← hσ_sq, ← mul_pow, ← sq_abs (t₁ 0 - t₀ 0),
      sq_le_sq₀ (abs_nonneg _) (by positivity), mul_comm]
  rw [multiSTEstimator_def, stEstimator_def, hW, hstat, hnorm_sq]
  simp only [PiLp.add_apply, PiLp.smul_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, PiLp.sub_apply, smul_eq_mul]
  congr 1
  split_ifs with h1 h2 h2
  · rw [one_mul]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · push Not at h1 h2
    have hne : t₁ 0 - t₀ 0 ≠ 0 := by
      intro hz; rw [hz, abs_zero] at h2; linarith [mul_pos hσ hc]
    have habs_pos : 0 < |t₁ 0 - t₀ 0| := abs_pos.mpr hne
    have hsqrt : √(stdNormalUpperQuantile (α / 2) ^ 2 /
          ((t₁ 0 - t₀ 0) ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2))) =
        diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) / |t₁ 0 - t₀ 0| := by
      have hinner : stdNormalUpperQuantile (α / 2) ^ 2 /
            ((t₁ 0 - t₀ 0) ^ 2 / (σ₀ ^ 2 + σ₁ ^ 2)) =
          (diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) / |t₁ 0 - t₀ 0|) ^ 2 := by
        rw [div_pow, mul_pow, hσ_sq, sq_abs]
        field_simp
      rw [hinner, Real.sqrt_sq (by positivity)]
    have hsign : (t₁ 0 - t₀ 0) / |t₁ 0 - t₀ 0| = (SignType.sign (t₁ 0 - t₀ 0) : ℝ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg hlt, sign_neg hlt, div_neg_self hlt.ne]; norm_num
      · rw [abs_of_pos hgt, sign_pos hgt, div_self hgt.ne']; norm_num
    rw [hsqrt]
    calc
      diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) / |t₁ 0 - t₀ 0| *
          (γ / (1 + γ) * (t₁ 0 - t₀ 0))
        = γ / (1 + γ) * (diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) *
            ((t₁ 0 - t₀ 0) / |t₁ 0 - t₀ 0|)) := by ring
      _ = γ / (1 + γ) * (diffStd σ₀ σ₁ * stdNormalUpperQuantile (α / 2) *
            (SignType.sign (t₁ 0 - t₀ 0) : ℝ)) := by rw [hsign]

/-- Appendix `sec:efron--morris` (James–Stein shrinkage, acceptance region): for $d \ge 3$,
$\Sigma_0 = \sigma_0^2 I_d$, $\Sigma_1 = (\sigma_0^2 / \gamma) I_d$, $q = 2(d - 2)$, and
$h_q^*(r) = 2(d - 2) / r$, when $\|\hat\tau_1 - \hat\tau_0\|_2^2 \le 2(d - 2)(\sigma_0^2 +
\sigma_0^2 / \gamma)$ the soft-thresholding estimator equals the precision-weighted estimator
$\hat\tau_0 + \frac{\gamma}{1 + \gamma}(\hat\tau_1 - \hat\tau_0)$. -/
theorem multiSTEstimator_james_stein_le {d : ℕ} {σ₀ γ : ℝ} (h₀ : 0 < σ₀) (hγ : 0 < γ)
    (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (hle : ‖t₁ - t₀‖ ^ 2 ≤ 2 * ((d : ℝ) - 2) * (σ₀ ^ 2 + σ₀ ^ 2 / γ)) :
    multiSTEstimator t₀ t₁ (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ((σ₀ ^ 2 / γ) • 1)
        (2 * ((d : ℝ) - 2)) (fun r ↦ 2 * ((d : ℝ) - 2) / r) =
      t₀ + (γ / (1 + γ)) • (t₁ - t₀) := by
  have hW := multiPWWeight_isotropic (d := d) h₀ hγ
  have hstat := norm_sq_inv_sqrt_add_isotropic (d := d) h₀ hγ (t₁ - t₀)
  have hcond : ‖t₁ - t₀‖ ^ 2 / (σ₀ ^ 2 + σ₀ ^ 2 / γ) ≤ 2 * ((d : ℝ) - 2) :=
    (div_le_iff₀ (by positivity)).mpr hle
  rw [multiSTEstimator_def, hW, hstat, ite_eq_left hcond, one_smul, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply]

/-- Appendix `sec:efron--morris` (James–Stein shrinkage, shrinkage region, `Combine.tex:1400`):
for $d \ge 3$, $\Sigma_0 = \sigma_0^2 I_d$, $\Sigma_1 = (\sigma_0^2 / \gamma) I_d$,
$q = 2(d - 2)$, and $h_q^*(r) = 2(d - 2) / r$, when
$\|\hat\tau_1 - \hat\tau_0\|_2^2 > 2(d - 2)(\sigma_0^2 + \sigma_0^2 / \gamma)$ the
soft-thresholding estimator equals
$\hat\tau_0 + \frac{2(d - 2)\sigma_0^2}{\|\hat\tau_1 - \hat\tau_0\|_2^2}(\hat\tau_1 - \hat\tau_0)$.
-/
theorem multiSTEstimator_james_stein_gt {d : ℕ} (hd : 3 ≤ d) {σ₀ γ : ℝ}
    (h₀ : 0 < σ₀) (hγ : 0 < γ) (t₀ t₁ : EuclideanSpace ℝ (Fin d))
    (hgt : 2 * ((d : ℝ) - 2) * (σ₀ ^ 2 + σ₀ ^ 2 / γ) < ‖t₁ - t₀‖ ^ 2) :
    multiSTEstimator t₀ t₁ (σ₀ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) ((σ₀ ^ 2 / γ) • 1)
        (2 * ((d : ℝ) - 2)) (fun r ↦ 2 * ((d : ℝ) - 2) / r) =
      t₀ + (2 * ((d : ℝ) - 2) * σ₀ ^ 2 / ‖t₁ - t₀‖ ^ 2) • (t₁ - t₀) := by
  have hW := multiPWWeight_isotropic (d := d) h₀ hγ
  have hstat := norm_sq_inv_sqrt_add_isotropic (d := d) h₀ hγ (t₁ - t₀)
  have hpos_var : 0 < σ₀ ^ 2 + σ₀ ^ 2 / γ := by positivity
  have hcond : ¬ ‖t₁ - t₀‖ ^ 2 / (σ₀ ^ 2 + σ₀ ^ 2 / γ) ≤ 2 * ((d : ℝ) - 2) := by
    rw [not_le, lt_div_iff₀ hpos_var]
    exact hgt
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hnorm_pos : 0 < ‖t₁ - t₀‖ ^ 2 := (by positivity : 0 < 2 * ((d : ℝ) - 2) *
    (σ₀ ^ 2 + σ₀ ^ 2 / γ)).trans hgt
  rw [multiSTEstimator_def, hW, hstat, ite_eq_right hcond, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, smul_smul]
  congr 2
  have h1γ : 1 + γ ≠ 0 := by positivity
  field_simp; ring

/-- Appendix `sec:efron--morris` (boundary case $q = 0, h_q^* \equiv 0$): for any positive-definite
covariances, `multiSTEstimator` with threshold $0$ and zero shrinkage reduces to the unbiased
estimator $\hat\tau_0$. -/
theorem multiSTEstimator_zero_zero {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ}
    (h₀ : S₀.PosDef) (h₁ : S₁.PosDef) (t₀ t₁ : EuclideanSpace ℝ (Fin d)) :
    multiSTEstimator t₀ t₁ S₀ S₁ 0 (fun _ ↦ 0) = t₀ := by
  rw [multiSTEstimator_def]
  split_ifs with h
  · have hzero : ‖(CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀)‖ = 0 := by
      nlinarith [norm_nonneg ((CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀))]
    have hv0 : (CFC.sqrt (S₀ + S₁))⁻¹.toEuclideanLin (t₁ - t₀) = 0 := norm_eq_zero.mp hzero
    have hdiff : t₁ - t₀ = 0 := by
      have := congrArg (CFC.sqrt (S₀ + S₁)).toEuclideanLin hv0
      rw [sqrt_toEuclideanLin_inv_sqrt (posDef_add_cov h₀ h₁), map_zero] at this
      exact this
    rw [hdiff, map_zero, smul_zero, add_zero]
  · rw [zero_smul, add_zero]

end Papers.arxiv_2602_16310
