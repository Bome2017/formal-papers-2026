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

public import Papers.arxiv_2602_13413.Preconditioner

/-!
# Counterexamples and Tightness Constructions for Clipping under Stochastic Preconditioning

This module formalizes counterexamples demonstrating:
1. Why the stepsize upper-bound hypotheses `η ≤ 1 / (L * M_D)` (in the small-gradient expected step
   bounds) and `η ≤ m_D / (24 * L * M_D ^ 2)` (in the large-gradient expected descent bounds) are
   necessary in Section 4 and Appendix C of `arXiv:2602.13413v1` (which implicitly assumes
   `M_D > 1` in the small-gradient step bound and `η` sufficiently small in the large-gradient
   bound); and
2. The one-dimensional stochastic-preconditioner construction (`\label{example}`, Section 4.1)
   showing that statistical dependence between `D_k` and `gBar_k` causes the covariance term
   `-(η - L η^2 M_D) ⟪∇f(x), 𝔼[D ε^u]⟫` to attain the exact `Θ(η 𝔼[‖ε^u‖^2])` order and
   produces strict expected objective ascent even under arbitrarily small positive stepsizes.

## Main declarations

* `Papers.arxiv_2602_13413.clipThenPrecond_covariance_tightness_example`: explicit
  one-dimensional stochastic-preconditioner construction attaining the `Θ(η 𝔼[‖ε^u‖^2])`
  covariance error order and exhibiting strict expected objective ascent.
* `Papers.arxiv_2602_13413.clipThenPrecond_small_grad_step_bound_fails_without_stepsize_bound`:
  counterexample showing the small-gradient step inequality fails without a small-stepsize
  condition (even when `M_D > 1`).
* `Papers.arxiv_2602_13413.clipThenPrecond_large_grad_descent_fails_without_stepsize_bound`:
  counterexample showing the large-gradient expected descent inequality fails when `η` is chosen
  above the threshold `m_D / (24 * L * M_D ^ 2)`.
* `Papers.arxiv_2602_13413.precondThenClip_large_grad_descent_fails_without_stepsize_bound`:
  counterexample showing the Preconditioning-Then-Clipping large-gradient descent inequality fails
  when `η` exceeds `m_D / (24 * L * M_D ^ 2)`.
* `Papers.arxiv_2602_13413.spsgd_standing_assumptions_nonvacuous`: joint non-vacuity witness
  satisfying `BddBelow (Set.range f)`, `TauCeti.HasLipschitzGrad L f (gradient f)`,
  `IsFilteredPBCM`, and `IsBoundedCondPrecond` on `EuclideanSpace ℝ (Fin 2)` with a non-diagonal
  stochastic preconditioner.

## Source correspondence

* `sec/4_analysis.tex` (`arXiv:2602.13413v1`): `\label{lemma42}`, and Section 4.2 small-gradient
  lemma.
* `sec/appendix_C.tex` (`arXiv:2602.13413v1`): `\label{append_D}`, and
  `\label{proof_example}` (lines 585–604).

## Formalization Notes

See `README.md#formalization-notes` for details on the missing `η` upper-bound hypotheses
in the small-gradient and large-gradient step bounds of Section 4 and Appendix C.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

section CounterexamplesAndExamples

private lemma fairCoin_isProbabilityMeasure :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_fairCoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool → E) :
    ∫ b, h b ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := by
  have : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    fairCoin_isProbabilityMeasure
  have hint : Integrable h
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.of_finite
  rw [integral_fintype hint, Fintype.sum_bool]
  have hreal_true : (((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false)).real {true} = 1 / 2 := by
    simp [Measure.real, ENNReal.toReal_inv]
  have hreal_false : (((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false)).real {false} = 1 / 2 := by
    simp [Measure.real, ENNReal.toReal_inv]
  rw [hreal_true, hreal_false]

private lemma quadObj_hasGradientAt {ι : Type*} [Fintype ι] (L : ℝ)
    (y : EuclideanSpace ℝ ι) :
    HasGradientAt (fun z : EuclideanSpace ℝ ι ↦ (L / 2) * ‖z‖ ^ 2) (L • y) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt y
  have h2 := h1.const_mul L
  have hfn : (fun z : EuclideanSpace ℝ ι ↦ L * (‖z‖ ^ 2 / 2)) =
      fun z ↦ (L / 2) * ‖z‖ ^ 2 := by
    ext z; ring
  have hlin : L • innerSL ℝ (id y) = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)) (L • y) := by
    ext v
    simp [innerSL_apply_apply]
  rwa [hfn, hlin] at h2

private lemma quadObj_bddBelow {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 ≤ L) :
    BddBelow (Set.range (fun y : EuclideanSpace ℝ ι ↦ (L / 2) * ‖y‖ ^ 2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact mul_nonneg (div_nonneg hL zero_le_two) (sq_nonneg _)

private lemma quadObj_hasLipschitzGrad {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (fun y : EuclideanSpace ℝ ι ↦ (L / 2) * ‖y‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ ι ↦ (L / 2) * ‖y‖ ^ 2)) := by
  have hgrad_eq : ∀ y : EuclideanSpace ℝ ι,
      gradient (fun z : EuclideanSpace ℝ ι ↦ (L / 2) * ‖z‖ ^ 2) y = L • y :=
    fun y ↦ (quadObj_hasGradientAt L y).gradient
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun y ↦ ?_, fun y z ↦ ?_⟩
  · have hg := (quadObj_hasGradientAt L y).hasFDerivAt
    rw [hgrad_eq y]
    convert hg using 1
    ext v
    simp [innerSL_apply_apply]
  · rw [hgrad_eq y, hgrad_eq z, ← smul_sub, norm_smul, Real.norm_of_nonneg hL]

private lemma scalarMat_isStepUniformPrecond {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Countable Ω] [DiscreteMeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) {m_D M_D : ℝ} (hm : 0 < m_D) (hmM : m_D ≤ M_D)
    (c : Ω → ℝ) (hc : ∀ ω, m_D ≤ c ω ∧ c ω ≤ M_D) :
    IsStepUniformPrecond μ (fun ω ↦ c ω • (1 : Matrix ι ι ℝ)) m_D M_D := by
  rw [isStepUniformPrecond_iff]
  refine ⟨hm, hm.trans_le hmM, StronglyMeasurable.aestronglyMeasurable (.of_discrete), fun ω ↦ ?_⟩
  have hone_psd : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosSemidef.one
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, ← sub_smul]
    exact hone_psd.smul (sub_nonneg.mpr (hc ω).1)
  · rw [Matrix.le_iff, ← sub_smul]
    exact hone_psd.smul (sub_nonneg.mpr (hc ω).2)

/-- Explicit one-dimensional construction on `EuclideanSpace ℝ (Fin 1)` over the fair-coin
probability space `Bool` demonstrating that when the stochastic preconditioner `D` depends on the
sign of the stochastic gradient `gBar`, the covariance error term
`-(η - L η^2 M_D) ⟪∇f(x), 𝔼[D ε^u]⟫` equals `(1 / 2) (η - L η^2 M_D) C ((M_D - m_D) / σ) 𝔼[‖ε^u‖^2]`
(attaining `Θ(η 𝔼[‖ε^u‖^2])` when `M_D - m_D = Θ(σ)`) and produces strict expected ascent
`f(x) < 𝔼[f(x_{k+1})]` for every `0 < η` whenever `(m_D + M_D) C < (M_D - m_D) σ`. -/
theorem clipThenPrecond_covariance_tightness_example
    {L C σ p m_D M_D τ η : ℝ}
    (hL : 0 < L) (hC : 0 < C) (hCσ : C < σ) (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hm : 0 < m_D) (hmM : m_D < M_D) (hτ₁ : 2 * C < τ) (hτ₂ : C + σ ≤ τ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (L / 2) * ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := (C / L) • e₀
    let gBar : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ if b then (C + σ) • e₀ else (C - σ) • e₀
    let D : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun b ↦ if b then m_D • 1 else M_D • 1
    IsProbabilityMeasure μ ∧
      BddBelow (Set.range f) ∧
      TauCeti.HasLipschitzGrad L f (gradient f) ∧
      IsStepPBCM μ f x gBar p σ ∧
      IsStepUniformPrecond μ D m_D M_D ∧
      ‖gradient f x‖ < τ / 2 ∧
      0 < gBar true 0 ∧ gBar false 0 < 0 ∧
      (∫ b, ‖clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b‖ ^ 2 ∂μ =
        σ ^ 2) ∧
      (∫ b, (D b).toEuclideanLin
          (clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b) ∂μ =
        (1 / 2 * σ * (m_D - M_D)) • e₀) ∧
      (-(η - L * η ^ 2 * M_D) *
          ⟪gradient f x,
            ∫ b, (D b).toEuclideanLin
              (clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b) ∂μ⟫_ℝ =
        1 / 2 * (η - L * η ^ 2 * M_D) * C * ((M_D - m_D) / σ) *
          ∫ b, ‖clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b‖ ^ 2 ∂μ) ∧
      ((m_D + M_D) * C < (M_D - m_D) * σ → 0 < η →
        f x < ∫ b, f (clipThenPrecondStep η τ x (D b) (gBar b)) ∂μ) := by
  intro e₀ μ f x gBar D
  have hprob : IsProbabilityMeasure μ := fairCoin_isProbabilityMeasure
  have hσ_pos : 0 < σ := hC.trans hCσ
  have hM_pos : 0 < M_D := hm.trans hmM
  have hτ_pos : 0 < τ := by linarith
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hgrad_eq : ∀ y : EuclideanSpace ℝ (Fin 1), gradient f y = L • y :=
    fun y ↦ (quadObj_hasGradientAt L y).gradient
  have hgrad_x : gradient f x = C • e₀ := by
    rw [hgrad_eq x, smul_smul, mul_div_cancel₀ _ hL.ne']
  have hbdd : BddBelow (Set.range f) := quadObj_bddBelow hL.le
  have hsmooth : TauCeti.HasLipschitzGrad L f (gradient f) := quadObj_hasLipschitzGrad hL.le
  have hgBar_mean : ∫ b, gBar b ∂μ = gradient f x := by
    rw [integral_fairCoin, hgrad_x]
    simp only [gBar, ↓reduceIte, Bool.false_eq_true, smul_smul, ← add_smul]
    congr 1
    ring
  have hPBCM : IsStepPBCM μ f x gBar p σ := by
    rw [isStepPBCM_iff]
    refine ⟨hp₁, hp₂, hσ_pos.le, Integrable.of_finite, Integrable.of_finite, hgBar_mean, ?_⟩
    rw [integral_fairCoin]
    have htrue : ‖gBar true - gradient f x‖ = σ := by
      rw [hgrad_x]
      simp only [gBar, ↓reduceIte, ← sub_smul, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg hσ_pos.le]
    have hfalse : ‖gBar false - gradient f x‖ = σ := by
      rw [hgrad_x]
      have hsub : (C - σ) - C = -σ := by ring
      simp only [gBar, Bool.false_eq_true, ↓reduceIte, ← sub_smul, hsub, neg_smul, norm_neg,
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hσ_pos.le]
    rw [htrue, hfalse]
    simp only [smul_eq_mul]
    linarith
  have hD_unif : IsStepUniformPrecond μ D m_D M_D := by
    have hD_eq : D = fun b ↦ (if b then m_D else M_D) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext b i j; cases b <;> simp [D]
    rw [hD_eq]
    refine scalarMat_isStepUniformPrecond μ hm hmM.le _ fun b ↦ ?_
    cases b <;> simp [hmM.le]
  have hgrad_lt : ‖gradient f x‖ < τ / 2 := by
    rw [hgrad_x, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hC.le]
    linarith
  have he₀_zero : e₀ 0 = 1 := by
    simp [e₀, EuclideanSpace.single]
  have hgBar_true_pos : 0 < gBar true 0 := by
    simp only [gBar, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, he₀_zero, mul_one]
    linarith
  have hgBar_false_neg : gBar false 0 < 0 := by
    simp only [gBar, Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, he₀_zero,
      mul_one]
    linarith
  have hclip_eq : (fun b ↦ clipThenPrecondGrad τ (gBar b)) = gBar := by
    funext b
    rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le]
    refine TauCeti.projClosedBall_of_norm_sub_le ?_
    rw [sub_zero]
    cases b
    · simp only [gBar, Bool.false_eq_true, ↓reduceIte, norm_smul, he₀_norm, mul_one,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hCσ)]
      linarith
    · simp only [gBar, ↓reduceIte, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (add_pos hC hσ_pos)]
      exact hτ₂
  have hu_true : clipUnbiasedErr μ gBar true = σ • e₀ := by
    rw [clipUnbiasedErr_def, hgBar_mean, hgrad_x]
    simp only [gBar, ↓reduceIte, ← sub_smul, add_sub_cancel_left]
  have hu_false : clipUnbiasedErr μ gBar false = (-σ) • e₀ := by
    rw [clipUnbiasedErr_def, hgBar_mean, hgrad_x]
    have hsub : (C - σ) - C = -σ := by ring
    simp only [gBar, Bool.false_eq_true, ↓reduceIte, ← sub_smul, hsub]
  have hvar_eq :
      ∫ b, ‖clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b‖ ^ 2 ∂μ = σ ^ 2 := by
    rw [hclip_eq, integral_fairCoin, hu_true, hu_false]
    simp only [neg_smul, norm_neg, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg hσ_pos.le, smul_eq_mul]
    ring
  have h1_lin : ∀ v : EuclideanSpace ℝ (Fin 1),
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v := by
    intro v; simp [Matrix.toEuclideanLin]
  have hcov_eq :
      ∫ b, (D b).toEuclideanLin
          (clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b) ∂μ =
        (1 / 2 * σ * (m_D - M_D)) • e₀ := by
    rw [hclip_eq, integral_fairCoin, hu_true, hu_false]
    simp only [D, ↓reduceIte, Bool.false_eq_true, map_smul, LinearMap.smul_apply, h1_lin,
      smul_smul, ← add_smul]
    congr 1
    ring
  have hscale_eq :
      -(η - L * η ^ 2 * M_D) *
          ⟪gradient f x,
            ∫ b, (D b).toEuclideanLin
              (clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b) ∂μ⟫_ℝ =
        1 / 2 * (η - L * η ^ 2 * M_D) * C * ((M_D - m_D) / σ) *
          ∫ b, ‖clipUnbiasedErr μ (fun b' ↦ clipThenPrecondGrad τ (gBar b')) b‖ ^ 2 ∂μ := by
    rw [hcov_eq, hvar_eq, hgrad_x, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      he₀_inner, mul_one]
    field_simp [hσ_pos.ne']
    ring
  have hascent : (m_D + M_D) * C < (M_D - m_D) * σ → 0 < η →
      f x < ∫ b, f (clipThenPrecondStep η τ x (D b) (gBar b)) ∂μ := by
    intro hdom hη_pos
    have hfx : f x = C ^ 2 / (2 * L) := by
      simp only [f, x, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      field_simp [hL.ne']
    have hstep_true : clipThenPrecondStep η τ x (D true) (gBar true) =
        (C / L - η * m_D * (C + σ)) • e₀ := by
      have hc_t := congr_fun hclip_eq true
      rw [clipThenPrecondStep_def, hc_t]
      simp only [D, ↓reduceIte, map_smul, LinearMap.smul_apply, h1_lin, x, gBar, smul_smul,
        ← sub_smul]
      congr 1
      ring
    have hstep_false : clipThenPrecondStep η τ x (D false) (gBar false) =
        (C / L - η * M_D * (C - σ)) • e₀ := by
      have hc_f := congr_fun hclip_eq false
      rw [clipThenPrecondStep_def, hc_f]
      simp only [D, Bool.false_eq_true, ↓reduceIte, map_smul, LinearMap.smul_apply, h1_lin, x,
        gBar, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [integral_fairCoin, hstep_true, hstep_false, hfx]
    simp only [f, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hexp_diff :
        1 / 2 * (L / 2 * (C / L - η * m_D * (C + σ)) ^ 2) +
            1 / 2 * (L / 2 * (C / L - η * M_D * (C - σ)) ^ 2) - C ^ 2 / (2 * L) =
          1 / 2 * η * C * ((M_D - m_D) * σ - (m_D + M_D) * C) +
            L / 4 * η ^ 2 * (m_D ^ 2 * (C + σ) ^ 2 + M_D ^ 2 * (C - σ) ^ 2) := by
      field_simp [hL.ne']
      ring
    have hpos1 : 0 < 1 / 2 * η * C * ((M_D - m_D) * σ - (m_D + M_D) * C) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hη_pos) hC) (sub_pos.mpr hdom)
    have hnn2 : 0 ≤ L / 4 * η ^ 2 * (m_D ^ 2 * (C + σ) ^ 2 + M_D ^ 2 * (C - σ) ^ 2) := by
      positivity
    linarith
  exact ⟨hprob, hbdd, hsmooth, hPBCM, hD_unif, hgrad_lt, hgBar_true_pos, hgBar_false_neg,
    hvar_eq, hcov_eq, hscale_eq, hascent⟩

private lemma dirac_quad1_setup {M : ℝ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (Measure.dirac ()) ∧
      TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
        (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)) ∧
      IsStepPBCM (Measure.dirac ()) (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
        (EuclideanSpace.single 0 1) (fun _ : Unit ↦ EuclideanSpace.single 0 1) 2 0 ∧
      IsStepUniformPrecond (Measure.dirac ())
        (fun _ : Unit ↦ M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 M ∧
      gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
        (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
      ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 ∧
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2) (EuclideanSpace.single 0 1) = 1 / 2 ∧
      ((M • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (EuclideanSpace.single 0 1)) =
        M • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  have hprob : IsProbabilityMeasure (Measure.dirac ()) := Measure.dirac.isProbabilityMeasure
  have hsmooth : TauCeti.HasLipschitzGrad 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)) :=
    quadObj_hasLipschitzGrad zero_le_one
  have he₀_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  have hgrad_x : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
      (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    rw [(quadObj_hasGradientAt 1 (EuclideanSpace.single 0 1)).gradient, one_smul]
  have hPBCM : IsStepPBCM (Measure.dirac ())
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2)
      (EuclideanSpace.single 0 1) (fun _ : Unit ↦ EuclideanSpace.single 0 1) 2 0 := by
    rw [isStepPBCM_iff]
    refine ⟨one_lt_two, le_rfl, le_rfl, Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
    · simp only [integral_dirac]; exact hgrad_x.symm
    · simp only [integral_dirac]; rw [hgrad_x]; simp
  have hD_unif : IsStepUniformPrecond (Measure.dirac ())
      (fun _ : Unit ↦ M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 M :=
    scalarMat_isStepUniformPrecond (Measure.dirac ()) zero_lt_one hM _ fun _ ↦ ⟨hM, le_rfl⟩
  have hfx :
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2) * ‖y‖ ^ 2) (EuclideanSpace.single 0 1) =
        1 / 2 := by
    simp [he₀_norm]
  have hD_lin : ((M • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (EuclideanSpace.single 0 1)) =
      M • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    simp [Matrix.toEuclideanLin]
  exact ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_x, he₀_norm, hfx, hD_lin⟩

/-- Counterexample showing that the small-gradient expected step inequality in Lemma 4.2
(`\label{lemma:large_clip}` / Appendix C) can fail when `η` exceeds `1 / (L * M_D)` even with
`M_D > 1` and zero gradient noise (`σ = 0`). -/
theorem clipThenPrecond_small_grad_step_bound_fails_without_stepsize_bound :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure Unit := Measure.dirac ()
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2) * ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := e₀
    let gBar : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let D : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (2 : ℝ) • 1
    let τ : ℝ := 4
    let η : ℝ := 1
    IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsStepPBCM μ f x gBar 2 0 ∧
      IsStepUniformPrecond μ D 1 2 ∧
      ‖gradient f x‖ < τ / 2 ∧
      f x - 1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) -
        (η - 1 * η ^ 2 * 2) *
          ⟪gradient f x,
            ∫ ω, (D ω).toEuclideanLin
              (clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω) ∂μ⟫_ℝ +
        1 / 2 * η * 2 *
          ‖clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω'))‖ ^ 2 +
        (η ^ 2 * 1 / 2) * 2 ^ 2 *
          ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ <
      ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ := by
  intro e₀ μ f x gBar D τ η
  obtain ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_x, he₀_norm, hfx, hD_lin⟩ :=
    dirac_quad1_setup (one_le_two : (1 : ℝ) ≤ 2)
  change gradient f x = e₀ at hgrad_x
  change ‖e₀‖ = 1 at he₀_norm
  change f x = 1 / 2 at hfx
  change (D ()).toEuclideanLin e₀ = (2 : ℝ) • e₀ at hD_lin
  have hgrad_lt : ‖gradient f x‖ < τ / 2 := by
    rw [hgrad_x, he₀_norm]
    norm_num [τ]
  have hclip_eq : (fun ω ↦ clipThenPrecondGrad τ (gBar ω)) = gBar := by
    funext ω
    rw [clipThenPrecondGrad_eq_projClosedBall (by norm_num [τ])]
    exact TauCeti.projClosedBall_of_norm_sub_le (by simp [gBar, he₀_norm, τ])
  have hu_zero : ∀ ω, clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω = 0 := by
    intro ω
    rw [hclip_eq, clipUnbiasedErr_def]
    simp [μ, gBar]
  have hb_zero : clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) = 0 := by
    rw [hclip_eq, clipBiasErr_def]
    simp [μ, gBar, hgrad_x]
  have hSg : ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ = 2 := by
    simp only [μ, integral_dirac, hgrad_x]
    obtain ⟨_, _, _, hD_bds⟩ := isStepUniformPrecond_iff.mp hD_unif
    have hPD : (D ()).PosDef :=
      (posDef_and_eigenvalue_bounds_of_loewner zero_lt_one (hD_bds ()).1 (hD_bds ()).2).1
    rw [← inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef e₀, hD_lin, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hlhs :
      f x - 1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) -
        (η - 1 * η ^ 2 * 2) *
          ⟪gradient f x,
            ∫ ω, (D ω).toEuclideanLin
              (clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω) ∂μ⟫_ℝ +
        1 / 2 * η * 2 *
          ‖clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω'))‖ ^ 2 +
        (η ^ 2 * 1 / 2) * 2 ^ 2 *
          ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ =
      -(1 / 2 : ℝ) := by
    simp only [hu_zero, hb_zero, map_zero, integral_zero, inner_zero_right, norm_zero]
    rw [hSg, hfx]
    norm_num [η]
  have hrhs : ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ = 1 / 2 := by
    simp only [μ, integral_dirac]
    rw [clipThenPrecondStep_def, congr_fun hclip_eq (), show gBar () = e₀ from rfl, hD_lin]
    have hstep_eq : x - η • ((2 : ℝ) • e₀) = (-1 : ℝ) • e₀ := by
      dsimp only [x, η]
      rw [one_smul]
      conv_lhs => arg 1; rw [← one_smul ℝ e₀]
      rw [← sub_smul]
      congr 1
      norm_num
    rw [hstep_eq]
    simp [f, he₀_norm]
  refine ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_lt, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing that the large-gradient expected descent inequality in Lemma 4.1
fails under the literal stepsize condition `0 < η < m_D / (24 * L)` when
`η > m_D / (24 * L * M_D ^ 2)` (here `L = 1`, `m_D = 1`, `M_D = 100`, `η = 1 / 25 < 1 / 24`, while
`m_D / (24 * L * M_D ^ 2) = 1 / 240000`). -/
theorem clipThenPrecond_large_grad_descent_fails_without_stepsize_bound :
    let μ : Measure Unit := Measure.dirac ()
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2) * ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := e₀
    let gBar : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let D : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (100 : ℝ) • 1
    let τ : ℝ := clipThenPrecondThreshold 1 100 2 0
    let η : ℝ := 1 / 25
    IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsStepPBCM μ f x gBar 2 0 ∧
      IsStepUniformPrecond μ D 1 100 ∧
      τ / 2 ≤ ‖gradient f x‖ ∧
      0 < η ∧ η < 1 / (24 * 1) ∧
      f x - 1 / 12 * η * 1 * ‖gradient f x‖ <
        ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ := by
  intro μ e₀ f x gBar D τ η
  obtain ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_x, he₀_norm, hfx, hD_lin⟩ :=
    dirac_quad1_setup (by norm_num : (1 : ℝ) ≤ 100)
  change gradient f x = e₀ at hgrad_x
  change ‖e₀‖ = 1 at he₀_norm
  change f x = 1 / 2 at hfx
  change (D ()).toEuclideanLin e₀ = (100 : ℝ) • e₀ at hD_lin
  have hτ_eq : τ = 2 := by simp [τ]
  have hgrad_ge : τ / 2 ≤ ‖gradient f x‖ := by
    rw [hτ_eq, hgrad_x, he₀_norm]
    norm_num
  refine ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_ge, by norm_num [η], by norm_num [η], ?_⟩
  have hclip_eq : clipThenPrecondGrad τ (gBar ()) = e₀ := by
    rw [hτ_eq, clipThenPrecondGrad_eq_projClosedBall zero_le_two]
    exact TauCeti.projClosedBall_of_norm_sub_le (by simp [gBar, he₀_norm])
  have hlhs : f x - 1 / 12 * η * 1 * ‖gradient f x‖ = 149 / 300 := by
    rw [hfx, hgrad_x, he₀_norm]
    norm_num [η]
  have hrhs : ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ = 9 / 2 := by
    simp only [μ, integral_dirac]
    rw [clipThenPrecondStep_def, hclip_eq, hD_lin]
    have hstep_eq : x - η • ((100 : ℝ) • e₀) = (-3 : ℝ) • e₀ := by
      dsimp only [x, η]
      rw [smul_smul]
      conv_lhs => arg 1; rw [← one_smul ℝ e₀]
      rw [← sub_smul]
      congr 1
      norm_num
    rw [hstep_eq]
    simp only [f, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing that the Preconditioning-Then-Clipping large-gradient descent inequality
in Lemma C.8 fails when `η` exceeds `m_D / (24 * L * M_D ^ 2)` (here `η = 2`,
while the threshold is `1 / 24`). -/
theorem precondThenClip_large_grad_descent_fails_without_stepsize_bound :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2) * ‖y‖ ^ 2
    let μ : Measure Unit := Measure.dirac ()
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x : EuclideanSpace ℝ (Fin 1) := e₀
    let gBar : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e₀
    let D : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 : ℝ) • 1
    let τ : ℝ := precondThenClipThreshold 1 1 2 0
    let η : ℝ := 2
    IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsStepPBCM μ f x gBar 2 0 ∧
      IsStepUniformPrecond μ D 1 1 ∧
      τ / (2 * 1) ≤ ‖gradient f x‖ ∧
      f x - η * 1 / (12 * 1) * ‖gradient f x‖ <
        ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ := by
  intro f μ e₀ x gBar D τ η
  obtain ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_x, he₀_norm, hfx, hD_lin⟩ :=
    dirac_quad1_setup (le_rfl : (1 : ℝ) ≤ 1)
  change gradient f x = e₀ at hgrad_x
  change ‖e₀‖ = 1 at he₀_norm
  change f x = 1 / 2 at hfx
  change (D ()).toEuclideanLin e₀ = (1 : ℝ) • e₀ at hD_lin
  have hτ_eq : τ = 2 := by simp [τ]
  have hgrad_ge : τ / (2 * 1) ≤ ‖gradient f x‖ := by
    rw [hτ_eq, hgrad_x, he₀_norm]
    norm_num
  refine ⟨hprob, hsmooth, hPBCM, hD_unif, hgrad_ge, ?_⟩
  have hD_e0 : (D ()).toEuclideanLin e₀ = e₀ := by rw [hD_lin, one_smul]
  have hclip_eq : precondThenClipGrad τ (D ()) (gBar ()) = e₀ := by
    rw [precondThenClipGrad_def]
    simp only [gBar]
    rw [hD_e0, he₀_norm, hτ_eq]
    norm_num
  have hlhs : f x - η * 1 / (12 * 1) * ‖gradient f x‖ = 1 / 3 := by
    rw [hfx, hgrad_x, he₀_norm]
    norm_num [η]
  have hrhs : ∫ ω, f (precondThenClipStep η τ x (D ω) (gBar ω)) ∂μ = 1 / 2 := by
    simp only [μ, integral_dirac]
    rw [precondThenClipStep_def, hclip_eq, hD_e0]
    have hstep_eq : x - η • e₀ = (-1 : ℝ) • e₀ := by
      dsimp only [x, η]
      conv_lhs => arg 1; rw [← one_smul ℝ e₀]
      rw [← sub_smul]
      congr 1
      norm_num
    rw [hstep_eq]
    simp [f, he₀_norm]
  rw [hlhs, hrhs]
  norm_num

private def detStateSeq (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₁ : EuclideanSpace ℝ (Fin 2))
    (θ η : ℝ) (D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → Bool → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ (x₁, gradient f x₁)
  | 1 => fun _ ↦ (x₁, gradient f x₁)
  | k + 2 => fun b ↦
      let st := detStateSeq f x₁ θ η D (k + 1) b
      let xNext := spsgdNormStep η st.1 (D (k + 1) b) st.2
      (xNext, θ • st.2 + (1 - θ) • gradient f xNext)

private lemma detStateSeq_spec (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin 2)) (θ η : ℝ)
    (D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (b : Bool) :
    let gBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
      fun j ω ↦ gradient f (detStateSeq f x₁ θ η D j ω).1
    spsgdIterates x₁ θ η gBar D k b = (detStateSeq f x₁ θ η D k b).1 ∧
      spsgdMomentum θ gBar k b = (detStateSeq f x₁ θ η D k b).2 := by
  intro gBar
  induction k with
  | zero =>
    refine ⟨spsgdIterates_zero _ _ _ _ _ _, ?_⟩
    rw [spsgdMomentum_zero]
    rfl
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨spsgdIterates_one _ _ _ _ _ _, ?_⟩
      rw [spsgdMomentum_one]
      rfl
    | succ m =>
      obtain ⟨hx, hm⟩ := ih
      have hx_succ : spsgdIterates x₁ θ η gBar D (m + 2) b =
          (detStateSeq f x₁ θ η D (m + 2) b).1 := by
        rw [spsgdIterates_succ_of_pos _ _ _ _ _ (Nat.succ_pos m) b, hx, hm]
        rfl
      refine ⟨hx_succ, ?_⟩
      rw [spsgdMomentum_succ, hm]
      simp only [detStateSeq, gBar]

private lemma stronglyMeasurable_bool_fn {β : Type} [TopologicalSpace β] (g : Bool → β) :
    StronglyMeasurable g := by
  have heq : g = fun b : Bool ↦ if b = true then g true else g false := by
    funext b; cases b <;> rfl
  rw [heq]
  exact stronglyMeasurable_const.ite (measurableSet_eq_fun measurable_id measurable_const)
    stronglyMeasurable_const

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with a non-diagonal symmetric
positive-definite stochastic preconditioner and filtered `p`-BCM gradient sequence, verifying
that Assumptions 1–5 (`BddBelow`, `TauCeti.HasLipschitzGrad`, `IsFilteredPBCM`,
`IsUniformBoundedPrecond`, and `IsBoundedCondPrecond`) hold simultaneously with condition number
`κ_D = 2`. -/
theorem spsgd_standing_assumptions_nonvacuous (θ η : ℝ) (T : ℕ) :
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
      Filtration.const (ι := ℕ) (inferInstance : MeasurableSpace Bool) le_rfl
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2) * ‖y‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let D : ℕ → Bool → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ b ↦ if b then Matrix.diagonal ![1, 2] else Matrix.diagonal ![2, 1]
    IsProbabilityMeasure μ ∧
      BddBelow (Set.range f) ∧
      TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      (∃ gBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2),
        IsFilteredPBCM μ ℱ f (spsgdIterates x₁ θ η gBar D) gBar 2 0 T) ∧
      IsUniformBoundedPrecond ℱ D 1 2 T ∧
      IsBoundedCondPrecond ℱ D 2 T ∧
      0 < initGap f x₁ := by
  intro μ ℱ f x₁ D
  have hprob : IsProbabilityMeasure μ := fairCoin_isProbabilityMeasure
  have hbdd : BddBelow (Set.range f) := quadObj_bddBelow zero_le_one
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := quadObj_hasLipschitzGrad zero_le_one
  have hPBCM : ∃ gBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2),
      IsFilteredPBCM μ ℱ f (spsgdIterates x₁ θ η gBar D) gBar 2 0 T := by
    refine ⟨fun k b ↦ gradient f (detStateSeq f x₁ θ η D k b).1, ?_⟩
    rw [isFilteredPBCM_iff]
    refine ⟨one_lt_two, le_rfl, le_rfl, fun k _ ↦ ?_⟩
    set gBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
      fun j b ↦ gradient f (detStateSeq f x₁ θ η D j b).1
    have hgBar_eq : gBar k = fun ω ↦ gradient f (spsgdIterates x₁ θ η gBar D k ω) :=
      funext fun ω ↦ congrArg (gradient f) (detStateSeq_spec f x₁ θ η D k ω).1.symm
    have hsm : StronglyMeasurable[ℱ k] (gBar k) := stronglyMeasurable_bool_fn (gBar k)
    have hint1 : Integrable (gBar k) μ := Integrable.of_finite
    have hint2 :
        Integrable (fun ω ↦ ‖gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ^ (2 : ℝ))
          μ := Integrable.of_finite
    have hce_mean : μ[gBar k | ℱ (k - 1)] =ᵐ[μ]
        fun ω ↦ gradient f (spsgdIterates x₁ θ η gBar D k ω) := by
      rw [hgBar_eq]
      exact Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le (k - 1)) (stronglyMeasurable_bool_fn _)
          Integrable.of_finite)
    have hce_mom :
        μ[fun ω ↦ ‖gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ^ (2 : ℝ) | ℱ (k - 1)]
          ≤ᵐ[μ] fun _ ↦ (0 : ℝ) ^ (2 : ℝ) := by
      have hzero :
          (fun ω ↦ ‖gBar k ω - gradient f (spsgdIterates x₁ θ η gBar D k ω)‖ ^ (2 : ℝ)) = 0 := by
        funext ω
        simp [hgBar_eq]
      rw [hzero, condExp_zero]
      refine ae_of_all μ fun _ ↦ ?_
      simp
    exact ⟨hsm, hint1, hint2, hce_mean, hce_mom⟩
  have hD_unif : IsUniformBoundedPrecond ℱ D 1 2 T := by
    rw [isUniformBoundedPrecond_iff]
    refine ⟨zero_lt_one, zero_lt_two, fun k _ ↦
      ⟨stronglyMeasurable_bool_fn (D k), fun b ↦ ?_⟩⟩
    have hdiag_lo : ∀ d : Fin 2 → ℝ, (∀ i, 1 ≤ d i) →
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Matrix.diagonal d := by
      intro d hd
      rw [Matrix.le_iff, one_smul, ← Matrix.diagonal_one]
      have hsub : Matrix.diagonal d - Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) =
          Matrix.diagonal (fun i ↦ d i - 1) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub]
      exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hd i)
    have hdiag_hi : ∀ d : Fin 2 → ℝ, (∀ i, d i ≤ 2) →
        Matrix.diagonal d ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro d hd
      rw [Matrix.le_iff]
      have h2diag : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hsub : Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)) - Matrix.diagonal d =
          Matrix.diagonal (fun i ↦ 2 - d i) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [h2diag, hsub]
      exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hd i)
    cases b
    · refine ⟨hdiag_lo _ fun i ↦ ?_, hdiag_hi _ fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
    · refine ⟨hdiag_lo _ fun i ↦ ?_, hdiag_hi _ fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
  have hD_cond : IsBoundedCondPrecond ℱ D 2 T := by
    simpa using hD_unif.to_isBoundedCondPrecond
  have hgap : 0 < initGap f x₁ := by
    rw [initGap_def]
    have hinf : objInf f = 0 := by
      rw [objInf_def]
      refine le_antisymm ?_ ?_
      · exact csInf_le hbdd ⟨0, by simp [f]⟩
      · refine le_csInf ⟨0, ⟨0, by simp [f]⟩⟩ ?_
        rintro _ ⟨y, rfl⟩
        exact mul_nonneg (by norm_num) (sq_nonneg _)
    have hx₁ : f x₁ = 1 / 2 := by
      have hn : ‖x₁‖ = 1 := by simp [x₁]
      simp [f, hn]
    linarith
  exact ⟨hprob, hbdd, hsmooth, hPBCM, hD_unif, hD_cond, hgap⟩

end CounterexamplesAndExamples

end Papers.arxiv_2602_13413

end
