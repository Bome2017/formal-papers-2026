module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.DirectionalClip
public import Papers.arxiv_2605_17394.MomentumFiltrations

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Momentum Conditional Mean, Error Decomposition, and Stopping Events

This module formalizes the single-sample conditional directional mean `momZbar`, the conditional
estimator mean `momCondMean`, the noise/bias error decomposition `g_s = ∇ f_μ(x_s) + a_s + b_s`,
the predictable localization predicate `momLocPred`, the stopped weighted fluctuation
`momStoppedFluct`, and conditional-expectation identities under `momFiltration` from El Bakkali,
Chayti, Zhang, Rahali, and Saadi (`arXiv:2605.17394v1`).

## Main declarations

* **Conditional directional mean and error decomposition**: `Papers.«arxiv-2605.17394».momZbar`,
  `momZbar_def`, `momCondMean`, `momCondMean_def`, `norm_clipSample_le`,
  `stronglyMeasurable_clipSample_prod`, `norm_momZbar_le`, `norm_momCondMean_le`,
  `stronglyMeasurable_momZbar`, `stronglyMeasurable_momCondMean`, `momNoiseErr`, `momNoiseErr_def`,
  `momBiasErr`, `momBiasErr_def`, `momNoiseErr_add_momBiasErr`.
* **Stopping events and conditional expectations**: `momLocPred`, `momLocPred_def`,
  `momLocPred.mono`, `measurableSet_momLocPred`, `momStoppedFluct`, `momStoppedFluct_def`,
  `momStoppedFluct_eq_zhat_of_loc`, `condExp_clipSample_ae_eq_momZbar`,
  `condExp_rscZoEstimator_ae_eq_momCondMean`, `condExp_momentumRscZoGrad_ae_eq`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{app:momentum}` Setup (`main.tex:3160-3223`),
  `\label{lem:momentum-onestep-estimator}` (`main.tex:3229-3313`),
  `\label{lem:momentum-stopped-fluctuation}` (`main.tex:3337-3444`): `momZbar`, `momCondMean`,
  `momNoiseErr`, `momBiasErr`, `momNoiseErr_add_momBiasErr`, `momLocPred`, `momStoppedFluct`,
  `condExp_clipSample_ae_eq_momZbar`, `condExp_rscZoEstimator_ae_eq_momCondMean`,
  `condExp_momentumRscZoGrad_ae_eq`.
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability PaperLib
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] : Nontrivial (MomVec d) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congr_arg (fun v : MomVec d ↦ v.ofLp 0) h; simp at this⟩⟩

/-! ### 1. Pointwise Conditional Mean, Error Decomposition, and Stopping Events -/

section ConditionalMeanAndDecomposition

/-- Single-sample conditional directional expectation `𝔼_{(u, ξ)}[ψ_τ(Y(x; u, ξ)) u]`. -/
def momZbar {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ) (μ τ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) : MomVec d :=
  ∫ q : MomSample d Ξ, scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d)
    ∂momLaw d ℙ

/-- Definitional formula for `momZbar`. -/
theorem momZbar_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ) (μ τ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) :
    momZbar ℙ μ τ F x =
      ∫ q : MomSample d Ξ, scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d)
        ∂momLaw d ℙ := by rfl

/-- Pointwise conditional mean `d • momZbar ℙ μ τ F x` of the scalar-clipped two-point
estimator. -/
def momCondMean {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ) (μ τ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) : MomVec d :=
  (d : ℝ) • momZbar ℙ μ τ F x

/-- Definitional formula for `momCondMean`. -/
theorem momCondMean_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ) (μ τ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) :
    momCondMean ℙ μ τ F x = (d : ℝ) • momZbar ℙ μ τ F x := by rfl

/-- Uniform pointwise norm bound `‖ψ_τ(twoPointSample μ F x q.1 q.2) • q.1‖ ≤ τ` when `0 ≤ τ`. -/
theorem norm_clipSample_le {d : ℕ} {Ξ : Type*} {τ : ℝ} (hτ : 0 ≤ τ)
    (μ : ℝ) (F : MomVec d → Ξ → ℝ) (x : MomVec d) (q : MomSample d Ξ) :
    ‖scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d)‖ ≤ τ := by
  rw [norm_smul, norm_eq_of_mem_sphere q.1, mul_one, Real.norm_eq_abs]
  exact abs_scalarClip_le hτ _

/-- Joint strong measurability of `(x, (u, ξ)) ↦ ψ_τ(twoPointSample μ F x u ξ) • u`. -/
theorem stronglyMeasurable_clipSample_prod {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} {L : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (μ τ : ℝ) :
    StronglyMeasurable (fun p : MomVec d × MomSample d Ξ ↦
      scalarClip τ (twoPointSample μ F p.1 p.2.1 p.2.2) • (p.2.1 : MomVec d)) :=
  (((measurable_scalarClip τ).comp (hF.measurable_twoPointSample μ)).smul
    (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))).stronglyMeasurable

/-- Pointwise norm bound `‖momZbar ℙ μ τ F x‖ ≤ τ` for `0 ≤ τ`. -/
theorem norm_momZbar_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    [IsProbabilityMeasure ℙ] {τ : ℝ} (hτ : 0 ≤ τ) (μ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) :
    ‖momZbar ℙ μ τ F x‖ ≤ τ := by
  have : Nontrivial (MomVec d) := nontrivial_euclideanSpace_fin d
  let φ : MomSample d Ξ → MomVec d :=
    fun q ↦ scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d)
  rw [momZbar_def]
  by_cases hi : Integrable φ (momLaw d ℙ)
  · exact (norm_integral_le_integral_norm φ).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const τ)
      (ae_of_all _ fun q ↦ norm_clipSample_le hτ μ F x q)).trans_eq (by simp))
  · rw [integral_undef hi, norm_zero]; exact hτ

/-- Pointwise norm bound `‖momCondMean ℙ μ τ F x‖ ≤ d * τ` for `0 ≤ τ`. -/
theorem norm_momCondMean_le {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    [IsProbabilityMeasure ℙ] {τ : ℝ} (hτ : 0 ≤ τ) (μ : ℝ)
    (F : MomVec d → Ξ → ℝ) (x : MomVec d) :
    ‖momCondMean ℙ μ τ F x‖ ≤ (d : ℝ) * τ := by
  rw [momCondMean_def, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_mul_of_nonneg_left (norm_momZbar_le ℙ hτ μ F x) (Nat.cast_nonneg d)

/-- Strong measurability of `x ↦ momZbar ℙ μ τ F x` under `IsSampleSmooth`. -/
theorem stronglyMeasurable_momZbar {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ τ : ℝ) : StronglyMeasurable (momZbar ℙ μ τ F) := by
  have : Nontrivial (MomVec d) := nontrivial_euclideanSpace_fin d
  rw [show momZbar ℙ μ τ F = fun x ↦ ∫ q,
      scalarClip τ (twoPointSample μ F x q.1 q.2) • (q.1 : MomVec d) ∂momLaw d ℙ from
    funext fun x ↦ momZbar_def ℙ μ τ F x]
  exact (stronglyMeasurable_clipSample_prod hF μ τ).integral_prod_right'

/-- Strong measurability of `x ↦ momCondMean ℙ μ τ F x` under `IsSampleSmooth`. -/
theorem stronglyMeasurable_momCondMean {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (μ τ : ℝ) : StronglyMeasurable (momCondMean ℙ μ τ F) :=
  (stronglyMeasurable_momZbar hF μ τ).const_smul (d : ℝ)

/-- Centered noise error `a_s := g_s - momCondMean ℙ μ τ F (x_s)` of Momentum RSC-ZO. -/
def momNoiseErr {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (s : ℕ) : MomVec d :=
  momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b s -
    momCondMean ℙ μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s)

/-- Definitional formula for `momNoiseErr`. -/
theorem momNoiseErr_def {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (s : ℕ) :
    momNoiseErr ℙ α β μ τ₀ τ F x₀ b₀ b s =
      momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b s -
        momCondMean ℙ μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s) := by rfl

/-- Clipping bias error `b_s := momCondMean ℙ μ τ F (x_s) - ∇ f_μ(x_s)` of Momentum RSC-ZO. -/
def momBiasErr {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (s : ℕ) : MomVec d :=
  momCondMean ℙ μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s) -
    gradient (Optimization.sphericalSmooth μ (popObj ℙ F))
      (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s)

/-- Definitional formula for `momBiasErr`. -/
theorem momBiasErr_def {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (s : ℕ) :
    momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s =
      momCondMean ℙ μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s) -
        gradient (Optimization.sphericalSmooth μ (popObj ℙ F))
          (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s) := by rfl

/-- Pointwise decomposition `g_s = ∇ f_μ(x_s) + a_s + b_s` at every step `s : ℕ`. -/
theorem momNoiseErr_add_momBiasErr {d M₀ M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ) (s : ℕ) :
    momentumRscZoGrad α β μ τ₀ τ F x₀ b₀ b s =
      gradient (Optimization.sphericalSmooth μ (popObj ℙ F))
          (momentumRscZoIter α β μ τ₀ τ F x₀ b₀ b s) +
        momNoiseErr ℙ α β μ τ₀ τ F x₀ b₀ b s +
        momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s := by
  rw [momNoiseErr_def, momBiasErr_def]; abel

/-- Trajectory localization predicate `L_t`: `∀ s ≤ t, f(x_s ω) - f_* ≤ 4 * Δbar₀`. -/
def momLocPred {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ Δbar₀ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (t : ℕ) (ω : Ω) : Prop :=
  ∀ s ≤ t, popObj ℙ F (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) -
    fStar (popObj ℙ F) ≤ 4 * Δbar₀

/-- Definitional proposition of `momLocPred`. -/
theorem momLocPred_def {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ Δbar₀ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (t : ℕ) (ω : Ω) :
    momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω =
      (∀ s ≤ t, popObj ℙ F (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) -
        fStar (popObj ℙ F) ≤ 4 * Δbar₀) := by rfl

/-- Monotonicity of `momLocPred` in the time index: `s ≤ t → L_t ω → L_s ω`. -/
theorem momLocPred.mono {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    {α β μ τ₀ τ Δbar₀ : ℝ} {F : MomVec d → Ξ → ℝ} {x₀ : MomVec d}
    {b₀ : Ω → Fin M₀ → MomSample d Ξ} {b : ℕ → Ω → Fin M → MomSample d Ξ}
    {s t : ℕ} {ω : Ω} (hst : s ≤ t)
    (ht : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω) :
    momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω := fun r hr ↦ ht r (hr.trans hst)

/-- Predictable measurability of `{ω | momLocPred ... t ω}` with respect to `ℱ_{t-1}`. -/
theorem measurableSet_momLocPred {d M₀ M : ℕ} {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (α β μ τ₀ τ Δbar₀ : ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ))
    (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ)) {t : ℕ} (ht : 1 ≤ t) :
    MeasurableSet[momFiltration b₀ b hb₀ hb (t - 1)]
      {ω | momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω} := by
  let ℱ := momFiltration b₀ b hb₀ hb
  have hx_m := (momentumRscZoIter_measurable_pred hF α β μ τ₀ τ x₀ b₀ b hb₀ hb).2.2.2
  have hf_cont : Continuous (popObj ℙ F) := hF.isGradSmooth_popObj.differentiable.continuous
  rw [show {ω | momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω} =
      ⋂ s ∈ Finset.range (t + 1),
        {ω | popObj ℙ F (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) -
          fStar (popObj ℙ F) ≤ 4 * Δbar₀} by ext ω; simp [momLocPred_def]]
  refine Finset.measurableSet_biInter (Finset.range (t + 1)) fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hxs_m : Measurable[ℱ (t - 1)]
      (fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) := by
    cases s with
    | zero => simp only [momentumRscZoIter_zero]; exact measurable_const
    | succ k => exact (hx_m (k + 1) (Nat.succ_pos k)).mono (ℱ.mono (by omega)) le_rfl
  exact measurableSet_le ((hf_cont.measurable.comp hxs_m).sub measurable_const) measurable_const

/-- Stopped weighted fluctuation process
`z_t = ∑ s ∈ [1, t], (β^(t - s) * (1 - β)) • (if L_s then a_s else 0)`. -/
def momStoppedFluct {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ Δbar₀ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (t : ℕ) (ω : Ω) : MomVec d :=
  ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
    @ite _ (momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω) (Classical.propDecidable _)
      (momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) 0

/-- Definitional formula for `momStoppedFluct`. -/
theorem momStoppedFluct_def {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ] (ℙ : Measure Ξ)
    (α β μ τ₀ τ Δbar₀ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (t : ℕ) (ω : Ω) :
    momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω =
      ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
        @ite _ (momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω) (Classical.propDecidable _)
          (momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) 0 := by rfl

/-- On the localized event `L_t`, the stopped fluctuation `z_t` equals the unstopped weighted sum
`zhat β a t`. -/
theorem momStoppedFluct_eq_zhat_of_loc {d M₀ M : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (ℙ : Measure Ξ) (α β μ τ₀ τ Δbar₀ : ℝ) (F : MomVec d → Ξ → ℝ) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    {t : ℕ} {ω : Ω} (hloc : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω) :
    momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω =
      ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
        momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s := by
  rw [momStoppedFluct_def]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  split_ifs with hnot
  · rfl
  · exact absurd (hloc.mono (Finset.mem_Icc.mp hs).2) hnot

/-- Conditional expectation of a single clipped directional sample under independence from `H`. -/
theorem condExp_clipSample_ae_eq_momZbar {d : ℕ} {Ω Ξ : Type*}
    {H : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    {L μ τ : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hτ : 0 ≤ τ)
    (hm : H ≤ mΩ) {x : Ω → MomVec d} (hx : Measurable[H] x)
    {uξ : Ω → MomSample d Ξ} (huξ : Measurable uξ)
    (hindep : ProbabilityTheory.Indep (MeasurableSpace.comap uξ inferInstance) H P)
    (hlaw : P.map uξ = momLaw d ℙ) :
    P[fun ω ↦ scalarClip τ (twoPointSample μ F (x ω) (uξ ω).1 (uξ ω).2) •
        ((uξ ω).1 : MomVec d) | H] =ᵐ[P]
      fun ω ↦ momZbar ℙ μ τ F (x ω) := by
  filter_upwards [ProbabilityTheory.condExp_comp_prod_ae_eq_integral_map hm hx huξ hindep
    (stronglyMeasurable_clipSample_prod hF μ τ)
    ⟨τ, fun p ↦ norm_clipSample_le hτ μ F p.1 p.2⟩] with ω hω
  rw [hω, hlaw]; rfl

/-- Conditional expectation of `rscZoEstimator μ τ F (x ω) (b ω)` given `H` equals
`momCondMean ℙ μ τ F (x ω)` almost surely when every batch sample is independent of `H` with law
`ν`. -/
theorem condExp_rscZoEstimator_ae_eq_momCondMean {d M : ℕ} {Ω Ξ : Type*}
    {H : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℙ : Measure Ξ}
    {L μ τ : ℝ} {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F) (hM : 0 < M)
    (hτ : 0 ≤ τ) (hm : H ≤ mΩ) {x : Ω → MomVec d} (hx : Measurable[H] x)
    {b : Ω → Fin M → MomSample d Ξ} (hb : ∀ ℓ, Measurable (fun ω ↦ b ω ℓ))
    (hindep : ∀ ℓ,
      ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω ↦ b ω ℓ) inferInstance) H P)
    (hlaw : ∀ ℓ, P.map (fun ω ↦ b ω ℓ) = momLaw d ℙ) :
    P[fun ω ↦ rscZoEstimator μ τ F (x ω) (b ω) | H] =ᵐ[P]
      fun ω ↦ momCondMean ℙ μ τ F (x ω) := by
  let Z : Fin M → Ω → MomVec d := fun ℓ ω ↦
    scalarClip τ (twoPointSample μ F (x ω) (b ω ℓ).1 (b ω ℓ).2) • ((b ω ℓ).1 : MomVec d)
  have hZ_int : ∀ ℓ : Fin M, Integrable (Z ℓ) P := fun ℓ ↦
    Integrable.of_bound ((stronglyMeasurable_clipSample_prod hF μ τ).comp_measurable
      ((hx.mono hm le_rfl).prodMk (hb ℓ))).aestronglyMeasurable τ
      (ae_of_all P fun ω ↦ norm_clipSample_le hτ μ F (x ω) (b ω ℓ))
  rw [show (fun ω ↦ rscZoEstimator μ τ F (x ω) (b ω)) =
      ((d : ℝ) / (M : ℝ)) • ∑ ℓ : Fin M, Z ℓ from funext fun ω ↦ by
    rw [rscZoEstimator_def]; simp [Z]]
  filter_upwards [condExp_smul ((d : ℝ) / (M : ℝ)) (∑ ℓ : Fin M, Z ℓ) H,
    condExp_finsetSum (fun ℓ _ ↦ hZ_int ℓ) H,
    ae_all_iff.mpr (fun ℓ : Fin M ↦
      condExp_clipSample_ae_eq_momZbar hF hτ hm hx (hb ℓ) (hindep ℓ) (hlaw ℓ))] with
    ω hsm hsu heach
  rw [hsm, Pi.smul_apply, hsu, Finset.sum_apply,
    Finset.sum_congr rfl fun ℓ _ ↦ heach ℓ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne'), momCondMean_def]

/-- Almost-sure conditional-expectation identification `P[g_s | ℱ_{s-1}] =ᵐ[P] momCondMean (x_s)`
for Momentum RSC-ZO at every step `s ≥ 1`. -/
theorem condExp_momentumRscZoGrad_ae_eq {d M₀ M : ℕ} {Ω Ξ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} {L : ℝ} {F : MomVec d → Ξ → ℝ}
    (hF : IsSampleSmooth ℙ L F) (hM : 0 < M) (α β μ τ₀ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (x₀ : MomVec d) (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ))
    (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ) {s : ℕ} (hs : 1 ≤ s) :
    P[fun ω ↦ momentumRscZoGrad α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s |
        momFiltration b₀ b hb₀ hb (s - 1)] =ᵐ[P]
      fun ω ↦ momCondMean ℙ μ τ F
        (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs)
  simp only [momentumRscZoGrad_succ]
  have hx := (momentumRscZoIter_measurable_pred hF α β μ τ₀ τ x₀ b₀ b hb₀ hb).2.2.2 (k + 1)
    (Nat.succ_pos k)
  rw [Nat.add_sub_cancel] at hx
  exact condExp_rscZoEstimator_ae_eq_momCondMean hF hM hτ ((momFiltration b₀ b hb₀ hb).le k)
    hx (hb (k + 1))
    (fun ℓ ↦ indep_comap_momFiltration b₀ b hb₀ hb hindep (Nat.succ_pos k) ℓ) (hlaw (k + 1))

end ConditionalMeanAndDecomposition

end Papers.arxiv_2605_17394
