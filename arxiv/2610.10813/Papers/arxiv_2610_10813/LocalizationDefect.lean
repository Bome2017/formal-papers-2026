module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.AdaptedChart
public import Papers.arxiv_2610_10813.AdaptedFrame
public import Papers.arxiv_2610_10813.Completion
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.Simplices
public import Papers.arxiv_2610_10813.TransportedFlow

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Short-Time Localization and Quadratic Defect Estimate (`arXiv:2610.10813`)

Formalization of the short-time localization lemma (`lem:localization`) and
the non-homogeneous quadratic defect estimate (`lem:defect`) for admissible
variations along strong-Legendre abnormal extremals from Boarotto (*Strong Legendre regularity and
short-time analysis of abnormal curves*, `arXiv:2610.10813`), using standard Lean axioms.

## Main declarations

* `centeredEndpoint`: centered base-chart endpoint displacement
  `κ(F^t_{q₀}(e₁ + v)) - κ(q(t))`.
* `centeredEndpointDiff`: first differential `d₀ G^t_{q(t)}(v)` in base-chart coordinates.
* `localization_admissible`: well-posedness and `2 L₀ t < δ` localization on `[0, t]` for every
  `t ∈ (0, t₀]` and every admissible variation `v`.
* `defect_estimate`: quadratic defect bound `‖G^t_{q(t)}(v) - d₀ G^t_{q(t)}(v)‖ ≤ C_Q t ‖V‖_H`
  uniform in `t ∈ (0, t₀]` and admissible `v`.

## Source correspondence

* `Legendre_paper.tex`: Section 4.3.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold NNReal Topology

public section

/-! ### 1. Private measure, integral, and chart helpers -/

section GeneralHelpers

private lemma integrableOn_coord {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hv : IntegrableOn v s) (i : Fin d) : IntegrableOn (fun τ ↦ v τ i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hv

private lemma integrableOn_sum_u_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → ℝ → F}
    {a b : ℝ} (hv : IntegrableOn v (Icc a b)) (hV : ∀ i, ContinuousOn (V i) (Icc a b)) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, v τ i • V i τ) (Icc a b) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hvi := integrableOn_coord hv i
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV i)
  refine (hvi.norm.mul_const (max B 0)).mono'
    (hvi.aestronglyMeasurable.smul ((hV i).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _)

private lemma integrableOn_prod_mul_smul_continuousOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} {a b : ℝ → ℝ} (ha : IntegrableOn a (Icc 0 t))
    (hb : IntegrableOn b (Icc 0 t)) {H : ℝ × ℝ → F} (hH : ContinuousOn H (Icc 0 t ×ˢ Icc 0 t)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (a p.1 * b p.2) • H p) (Icc 0 t ×ˢ Icc 0 t) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hpr : (volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t)) =
      volume.restrict (Icc 0 t ×ˢ Icc 0 t) := Measure.prod_restrict _ _
  rw [IntegrableOn, ← hpr]
  refine ((ha.norm.mul_prod hb.norm).mul_const (max C 0)).mono'
    (((ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).smul
      (hpr ▸ hH.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))) ?_
  rw [hpr]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC p hp).trans (le_max_left C 0)) (by positivity)

private lemma chartFieldCoord_sum {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] (q₀ : M) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (V : ι → (x : M) → TangentSpace I x)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartFieldCoord I q₀ (fun x ↦ ∑ i ∈ s, a i • V i x) z =
      ∑ i ∈ s, a i • chartFieldCoord I q₀ (V i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact chartFieldCoord_zero I q₀ z
  | insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, a i • V i x) =
        (a k • V k) + fun x ↦ ∑ i ∈ s, a i • V i x :=
      funext fun x ↦ Finset.sum_insert hk
    rw [hfun, chartFieldCoord_add, chartFieldCoord_smul, ih, Finset.sum_insert hk]

private lemma transportedField_controlField {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {d : ℕ} (X₁ : (x : M) → TangentSpace I x)
    (X : Fin d → (x : M) → TangentSpace I x) (w : EuclideanSpace ℝ (Fin d)) (t τ : ℝ) (x : M) :
    transportedField X₁ (controlField X w) t τ x =
      ∑ i : Fin d, w i • transportedField X₁ (X i) t τ x := by
  rw [transportedField_apply, VectorField.mpullback_apply, controlField_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul]
    exact congrArg (w i • ·) (transportedField_apply X₁ (X i) t τ x).symm

private lemma intervalIntegrable_triangle_inner {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ → F}
    (hg : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) t)))) :
    IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..τ₁, g τ₂ τ₁) volume 0 t := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine (hg.indicator hS).integral_prod_right.congr
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun τ₁ hτ₁ ↦ ?_))
  dsimp only
  rw [intervalIntegral.integral_of_le hτ₁.1.le]
  have hfun : (fun τ₂ ↦ (S.indicator (Function.uncurry g)) (τ₂, τ₁)) =
      (Iic τ₁).indicator (fun τ₂ ↦ g τ₂ τ₁) := by
    ext τ₂; simp [S, Set.indicator]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic τ₁ ∩ Ioc 0 t = Ioc 0 τ₁ := by
    ext τ₂; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hτ₁.2⟩⟩
  rw [hinter]

lemma simplex2Integral_norm_le_of_integrableOn_prod {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ → F}
    (hf_prod : IntegrableOn (Function.uncurry f) (Icc 0 t ×ˢ Icc 0 t))
    (hf_slice : ∀ τ₁ ∈ Ioc 0 t, IntervalIntegrable (fun τ₂ ↦ f τ₂ τ₁) volume 0 t) :
    ‖simplex2Integral t f‖ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have hf_ioc : Integrable (Function.uncurry f) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact hf_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hf_cube : IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hf_ioc.norm.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ₁ _ ↦ (intervalIntegral.integral_of_le ht).symm))
  exact norm_simplex2Integral_le_cube ht (intervalIntegrable_triangle_inner ht hf_ioc)
    (intervalIntegrable_triangle_inner ht hf_ioc.norm) hf_cube
    fun τ₁ hτ₁ ↦ (hf_slice τ₁ hτ₁).norm

lemma sq_intervalIntegral_norm_le {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 (volume.restrict (Icc 0 t))) :
    (∫ τ in (0 : ℝ)..t, ‖v τ‖) ^ 2 ≤ t * ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hv_ioc : MemLp (fun τ ↦ ‖v τ‖) 2 μ :=
    hv.norm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have h1_ioc : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const (1 : ℝ)
  let f₁ : Lp ℝ 2 μ := h1_ioc.toLp (fun _ ↦ 1)
  let f₂ : Lp ℝ 2 μ := hv_ioc.toLp (fun τ ↦ ‖v τ‖)
  have hinn : (∫ τ in (0 : ℝ)..t, ‖v τ‖) = ⟪f₁, f₂⟫_ℝ := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [h1_ioc.coeFn_toLp, hv_ioc.coeFn_toLp] with τ h1 h2
    simp only [f₁, f₂, h1, h2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_one]
  have hf₁_sq : ‖f₁‖ ^ 2 = t := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f₁]
    have hc : (∫ τ, ‖f₁ τ‖ ^ 2 ∂μ) = ∫ _ in Ioc 0 t, (1 : ℝ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [h1_ioc.coeFn_toLp] with τ h1
      rw [h1, norm_one, one_pow]
    rw [hc, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
  have hf₂_sq : ‖f₂‖ ^ 2 = ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f₂, intervalIntegral.integral_of_le ht]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hv_ioc.coeFn_toLp] with τ h2
    rw [h2, Real.norm_of_nonneg (norm_nonneg _)]
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, ‖v τ‖ :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ norm_nonneg _
  have hcs : (∫ τ in (0 : ℝ)..t, ‖v τ‖) ≤ ‖f₁‖ * ‖f₂‖ := by
    rw [hinn]; exact real_inner_le_norm f₁ f₂
  calc (∫ τ in (0 : ℝ)..t, ‖v τ‖) ^ 2
    _ ≤ (‖f₁‖ * ‖f₂‖) ^ 2 := pow_le_pow_left₀ hint_nn hcs 2
    _ = ‖f₁‖ ^ 2 * ‖f₂‖ ^ 2 := by ring
    _ = t * ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2 := by rw [hf₁_sq, hf₂_sq]

private lemma sum_abs_le_sqrt_card_mul_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, |w i| ≤ √(d : ℝ) * ‖w‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) (fun i ↦ |w i|)
  have h1 : √(∑ _ : Fin d, (1 : ℝ) ^ 2) = √(d : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have h2 : √(∑ i : Fin d, |w i| ^ 2) = ‖w‖ := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm ▸ rfl)
  rw [h1, h2] at hcs
  simpa only [one_mul] using hcs

end GeneralHelpers

/-! ### 2. Centered endpoint map and first differential -/

section ManifoldTheory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
  {u : ℝ → EuclideanSpace ℝ (Fin d)} {q : ℝ → M}
  {lam : ℝ → TauCeti.CotangentBundle I M} {c : ℝ}

/-- Centered endpoint displacement `κ(F^t_{q₀}(e₁ + v)) - κ(q(t))` in base-chart
coordinates. -/
def centeredEndpoint (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  adaptedBaseChart I q₀ (endpointMap A.Y q₀ (fun τ ↦ e1Vec d + v τ) t) -
    adaptedBaseChart I q₀ (q t)

lemma centeredEndpoint_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    centeredEndpoint A t = fun v ↦
      adaptedBaseChart I q₀ (endpointMap A.Y q₀ (fun τ ↦ e1Vec d + v τ) t) -
        adaptedBaseChart I q₀ (q t) := by
  rfl

@[simp, grind =]
lemma centeredEndpoint_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    centeredEndpoint A t v =
      adaptedBaseChart I q₀ (endpointMap A.Y q₀ (fun τ ↦ e1Vec d + v τ) t) -
        adaptedBaseChart I q₀ (q t) := by
  rfl

/-- Linearized centered endpoint differential
`d₀ G^t_{q(t)}(v) = ∫₀^t ∑ i, v_i(τ) H_joint A i (τ - t, κ(q(t))) dτ`. -/
def centeredEndpointDiff (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ∫ τ in (0 : ℝ)..t,
    ∑ i : Fin d, v τ i • H_joint A i (τ - t, adaptedBaseChart I q₀ (q t))

lemma centeredEndpointDiff_def (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ) :
    centeredEndpointDiff A t = fun v ↦
      ∫ τ in (0 : ℝ)..t,
        ∑ i : Fin d, v τ i • H_joint A i (τ - t, adaptedBaseChart I q₀ (q t)) := by
  rfl

@[simp, grind =]
lemma centeredEndpointDiff_apply (A : AdaptedNormalization X q₀ u q lam c) (t : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    centeredEndpointDiff A t v =
      ∫ τ in (0 : ℝ)..t,
        ∑ i : Fin d, v τ i • H_joint A i (τ - t, adaptedBaseChart I q₀ (q t)) := by
  rfl

/-! ### 3. Private chart-ODE and defect helpers -/

private lemma closedBall_delta_subset_image_closure (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    Metric.closedBall (adaptedBaseChart I q₀ (q t)) A.δ ⊆
      adaptedBaseChart I q₀ '' closure A.O₁ := by
  have hκ_cont : ContinuousOn (adaptedBaseChart I q₀) (closure A.O₁) := by
    rw [adaptedBaseChart_def]
    exact (modelChartEquiv E).continuous.comp_continuousOn
      ((continuousOn_extChartAt q₀).mono (A.hO₁_sub.trans A.hO_src))
  have himg_closed : IsClosed (adaptedBaseChart I q₀ '' closure A.O₁) :=
    (A.hK₁_compact.image_of_continuousOn hκ_cont).isClosed
  rw [← closure_ball (adaptedBaseChart I q₀ (q t)) A.hδ_pos.ne']
  exact (closure_mono (A.hδ_ball t ht)).trans
    (closure_minimal (image_mono subset_closure) himg_closed)

private lemma closedBall_delta_subset_UB (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Icc 0 A.t₀) :
    Metric.closedBall (adaptedBaseChart I q₀ (q t)) A.δ ⊆ A.U_B := by
  rw [← closure_ball (adaptedBaseChart I q₀ (q t)) A.hδ_pos.ne']
  exact (closure_mono (A.hδ_ball t ht)).trans A.hUB_sub

private lemma shifted_time_mem_Icc (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 t) :
    τ - t ∈ Icc (-2 * A.t₀) (2 * A.t₀) :=
  ⟨by linarith [hτ.1, ht.2, A.ht₀_pos], by linarith [hτ.2, ht.1, A.ht₀_pos]⟩

private lemma contDiffOn_H_joint (A : AdaptedNormalization X q₀ u q lam c) (i : Fin d) :
    ContDiffOn ℝ ∞ (H_joint A i) (A.U_t ×ˢ A.U_B) := by
  rw [H_joint_def]
  exact (A.contDiffOn_H_joint i).congr fun p _ ↦ by simp [AdaptedNormalization.Y₀_def]

private lemma norm_sum_H_joint_le_L₀ (A : AdaptedNormalization X q₀ u q lam c) {t τ : ℝ}
    (ht : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 t)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hz : z ∈ Metric.closedBall (adaptedBaseChart I q₀ (q t)) A.δ)
    (w : EuclideanSpace ℝ (Fin d)) :
    ‖∑ i : Fin d, w i • H_joint A i (τ - t, z)‖ ≤ A.L₀ * ‖w‖ := by
  have hz_UB : z ∈ A.U_B := closedBall_delta_subset_UB A ht hz
  have hz_img : z ∈ adaptedBaseChart I q₀ '' closure A.O₁ :=
    closedBall_delta_subset_image_closure A ht hz
  have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ.1, hτ.2.trans ht.2⟩
  have h_eq : ∑ i : Fin d, w i • H_joint A i (τ - t, z) =
      ∑ i : Fin d, w i • chartFieldCoord I q₀ (transportedField A.Y₀ (A.Y i) t τ) z :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [H_joint_apply, AdaptedNormalization.Y₀_def,
        ← A.transported_eq_shift i t τ z ht hτ_t₀ hz_UB]
  rw [h_eq]
  simpa only [AdaptedNormalization.Y₀_def] using A.hL₀_bnd t ht τ hτ_t₀ z hz_img w

private lemma exists_lipschitz_cutoff_H_joint (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) :
    let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let z_t : F_κ := adaptedBaseChart I q₀ (q t)
    ∃ ρ : ContDiffBump z_t, ρ.rOut = A.δ ∧ 2 * A.L₀ * t ≤ ρ.rIn ∧
      ∃ C_L : Fin d → ℝ, (∀ i, 0 ≤ C_L i) ∧
        (∀ i, ContinuousOn (fun p : ℝ × F_κ ↦ ρ p.2 • H_joint A i (p.1 - t, p.2))
          (Icc 0 t ×ˢ univ)) ∧
        (∀ i, ∀ τ ∈ Icc 0 t, ∀ z₁ z₂ : F_κ,
          ‖ρ z₁ • H_joint A i (τ - t, z₁) - ρ z₂ • H_joint A i (τ - t, z₂)‖ ≤
            C_L i * ‖z₁ - z₂‖) := by
  intro F_κ z_t
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hLt_pos : 0 < A.L₀ * t := mul_pos A.hL₀_pos ht.1
  have h2Lt_lt : 2 * A.L₀ * t < A.δ :=
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg zero_le_two A.hL₀_pos.le)).trans_lt A.ht₀_loc
  let ρ : ContDiffBump z_t :=
    { rIn := (2 * A.L₀ * t + A.δ) / 2
      rOut := A.δ
      rIn_pos := by linarith [hLt_pos, A.hδ_pos]
      rIn_lt_rOut := by linarith }
  have h2Lt_le : 2 * A.L₀ * t ≤ ρ.rIn := by dsimp only [ρ]; linarith
  let I_open : Set ℝ := {τ : ℝ | τ - t ∈ A.U_t}
  have hI_open : IsOpen I_open := A.hUt_open.preimage (continuous_id.sub continuous_const)
  have hI_sub : Icc 0 t ⊆ I_open := fun τ hτ ↦ A.hUt_sub (shifted_time_mem_Icc A ht_icc hτ)
  have hU_open : IsOpen (I_open ×ˢ univ : Set (ℝ × F_κ)) := hI_open.prod isOpen_univ
  have hcb_UB : Metric.closedBall z_t A.δ ⊆ A.U_B := closedBall_delta_subset_UB A ht_icc
  let G : Fin d → ℝ × F_κ → F_κ := fun i p ↦ ρ p.2 • H_joint A i (p.1 - t, p.2)
  have hG_cd : ∀ i, ContDiffOn ℝ ∞ (G i) (I_open ×ˢ univ) := fun i ↦ by
    have h1 : ContDiffOn ℝ ∞ (G i) (I_open ×ˢ A.U_B) :=
      (ρ.contDiff.comp contDiff_snd).contDiffOn.smul
        ((contDiffOn_H_joint A i).comp
          ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
          fun p hp ↦ ⟨hp.1, hp.2⟩)
    have h2 : ContDiffOn ℝ ∞ (G i) (I_open ×ˢ (Metric.closedBall z_t A.δ)ᶜ) :=
      (contDiffOn_const (c := (0 : F_κ))).congr fun p hp ↦ by
        have hnot : ¬ (dist p.2 z_t ≤ A.δ) := by simpa using hp.2
        dsimp only [G]
        rw [ρ.zero_of_le_dist (by simpa only [ρ] using (not_le.mp hnot).le), zero_smul]
    have hunion : (I_open ×ˢ univ : Set (ℝ × F_κ)) =
        (I_open ×ˢ A.U_B) ∪ (I_open ×ˢ (Metric.closedBall z_t A.δ)ᶜ) := by
      ext p; simp only [mem_union, mem_prod, mem_univ, and_true, mem_compl_iff]
      refine ⟨fun hp ↦ ?_, fun hp ↦ hp.elim And.left And.left⟩
      by_cases hz : p.2 ∈ Metric.closedBall z_t A.δ
      · exact Or.inl ⟨hp, hcb_UB hz⟩
      · exact Or.inr ⟨hp, hz⟩
    rw [hunion]
    exact h1.union_of_isOpen h2 (hI_open.prod A.hUB_open)
      (hI_open.prod isClosed_closedBall.isOpen_compl)
  have hD_bnd : ∀ i, ∃ B : ℝ, ∀ p ∈ Icc 0 t ×ˢ Metric.closedBall z_t A.δ,
      ‖(fderiv ℝ (G i) p).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)‖ ≤ B := fun i ↦ by
    have hD_cont : ContinuousOn
        (fun p : ℝ × F_κ ↦ (fderiv ℝ (G i) p).comp (ContinuousLinearMap.inr ℝ ℝ F_κ))
        (I_open ×ˢ univ) :=
      ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
        (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.comp_continuousOn
        ((hG_cd i).continuousOn_fderiv_of_isOpen hU_open (by simp))
    exact (isCompact_Icc.prod (isCompact_closedBall z_t A.δ)).exists_bound_of_continuousOn
      (hD_cont.mono (prod_mono hI_sub (subset_univ _)))
  choose B hB using hD_bnd
  refine ⟨ρ, rfl, h2Lt_le, fun i ↦ max (B i) 0, fun i ↦ le_max_right _ _,
    fun i ↦ (hG_cd i).continuousOn.mono (prod_mono hI_sub Subset.rfl),
    fun i τ hτ z₁ z₂ ↦ ?_⟩
  have hslice_diff : Differentiable ℝ (fun z ↦ G i (τ, z)) := fun z ↦
    ((hG_cd i).contDiffAt (hU_open.mem_nhds ⟨hI_sub hτ, mem_univ z⟩)).differentiableAt
      (by simp) |>.comp z (differentiableAt_const τ |>.prodMk differentiableAt_id)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hslice_diff z)
    (fun z _ ↦ ?_) (mem_univ z₂) (mem_univ z₁)
  by_cases hz : z ∈ Metric.closedBall z_t A.δ
  · have hfd : fderiv ℝ (fun z' ↦ G i (τ, z')) z =
        (fderiv ℝ (G i) (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ) :=
      (((hG_cd i).contDiffAt (hU_open.mem_nhds ⟨hI_sub hτ, mem_univ z⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right τ z) |>.fderiv
    rw [hfd]
    exact (hB i (τ, z) ⟨hτ, hz⟩).trans (le_max_left _ _)
  · have h0 : (fun z' ↦ G i (τ, z')) =ᶠ[𝓝 z] fun _ ↦ (0 : F_κ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with z' hz'
      have hnot : ¬ (dist z' z_t ≤ A.δ) := by simpa using hz'
      dsimp only [G]
      rw [ρ.zero_of_le_dist (by simpa only [ρ] using (not_le.mp hnot).le), zero_smul]
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]
    exact le_max_right _ _

private lemma isCaratheodoryLipschitzOn_cutoff_H_joint
    (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ} (ht : 0 ≤ t)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv_int : IntegrableOn v (Icc 0 t))
    {z_t : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (ρ : ContDiffBump z_t)
    (C_L : Fin d → ℝ) (hC_L : ∀ i, 0 ≤ C_L i)
    (hG_cont : ∀ i, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        ρ p.2 • H_joint A i (p.1 - t, p.2)) (Icc 0 t ×ˢ univ))
    (hG_lip : ∀ i, ∀ τ ∈ Icc 0 t,
      ∀ z₁ z₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        ‖ρ z₁ • H_joint A i (τ - t, z₁) - ρ z₂ • H_joint A i (τ - t, z₂)‖ ≤
          C_L i * ‖z₁ - z₂‖) :
    ODE.IsCaratheodoryLipschitzOn
      (fun τ z ↦ ∑ i : Fin d, v τ i • (ρ z • H_joint A i (τ - t, z)))
      0 t (fun τ ↦ ∑ i : Fin d, ‖v τ i‖ * C_L i) := by
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hGz_cont : ∀ (z : F_κ) (i : Fin d),
      ContinuousOn (fun τ ↦ ρ z • H_joint A i (τ - t, z)) (Icc 0 t) := fun z i ↦
    (hG_cont i).comp (f := fun τ : ℝ ↦ (τ, z))
      (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ z⟩
  refine ⟨ht, integrable_finsetSum Finset.univ fun i _ ↦
      (integrableOn_coord hv_int i).norm.mul_const (C_L i),
    Eventually.of_forall fun τ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (norm_nonneg _) (hC_L i),
    fun z ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (integrableOn_coord hv_int i).aestronglyMeasurable.smul
        ((hGz_cont z i).aestronglyMeasurable measurableSet_Icc),
    integrableOn_sum_u_smul_continuousOn hv_int (hGz_cont 0),
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ z₁ z₂ ↦ ?_)⟩
  dsimp only
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hG_lip i τ hτ z₁ z₂) (norm_nonneg _)

private lemma exists_chart_ode_solution (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let z_t : F_κ := adaptedBaseChart I q₀ (q t)
    ∃ y : ℝ → F_κ, ContinuousOn y (Icc 0 t) ∧
      (∀ τ ∈ Icc 0 t, y τ ∈ Metric.ball z_t A.δ) ∧
      (∀ τ ∈ Icc 0 t, ‖y τ - z_t‖ ≤ 2 * A.L₀ * t) ∧
      IntegrableOn (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, y s = z_t +
        ∫ τ in (0 : ℝ)..s, ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) := by
  intro F_κ z_t
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  obtain ⟨ρ, hρ_out, h2Lt_le, C_L, hC_L, hG_cont, hG_lip⟩ :=
    exists_lipschitz_cutoff_H_joint A ht
  let F_ode : ℝ → F_κ → F_κ := fun τ z ↦
    ∑ i : Fin d, v τ i • (ρ z • H_joint A i (τ - t, z))
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).mp hv |>.1
  have hv_int : IntegrableOn v (Icc 0 t) := hv_mem.integrable one_le_two
  have hF_ode := isCaratheodoryLipschitzOn_cutoff_H_joint A ht.1.le hv_int ρ C_L hC_L
    hG_cont hG_lip
  let y : ℝ → F_κ := hF_ode.forwardSol z_t
  have hy_cont : ContinuousOn y (Icc 0 t) := hF_ode.continuousOn_forwardSol z_t
  have hy_sol : ∀ s ∈ Icc 0 t, y s = z_t + ∫ τ in (0 : ℝ)..s, F_ode τ (y τ) :=
    hF_ode.forwardSol_eq_add_intervalIntegral z_t
  have hFy_int : IntegrableOn (fun τ ↦ F_ode τ (y τ)) (Icc 0 t) :=
    hF_ode.integrableOn_comp hy_cont
  have hF_bnd : ∀ τ ∈ Icc 0 t, ∀ z : F_κ, ‖F_ode τ z‖ ≤ A.L₀ * ‖v τ‖ := by
    intro τ hτ z
    have hF_eq : F_ode τ z = ρ z • ∑ i : Fin d, v τ i • H_joint A i (τ - t, z) := by
      dsimp only [F_ode]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm (v τ i) (ρ z) _
    rw [hF_eq]
    by_cases hz : z ∈ Metric.closedBall z_t A.δ
    · rw [norm_smul, Real.norm_of_nonneg ρ.nonneg]
      calc ρ z * ‖∑ i : Fin d, v τ i • H_joint A i (τ - t, z)‖
        _ ≤ 1 * (A.L₀ * ‖v τ‖) :=
            mul_le_mul ρ.le_one (norm_sum_H_joint_le_L₀ A ht_icc hτ hz (v τ))
              (norm_nonneg _) zero_le_one
        _ = A.L₀ * ‖v τ‖ := one_mul _
    · have hnot : ¬ (dist z z_t ≤ A.δ) := by simpa using hz
      have hρ0 : ρ z = 0 := ρ.zero_of_le_dist (by simpa only [hρ_out] using (not_le.mp hnot).le)
      rw [hρ0, zero_smul, norm_zero]
      exact mul_nonneg A.hL₀_pos.le (norm_nonneg _)
  have hy_dist_le : ∀ s ∈ Icc 0 t, ‖y s - z_t‖ ≤ 2 * A.L₀ * t := fun s hs ↦ by
    have hsub : y s - z_t = ∫ τ in (0 : ℝ)..s, F_ode τ (y τ) :=
      sub_eq_iff_eq_add'.mpr (hy_sol s hs)
    have h_iv : IntervalIntegrable (fun τ ↦ A.L₀ * ‖v τ‖) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hv_int.norm).const_mul A.L₀
    have h_ivs : IntervalIntegrable (fun τ ↦ A.L₀ * ‖v τ‖) volume 0 s :=
      h_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le ht.1.le).symm ▸ hs))
    have hint_mono : (∫ τ in (0 : ℝ)..s, ‖v τ‖) ≤ ∫ τ in (0 : ℝ)..t, ‖v τ‖ :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr hv_int.norm)
    calc ‖y s - z_t‖
      _ = ‖∫ τ in (0 : ℝ)..s, F_ode τ (y τ)‖ := by rw [hsub]
      _ ≤ ∫ τ in (0 : ℝ)..s, ‖F_ode τ (y τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ τ in (0 : ℝ)..s, A.L₀ * ‖v τ‖ :=
          intervalIntegral.integral_mono_on hs.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
              (hFy_int.mono_set (Icc_subset_Icc_right hs.2))).norm
            h_ivs fun τ hτ ↦ hF_bnd τ ⟨hτ.1, hτ.2.trans hs.2⟩ (y τ)
      _ = A.L₀ * ∫ τ in (0 : ℝ)..s, ‖v τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ A.L₀ * ∫ τ in (0 : ℝ)..t, ‖v τ‖ :=
          mul_le_mul_of_nonneg_left hint_mono A.hL₀_pos.le
      _ ≤ A.L₀ * (2 * t) :=
          mul_le_mul_of_nonneg_left (admissible_l1_norm_le ht.1.le hv) A.hL₀_pos.le
      _ = 2 * A.L₀ * t := by ring
  have h2Lt_lt : 2 * A.L₀ * t < A.δ :=
    (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg zero_le_two A.hL₀_pos.le)).trans_lt A.ht₀_loc
  have hy_ball : ∀ s ∈ Icc 0 t, y s ∈ Metric.ball z_t A.δ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hy_dist_le s hs).trans_lt h2Lt_lt
  have hF_unfold : ∀ τ ∈ Icc 0 t,
      F_ode τ (y τ) = ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ) := fun τ hτ ↦ by
    have hρ1 : ρ (y τ) = 1 := by
      refine ρ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hy_dist_le τ hτ).trans h2Lt_le
    dsimp only [F_ode]
    simp_rw [hρ1, one_smul]
  have hy_int_H : IntegrableOn
      (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) (Icc 0 t) :=
    hFy_int.congr_fun hF_unfold measurableSet_Icc
  have hy_sol_H : ∀ s ∈ Icc 0 t, y s = z_t +
      ∫ τ in (0 : ℝ)..s, ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ) := fun s hs ↦ by
    rw [hy_sol s hs]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦
      hF_unfold τ (uIcc_subset_Icc ⟨le_rfl, ht.1.le⟩ hs hτ)
  exact ⟨y, hy_cont, hy_ball, hy_dist_le, hy_int_H, hy_sol_H⟩

private lemma chart_integral_eq_mvfderiv_transported
    (A : AdaptedNormalization X q₀ u q lam c) {t : ℝ} (ht : t ∈ Ioc 0 A.t₀)
    (v : ℝ → EuclideanSpace ℝ (Fin d))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (hy_int : IntegrableOn
      (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = adaptedBaseChart I q₀ (q t) +
      ∫ τ in (0 : ℝ)..s, ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ))
    (hqt_flow : TauCeti.flowOf A.Y₀ t q₀ = q t)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {s : ℝ} (hs : s ∈ Icc 0 t) :
    let η : ℝ → M := fun τ ↦ adaptedBaseChartSymm I q₀ (y τ)
    f (η s) = f (TauCeti.flowOf A.Y₀ t q₀) + ∫ τ in (0 : ℝ)..s, mvfderiv I f (η τ)
      (transportedField A.Y₀ (controlField A.Y (v τ)) t τ (η τ)) := by
  intro η
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let g : F_κ → ℝ := (f ∘ (extChartAt I q₀).symm) ∘ (modelChartEquiv E).symm
  have h1 : ContDiffOn ℝ ∞ (f ∘ (extChartAt I q₀).symm) (extChartAt I q₀).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm q₀))
  have hg_cd : ContDiffOn ℝ 1 g A.U_B :=
    (h1.comp (modelChartEquiv E).symm.contDiff.contDiffOn
      fun _ hz ↦ A.hUB_tar hz).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let Z_chart : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
  have hvolt := volterra_expansion_zero (Z := Z_chart) ht.1.le A.hUB_open hy_UB
    hy_int hy_sol hg_cd hs
  have hgs : g (y s) = f (η s) := by
    simp only [g, η, Function.comp_apply, adaptedBaseChartSymm_apply]
  have hqt_src : q t ∈ (extChartAt I q₀).source :=
    A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ t ht_icc)))
  have hg0 : g (adaptedBaseChart I q₀ (q t)) = f (TauCeti.flowOf A.Y₀ t q₀) := by
    dsimp only [g, Function.comp_apply]
    rw [adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I q₀).left_inv hqt_src, hqt_flow]
  rw [hgs, hg0, sub_eq_iff_eq_add'] at hvolt
  rw [hvolt]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_icc : τ ∈ Icc 0 t := uIcc_subset_Icc ⟨le_rfl, ht.1.le⟩ hs hτ
  have hτ_t₀ : τ ∈ Icc 0 A.t₀ := ⟨hτ_icc.1, hτ_icc.2.trans ht.2⟩
  have hz_UB : y τ ∈ A.U_B := hy_UB τ hτ_icc
  have hη_src : η τ ∈ (extChartAt I q₀).source := by
    dsimp only [η]
    rw [adaptedBaseChartSymm_apply]
    exact (extChartAt I q₀).map_target (A.hUB_tar hz_UB)
  have hη_chart : adaptedBaseChart I q₀ (η τ) = y τ := by
    dsimp only [η]
    rw [adaptedBaseChart_apply, adaptedBaseChartSymm_apply,
      (extChartAt I q₀).right_inv (A.hUB_tar hz_UB),
      ContinuousLinearEquiv.apply_symm_apply]
  let V : (x : M) → TangentSpace I x :=
    transportedField A.Y₀ (controlField A.Y (v τ)) t τ
  have hZ_eq : Z_chart τ (y τ) = chartFieldCoord I q₀ V (y τ) := by
    have hV_sum : V = fun x ↦ ∑ i : Fin d, v τ i • transportedField A.Y₀ (A.Y i) t τ x :=
      funext fun x ↦ transportedField_controlField A.Y₀ A.Y (v τ) t τ x
    dsimp only [Z_chart]
    rw [hV_sum, chartFieldCoord_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [H_joint_apply, AdaptedNormalization.Y₀_def,
      ← A.transported_eq_shift i t τ (y τ) ht_icc hτ_t₀ hz_UB]
  rw [vfApply_apply, hZ_eq]
  have hchart_diff : DifferentiableAt ℝ (f ∘ (extChartAt I q₀).symm)
      ((modelChartEquiv E).symm (y τ)) :=
    (h1.contDiffAt ((isOpen_extChartAt_target q₀).mem_nhds
      (A.hUB_tar hz_UB))).differentiableAt (by simp)
  have hfd_g : fderiv ℝ g (y τ) =
      (fderiv ℝ (f ∘ (extChartAt I q₀).symm) ((modelChartEquiv E).symm (y τ))).comp
        (modelChartEquiv E).symm.toContinuousLinearMap :=
    (hchart_diff.hasFDerivAt.comp (y τ) (modelChartEquiv E).symm.hasFDerivAt).fderiv
  rw [hfd_g, ContinuousLinearMap.comp_apply, chartFieldCoord_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hy_eq_ext : (modelChartEquiv E).symm (y τ) = extChartAt I q₀ (η τ) := by
    rw [← hη_chart, adaptedBaseChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hy_eq_ext]
  have hfc := TauCeti.fderivWithin_chart_apply_mpullbackWithin (p := f) (U := V) (x := q₀)
    ((extChartAt I q₀).map_source hη_src)
  rw [(extChartAt I q₀).left_inv hη_src, I.range_eq_univ, fderivWithin_univ,
    VectorField.mpullbackWithin_univ, ← chartField_apply] at hfc
  exact hfc

private lemma lift_chart_solution_to_manifold (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v)
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_cont : ContinuousOn y (Icc 0 t))
    (hy_ball : ∀ τ ∈ Icc 0 t, y τ ∈ Metric.ball (adaptedBaseChart I q₀ (q t)) A.δ)
    (hy_int : IntegrableOn
      (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) (Icc 0 t))
    (hy_sol : ∀ s ∈ Icc 0 t, y s = adaptedBaseChart I q₀ (q t) +
      ∫ τ in (0 : ℝ)..s, ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) :
    let η : ℝ → M := fun τ ↦ adaptedBaseChartSymm I q₀ (y τ)
    let γ : ℝ → M := fun τ ↦ TauCeti.flowOf A.Y₀ (τ - t) (η τ)
    IsControlledCurve A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ ∧
      ∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain A.Y₀ ∧
        TauCeti.flowOf A.Y₀ (t - τ) (γ τ) = η τ ∧
        η τ ∈ A.O₁ ∧ adaptedBaseChart I q₀ (η τ) = y τ := by
  intro η γ
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hY₀_cd : ContMDiff I I.tangent ∞ (T% A.Y₀) := by
    rw [AdaptedNormalization.Y₀_def]; exact A.hY_cd ⟨0, A.hd_pos⟩
  have hY₀_1 : ContMDiff I I.tangent 1 (T% A.Y₀) := hY₀_cd.of_le (by simp)
  have hη_props : ∀ τ ∈ Icc 0 t,
      η τ ∈ A.O₁ ∧ η τ ∈ (extChartAt I q₀).source ∧ adaptedBaseChart I q₀ (η τ) = y τ := by
    intro τ hτ
    obtain ⟨x, hx_O₁, hxy⟩ := A.hδ_ball t ht_icc (hy_ball τ hτ)
    have hx_src : x ∈ (extChartAt I q₀).source := A.hO_src (A.hO₁_sub (subset_closure hx_O₁))
    have hη_eq : η τ = x := by
      dsimp only [η]
      rw [← hxy, adaptedBaseChartSymm_apply, adaptedBaseChart_apply,
        ContinuousLinearEquiv.symm_apply_apply, (extChartAt I q₀).left_inv hx_src]
    rw [hη_eq]; exact ⟨hx_O₁, hx_src, hxy⟩
  have hη_dom : ∀ τ ∈ Icc 0 t, (τ - t, η τ) ∈ TauCeti.flowDomain A.Y₀ := fun τ hτ ↦ by
    rw [AdaptedNormalization.Y₀_def]
    exact (A.hflow_dom (τ - t) (shifted_time_mem_Icc A ht_icc hτ) (η τ)
      (subset_closure (hη_props τ hτ).1)).1
  have hγ_dom : ∀ τ ∈ Icc 0 t,
      (t - τ, γ τ) ∈ TauCeti.flowDomain A.Y₀ ∧
        TauCeti.flowOf A.Y₀ (t - τ) (γ τ) = η τ := fun τ hτ ↦ by
    have h1 := TauCeti.neg_mem_flowDomain_flowOf hY₀_1 (hη_dom τ hτ)
    have h2 := TauCeti.flowOf_neg_flowOf hY₀_1 (hη_dom τ hτ)
    rw [neg_sub] at h1 h2; exact ⟨h1, h2⟩
  have hqt_flow : (t, q₀) ∈ TauCeti.flowDomain A.Y₀ ∧ TauCeti.flowOf A.Y₀ t q₀ = q t := by
    rw [AdaptedNormalization.Y₀_def]
    have h0 := A.hq_flow t ht_icc 0 (left_mem_Icc.mpr A.ht₀_pos.le)
    have hq0 : q 0 = q₀ :=
      (isControlledCurve_iff A.Y q₀ (fun _ ↦ e1Vec d) 0 A.t₀ q).mp A.hq_ctrl |>.2.2.1
    simpa only [sub_zero, hq0] using h0
  have hη0 : η 0 = TauCeti.flowOf A.Y₀ t q₀ := by
    have hy0 : y 0 = adaptedBaseChart I q₀ (q t) := by
      simpa only [intervalIntegral.integral_same, add_zero] using
        hy_sol 0 (left_mem_Icc.mpr ht.1.le)
    have hqt_src : q t ∈ (extChartAt I q₀).source :=
      A.hO_src (A.hO₁_sub (subset_closure (A.hq_O₁ t ht_icc)))
    dsimp only [η]
    rw [hy0, adaptedBaseChartSymm_apply, adaptedBaseChart_apply,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I q₀).left_inv hqt_src, hqt_flow.2]
  have hγ0 : γ 0 = q₀ := by
    dsimp only [γ]; rw [zero_sub, hη0]; exact TauCeti.flowOf_neg_flowOf hY₀_1 hqt_flow.1
  have hy_UB : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B := fun τ hτ ↦
    closedBall_delta_subset_UB A ht_icc (ball_subset_closedBall (hy_ball τ hτ))
  have hη_cont : ContinuousOn η (Icc 0 t) := by
    rw [show η = (extChartAt I q₀).symm ∘ (modelChartEquiv E).symm ∘ y from
      funext fun τ ↦ adaptedBaseChartSymm_apply I q₀ (y τ)]
    exact (continuousOn_extChartAt_symm q₀).comp
      ((modelChartEquiv E).symm.continuous.continuousOn.comp hy_cont (mapsTo_univ _ _))
      fun τ hτ ↦ A.hUB_tar (hy_UB τ hτ)
  have hγ_ctrl : IsControlledCurve A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t γ := by
    have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) :=
      (isAdmissibleVariation_iff t v).mp hv |>.1
    have hiff := isControlledCurve_e1_iff_transported (q₀ := q₀) A.hd_pos A.hY_cd ht.1.le hv_mem
      (fun τ hτ ↦ by simpa only [AdaptedNormalization.Y₀_def] using (hγ_dom τ hτ).1)
    have hη_eq' : ∀ τ ∈ Icc 0 t,
        TauCeti.flowOf (A.Y ⟨0, A.hd_pos⟩) (t - τ) (γ τ) = η τ := fun τ hτ ↦ by
      rw [← AdaptedNormalization.Y₀_def]; exact (hγ_dom τ hτ).2
    refine hiff.mpr ⟨hγ0, hη_cont.congr hη_eq', fun f hf s hs ↦ ?_⟩
    dsimp only
    have h1 : ∀ τ ∈ Icc 0 t,
        (d% f (TauCeti.flowOf A.Y₀ (t - τ) (γ τ)))
          (transportedField A.Y₀ (controlField A.Y (v τ)) t τ
            (TauCeti.flowOf A.Y₀ (t - τ) (γ τ))) =
        (d% f (η τ)) (transportedField A.Y₀ (controlField A.Y (v τ)) t τ (η τ)) :=
      fun τ hτ ↦ by rw [(hγ_dom τ hτ).2]
    rw [← AdaptedNormalization.Y₀_def, (hγ_dom s hs).2,
      chart_integral_eq_mvfderiv_transported A ht v hy_UB hy_int hy_sol hqt_flow.2 hf hs]
    congr 1
    exact (intervalIntegral.integral_congr fun τ hτ ↦
      h1 τ (Icc_subset_Icc_right hs.2 (uIcc_of_le hs.1 ▸ hτ))).symm
  exact ⟨hγ_ctrl, fun τ hτ ↦
    ⟨(hγ_dom τ hτ).1, (hγ_dom τ hτ).2, (hη_props τ hτ).1, (hη_props τ hτ).2.2⟩⟩

/-! ### 4. Short-time localization lemma -/

/-- **Short-time localization for admissible variations**: for `t ∈ (0, A.t₀]` and every
admissible variation `v` on `[0, t]`,
the perturbed control `e₁ + v` admits a controlled trajectory `γ` starting at `q₀` whose
transported trajectory `η(τ) = flowOf A.Y₀ (t - τ) (γ τ)` stays in `A.O₁` and within distance
`2 A.L₀ t < A.δ` of `κ(q(t))` in base chart coordinates, satisfying the transported integral
equation on `[0, t]`. -/
theorem localization_admissible (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : IsAdmissibleVariation t v) :
    HasControlledTrajectory A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t ∧
      (let γ := controlledTrajectory A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t
       let η := fun τ ↦ TauCeti.flowOf A.Y₀ (t - τ) (γ τ)
       (∀ τ ∈ Icc 0 t, (t - τ, γ τ) ∈ TauCeti.flowDomain A.Y₀ ∧ η τ ∈ A.O₁ ∧
         adaptedBaseChart I q₀ (η τ) ∈ Metric.ball (adaptedBaseChart I q₀ (q t)) A.δ ∧
         ‖adaptedBaseChart I q₀ (η τ) - adaptedBaseChart I q₀ (q t)‖ ≤ 2 * A.L₀ * t) ∧
       IntegrableOn (fun τ ↦ ∑ i : Fin d, v τ i •
         H_joint A i (τ - t, adaptedBaseChart I q₀ (η τ))) (Icc 0 t) ∧
       (∀ s ∈ Icc 0 t, adaptedBaseChart I q₀ (η s) = adaptedBaseChart I q₀ (q t) +
         ∫ τ in (0 : ℝ)..s, ∑ i : Fin d, v τ i •
           H_joint A i (τ - t, adaptedBaseChart I q₀ (η τ))) ∧
       adaptedBaseChart I q₀ (η t) - adaptedBaseChart I q₀ (q t) = centeredEndpoint A t v) := by
  obtain ⟨y, hy_cont, hy_ball, hy_dist_le, hy_int_H, hy_sol_H⟩ :=
    exists_chart_ode_solution A ht hv
  obtain ⟨hγ_ctrl, hcand⟩ :=
    lift_chart_solution_to_manifold A ht hv hy_cont hy_ball hy_int_H hy_sol_H
  have hhas : HasControlledTrajectory A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t :=
    (hasControlledTrajectory_iff A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t).mpr ⟨_, hγ_ctrl⟩
  refine ⟨hhas, ?_⟩
  intro γ η
  have hγ_eq : ∀ τ ∈ Icc 0 t,
      γ τ = TauCeti.flowOf A.Y₀ (τ - t) (adaptedBaseChartSymm I q₀ (y τ)) :=
    fun τ hτ ↦ controlledTrajectory_eq_of_isControlledCurve A.hY_cd hγ_ctrl hτ
  have hη_eq : ∀ τ ∈ Icc 0 t, η τ = adaptedBaseChartSymm I q₀ (y τ) := fun τ hτ ↦ by
    dsimp only [η]; rw [hγ_eq τ hτ]; exact (hcand τ hτ).2.1
  have hchart_eq : ∀ τ ∈ Icc 0 t, adaptedBaseChart I q₀ (η τ) = y τ := fun τ hτ ↦ by
    rw [hη_eq τ hτ]; exact (hcand τ hτ).2.2.2
  refine ⟨fun τ hτ ↦ ?_, ?_, fun s hs ↦ ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hγ_eq τ hτ]; exact (hcand τ hτ).1
    · rw [hη_eq τ hτ]; exact (hcand τ hτ).2.2.1
    · rw [hchart_eq τ hτ]; exact hy_ball τ hτ
    · rw [hchart_eq τ hτ]; exact hy_dist_le τ hτ
  · exact hy_int_H.congr_fun (fun τ hτ ↦ by rw [hchart_eq τ hτ]) measurableSet_Icc
  · rw [hchart_eq s hs, hy_sol_H s hs]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [hchart_eq τ (uIcc_subset_Icc ⟨le_rfl, ht.1.le⟩ hs hτ)]
  · have hηt : η t = γ t := by dsimp only [η]; rw [sub_self, TauCeti.flowOf_zero]
    have hγt : γ t = endpointMap A.Y q₀ (fun τ ↦ e1Vec d + v τ) t :=
      (endpointMap_eq_of_isControlledCurve A.hY_cd
        (isControlledCurve_controlledTrajectory hhas)).symm
    rw [centeredEndpoint_apply, hηt, hγt]

/-! ### 5. Quadratic defect estimate -/

private lemma fderiv_sum_H_joint (A : AdaptedNormalization X q₀ u q lam c)
    {t τ : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) (hτ : τ ∈ Icc 0 t)
    (v : ℝ → EuclideanSpace ℝ (Fin d))
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ A.U_B) :
    fderiv ℝ (fun z' ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z')) z =
      ∑ i : Fin d, v τ i •
        ((fderiv ℝ (H_joint A i) (τ - t, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) := by
  have hτ_Ut : τ - t ∈ A.U_t := A.hUt_sub (shifted_time_mem_Icc A ht_icc hτ)
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  have h_at : ∀ i : Fin d, HasFDerivAt (fun z' ↦ H_joint A i (τ - t, z'))
      ((fderiv ℝ (H_joint A i) (τ - t, z)).comp (ContinuousLinearMap.inr ℝ ℝ _)) z := fun i ↦
    ((contDiffOn_H_joint A i).contDiffAt
      (hU_open.mem_nhds ⟨hτ_Ut, hz⟩)).differentiableAt (by simp) |>.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right (τ - t) z)
  exact (HasFDerivAt.fun_sum fun i _ ↦ (h_at i).const_smul (v τ i)).fderiv

private lemma defect_integrand_integrable (A : AdaptedNormalization X q₀ u q lam c)
    {t : ℝ} (ht : t ∈ Ioc 0 A.t₀) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_int : IntegrableOn v (Icc 0 t))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (hint_Z : IntegrableOn
      (fun τ ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, y τ)) (Icc 0 t)) :
    let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
    let f : ℝ → ℝ → F_κ := fun τ₂ τ₁ ↦ fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))
    IntegrableOn (Function.uncurry f) (Icc 0 t ×ˢ Icc 0 t) ∧
      ∀ τ₁ ∈ Icc 0 t, IntervalIntegrable (fun τ₂ ↦ f τ₂ τ₁) volume 0 t := by
  intro F_κ Z f
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht.1.le, ht.2⟩
  have hU_open : IsOpen (A.U_t ×ˢ A.U_B) := A.hUt_open.prod A.hUB_open
  have hf_prod : IntegrableOn (Function.uncurry f) (Icc 0 t ×ˢ Icc 0 t) := by
    let G_ij : Fin d → Fin d → ℝ × ℝ → F_κ := fun i j p ↦
      ((fderiv ℝ (H_joint A i) (p.2 - t, y p.1)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ))
        (H_joint A j (p.1 - t, y p.1))
    have hG_cont : ∀ i j : Fin d, ContinuousOn (G_ij i j) (Icc 0 t ×ˢ Icc 0 t) := fun i j ↦ by
      have hm1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - t, y p.1)) (Icc 0 t ×ˢ Icc 0 t) :=
        (continuousOn_snd.sub continuousOn_const).prodMk
          (hy_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
      have hm1_sub : MapsTo (fun p : ℝ × ℝ ↦ (p.2 - t, y p.1))
          (Icc 0 t ×ˢ Icc 0 t) (A.U_t ×ˢ A.U_B) := fun p hp ↦
        ⟨A.hUt_sub (shifted_time_mem_Icc A ht_icc hp.2), hy_mem p.1 hp.1⟩
      have hm2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - t, y p.1)) (Icc 0 t ×ˢ Icc 0 t) :=
        (continuousOn_fst.sub continuousOn_const).prodMk
          (hy_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
      have hm2_sub : MapsTo (fun p : ℝ × ℝ ↦ (p.1 - t, y p.1))
          (Icc 0 t ×ˢ Icc 0 t) (A.U_t ×ˢ A.U_B) := fun p hp ↦
        ⟨A.hUt_sub (shifted_time_mem_Icc A ht_icc hp.1), hy_mem p.1 hp.1⟩
      have hfd_cont : ContinuousOn
          (fun p : ℝ × ℝ ↦
            (fderiv ℝ (H_joint A i) (p.2 - t, y p.1)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ))
          (Icc 0 t ×ˢ Icc 0 t) :=
        ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
          (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.comp_continuousOn
          (((contDiffOn_H_joint A i).continuousOn_fderiv_of_isOpen hU_open
            (by simp)).comp hm1 hm1_sub)
      exact hfd_cont.clm_apply ((contDiffOn_H_joint A j).continuousOn.comp hm2 hm2_sub)
    have hsum_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, (v p.1 j * v p.2 i) • G_ij i j p)
        (Icc 0 t ×ˢ Icc 0 t) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrableOn_prod_mul_smul_continuousOn
            (integrableOn_coord hv_int j) (integrableOn_coord hv_int i) (hG_cont i j)
    refine hsum_int.congr_fun (fun p hp ↦ ?_) (measurableSet_Icc.prod measurableSet_Icc)
    dsimp only [Function.uncurry, f, G_ij]
    rw [fderiv_sum_H_joint A ht_icc hp.2 v (hy_mem p.1 hp.1), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_smul, mul_comm]
  have hf_slice : ∀ τ₁ ∈ Icc 0 t, IntervalIntegrable (fun τ₂ ↦ f τ₂ τ₁) volume 0 t := by
    intro τ₁ hτ₁_icc
    have hL_cont : ContinuousOn (fun τ₂ ↦ fderiv ℝ (Z τ₁) (y τ₂)) (Icc 0 t) := by
      have hsum_c : ContinuousOn (fun τ₂ ↦ ∑ i : Fin d, v τ₁ i •
          ((fderiv ℝ (H_joint A i) (τ₁ - t, y τ₂)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)))
          (Icc 0 t) := by
        refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.const_smul ?_ (v τ₁ i)
        have hm : ContinuousOn (fun τ₂ ↦ (τ₁ - t, y τ₂)) (Icc 0 t) :=
          continuousOn_const.prodMk hy_cont
        have hm_sub : MapsTo (fun τ₂ ↦ (τ₁ - t, y τ₂)) (Icc 0 t) (A.U_t ×ˢ A.U_B) :=
          fun τ₂ hτ₂ ↦ ⟨A.hUt_sub (shifted_time_mem_Icc A ht_icc hτ₁_icc), hy_mem τ₂ hτ₂⟩
        exact ((ContinuousLinearMap.compL ℝ F_κ (ℝ × F_κ) F_κ).flip
          (ContinuousLinearMap.inr ℝ ℝ F_κ)).continuous.comp_continuousOn
          (((contDiffOn_H_joint A i).continuousOn_fderiv_of_isOpen hU_open
            (by simp)).comp hm hm_sub)
      exact hsum_c.congr fun τ₂ hτ₂ ↦ fderiv_sum_H_joint A ht_icc hτ₁_icc v (hy_mem τ₂ hτ₂)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hL_cont
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le]
    refine (hint_Z.norm.const_mul (max B 0)).mono'
      ((ContinuousLinearMap.id ℝ (F_κ →L[ℝ] F_κ)).aestronglyMeasurable_comp₂
        (hL_cont.aestronglyMeasurable measurableSet_Icc) hint_Z.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ₂ hτ₂
    exact ((fderiv ℝ (Z τ₁) (y τ₂)).le_opNorm (Z τ₂ (y τ₂))).trans
      (mul_le_mul_of_nonneg_right ((hB τ₂ hτ₂).trans (le_max_left B 0)) (norm_nonneg _))
  exact ⟨hf_prod, hf_slice⟩

private lemma norm_sum_v_smul_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : EuclideanSpace ℝ (Fin d)) (g : Fin d → F) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hg : ∀ i, ‖g i‖ ≤ Λ) :
    ‖∑ i : Fin d, w i • g i‖ ≤ Λ * √(d : ℝ) * ‖w‖ := by
  calc ‖∑ i : Fin d, w i • g i‖
    _ ≤ ∑ i : Fin d, ‖w i • g i‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |w i| * ‖g i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, |w i| * Λ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
    _ = Λ * ∑ i : Fin d, |w i| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Λ * (√(d : ℝ) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_norm w) hΛ
    _ = Λ * √(d : ℝ) * ‖w‖ := by ring

private lemma defect_integrand_norm_le (A : AdaptedNormalization X q₀ u q lam c)
    {Λ : ℝ} (hΛ_pos : 0 < Λ)
    (hΛ_bnd : ∀ i : Fin d, ∀ k ≤ 3,
      ∀ p ∈ Icc (-2 * A.t₀) (2 * A.t₀) ×ˢ (adaptedBaseChart I q₀ '' closure A.O₁),
        ‖iteratedFDeriv ℝ k (H_joint A i) p‖ ≤ Λ)
    {t : ℝ} (ht_icc : t ∈ Icc 0 A.t₀) (v : ℝ → EuclideanSpace ℝ (Fin d))
    {y : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B)
    (hy_img : ∀ τ ∈ Icc 0 t, y τ ∈ adaptedBaseChart I q₀ '' closure A.O₁)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Icc 0 t) (hτ₂ : τ₂ ∈ Icc 0 t) :
    let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
    ‖fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))‖ ≤ (Λ ^ 2 * (d : ℝ)) * (‖v τ₁‖ * ‖v τ₂‖) := by
  intro F_κ Z
  have hZ_bnd : ‖Z τ₂ (y τ₂)‖ ≤ Λ * √(d : ℝ) * ‖v τ₂‖ :=
    norm_sum_v_smul_le (v τ₂) (fun i ↦ H_joint A i (τ₂ - t, y τ₂)) hΛ_pos.le fun i ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hΛ_bnd i 0 (by norm_num) (τ₂ - t, y τ₂)
        ⟨shifted_time_mem_Icc A ht_icc hτ₂, hy_img τ₂ hτ₂⟩
  have hinr : ‖ContinuousLinearMap.inr ℝ ℝ F_κ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [Prod.norm_def]
  have hDZ_bnd : ‖fderiv ℝ (Z τ₁) (y τ₂)‖ ≤ Λ * √(d : ℝ) * ‖v τ₁‖ := by
    rw [fderiv_sum_H_joint A ht_icc hτ₁ v (hy_mem τ₂ hτ₂)]
    refine norm_sum_v_smul_le (v τ₁)
      (fun i ↦ (fderiv ℝ (H_joint A i) (τ₁ - t, y τ₂)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ))
      hΛ_pos.le fun i ↦ ?_
    calc ‖(fderiv ℝ (H_joint A i) (τ₁ - t, y τ₂)).comp (ContinuousLinearMap.inr ℝ ℝ F_κ)‖
      _ ≤ ‖fderiv ℝ (H_joint A i) (τ₁ - t, y τ₂)‖ * ‖ContinuousLinearMap.inr ℝ ℝ F_κ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖iteratedFDeriv ℝ 1 (H_joint A i) (τ₁ - t, y τ₂)‖ * 1 := by
          rw [norm_iteratedFDeriv_one]; exact mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
      _ ≤ Λ * 1 := mul_le_mul_of_nonneg_right (hΛ_bnd i 1 (by norm_num) (τ₁ - t, y τ₂)
          ⟨shifted_time_mem_Icc A ht_icc hτ₁, hy_img τ₂ hτ₂⟩) zero_le_one
      _ = Λ := mul_one _
  calc ‖fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))‖
    _ ≤ ‖fderiv ℝ (Z τ₁) (y τ₂)‖ * ‖Z τ₂ (y τ₂)‖ :=
        (fderiv ℝ (Z τ₁) (y τ₂)).le_opNorm (Z τ₂ (y τ₂))
    _ ≤ (Λ * √(d : ℝ) * ‖v τ₁‖) * (Λ * √(d : ℝ) * ‖v τ₂‖) :=
        mul_le_mul hDZ_bnd hZ_bnd (norm_nonneg _) (by positivity)
    _ = Λ ^ 2 * (√(d : ℝ) * √(d : ℝ)) * (‖v τ₁‖ * ‖v τ₂‖) := by ring
    _ = (Λ ^ 2 * (d : ℝ)) * (‖v τ₁‖ * ‖v τ₂‖) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]

/-- **Quadratic defect estimate**:
there exists `C_Q > 0` independent of `t ∈ (0, A.t₀]` and of the admissible variation `v` on
`[0, t]` such that
`‖centeredEndpoint A t v - centeredEndpointDiff A t v‖ ≤ C_Q * t * hNorm t (primitive v)`. -/
theorem defect_estimate (A : AdaptedNormalization X q₀ u q lam c) :
    ∃ C_Q > 0, ∀ t ∈ Ioc 0 A.t₀, ∀ v : ℝ → EuclideanSpace ℝ (Fin d),
      IsAdmissibleVariation t v →
        ‖centeredEndpoint A t v - centeredEndpointDiff A t v‖ ≤
          C_Q * t * hNorm t (primitive v) := by
  obtain ⟨Λ, hΛ_pos, hΛ_bnd⟩ := exists_bound_iteratedFDeriv_H_joint A
  refine ⟨2 * Λ ^ 2 * (d : ℝ),
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hΛ_pos)) (Nat.cast_pos.mpr A.hd_pos),
    fun t ht v hv ↦ ?_⟩
  let F_κ := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have ht_nonneg : 0 ≤ t := ht.1.le
  have ht_icc : t ∈ Icc 0 A.t₀ := ⟨ht_nonneg, ht.2⟩
  obtain ⟨_, hloc, hint_Z, hsol_y, hend_eq⟩ := localization_admissible A ht hv
  let γ := controlledTrajectory A.Y q₀ (fun τ ↦ e1Vec d + v τ) 0 t
  let η : ℝ → M := fun τ ↦ TauCeti.flowOf A.Y₀ (t - τ) (γ τ)
  let y : ℝ → F_κ := fun τ ↦ adaptedBaseChart I q₀ (η τ)
  let z_t : F_κ := adaptedBaseChart I q₀ (q t)
  let Z : ℝ → F_κ → F_κ := fun τ z ↦ ∑ i : Fin d, v τ i • H_joint A i (τ - t, z)
  have hy_mem : ∀ τ ∈ Icc 0 t, y τ ∈ A.U_B := fun τ hτ ↦
    closedBall_delta_subset_UB A ht_icc (ball_subset_closedBall (hloc τ hτ).2.2.1)
  have hy_img : ∀ τ ∈ Icc 0 t, y τ ∈ adaptedBaseChart I q₀ '' closure A.O₁ := fun τ hτ ↦
    ⟨η τ, subset_closure (hloc τ hτ).2.1, rfl⟩
  have hZ_cd : ∀ τ ∈ Icc 0 t, ContDiffOn ℝ 1 (Z τ) A.U_B := fun τ hτ ↦ by
    have hτ_Ut : τ - t ∈ A.U_t := A.hUt_sub (shifted_time_mem_Icc A ht_icc hτ)
    refine ContDiffOn.sum fun i _ ↦ ?_
    exact ((contDiffOn_H_joint A i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun z hz ↦ ⟨hτ_Ut, hz⟩).const_smul (v τ i) |>.of_le (by simp)
  have hv_mem : MemLp v 2 (volume.restrict (Icc 0 t)) := (isAdmissibleVariation_iff t v).mp hv |>.1
  have hv_int : IntegrableOn v (Icc 0 t) := hv_mem.integrable one_le_two
  have hz_t_UB : z_t ∈ A.U_B := A.hUB_sub (subset_closure ⟨q t, A.hq_O₁ t ht_icc, rfl⟩)
  have hZy0_int : IntegrableOn (fun τ ↦ Z τ z_t) (Icc 0 t) :=
    integrableOn_sum_u_smul_continuousOn hv_int fun i ↦
      (contDiffOn_H_joint A i).continuousOn.comp
        (continuousOn_id.sub continuousOn_const |>.prodMk continuousOn_const)
        fun τ hτ ↦ ⟨A.hUt_sub (shifted_time_mem_Icc A ht_icc hτ), hz_t_UB⟩
  have hvolt := volterra_expansion_one_vec (Z := Z) ht_nonneg A.hUB_open hy_mem hint_Z
    hZy0_int hsol_y hZ_cd
  have hdiff_eq : centeredEndpoint A t v - centeredEndpointDiff A t v =
      simplex2Integral t (fun τ₂ τ₁ ↦ fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))) := by
    rw [← hend_eq, centeredEndpointDiff_apply, hvolt]; abel
  have hy_cont : ContinuousOn y (Icc 0 t) := by
    have hprim := (intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le ht_nonneg ▸ hint_Z)).const_add z_t
    rw [uIcc_of_le ht_nonneg] at hprim
    exact hprim.congr fun s hs ↦ hsol_y s hs
  let f : ℝ → ℝ → F_κ := fun τ₂ τ₁ ↦ fderiv ℝ (Z τ₁) (y τ₂) (Z τ₂ (y τ₂))
  obtain ⟨hf_prod, hf_slice_icc⟩ :=
    defect_integrand_integrable A ht hv_int hy_cont hy_mem hint_Z
  have hnorm_iv : IntervalIntegrable (fun τ ↦ ‖v τ‖) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht_nonneg).mpr hv_int.norm
  have houter_norm_iv :
      IntervalIntegrable (fun τ₁ ↦ ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖) volume 0 t := by
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
    have hf_ioc : Integrable (Function.uncurry f) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact hf_prod.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nonneg]
    exact hf_ioc.norm.integral_prod_right.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun τ₁ _ ↦ (intervalIntegral.integral_of_le ht_nonneg).symm))
  have hinner : ∀ τ₁ ∈ Icc 0 t, (∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖) ≤
      (Λ ^ 2 * (d : ℝ)) * ‖v τ₁‖ * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) := by
    intro τ₁ hτ₁
    calc (∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖)
      _ ≤ ∫ τ₂ in (0 : ℝ)..t, (Λ ^ 2 * (d : ℝ)) * (‖v τ₁‖ * ‖v τ₂‖) :=
          intervalIntegral.integral_mono_on ht_nonneg (hf_slice_icc τ₁ hτ₁).norm
            ((hnorm_iv.const_mul ‖v τ₁‖).const_mul (Λ ^ 2 * (d : ℝ)))
            (fun τ₂ hτ₂ ↦ defect_integrand_norm_le A hΛ_pos hΛ_bnd ht_icc v hy_mem hy_img
              hτ₁ hτ₂)
      _ = (Λ ^ 2 * (d : ℝ)) * ‖v τ₁‖ * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) := by
          simp_rw [← mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  calc ‖centeredEndpoint A t v - centeredEndpointDiff A t v‖
    _ = ‖simplex2Integral t f‖ := by rw [hdiff_eq]
    _ ≤ ∫ τ₁ in (0 : ℝ)..t, ∫ τ₂ in (0 : ℝ)..t, ‖f τ₂ τ₁‖ :=
        simplex2Integral_norm_le_of_integrableOn_prod ht_nonneg hf_prod
          (fun τ₁ hτ₁ ↦ hf_slice_icc τ₁ (Ioc_subset_Icc_self hτ₁))
    _ ≤ ∫ τ₁ in (0 : ℝ)..t, (Λ ^ 2 * (d : ℝ)) * ‖v τ₁‖ * (∫ τ₂ in (0 : ℝ)..t, ‖v τ₂‖) :=
        intervalIntegral.integral_mono_on ht_nonneg houter_norm_iv
          ((hnorm_iv.const_mul (Λ ^ 2 * (d : ℝ))).mul_const _) hinner
    _ = (Λ ^ 2 * (d : ℝ)) * (∫ τ in (0 : ℝ)..t, ‖v τ‖) ^ 2 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]; ring
    _ ≤ (Λ ^ 2 * (d : ℝ)) * (t * ∫ τ in (0 : ℝ)..t, ‖v τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_intervalIntegral_norm_le ht_nonneg hv_mem) (by positivity)
    _ ≤ (Λ ^ 2 * (d : ℝ)) * (t * (2 * hNorm t (primitive v))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (admissible_l2_norm_sq_le_hNorm A.hd_pos ht_nonneg hv)
            ht_nonneg)
          (by positivity)
    _ = 2 * Λ ^ 2 * (d : ℝ) * t * hNorm t (primitive v) := by ring

end ManifoldTheory

end

end Papers.arxiv_2610_10813
