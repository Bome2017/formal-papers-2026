module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
public import TauCeti.Analysis.Sobolev.W1p.Truncation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Planar harmonic gradient estimates and weak maximum principle

This module establishes the two planar analytic lemmas for harmonic and `W^{1,2}`-harmonic
functions on bounded open subsets of `EuclideanSpace ℝ (Fin 2)` used to estimate the Dirichlet
correction field in bounded domains:

1. **Planar harmonic gradient bound.** If `u : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on
   `ball x₀ R` (`0 < R`) with `|u x| ≤ M` on `ball x₀ R`, then for every unit vector `ξ`,
   `|fderiv ℝ u x₀ ξ| ≤ (4 / (Real.pi * R)) * M ≤ 2 * M / R`, and hence
   `‖∇ u x₀‖ ≤ (4 / (Real.pi * R)) * M ≤ 2 * M / R`. The proof applies the ball mean-value
   property to the harmonic directional derivative `y ↦ fderiv ℝ u y ξ` on `ball x₀ r`
   (`0 < r < R`), changes variables to `(t, s) ↦ x₀ + t • ξ + s • ξ⊥`, applies Fubini's theorem
   and the 1D fundamental theorem of calculus on each chord `[-√(r² - s²), √(r² - s²)]`, and
   passes `r ↑ R`.
2. **Weak maximum principle with continuous boundary bound.** Let
   `Ω : Opens (EuclideanSpace ℝ (Fin 2))` be bounded, let `u, u_g : W1p volume Ω 2` satisfy
   `u - u_g ∈ w1p0Submodule volume Ω 2` with `W1p.value u_g =ᵐ[volume.restrict Ω] g` for a
   function `g` continuous on `closure Ω`, and let `u` be weakly harmonic on `Ω`. If `0 ≤ M` and
   `g ≤ M` on `frontier Ω`, then `(u - M)⁺ ∈ w1p0Submodule volume Ω 2` and `u ≤ M` a.e. on `Ω`.
   When `|g| ≤ M` on `frontier Ω`, any harmonic representative `h` of `u` satisfies `|h x| ≤ M` and
   `‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier Ω)` for all `x ∈ Ω`.

## Main declarations

* `AntiPlaneShear.harmonic_abs_fderiv_le_of_abs_le`: sharp `(4 / (Real.pi * R)) * M` directional
  derivative bound for planar harmonic functions bounded on `ball x₀ R`.
* `AntiPlaneShear.harmonic_abs_fderiv_le_two_mul_div_of_abs_le`: the `2 * M / R` directional
  derivative bound.
* `AntiPlaneShear.harmonic_norm_gradient_le_of_abs_le`: sharp `(4 / (Real.pi * R)) * M` gradient
  norm bound for planar harmonic functions bounded on `ball x₀ R`.
* `AntiPlaneShear.harmonic_norm_gradient_le_two_mul_div_of_abs_le`: the `2 * M / R` gradient norm
  bound.
* `AntiPlaneShear.harmonic_norm_gradient_le_infDist_of_abs_le`: interior gradient bound
  `‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set _))` for bounded harmonic functions on a
  bounded open planar set `Ω`.
* `AntiPlaneShear.posPartAbove_mem_w1p0Submodule_of_sub_mem`: boundary truncation
  `(u - M)⁺ ∈ W^{1,2}_0(Ω)` when `u - u_g ∈ W^{1,2}_0(Ω)` and `g ≤ M` on `frontier Ω`.
* `AntiPlaneShear.ae_value_le_of_sub_mem_w1p0_of_weaklyHarmonic`: one-sided a.e. weak maximum
  principle for weakly harmonic `W^{1,2}` functions with continuous boundary majorant `g ≤ M`.
* `AntiPlaneShear.harmonicRep_abs_le_of_sub_mem_w1p0`: pointwise `|h x| ≤ M` bound on the harmonic
  representative `h` of a weakly harmonic `W^{1,2}` function with `|g| ≤ M` on `frontier Ω`.
* `AntiPlaneShear.harmonicRep_norm_gradient_le_of_sub_mem_w1p0`: pointwise interior gradient bound
  `‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set _))` for the harmonic representative `h`.
* `AntiPlaneShear.exists_harmonicRep_abs_le_of_sub_mem_w1p0`: existential form producing a
  harmonic representative `h` satisfying both the pointwise value and interior gradient bounds.

## Source correspondence

* Source preprint: Heiner Olbermann, Hidde Schönberger, *Formation of shear bands through discrete
  localized plastic increments*, `arXiv:2609.37584v1` (2026-09-29), Section 6.1, Lemma 6.1
  (estimates `\eqref{eq:corrbound}` on the harmonic Dirichlet corrector `V_y`).

All results in this module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_37584.AntiPlaneShear

open Filter InnerProductSpace MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions Gradient RealInnerProductSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ### Planar harmonic gradient estimate -/

section PlanarGradient

/-- Quarter-turn orthogonal unit vector `(-ξ₁, ξ₀)` in `ℝ²`. -/
private def orthoVec (ξ : Plane) : Plane :=
  WithLp.toLp 2 ![-(ξ 1), ξ 0]

private lemma norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_plane (v w : Plane) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma orthoVec_apply_zero (ξ : Plane) : orthoVec ξ 0 = -(ξ 1) := by
  simp [orthoVec, PiLp.toLp_apply]

private lemma orthoVec_apply_one (ξ : Plane) : orthoVec ξ 1 = ξ 0 := by
  simp [orthoVec, PiLp.toLp_apply]

private lemma norm_sq_add_smul_orthoVec {ξ : Plane} (hξ : ‖ξ‖ = 1) (a b : ℝ) :
    ‖a • ξ + b • orthoVec ξ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hsq : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 := by
    simpa [hξ] using (norm_sq_plane ξ).symm
  rw [norm_sq_plane]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthoVec_apply_zero,
    orthoVec_apply_one]
  linear_combination (a ^ 2 + b ^ 2) * hsq

/-- Orthonormal frame linear isometry equivalence mapping `(e₀, e₁)` to `(ξ, orthoVec ξ)`. -/
private noncomputable def frameEquiv {ξ : Plane} (hξ : ‖ξ‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := x 0 • ξ + x 1 • orthoVec ξ
  invFun y := WithLp.toLp 2 ![⟪y, ξ⟫_ℝ, ⟪y, orthoVec ξ⟫_ℝ]
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, add_smul]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv x := by
    have hsq : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 := by
      simpa [hξ] using (norm_sq_plane ξ).symm
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [inner_plane]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthoVec_apply_zero,
        orthoVec_apply_one]
      linear_combination x 0 * hsq
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [inner_plane]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthoVec_apply_zero,
        orthoVec_apply_one]
      linear_combination x 1 * hsq
  right_inv y := by
    have hsq : (ξ 0) ^ 2 + (ξ 1) ^ 2 = 1 := by
      simpa [hξ] using (norm_sq_plane ξ).symm
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, orthoVec_apply_zero]
      rw [inner_plane, inner_plane]
      simp only [orthoVec_apply_zero, orthoVec_apply_one]
      linear_combination y 0 * hsq
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, orthoVec_apply_one]
      rw [inner_plane, inner_plane]
      simp only [orthoVec_apply_zero, orthoVec_apply_one]
      linear_combination y 1 * hsq
  norm_map' x := by
    change ‖x 0 • ξ + x 1 • orthoVec ξ‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_add_smul_orthoVec hξ, norm_sq_plane]

private lemma frameEquiv_apply {ξ : Plane} (hξ : ‖ξ‖ = 1) (x : Plane) :
    frameEquiv hξ x = x 0 • ξ + x 1 • orthoVec ξ := rfl

/-- Measure-preserving chart `(t, s) ↦ x₀ + t • ξ + s • orthoVec ξ` on `ℝ²`. -/
private noncomputable def planeChart (x₀ : Plane) {ξ : Plane} (hξ : ‖ξ‖ = 1) :
    ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans
      ((frameEquiv hξ).toHomeomorph.toMeasurableEquiv.trans
        (Homeomorph.addLeft x₀).toMeasurableEquiv))

private lemma planeChart_apply (x₀ : Plane) {ξ : Plane} (hξ : ‖ξ‖ = 1) (p : ℝ × ℝ) :
    planeChart x₀ hξ p = x₀ + (p.1 • ξ + p.2 • orthoVec ξ) := by
  simp [planeChart, frameEquiv_apply, MeasurableEquiv.finTwoArrow]

private lemma measurePreserving_planeChart (x₀ : Plane) {ξ : Plane} (hξ : ‖ξ‖ = 1) :
    MeasurePreserving (planeChart x₀ hξ) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h3 : MeasurePreserving (frameEquiv hξ).toHomeomorph.toMeasurableEquiv volume volume :=
    (frameEquiv hξ).measurePreserving
  have h4 : MeasurePreserving (Homeomorph.addLeft x₀).toMeasurableEquiv volume volume :=
    measurePreserving_add_left volume x₀
  exact h4.comp (h3.comp (h2.comp h1))

private lemma mem_preimage_ball_planeChart_iff (x₀ : Plane) {ξ : Plane} (hξ : ‖ξ‖ = 1)
    {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ) :
    p ∈ planeChart x₀ hξ ⁻¹' ball x₀ r ↔ p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := by
  rw [mem_preimage, mem_ball, dist_eq_norm, planeChart_apply, add_sub_cancel_left,
    ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sq_add_smul_orthoVec hξ]

private lemma preimage_ball_planeChart_mem_iff (x₀ : Plane) {ξ : Plane} (hξ : ‖ξ‖ = 1)
    {r : ℝ} (hr : 0 < r) (t s : ℝ) :
    (t, s) ∈ planeChart x₀ hξ ⁻¹' ball x₀ r ↔
      s ∈ Ioo (-r) r ∧ t ∈ Ioo (-√(r ^ 2 - s ^ 2)) (√(r ^ 2 - s ^ 2)) := by
  rw [mem_preimage_ball_planeChart_iff x₀ hξ hr (t, s)]
  constructor
  · intro h
    have hs2 : s ^ 2 < r ^ 2 := by nlinarith [sq_nonneg t]
    have hs_abs : |s| < r := by
      simpa [abs_of_pos hr] using sq_lt_sq.mp hs2
    have hsq_pos : 0 < √(r ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have ht2 : t ^ 2 < √(r ^ 2 - s ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have ht_abs : |t| < √(r ^ 2 - s ^ 2) := by
      simpa [abs_of_pos hsq_pos] using sq_lt_sq.mp ht2
    exact ⟨abs_lt.mp hs_abs, abs_lt.mp ht_abs⟩
  · rintro ⟨hs, ht⟩
    have hs_abs : |s| < |r| := by
      rw [abs_of_pos hr]
      exact abs_lt.mpr hs
    have hs2 : s ^ 2 < r ^ 2 := sq_lt_sq.mpr hs_abs
    have hsq_pos : 0 < √(r ^ 2 - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have ht_abs : |t| < |√(r ^ 2 - s ^ 2)| := by
      rw [abs_of_pos hsq_pos]
      exact abs_lt.mpr ht
    have ht2 : t ^ 2 < r ^ 2 - s ^ 2 := by
      have hsq := sq_lt_sq.mpr ht_abs
      rwa [Real.sq_sqrt (by linarith)] at hsq
    linarith

private lemma volume_real_ball_plane (x₀ : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x₀ r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg, mul_comm]

private lemma setIntegral_ball_plane_bound {u : Plane → ℝ} {x₀ : Plane} {r R M : ℝ}
    (hr0 : 0 < r) (hrR : r < R) (hu : HarmonicOnNhd u (ball x₀ R))
    (hM : ∀ x ∈ ball x₀ R, |u x| ≤ M) {ξ : Plane} (hξ : ‖ξ‖ = 1) :
    ‖∫ y in ball x₀ r, fderiv ℝ u y ξ ∂volume‖ ≤ 4 * M * r := by
  let v : Plane → ℝ := fun y ↦ fderiv ℝ u y ξ
  have hv_harm : HarmonicOnNhd v (ball x₀ R) := hu.fderiv_apply ξ
  have hv_cont : ContinuousOn v (ball x₀ R) := hv_harm.continuousOn
  have hsub : closedBall x₀ r ⊆ ball x₀ R := closedBall_subset_ball hrR
  have hv_int : IntegrableOn v (ball x₀ r) volume :=
    (hv_cont.mono hsub).integrableOn_compact (isCompact_closedBall x₀ r)
      |>.mono_set ball_subset_closedBall
  let e := planeChart x₀ hξ
  have he := measurePreserving_planeChart x₀ hξ
  have hpre_int : Integrable ((e ⁻¹' ball x₀ r).indicator (v ∘ e)) (volume.prod volume) := by
    rw [integrable_indicator_iff (e.measurable measurableSet_ball)]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).mpr hv_int
  have hint_eq : ∫ y in ball x₀ r, v y ∂volume =
      ∫ s, ∫ t, (e ⁻¹' ball x₀ r).indicator (v ∘ e) (t, s) ∂volume ∂volume := by
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding v (ball x₀ r),
      ← integral_indicator (e.measurable measurableSet_ball)]
    exact integral_prod_symm _ hpre_int
  let g : ℝ → ℝ := fun s ↦ ∫ t, (e ⁻¹' ball x₀ r).indicator (v ∘ e) (t, s) ∂volume
  have hg_zero : ∀ s ∉ Ioo (-r) r, g s = 0 := by
    intro s hs
    have hzero : ∀ t, (e ⁻¹' ball x₀ r).indicator (v ∘ e) (t, s) = 0 := fun t ↦ by
      refine indicator_of_notMem ?_ _
      rw [preimage_ball_planeChart_mem_iff x₀ hξ hr0]
      exact fun h ↦ hs h.1
    simp [g, hzero]
  have hg_norm : ∀ s ∈ Ioo (-r) r, ‖g s‖ ≤ 2 * M := by
    intro s hs
    let a : ℝ := √(r ^ 2 - s ^ 2)
    have hs2 : s ^ 2 < r ^ 2 := by
      have habs : |s| < |r| := by
        rw [abs_of_pos hr0]
        exact abs_lt.mpr hs
      exact sq_lt_sq.mpr habs
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hs2)
    have ha_sq : a ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hs2.le)
    have hmem_ball : ∀ t ∈ uIcc (-a) a, e (t, s) ∈ ball x₀ R := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have ht_abs : |t| ≤ |a| := by
        rw [abs_of_pos ha_pos]
        exact abs_le.mpr ht
      have ht2 : t ^ 2 ≤ a ^ 2 := sq_le_sq.mpr ht_abs
      rw [mem_ball, dist_eq_norm, show e (t, s) = planeChart x₀ hξ (t, s) from rfl,
        planeChart_apply, add_sub_cancel_left,
        ← sq_lt_sq₀ (norm_nonneg _) (hr0.trans hrR).le, norm_sq_add_smul_orthoVec hξ]
      have hrR2 : r ^ 2 < R ^ 2 :=
        sq_lt_sq₀ hr0.le (hr0.trans hrR).le |>.mpr hrR
      linarith
    have hderiv : ∀ t ∈ uIcc (-a) a,
        HasDerivAt (fun t' ↦ u (e (t', s))) (v (e (t, s))) t := by
      intro t ht
      have hdiff : DifferentiableAt ℝ u (e (t, s)) :=
        ((hu (e (t, s)) (hmem_ball t ht)).1.differentiableAt (by norm_num))
      have hline : HasDerivAt (fun t' : ℝ ↦ e (t', s)) ξ t := by
        have heq : (fun t' : ℝ ↦ e (t', s)) =
            fun t' : ℝ ↦ (x₀ + s • orthoVec ξ) + t' • ξ := by
          funext t'
          simp only [e, planeChart_apply]
          abel
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const ξ).const_add (x₀ + s • orthoVec ξ)
      exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
    have hint_line : IntervalIntegrable (fun t' ↦ v (e (t', s))) volume (-a) a := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hv_cont.comp (Continuous.continuousOn ?_) (fun t ht ↦ hmem_ball t ht)
      have heq : (fun t' : ℝ ↦ e (t', s)) = fun t' : ℝ ↦ (x₀ + s • orthoVec ξ) + t' • ξ := by
        funext t'
        simp only [e, planeChart_apply]
        abel
      rw [heq]
      fun_prop
    have hg_eq : g s = u (e (a, s)) - u (e (-a, s)) := by
      have hind : (fun t ↦ (e ⁻¹' ball x₀ r).indicator (v ∘ e) (t, s)) =
          (Ioo (-a) a).indicator (fun t ↦ v (e (t, s))) := by
        funext t
        by_cases ht : t ∈ Ioo (-a) a
        · have hmem : (t, s) ∈ e ⁻¹' ball x₀ r :=
            (preimage_ball_planeChart_mem_iff x₀ hξ hr0 t s).mpr ⟨hs, ht⟩
          rw [indicator_of_mem hmem, indicator_of_mem ht]
          rfl
        · have hnot : (t, s) ∉ e ⁻¹' ball x₀ r := by
            rw [preimage_ball_planeChart_mem_iff x₀ hξ hr0 t s]
            exact fun h ↦ ht h.2
          rw [indicator_of_notMem hnot, indicator_of_notMem ht]
      dsimp only [g]
      rw [hind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_line
    have ha_mem : e (a, s) ∈ ball x₀ R :=
      hmem_ball a (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩)
    have hna_mem : e (-a, s) ∈ ball x₀ R :=
      hmem_ball (-a) (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
    rw [hg_eq, Real.norm_eq_abs]
    calc |u (e (a, s)) - u (e (-a, s))|
        ≤ |u (e (a, s))| + |u (e (-a, s))| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM _ ha_mem) (hM _ hna_mem)
      _ = 2 * M := by ring
  rw [hint_eq]
  change ‖∫ s, g s ∂volume‖ ≤ 4 * M * r
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg_zero]
  have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (-r) r)
    measure_Ioo_lt_top hg_norm
  have hvol : volume.real (Ioo (-r) r) = 2 * r := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hvol] at hbound
  linarith

/-- **Planar harmonic directional-derivative bound (sharp `4 / (π R)` constant).**
If `u : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on `ball x₀ R` (`0 < R`) and satisfies
`|u x| ≤ M` on `ball x₀ R`, then `|fderiv ℝ u x₀ ξ| ≤ (4 / (Real.pi * R)) * M` for every unit
vector `ξ`. -/
theorem harmonic_abs_fderiv_le_of_abs_le {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ R, |u x| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    |fderiv ℝ u x₀ ξ| ≤ 4 / (Real.pi * R) * M := by
  have hr_bound : ∀ r, 0 < r → r < R → |fderiv ℝ u x₀ ξ| ≤ 4 / (Real.pi * r) * M := by
    intro r hr0 hrR
    have hmean : ∫ y in ball x₀ r, fderiv ℝ u y ξ ∂volume =
        volume.real (ball x₀ r) * fderiv ℝ u x₀ ξ := by
      have hball := ((hu.fderiv_apply ξ).mono (closedBall_subset_ball hrR)).setIntegral_ball_eq
        (μ := volume)
      simpa [smul_eq_mul] using hball
    have hvol : volume.real (ball x₀ r) = Real.pi * r ^ 2 := volume_real_ball_plane x₀ hr0.le
    have hball_pos : 0 < Real.pi * r ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hr0)
    have hnorm := setIntegral_ball_plane_bound hr0 hrR hu hM hξ
    rw [hmean, hvol, norm_mul, Real.norm_of_nonneg hball_pos.le, Real.norm_eq_abs] at hnorm
    calc |fderiv ℝ u x₀ ξ| = (Real.pi * r ^ 2 * |fderiv ℝ u x₀ ξ|) / (Real.pi * r ^ 2) := by
          field_simp [hball_pos.ne']
      _ ≤ (4 * M * r) / (Real.pi * r ^ 2) := div_le_div_of_nonneg_right hnorm hball_pos.le
      _ = 4 / (Real.pi * r) * M := by
          field_simp [hr0.ne', Real.pi_ne_zero]
  have htend : Tendsto (fun r : ℝ ↦ 4 / (Real.pi * r) * M) (𝓝[<] R)
      (𝓝 (4 / (Real.pi * R) * M)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ 4 / (Real.pi * r) * M) R := by
      refine ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero Real.pi_ne_zero hR.ne')).mul continuousAt_const)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact hr_bound r hr.1 hr.2

/-- **Planar harmonic directional-derivative bound (`2 M / R` constant).**
If `u : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on `ball x₀ R` (`0 < R`) and satisfies
`|u x| ≤ M` on `ball x₀ R`, then `|fderiv ℝ u x₀ ξ| ≤ 2 * M / R` for every unit vector `ξ`. -/
theorem harmonic_abs_fderiv_le_two_mul_div_of_abs_le {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ R, |u x| ≤ M)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    |fderiv ℝ u x₀ ξ| ≤ 2 * M / R := by
  have hM0 : 0 ≤ M := (abs_nonneg (u x₀)).trans (hM x₀ (mem_ball_self hR))
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  refine (harmonic_abs_fderiv_le_of_abs_le hR hu hM hξ).trans ?_
  calc 4 / (Real.pi * R) * M ≤ 4 / (2 * R) * M := by gcongr
    _ = 2 * M / R := by ring

/-- **Planar harmonic gradient bound (sharp `4 / (π R)` constant).**
If `u : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on `ball x₀ R` (`0 < R`) and satisfies
`|u x| ≤ M` on `ball x₀ R`, then `‖∇ u x₀‖ ≤ (4 / (Real.pi * R)) * M`. -/
theorem harmonic_norm_gradient_le_of_abs_le {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ R, |u x| ≤ M) :
    ‖∇ u x₀‖ ≤ 4 / (Real.pi * R) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (u x₀)).trans (hM x₀ (mem_ball_self hR))
  by_cases hg : ∇ u x₀ = 0
  · rw [hg, norm_zero]
    positivity
  · let ξ : Plane := ‖∇ u x₀‖⁻¹ • ∇ u x₀
    have hξ : ‖ξ‖ = 1 := by
      simp [ξ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    have hbound := harmonic_abs_fderiv_le_of_abs_le hR hu hM hξ
    have hfderiv : fderiv ℝ u x₀ ξ = ‖∇ u x₀‖ := by
      rw [← inner_gradient_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
    rw [hfderiv, abs_of_nonneg (norm_nonneg _)] at hbound
    exact hbound

/-- **Planar harmonic gradient bound (`2 M / R` constant).**
If `u : EuclideanSpace ℝ (Fin 2) → ℝ` is harmonic on `ball x₀ R` (`0 < R`) and satisfies
`|u x| ≤ M` on `ball x₀ R`, then `‖∇ u x₀‖ ≤ 2 * M / R`. -/
theorem harmonic_norm_gradient_le_two_mul_div_of_abs_le {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ R, |u x| ≤ M) :
    ‖∇ u x₀‖ ≤ 2 * M / R := by
  have hM0 : 0 ≤ M := (abs_nonneg (u x₀)).trans (hM x₀ (mem_ball_self hR))
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  refine (harmonic_norm_gradient_le_of_abs_le hR hu hM).trans ?_
  calc 4 / (Real.pi * R) * M ≤ 4 / (2 * R) * M := by gcongr
    _ = 2 * M / R := by ring

/-- Interior ball contained in a bounded open set `Ω` with radius `infDist x (frontier Ω)`. -/
private lemma infDist_frontier_pos_and_ball_subset {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {x : Plane} (hx : x ∈ (Ω : Set Plane)) :
    0 < Metric.infDist x (frontier (Ω : Set Plane)) ∧
      ball x (Metric.infDist x (frontier (Ω : Set Plane))) ⊆ (Ω : Set Plane) := by
  have hne_univ : (Ω : Set Plane) ≠ univ := by
    intro huniv
    obtain ⟨R, hR⟩ := (huniv ▸ hΩ).subset_ball (0 : Plane)
    let z : Plane := WithLp.toLp 2 ![|R| + 1, 0]
    have hz : z ∈ ball (0 : Plane) R := hR (mem_univ z)
    rw [mem_ball_zero_iff] at hz
    have hzn : ‖z‖ = |R| + 1 := by
      have hsq : ‖z‖ ^ 2 = (|R| + 1) ^ 2 := by
        rw [norm_sq_plane]
        simp [z]
      exact (sq_eq_sq₀ (norm_nonneg z) (by positivity)).mp hsq
    rw [hzn] at hz
    linarith [le_abs_self R]
  have hfr_ne : (frontier (Ω : Set Plane)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨x, hx⟩, hne_univ⟩
  have hx_not_cl : x ∉ closure (frontier (Ω : Set Plane)) := by
    rw [isClosed_frontier.closure_eq]
    intro h
    exact h.2 (Ω.isOpen.interior_eq.symm ▸ hx)
  have hr_pos : 0 < Metric.infDist x (frontier (Ω : Set Plane)) :=
    (Metric.infDist_pos_iff_notMem_closure hfr_ne).mp hx_not_cl
  refine ⟨hr_pos, ?_⟩
  have hconv : IsPreconnected (ball x (Metric.infDist x (frontier (Ω : Set Plane)))) :=
    (convex_ball x _).isPreconnected
  have hsub : ball x (Metric.infDist x (frontier (Ω : Set Plane))) ⊆
      (Ω : Set Plane) ∪ (closure (Ω : Set Plane))ᶜ := by
    intro y hy
    have hnot : y ∉ frontier (Ω : Set Plane) :=
      disjoint_left.mp Metric.disjoint_ball_infDist hy
    by_cases hycl : y ∈ closure (Ω : Set Plane)
    · left
      by_contra hyO
      exact hnot ⟨hycl, by rwa [Ω.isOpen.interior_eq]⟩
    · exact Or.inr hycl
  exact hconv.subset_left_of_subset_union Ω.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff.mpr subset_closure) hsub ⟨x, mem_ball_self hr_pos, hx⟩

/-- **Planar harmonic interior gradient bound by boundary distance.**
If `Ω ⊆ EuclideanSpace ℝ (Fin 2)` is a bounded open set and `h` is harmonic on `Ω` with
`∀ y ∈ Ω, |h y| ≤ M`, then `‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set _))` for all
`x ∈ Ω`. -/
theorem harmonic_norm_gradient_le_infDist_of_abs_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : HarmonicOnNhd h (Ω : Set _))
    {M : ℝ} (hM : ∀ y ∈ (Ω : Set _), |h y| ≤ M)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set _)) :
    ‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨hr, hball⟩ := infDist_frontier_pos_and_ball_subset hΩ hx
  exact harmonic_norm_gradient_le_two_mul_div_of_abs_le hr (hh.mono hball)
    (fun y hy ↦ hM y (hball hy))

end PlanarGradient

/-! ### Weak maximum principle for `W^{1,2}` harmonic functions -/

section WeakMaximumPrinciple

open TauCeti

/-- **Boundary truncation membership.** If `Ω ⊆ ℝ²` is bounded, `u - u_g ∈ W^{1,2}_0(Ω)` where
`u_g` agrees a.e. on `Ω` with a function `g` continuous on `closure Ω` and bounded above by
`M ≥ 0` on `frontier Ω`, then `(u - M)⁺ ∈ W^{1,2}_0(Ω)`. -/
theorem posPartAbove_mem_w1p0Submodule_of_sub_mem {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), g x ≤ M) :
    W1p.posPartAbove (by norm_num) hM u ∈ w1p0Submodule volume Ω 2 := by
  let S : Set (W1p volume Ω 2) :=
    {w | W1p.posPartAbove (by norm_num) hM (u_g + w) ∈ w1p0Submodule volume Ω 2}
  have hS_closed : IsClosed S :=
    (w1p0Submodule volume Ω 2).isClosed.preimage
      ((W1p.continuous_posPartAbove (by norm_num) hM).comp (continuous_const.add continuous_id))
  have hS_test : ∀ φ : 𝓓(Ω, ℝ), W1p.ofTestFunctionₗ volume Ω 2 φ ∈ S := by
    intro φ
    change W1p.posPartAbove (by norm_num) hM (u_g + W1p.ofTestFunctionₗ volume Ω 2 φ) ∈
      w1p0Submodule volume Ω 2
    let g_trunc : Plane → ℝ := fun x ↦ max (g x + φ x - M) 0
    have hg_cont : ContinuousOn g_trunc (closure (Ω : Set Plane)) :=
      ((hg.add φ.contDiff.continuous.continuousOn).sub continuousOn_const).sup continuousOn_const
    have hg_zero : ∀ x ∈ frontier (Ω : Set Plane), g_trunc x = 0 := by
      intro x hx
      have hx_not : x ∉ (Ω : Set Plane) := by
        simpa [Ω.isOpen.interior_eq] using hx.2
      have hφx : φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx_not (φ.tsupport_subset hmem)
      simp [g_trunc, hφx, sub_nonpos.mpr (hgM x hx)]
    have hae : (W1p.value (W1p.posPartAbove (by norm_num) hM
        (u_g + W1p.ofTestFunctionₗ volume Ω 2 φ)) : Plane → ℝ) =ᵐ[volume.restrict Ω] g_trunc := by
      filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM
          (u_g + W1p.ofTestFunctionₗ volume Ω 2 φ),
        W1p.value_add_ae u_g (W1p.ofTestFunctionₗ volume Ω 2 φ), hu_g,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ]
        with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    exact W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hΩ hg_cont hg_zero hae
  have hsub_mem : u - u_g ∈ S := by
    have hcl : closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) ⊆ S :=
      closure_minimal (by rintro _ ⟨φ, rfl⟩; exact hS_test φ) hS_closed
    rw [← coe_w1p0Submodule] at hcl
    exact hcl hub
  simpa [S, add_sub_cancel] using hsub_mem

/-- **One-sided weak maximum principle for `W^{1,2}` harmonic functions.**
If `Ω ⊆ ℝ²` is bounded, `u - u_g ∈ W^{1,2}_0(Ω)` with `W1p.value u_g =ᵐ[volume.restrict Ω] g` for
a function `g` continuous on `closure Ω` and bounded above by `M ≥ 0` on `frontier Ω`, and `u`
is weakly harmonic on `Ω`, then `W1p.value u ≤ M` almost everywhere on `Ω`. -/
theorem ae_value_le_of_sub_mem_w1p0_of_weaklyHarmonic {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), g x ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value u x ≤ M := by
  obtain ⟨hcoeff, hcoer⟩ := PDE.exists_isCoercive_laplacian_of_isBounded hΩ
  obtain ⟨C, hC, hlower⟩ := hcoer
  have hu_test : ∀ φ : 𝓓(Ω, ℝ),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ x ∂volume := by
    intro φ
    rw [PDE.energyFormH1_one_zero_zero_eq_inner, hu φ]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Plane))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hu_w1p0 : ∀ v : W1p0 volume Ω 2,
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : W1p volume Ω 2) = 0 := by
    have hiff := (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (ι := Fin 2)
      hcoeff 0 u).mpr hu_test
    intro v
    rw [hiff v]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set Plane))] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hbound := posPartAbove_mem_w1p0Submodule_of_sub_mem hΩ hg hu_g hub hM hgM
  refine PDE.value_le_of_energyFormH1_nonpos (ι := Fin 2) hcoeff (.of_forall fun _ ↦ le_rfl)
    hM hbound hC (fun w ↦ ?_) (fun v _ ↦ (hu_w1p0 v).le)
  calc C * ‖w‖ ^ 2 = C * ‖w‖ * ‖w‖ := by ring
    _ ≤ PDE.energyFormH1L0 hcoeff w w := hlower w
    _ = PDE.energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2) :=
        PDE.energyFormH1L0_apply hcoeff w w

/-- **Two-sided a.e. weak maximum principle for `W^{1,2}` harmonic functions.**
Under the boundary condition `u - u_g ∈ W^{1,2}_0(Ω)` with `g` continuous on `closure Ω` and
`|g| ≤ M` on `frontier Ω` (`0 ≤ M`), a weakly harmonic function `u` satisfies `|W1p.value u| ≤ M`
almost everywhere on `Ω`. -/
theorem ae_abs_value_le_of_sub_mem_w1p0_of_weaklyHarmonic
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), |g x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x| ≤ M := by
  have hupper : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), W1p.value u x ≤ M :=
    ae_value_le_of_sub_mem_w1p0_of_weaklyHarmonic hΩ hg hu_g hub hu hM
      fun x hx ↦ (le_abs_self _).trans (hgM x hx)
  have hneg_ug : (W1p.value (-u_g) : Plane → ℝ) =ᵐ[volume.restrict Ω] -g := by
    filter_upwards [W1p.value_neg_ae u_g, hu_g] with x h1 h2
    rw [h1, Pi.neg_apply, h2, Pi.neg_apply]
  have hneg_sub : -u - -u_g ∈ w1p0Submodule volume Ω 2 := by
    have h := (w1p0Submodule volume Ω 2).neg_mem hub
    simpa [sub_eq_add_neg, neg_add, add_comm] using h
  have hneg_harm : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient (-u), W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0 := by
    intro φ
    rw [W1p.gradient_neg, inner_neg_left, hu φ, neg_zero]
  have hlower : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), W1p.value (-u) x ≤ M :=
    ae_value_le_of_sub_mem_w1p0_of_weaklyHarmonic hΩ hg.neg hneg_ug hneg_sub hneg_harm hM
      fun x hx ↦ (neg_le_abs _).trans (hgM x hx)
  filter_upwards [hupper, hlower, W1p.value_neg_ae u] with x hx_up hx_lo hx_neg
  rw [hx_neg, Pi.neg_apply] at hx_lo
  exact abs_le.mpr ⟨by linarith, hx_up⟩

/-- **Pointwise weak maximum principle for the harmonic representative.**
If `Ω ⊆ ℝ²` is bounded, `u - u_g ∈ W^{1,2}_0(Ω)` with `W1p.value u_g =ᵐ[volume.restrict Ω] g`
for `g` continuous on `closure Ω` and `|g| ≤ M` on `frontier Ω` (`0 ≤ M`), `u` is weakly
harmonic on `Ω`, and `h` is a harmonic representative of `u` on `Ω`, then `|h x| ≤ M` for all
`x ∈ Ω`. -/
theorem harmonicRep_abs_le_of_sub_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), |g x| ≤ M)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : HarmonicOnNhd h (Ω : Set _))
    (huh : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] h) :
    ∀ x ∈ (Ω : Set _), |h x| ≤ M := by
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set Plane), |h x| ≤ M := by
    filter_upwards [ae_abs_value_le_of_sub_mem_w1p0_of_weaklyHarmonic hΩ hg hu_g hub hu hM hgM,
      huh] with x hx hxu
    rwa [← hxu]
  let U : Set Plane := (Ω : Set Plane) ∩ (fun x ↦ |h x|) ⁻¹' Ioi M
  have hU_open : IsOpen U :=
    (hh.contDiffOn.continuousOn.abs).isOpen_inter_preimage Ω.isOpen isOpen_Ioi
  have hU_null : volume U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hae] with x hx hxU
    exact (not_lt_of_ge (hx hxU.1)) hxU.2
  have hU_empty : U = ∅ := (hU_open.measure_eq_zero_iff volume).mp hU_null
  intro x hx
  by_contra hgt
  have hxU : x ∈ U := ⟨hx, lt_of_not_ge hgt⟩
  rw [hU_empty] at hxU
  exact hxU

/-- **Interior gradient bound for the harmonic representative.**
Under the hypotheses of `AntiPlaneShear.harmonicRep_abs_le_of_sub_mem_w1p0`, any harmonic
representative `h` of `u` satisfies `‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set _))`
for all `x ∈ Ω`. -/
theorem harmonicRep_norm_gradient_le_of_sub_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), |g x| ≤ M)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : HarmonicOnNhd h (Ω : Set _))
    (huh : (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] h) :
    ∀ x ∈ (Ω : Set _),
      ‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  fun _ hx ↦ harmonic_norm_gradient_le_infDist_of_abs_le hΩ hh
    (harmonicRep_abs_le_of_sub_mem_w1p0 hΩ hg hu_g hub hu hM hgM hh huh) hx

/-- **Existence of bounded harmonic representative with interior gradient bound.**
Given a bounded planar open set `Ω` and a weakly harmonic `u ∈ W^{1,2}(Ω)` with
`u - u_g ∈ W^{1,2}_0(Ω)` for `u_g = g` a.e. on `Ω` where `g` is continuous on `closure Ω` and
`|g| ≤ M` on `frontier Ω` (`0 ≤ M`), there exists a harmonic function `h` on `Ω` agreeing a.e.
with `W1p.value u` such that `|h x| ≤ M` and
`‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set _))` for all `x ∈ Ω`. -/
theorem exists_harmonicRep_abs_le_of_sub_mem_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {u u_g : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set _)))
    (hu_g : (W1p.value u_g : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] g)
    (hub : u - u_g ∈ w1p0Submodule volume Ω 2)
    (hu : ∀ φ : 𝓓(Ω, ℝ),
      ⟪W1p.gradient u, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x ∈ frontier (Ω : Set _), |g x| ≤ M) :
    ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, HarmonicOnNhd h (Ω : Set _) ∧
      (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω] h ∧
      (∀ x ∈ (Ω : Set _), |h x| ≤ M) ∧
      (∀ x ∈ (Ω : Set _),
        ‖∇ h x‖ ≤ 2 * M / Metric.infDist x (frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))))) := by
  have hu_e : ∀ φ : 𝓓(Ω, ℝ),
      PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := fun φ ↦ by
    rw [PDE.energyFormH1_one_zero_zero_eq_inner, hu φ]
  obtain ⟨h, hh, huh⟩ := PDE.exists_harmonicOnNhd_ae_eq_of_forall_energyFormH1_eq_zero hu_e
  exact ⟨h, hh, huh,
    harmonicRep_abs_le_of_sub_mem_w1p0 hΩ hg hu_g hub hu hM hgM hh huh,
    harmonicRep_norm_gradient_le_of_sub_mem_w1p0 hΩ hg hu_g hub hu hM hgM hh huh⟩

end WeakMaximumPrinciple

end Papers.arxiv_2609_37584.AntiPlaneShear
