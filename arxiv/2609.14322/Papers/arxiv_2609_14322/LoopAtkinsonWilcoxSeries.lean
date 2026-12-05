module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan K. Zhogolev, Mikhail Y. Petrov,
   Aleksandr O. Makarenko, Mikhail Lapine, Alexey A. Shcherbakov, "Efficient calculation of
   inductive coupling for arrays of wire ring resonators", arXiv:2609.14322 (v1),
   https://arxiv.org/abs/2609.14322. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14322.Defs
public import Papers.arxiv_2609_14322.SphericalAtkinsonWilcox

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2609_14322.LoopInductanceFormulas
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Constructive Atkinson–Wilcox Series and Eq. (13) Recurrence for Bounded Loops

Constructs the smooth outgoing Atkinson–Wilcox expansion
`L₁₂(R, ϑ, φ) = exp(ikR) ∑ L_n(ϑ, φ) / (kR)^n` on `R > 2 * R_b` for arbitrary bounded `C¹` wire
loops (`eq:L_ansatz`), proves termwise angular Laplacian convergence via Cauchy integral
representations, and instantiates `helmholtz_atkinsonWilcox_recurrence` to establish the full
Atkinson–Wilcox forward recurrence `eq:Ln_recurrence` (`main.tex:167-180`).

## Main declarations

* `Papers.arxiv_2609_14322.exists_atkinsonWilcox_series_mutualInductanceLoops`: constructive
  outgoing series with `C^∞` angular coefficients `L_n` satisfying `L 0 = 0`, `HasSum` on
  `R > 2 * R_b`, and the forward recurrence `eq:Ln_recurrence` for `1 ≤ n` (`Real.sin ϑ ≠ 0`).

## Source correspondence

* `main.tex` (`arXiv:2609.14322v1`):
  Sec. 3 (`main.tex:167-180`), `eq:L_ansatz`, and `eq:Ln_recurrence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_14322

open Complex Filter Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff InnerProductSpace

private abbrev LoopInterval : Type := Set.Icc (0 : ℝ) (2 * Real.pi)
private abbrev LoopSquare : Type := LoopInterval × LoopInterval

private def loopIntervalMeasure : Measure LoopInterval :=
  (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).comap (↑)

private def loopSquareMeasure : Measure LoopSquare :=
  loopIntervalMeasure.prod loopIntervalMeasure

private lemma loopIntervalMeasure_map :
    Measure.map ((↑) : LoopInterval → ℝ) loopIntervalMeasure =
      volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
  rw [loopIntervalMeasure, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_restrict measurableSet_Icc, inter_self]

private instance instIsFiniteMeasureLoopInterval : IsFiniteMeasure loopIntervalMeasure := by
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := ((↑) : LoopInterval → ℝ)),
    ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, loopIntervalMeasure_map,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance instIsFiniteMeasureLoopSquare : IsFiniteMeasure loopSquareMeasure :=
  Measure.prod.instIsFiniteMeasure _ _

private lemma integral_loopInterval_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    (∫ p : LoopInterval, f p.1 ∂loopIntervalMeasure) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
  have h := hemb.integral_map (μ := loopIntervalMeasure) f
  rw [loopIntervalMeasure_map] at h
  rw [intervalIntegral.integral_of_le (by positivity),
    MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
  exact h.symm

private lemma cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((2 : ℂ)⁻¹)).re ∧ z ^ ((2 : ℂ)⁻¹) ≠ 0 ∧ z ^ ((2 : ℂ)⁻¹) + 1 ≠ 0 := by
  have hre : 0 < (z ^ ((2 : ℂ)⁻¹)).re := by
    rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal_re]
    refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)) _) ?_
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg z],
      by linarith [(Complex.arg_le_pi z).lt_of_ne (Complex.slitPlane_arg_ne_pi hz)]⟩
  refine ⟨hre, fun h ↦ by simp [h] at hre, fun h ↦ ?_⟩
  have h1 : (z ^ ((2 : ℂ)⁻¹) + 1).re = 0 := by simp [h]
  linarith [show (z ^ ((2 : ℂ)⁻¹) + 1).re = (z ^ ((2 : ℂ)⁻¹)).re + 1 by simp]

private def awQ (u dr : Euclid3) (w : ℂ) : ℂ :=
  1 + ((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) * w + ((‖dr‖ ^ 2 : ℝ) : ℂ) * w ^ 2

private lemma awQ_mem_slitPlane {u dr : Euclid3} (hu : ‖u‖ = 1) {w : ℂ}
    (hw : ‖dr‖ * ‖w‖ < 1) : awQ u dr w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (awQ u dr w).im = 0
  · refine Or.inl ?_
    have him' : 2 * w.im * (⟪u, dr⟫_ℝ + ‖dr‖ ^ 2 * w.re) = 0 := by
      have h := him
      simp only [awQ, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, sq] at h
      linarith
    have hre' : (awQ u dr w).re =
        1 + 2 * ⟪u, dr⟫_ℝ * w.re + ‖dr‖ ^ 2 * (w.re ^ 2 - w.im ^ 2) := by
      simp only [awQ, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, sq]
    rcases mul_eq_zero.mp him' with hm | hm
    · have hwim : w.im = 0 := by linarith
      have hin : -(‖dr‖ * |w.re|) ≤ ⟪u, dr⟫_ℝ * w.re := by
        have h1 : |⟪u, dr⟫_ℝ * w.re| ≤ ‖dr‖ * |w.re| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [hu] using abs_real_inner_le_norm u dr)
            (abs_nonneg _)
        exact (abs_le.mp h1).1
      have hlt : ‖dr‖ * |w.re| < 1 :=
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (norm_nonneg dr)).trans_lt hw
      have hsq : (1 - ‖dr‖ * |w.re|) ^ 2 > 0 := sq_pos_of_pos (sub_pos.mpr hlt)
      rw [hre', hwim, zero_pow two_ne_zero, sub_zero]
      nlinarith [sq_abs w.re]
    · have hb : ⟪u, dr⟫_ℝ = -(‖dr‖ ^ 2 * w.re) := by linarith
      have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hre', hb]
      calc 1 + 2 * -(‖dr‖ ^ 2 * w.re) * w.re + ‖dr‖ ^ 2 * (w.re ^ 2 - w.im ^ 2)
          = 1 - (‖dr‖ * ‖w‖) ^ 2 := by rw [mul_pow, hn]; ring
        _ > 0 := by nlinarith [mul_nonneg (norm_nonneg dr) (norm_nonneg w)]
  · exact Or.inr him

private def awKernel (u y₁ y₂ : Euclid3) (k : ℝ) (w : ℂ) : ℂ :=
  let dr := y₂ - y₁
  let S := (awQ u dr w) ^ ((2 : ℂ)⁻¹)
  w * Complex.exp (Complex.I * (k : ℂ) *
    (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + ((‖dr‖ ^ 2 : ℝ) : ℂ) * w) / (S + 1)) / S

private def awKernelDeriv (u y₁ y₂ : Euclid3) (k : ℝ) (w : ℂ) : ℂ :=
  let dr := y₂ - y₁
  let Q := awQ u dr w
  let S := Q ^ ((2 : ℂ)⁻¹)
  let Q' := ((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + 2 * ((‖dr‖ ^ 2 : ℝ) : ℂ) * w
  let S' := (2 : ℂ)⁻¹ * Q ^ ((2 : ℂ)⁻¹ - 1) * Q'
  let N := Complex.I * (k : ℂ) * (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + ((‖dr‖ ^ 2 : ℝ) : ℂ) * w)
  let N' := Complex.I * (k : ℂ) * ((‖dr‖ ^ 2 : ℝ) : ℂ)
  let A := N / (S + 1)
  let A' := (N' * (S + 1) - N * S') / (S + 1) ^ 2
  let E := Complex.exp A
  ((E + w * (E * A')) * S - (w * E) * S') / S ^ 2

private lemma hasDerivAt_awKernel {u y₁ y₂ : Euclid3} {k : ℝ} {w : ℂ}
    (hw : awQ u (y₂ - y₁) w ∈ Complex.slitPlane) :
    HasDerivAt (awKernel u y₁ y₂ k) (awKernelDeriv u y₁ y₂ k w) w := by
  have hS := cpow_half_re_pos hw
  have hQ : HasDerivAt (awQ u (y₂ - y₁))
      (((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ) + 2 * ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * w) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 + ((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ) * z +
        ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * z ^ 2)
        (0 + ((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ) * 1 +
          ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * (((2 : ℕ) : ℂ) * w ^ (2 - 1))) w :=
      ((hasDerivAt_const w (1 : ℂ)).add
        ((hasDerivAt_id' w).const_mul ((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ))).add
        ((hasDerivAt_pow 2 w).const_mul ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hSd := hQ.cpow_const (c := ((2 : ℂ)⁻¹)) hw
  have hN : HasDerivAt (fun z ↦ Complex.I * (k : ℂ) *
      (((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ) + ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * z))
      (Complex.I * (k : ℂ) * ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ)) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ Complex.I * (k : ℂ) *
        (((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ) + ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * z))
        (Complex.I * (k : ℂ) * (0 + ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ) * 1)) w :=
      ((hasDerivAt_const w (((2 * ⟪u, y₂ - y₁⟫_ℝ : ℝ) : ℂ))).add
        ((hasDerivAt_id' w).const_mul ((‖y₂ - y₁‖ ^ 2 : ℝ) : ℂ))).const_mul (Complex.I * (k : ℂ))
    refine h1.congr_deriv ?_
    ring
  have hA := hN.div (hSd.add (hasDerivAt_const w 1)) hS.2.2
  have hE := hA.cexp
  have hnum := (hasDerivAt_id' w).mul hE
  exact (hnum.div hSd hS.2.1).congr_deriv (by dsimp [awKernelDeriv]; ring)

private lemma awKernel_of_real {k R ϑ φ : ℝ} (hR : 0 < R) {y₁ y₂ : Euclid3}
    (hdr : ‖y₂ - y₁‖ < R) :
    Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        awKernel (sphericalUnitVec ϑ φ) y₁ y₂ k (R : ℂ)⁻¹ =
      helmholtzGreen k ‖sphericalVec R ϑ φ + (y₂ - y₁)‖ := by
  let u := sphericalUnitVec ϑ φ
  let dr := y₂ - y₁
  let qR : ℝ := 1 + 2 * ⟪u, dr⟫_ℝ * R⁻¹ + ‖dr‖ ^ 2 * R⁻¹ ^ 2
  have hnorm_sq : ‖sphericalVec R ϑ φ + dr‖ ^ 2 = R ^ 2 * qR := by
    rw [sphericalVec_def, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hR.le,
      norm_sphericalUnitVec, mul_one, real_inner_smul_left]
    dsimp [qR]; field_simp [hR.ne']; ring
  have hnorm_pos : 0 < ‖sphericalVec R ϑ φ + dr‖ := by
    have h1 : R - ‖dr‖ ≤ ‖sphericalVec R ϑ φ + dr‖ := by
      have := norm_sub_le (sphericalVec R ϑ φ + dr) dr
      simpa [norm_sphericalVec, abs_of_pos hR] using this
    linarith
  have hqR_pos : 0 < qR := by
    have h : 0 < R ^ 2 * qR := hnorm_sq ▸ sq_pos_of_pos hnorm_pos
    exact pos_of_mul_pos_right h (sq_nonneg R)
  have hQ_eq : awQ u dr (R : ℂ)⁻¹ = (qR : ℂ) := by
    simp only [awQ, qR]; push_cast; ring
  have hS_eq : (awQ u dr (R : ℂ)⁻¹) ^ ((2 : ℂ)⁻¹) = (Real.sqrt qR : ℂ) := by
    rw [hQ_eq, Real.sqrt_eq_rpow, show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hqR_pos.le]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt qR := Real.sqrt_pos.mpr hqR_pos
  have hnorm_eq : ‖sphericalVec R ϑ φ + dr‖ = R * Real.sqrt qR := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hS_sq : Real.sqrt qR ^ 2 = qR := Real.sq_sqrt hqR_pos.le
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hexp_real : R + (2 * ⟪u, dr⟫_ℝ + ‖dr‖ ^ 2 * R⁻¹) / (Real.sqrt qR + 1) =
      ‖sphericalVec R ϑ φ + dr‖ := by
    have hsp : Real.sqrt qR + 1 ≠ 0 := by positivity
    rw [hnorm_eq]
    symm
    refine sub_eq_zero.mp ?_
    field_simp [hsp, hR.ne']
    have hq_alg : R ^ 2 * qR = R ^ 2 + 2 * ⟪u, dr⟫_ℝ * R + ‖dr‖ ^ 2 := by
      dsimp [qR]; field_simp [hR.ne']
    nlinarith [hS_sq, hq_alg]
  have hexp_arg : (R : ℂ) + (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + ((‖dr‖ ^ 2 : ℝ) : ℂ) * (R : ℂ)⁻¹) /
      ((Real.sqrt qR : ℂ) + 1) = ((‖sphericalVec R ϑ φ + dr‖ : ℝ) : ℂ) := by
    exact_mod_cast hexp_real
  have hsC : (Real.sqrt qR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  simp only [awKernel, helmholtzGreen_def]
  change Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
      ((R : ℂ)⁻¹ * Complex.exp (Complex.I * (k : ℂ) *
        (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + ((‖dr‖ ^ 2 : ℝ) : ℂ) * (R : ℂ)⁻¹) /
        ((awQ u dr (R : ℂ)⁻¹) ^ ((2 : ℂ)⁻¹) + 1)) /
        (awQ u dr (R : ℂ)⁻¹) ^ ((2 : ℂ)⁻¹)) = _
  rw [hS_eq, mul_div_assoc', mul_left_comm (Complex.exp _), ← Complex.exp_add]
  have harg : Complex.I * (k : ℂ) * (R : ℂ) + Complex.I * (k : ℂ) *
      (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) + ((‖dr‖ ^ 2 : ℝ) : ℂ) * (R : ℂ)⁻¹) / ((Real.sqrt qR : ℂ) + 1) =
      Complex.I * (k : ℂ) * ((‖sphericalVec R ϑ φ + dr‖ : ℝ) : ℂ) := by
    calc _ = Complex.I * (k : ℂ) * ((R : ℂ) + (((2 * ⟪u, dr⟫_ℝ : ℝ) : ℂ) +
          ((‖dr‖ ^ 2 : ℝ) : ℂ) * (R : ℂ)⁻¹) / ((Real.sqrt qR : ℂ) + 1)) := by ring
      _ = _ := by rw [hexp_arg]
  rw [harg, hnorm_eq]; push_cast; field_simp [hsC, hRC]

private lemma deriv_fst_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × ℝ → E} (hG : ContDiff ℝ 1 G) (x s : ℝ) :
    deriv (fun y : ℝ ↦ G (y, s)) x = fderiv ℝ G (x, s) (1, 0) := by
  have hfd := (hG.differentiable one_ne_zero (x, s)).hasFDerivAt
  have hsl := (hfd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))).hasDerivAt
  simpa [Function.comp_def] using hsl.deriv

private lemma intervalIntegral_deriv_mul_contDiff {r₀ : ℝ} {H : ℝ → ℂ → ℂ}
    (hH_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) (Set.univ ×ˢ Metric.ball 0 r₀))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < r₀)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x₀ : ℝ) :
    deriv (fun x : ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s * H x (circleMap 0 ρ s)) x₀ =
      (∫ s in (0 : ℝ)..(2 * Real.pi),
        ψ s * deriv (fun x : ℝ ↦ H x (circleMap 0 ρ s)) x₀) ∧
    iteratedDeriv 2 (fun x : ℝ ↦
        ∫ s in (0 : ℝ)..(2 * Real.pi), ψ s * H x (circleMap 0 ρ s)) x₀ =
      ∫ s in (0 : ℝ)..(2 * Real.pi),
        ψ s * iteratedDeriv 2 (fun x : ℝ ↦ H x (circleMap 0 ρ s)) x₀ := by
  have hcmap : ContDiff ℝ ∞ (fun s : ℝ ↦ circleMap 0 ρ s) := by
    rw [show (fun s : ℝ ↦ circleMap 0 ρ s) = fun s : ℝ ↦
        (ρ : ℂ) * Complex.exp (Complex.ofRealCLM s * Complex.I) from
      funext fun s ↦ by simp [circleMap]]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hmem : ∀ s : ℝ, circleMap 0 ρ s ∈ Metric.ball (0 : ℂ) r₀ := fun s ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]
    exact hρ_lt
  have hH_comp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ H q.1 (circleMap 0 ρ q.2)) :=
    contDiffOn_univ.mp (hH_smooth.comp (contDiff_fst.prodMk (hcmap.comp contDiff_snd)).contDiffOn
      fun q _ ↦ ⟨Set.mem_univ _, hmem q.2⟩)
  let G : ℝ × ℝ → ℂ := fun q ↦ ψ q.2 * H q.1 (circleMap 0 ρ q.2)
  have hG_cd : ContDiff ℝ ∞ G := (hψ.comp contDiff_snd).mul hH_comp
  have hG1_cd : ContDiff ℝ 1 G := hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hG_fd : ∀ x s : ℝ, fderiv ℝ G (x, s) (1, 0) =
      ψ s * deriv (fun y : ℝ ↦ H y (circleMap 0 ρ s)) x := fun x s ↦ by
    have heq : (fun y : ℝ ↦ G (y, s)) = fun y : ℝ ↦ ψ s * H y (circleMap 0 ρ s) := rfl
    rw [← deriv_fst_of_contDiff hG1_cd x s, heq, deriv_const_mul_field]
  have hd1 : ∀ x : ℝ, deriv (fun y : ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), G (y, s)) x =
      ∫ s in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (x, s) (1, 0) := fun x ↦
    (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      hG1_cd.contDiffOn (Set.subset_univ _)).2.deriv
  refine ⟨(hd1 x₀).trans (intervalIntegral.integral_congr fun s _ ↦ hG_fd x₀ s), ?_⟩
  let G₁ : ℝ × ℝ → ℂ := fun q ↦ fderiv ℝ G q (1, 0)
  have hG₂_cd : ContDiff ℝ 2 G := hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hG₁_cd : ContDiff ℝ 1 G₁ :=
    ((hG₂_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
  have hd2 := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hG₁_cd.contDiffOn (Set.subset_univ _) (x₀ := x₀)
    (a := 0) (b := 2 * Real.pi)).2.deriv
  have hG₁_fd : ∀ s : ℝ, fderiv ℝ G₁ (x₀, s) (1, 0) =
      ψ s * iteratedDeriv 2 (fun y : ℝ ↦ H y (circleMap 0 ρ s)) x₀ := fun s ↦ by
    have hfun : (fun y : ℝ ↦ G₁ (y, s)) = fun y : ℝ ↦
        ψ s * deriv (fun z : ℝ ↦ H z (circleMap 0 ρ s)) y :=
      funext fun y ↦ hG_fd y s
    rw [← deriv_fst_of_contDiff hG₁_cd x₀ s, hfun, deriv_const_mul_field,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hder_eq : deriv (fun y : ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), G (y, s)) =
      fun x : ℝ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), G₁ (x, s) := funext hd1
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder_eq, hd2]
  exact intervalIntegral.integral_congr fun s _ ↦ hG₁_fd s

private lemma cauchy_param_deriv_hasSum {r₀ : ℝ} (hr₀ : 0 < r₀) {H : ℝ → ℂ → ℂ}
    (hH_smooth : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ H q.1 q.2) (Set.univ ×ˢ Metric.ball 0 r₀))
    (hH_holo : ∀ x : ℝ, DifferentiableOn ℂ (H x) (Metric.ball 0 r₀))
    (hH0 : ∀ x : ℝ, H x 0 = 0)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) r₀) (x₀ : ℝ) :
    HasSum (fun n : ℕ ↦ deriv (fun x : ℝ ↦ ((n + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (n + 1) (H x) 0 * w₀ ^ (n + 1)) x₀)
      (deriv (fun x : ℝ ↦ H x w₀) x₀) ∧
    HasSum (fun n : ℕ ↦ iteratedDeriv 2 (fun x : ℝ ↦ ((n + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (n + 1) (H x) 0 * w₀ ^ (n + 1)) x₀)
      (iteratedDeriv 2 (fun x : ℝ ↦ H x w₀) x₀) := by
  let ρ : ℝ := (‖w₀‖ + r₀) / 2
  have hw₀_lt : ‖w₀‖ < r₀ := by simpa using Metric.mem_ball.mp hw₀
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg w₀]
  have hw₀_lt_ρ : ‖w₀‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < r₀ := by dsimp [ρ]; linarith
  have hsub_cb : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r₀ := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt hρ_lt
  have hcmap : ContDiff ℝ ∞ (fun s : ℝ ↦ circleMap 0 ρ s) := by
    rw [show (fun s : ℝ ↦ circleMap 0 ρ s) = fun s : ℝ ↦
        (ρ : ℂ) * Complex.exp (Complex.ofRealCLM s * Complex.I) from
      funext fun s ↦ by simp [circleMap]]
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hderiv_c : ContDiff ℝ ∞ (fun s : ℝ ↦ deriv (circleMap 0 ρ) s) := by
    simp_rw [deriv_circleMap]; exact hcmap.mul contDiff_const
  have hmem_ball : ∀ s : ℝ, circleMap 0 ρ s ∈ Metric.ball (0 : ℂ) r₀ := fun s ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ_lt
  have hne0 : ∀ s : ℝ, circleMap 0 ρ s ≠ 0 := fun s ↦ circleMap_ne_center hρ_pos.ne'
  have hne_w : ∀ s : ℝ, circleMap 0 ρ s - w₀ ≠ 0 := fun s ↦ by
    intro h
    have heq : circleMap 0 ρ s = w₀ := sub_eq_zero.mp h
    have hn := congrArg norm heq
    rw [norm_circleMap_zero, abs_of_pos hρ_pos] at hn
    linarith
  let c0 : ℂ := (2 * Real.pi * Complex.I)⁻¹
  have hc0 : c0 * (2 * Real.pi * Complex.I : ℂ) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero)
  let K₁ : ℝ → ℂ := fun s ↦
    c0 * deriv (circleMap 0 ρ) s * ((circleMap 0 ρ s - w₀)⁻¹ - (circleMap 0 ρ s)⁻¹)
  let Kn : ℕ → ℝ → ℂ := fun n s ↦
    c0 * deriv (circleMap 0 ρ) s * (w₀ ^ (n + 1) / (circleMap 0 ρ s) ^ (n + 2))
  have hK₁_cd : ContDiff ℝ ∞ K₁ :=
    (contDiff_const.mul hderiv_c).mul (contDiffOn_univ.mp
      (((hcmap.sub contDiff_const).contDiffOn.inv fun s _ ↦ hne_w s).sub
        (hcmap.contDiffOn.inv fun s _ ↦ hne0 s)))
  have hKn_cd : ∀ n : ℕ, ContDiff ℝ ∞ (Kn n) := fun n ↦
    contDiffOn_univ.mp ((((contDiff_const.mul hderiv_c).contDiffOn).mul
      (contDiffOn_const.mul (((hcmap.pow (n + 2)).contDiffOn).inv
        fun s _ ↦ pow_ne_zero _ (hne0 s)))).congr fun s _ ↦ by
      dsimp [Kn]; rw [div_eq_mul_inv])
  have hH_rep : (fun x : ℝ ↦ H x w₀) = fun x : ℝ ↦
      ∫ s in (0 : ℝ)..(2 * Real.pi), K₁ s * H x (circleMap 0 ρ s) := by
    ext x
    have hc : DifferentiableOn ℂ (H x) (Metric.closedBall 0 ρ) := (hH_holo x).mono hsub_cb
    have hcw := hc.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hw₀_lt_ρ)
    have hc0' := hc.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ_pos)
    rw [hH0 x, smul_zero] at hc0'
    simp only [circleIntegral, smul_eq_mul] at hcw hc0'
    have hsub := congrArg (fun z ↦ c0 * z) (congrArg₂ (· - ·) hcw hc0')
    simp only [sub_zero] at hsub
    have hint₁ : IntervalIntegrable (fun s : ℝ ↦ deriv (circleMap 0 ρ) s *
        ((circleMap 0 ρ s - w₀)⁻¹ * H x (circleMap 0 ρ s))) volume 0 (2 * Real.pi) :=
      (((hderiv_c.continuous.mul ((hcmap.continuous.sub continuous_const).inv₀ hne_w)).mul
        ((hH_smooth.continuousOn.comp_continuous ((continuous_const (y := x)).prodMk
        hcmap.continuous) fun s ↦ ⟨Set.mem_univ _, hmem_ball s⟩))).congr fun s ↦ by
          simp only [Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, Function.comp_apply]
          ring).intervalIntegrable 0 (2 * Real.pi)
    have hint₂ : IntervalIntegrable (fun s : ℝ ↦ deriv (circleMap 0 ρ) s *
        ((circleMap 0 ρ s)⁻¹ * H x (circleMap 0 ρ s))) volume 0 (2 * Real.pi) :=
      (((hderiv_c.continuous.mul (hcmap.continuous.inv₀ hne0)).mul
        ((hH_smooth.continuousOn.comp_continuous ((continuous_const (y := x)).prodMk
        hcmap.continuous) fun s ↦ ⟨Set.mem_univ _, hmem_ball s⟩))).congr fun s ↦ by
          simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply]
          ring).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_sub hint₁ hint₂,
      ← intervalIntegral.integral_const_mul] at hsub
    rw [← mul_assoc c0 (2 * Real.pi * Complex.I), hc0, one_mul] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [K₁]; ring
  have hcoeff_rep : ∀ n : ℕ, (fun x : ℝ ↦ ((n + 1).factorial : ℂ)⁻¹ *
      iteratedDeriv (n + 1) (H x) 0 * w₀ ^ (n + 1)) = fun x : ℝ ↦
      ∫ s in (0 : ℝ)..(2 * Real.pi), Kn n s * H x (circleMap 0 ρ s) := fun n ↦ by
    ext x
    have hc : DifferentiableOn ℂ (H x) (Metric.closedBall 0 ρ) := (hH_holo x).mono hsub_cb
    have hcif := hc.circleIntegral_one_div_sub_center_pow_smul hρ_pos (n + 1)
    simp only [circleIntegral, sub_zero, smul_eq_mul] at hcif
    have hmul := congrArg (fun z ↦ c0 * w₀ ^ (n + 1) * z) hcif
    rw [show c0 * w₀ ^ (n + 1) * (2 * Real.pi * Complex.I / ((n + 1).factorial : ℂ) *
        iteratedDeriv (n + 1) (H x) 0) =
        ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) (H x) 0 * w₀ ^ (n + 1) by
      calc _ = (c0 * (2 * Real.pi * Complex.I)) * ((n + 1).factorial : ℂ)⁻¹ *
              iteratedDeriv (n + 1) (H x) 0 * w₀ ^ (n + 1) := by ring
        _ = _ := by rw [hc0, one_mul]] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [Kn]
    rw [show n + 1 + 1 = n + 2 from rfl]
    ring
  have hsum_dom : ∀ g : ℝ → ℂ, Continuous g →
      HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(2 * Real.pi), Kn n s * g s)
        (∫ s in (0 : ℝ)..(2 * Real.pi), K₁ s * g s) := fun g hg_cont ↦ by
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hg_cont.continuousOn : ContinuousOn g (Set.uIcc 0 (2 * Real.pi)))
    let M₀ : ℝ := max 0 M
    have hM₀ : 0 ≤ M₀ := le_max_left 0 M
    let q : ℝ := ‖w₀‖ / ρ
    have hq_nn : 0 ≤ q := div_nonneg (norm_nonneg _) hρ_pos.le
    have hq_lt : q < 1 := (div_lt_one hρ_pos).mpr hw₀_lt_ρ
    let C : ℝ := ‖c0‖ * ρ * (‖w₀‖ / ρ ^ 2) * M₀
    have hC : 0 ≤ C := by positivity
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ ↦ C * q ^ n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact ((hKn_cd n).continuous.mul hg_cont).aestronglyMeasurable
    · intro n
      filter_upwards with s hs
      have hs' : s ∈ Set.uIcc 0 (2 * Real.pi) := Set.uIoc_subset_uIcc hs
      have hg_bd : ‖g s‖ ≤ M₀ := (hM s hs').trans (le_max_right 0 M)
      have hderiv_n : ‖deriv (circleMap 0 ρ) s‖ = ρ := by
        rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
          abs_of_pos hρ_pos]
      have hpow_n : ‖circleMap 0 ρ s‖ ^ (n + 2) = ρ ^ (n + 2) := by
        rw [norm_circleMap_zero, abs_of_pos hρ_pos]
      dsimp only [Kn]
      rw [norm_mul, norm_mul, norm_mul, hderiv_n, norm_div, norm_pow, norm_pow, hpow_n]
      calc ‖c0‖ * ρ * (‖w₀‖ ^ (n + 1) / ρ ^ (n + 2)) * ‖g s‖
          ≤ ‖c0‖ * ρ * (‖w₀‖ ^ (n + 1) / ρ ^ (n + 2)) * M₀ := by gcongr
        _ = C * q ^ n := by
            dsimp only [C, q]
            rw [div_pow ‖w₀‖ ρ n, pow_succ ‖w₀‖ n, pow_add ρ n 2]
            field_simp [hρ_pos.ne']
    · filter_upwards with _ _
      exact (summable_geometric_of_lt_one hq_nn hq_lt).mul_left C
    · exact intervalIntegrable_const
    · filter_upwards with s _
      have hq_s : ‖w₀ / circleMap 0 ρ s‖ < 1 := by
        rw [norm_div, norm_circleMap_zero, abs_of_pos hρ_pos]
        exact (div_lt_one hρ_pos).mpr hw₀_lt_ρ
      have hgeom := (hasSum_geometric_of_norm_lt_one hq_s).mul_left
        (c0 * deriv (circleMap 0 ρ) s * (w₀ / circleMap 0 ρ s ^ 2) * g s)
      have hlim_eq : c0 * deriv (circleMap 0 ρ) s * (w₀ / circleMap 0 ρ s ^ 2) * g s *
          (1 - w₀ / circleMap 0 ρ s)⁻¹ = K₁ s * g s := by
        have hsub : circleMap 0 ρ s - w₀ ≠ 0 := hne_w s
        have hz0 : circleMap 0 ρ s ≠ 0 := hne0 s
        dsimp [K₁]
        field_simp [hsub, hz0]
        ring
      rw [hlim_eq] at hgeom
      refine hgeom.congr_fun fun n ↦ ?_
      dsimp [Kn]
      rw [div_pow, pow_succ w₀ n, pow_add (circleMap 0 ρ s) n 2]
      ring
  have hH_comp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ H q.1 (circleMap 0 ρ q.2)) :=
    contDiffOn_univ.mp (hH_smooth.comp (contDiff_fst.prodMk (hcmap.comp contDiff_snd)).contDiffOn
      fun q _ ↦ ⟨Set.mem_univ _, hmem_ball q.2⟩)
  have hH1_comp : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ H q.1 (circleMap 0 ρ q.2)) :=
    hH_comp.of_le (WithTop.coe_le_coe.mpr le_top)
  have hH2_comp : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ H q.1 (circleMap 0 ρ q.2)) :=
    hH_comp.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1_cont : Continuous fun s : ℝ ↦ deriv (fun x : ℝ ↦ H x (circleMap 0 ρ s)) x₀ := by
    have hfd_cont : Continuous fun s : ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ H q.1 (circleMap 0 ρ q.2))
        (x₀, s) (1, 0) :=
      ((hH1_comp.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    exact hfd_cont.congr fun s ↦ (deriv_fst_of_contDiff hH1_comp x₀ s).symm
  have hg2_cont : Continuous fun s : ℝ ↦
      iteratedDeriv 2 (fun x : ℝ ↦ H x (circleMap 0 ρ s)) x₀ := by
    let G₁ : ℝ × ℝ → ℂ := fun q ↦
      fderiv ℝ (fun p : ℝ × ℝ ↦ H p.1 (circleMap 0 ρ p.2)) q (1, 0)
    have hG₁_cd : ContDiff ℝ 1 G₁ :=
      ((hH2_comp.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const)
    have hfd_cont : Continuous fun s : ℝ ↦ fderiv ℝ G₁ (x₀, s) (1, 0) :=
      ((hG₁_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    refine hfd_cont.congr fun s ↦ ?_
    have hG₁_eq : (fun y : ℝ ↦ G₁ (y, s)) = fun y : ℝ ↦
        deriv (fun z : ℝ ↦ H z (circleMap 0 ρ s)) y :=
      funext fun y ↦ (deriv_fst_of_contDiff hH1_comp y s).symm
    rw [← deriv_fst_of_contDiff hG₁_cd x₀ s, hG₁_eq, iteratedDeriv_succ, iteratedDeriv_one]
  constructor
  · rw [hH_rep, (intervalIntegral_deriv_mul_contDiff hH_smooth hρ_pos hρ_lt hK₁_cd x₀).1]
    simp_rw [hcoeff_rep]
    refine (hsum_dom _ hg1_cont).congr_fun fun n ↦ ?_
    exact (intervalIntegral_deriv_mul_contDiff hH_smooth hρ_pos hρ_lt (hKn_cd n) x₀).1
  · rw [hH_rep, (intervalIntegral_deriv_mul_contDiff hH_smooth hρ_pos hρ_lt hK₁_cd x₀).2]
    simp_rw [hcoeff_rep]
    refine (hsum_dom _ hg2_cont).congr_fun fun n ↦ ?_
    exact (intervalIntegral_deriv_mul_contDiff hH_smooth hρ_pos hρ_lt (hKn_cd n) x₀).2

/-- Constructive outgoing Atkinson–Wilcox series `L₁₂(R, ϑ, φ) = exp(ikR) ∑ L_n(ϑ,φ)/(kR)^n`
with `C^∞` angular coefficients satisfying `L 0 = 0`, convergent `HasSum` on `R > 2 * R_b`
(`eq:L_ansatz`), and the forward recurrence `eq:Ln_recurrence` for `1 ≤ n` (`Real.sin ϑ ≠ 0`). -/
theorem exists_atkinsonWilcox_series_mutualInductanceLoops (μ₀ : ℝ) {k R_b : ℝ}
    (hk : k ≠ 0) (hR_b : 0 < R_b) {γ₁ γ₂' : ℝ → Euclid3}
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂')
    (hb₁ : ∀ φ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₁ φ₁‖ ≤ R_b)
    (hb₂ : ∀ φ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖γ₂' φ₂‖ ≤ R_b) :
    ∃ L : ℕ → ℝ → ℝ → ℂ,
      (∀ n : ℕ, ContDiff ℝ ∞ (Function.uncurry (L n))) ∧
      (∀ ϑ φ : ℝ, L 0 ϑ φ = 0) ∧
      (∀ R > 2 * R_b, ∀ ϑ φ : ℝ,
        HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
          L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
          (mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ sphericalVec R ϑ φ + γ₂' φ₂))) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ϑ φ : ℝ, Real.sin ϑ ≠ 0 →
        -2 * Complex.I * (n : ℂ) * L (n + 1) ϑ φ + ((n * (n - 1) : ℕ) : ℂ) * L n ϑ φ +
          angularLaplacian (L n) ϑ φ = 0 ∧
        L (n + 1) ϑ φ = atkinsonWilcoxRecurrenceStep (L n) n ϑ φ) := by
  let r₀ : ℝ := (2 * R_b)⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  let F : ℝ → ℝ → ℂ → ℂ := fun ϑ φ w ↦
    ((μ₀ / (4 * Real.pi) : ℝ) : ℂ) * ∫ p : LoopSquare,
      ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ •
        awKernel (sphericalUnitVec ϑ φ) (γ₁ p.1.1) (γ₂' p.2.1) k w ∂loopSquareMeasure
  have hdr_bd : ∀ p : LoopSquare, ‖γ₂' p.2.1 - γ₁ p.1.1‖ ≤ 2 * R_b := fun p ↦
    (norm_sub_le _ _).trans (by linarith [hb₂ p.2.1 p.2.2, hb₁ p.1.1 p.1.2])
  have hQ_ball : ∀ ϑ φ : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) r₀, ∀ p : LoopSquare,
      awQ (sphericalUnitVec ϑ φ) (γ₂' p.2.1 - γ₁ p.1.1) w ∈ Complex.slitPlane := by
    intro ϑ φ w hw p
    have hw_lt : ‖w‖ < (2 * R_b)⁻¹ := by simpa [r₀] using Metric.mem_ball.mp hw
    refine awQ_mem_slitPlane (norm_sphericalUnitVec ϑ φ) ?_
    calc ‖γ₂' p.2.1 - γ₁ p.1.1‖ * ‖w‖ ≤ (2 * R_b) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hdr_bd p) (norm_nonneg w)
      _ < (2 * R_b) * (2 * R_b)⁻¹ := mul_lt_mul_of_pos_left hw_lt (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hwt_int : Integrable (fun p : LoopSquare ↦ ⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ)
      loopSquareMeasure :=
    (((hγ₁.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_fst)).inner
      ((hγ₂.continuous_deriv le_rfl).comp
        (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hι_cont : Continuous (fun p : LoopSquare ↦ (γ₁ p.1.1, γ₂' p.2.1)) :=
    (hγ₁.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (hγ₂.continuous.comp (continuous_subtype_val.comp continuous_snd))
  let W : Set (((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3)) :=
    {q | awQ (sphericalUnitVec q.1.1.1 q.1.1.2) (q.2.2 - q.2.1) q.1.2 ∈ Complex.slitPlane}
  have hsph_cd : ContDiff ℝ ∞ (fun t : ℝ × ℝ ↦ sphericalUnitVec t.1 t.2) := by
    rw [show (fun t : ℝ × ℝ ↦ sphericalUnitVec t.1 t.2) = fun t ↦
        euc3 (Real.sin t.1 * Real.cos t.2) (Real.sin t.1 * Real.sin t.2) (Real.cos t.1) from
      funext fun t ↦ sphericalUnitVec_def t.1 t.2]
    exact contDiff_euc3 ((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_cos.comp contDiff_snd)) ((Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp contDiff_snd)) (Real.contDiff_cos.comp contDiff_fst)
  have hu_cd : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
      sphericalUnitVec q.1.1.1 q.1.1.2) := hsph_cd.comp (contDiff_fst.comp contDiff_fst)
  have hdr_cd : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦ q.2.2 - q.2.1) :=
    (contDiff_snd.comp contDiff_snd).sub (contDiff_fst.comp contDiff_snd)
  have hnsq_cd : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
      ‖q.2.2 - q.2.1‖ ^ 2) := by
    rw [show (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦ ‖q.2.2 - q.2.1‖ ^ 2) =
        fun q ↦ ⟪q.2.2 - q.2.1, q.2.2 - q.2.1⟫_ℝ from
      funext fun q ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hdr_cd.inner ℝ hdr_cd
  have hQ_cd : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
      awQ (sphericalUnitVec q.1.1.1 q.1.1.2) (q.2.2 - q.2.1) q.1.2) :=
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (hu_cd.inner ℝ hdr_cd))).mul (contDiff_snd.comp contDiff_fst))).add
      ((Complex.ofRealCLM.contDiff.comp hnsq_cd).mul ((contDiff_snd.comp contDiff_fst).pow 2))
  have hW : IsOpen W := Complex.isOpen_slitPlane.preimage hQ_cd.continuous
  have hK_cd : ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
      awKernel (sphericalUnitVec q.1.1.1 q.1.1.2) q.2.1 q.2.2 k q.1.2) W := by
    have hS_cd : ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
        (awQ (sphericalUnitVec q.1.1.1 q.1.1.2) (q.2.2 - q.2.1) q.1.2) ^ ((2 : ℂ)⁻¹)) W := by
      intro q hq
      have hcp : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z ^ ((2 : ℂ)⁻¹))
          (awQ (sphericalUnitVec q.1.1.1 q.1.1.2) (q.2.2 - q.2.1) q.1.2) :=
        ((analyticAt_id (𝕜 := ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ z) _).cpow
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ ((2 : ℂ)⁻¹)) _)
          hq).contDiffAt.restrict_scalars ℝ
      exact (hcp.comp q hQ_cd.contDiffAt).contDiffWithinAt
    have hN_cd : ContDiff ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
        Complex.I * (k : ℂ) * (((2 * ⟪sphericalUnitVec q.1.1.1 q.1.1.2,
          q.2.2 - q.2.1⟫_ℝ : ℝ) : ℂ) + ((‖q.2.2 - q.2.1‖ ^ 2 : ℝ) : ℂ) * q.1.2)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (hu_cd.inner ℝ hdr_cd))).add ((Complex.ofRealCLM.contDiff.comp hnsq_cd).mul
        (contDiff_snd.comp contDiff_fst)))
    have hE_cd : ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × ℂ) × (Euclid3 × Euclid3) ↦
        Complex.exp (Complex.I * (k : ℂ) * (((2 * ⟪sphericalUnitVec q.1.1.1 q.1.1.2,
          q.2.2 - q.2.1⟫_ℝ : ℝ) : ℂ) + ((‖q.2.2 - q.2.1‖ ^ 2 : ℝ) : ℂ) * q.1.2) /
        ((awQ (sphericalUnitVec q.1.1.1 q.1.1.2) (q.2.2 - q.2.1) q.1.2) ^ ((2 : ℂ)⁻¹) + 1))) W :=
      ((hN_cd.contDiffOn.mul ((hS_cd.add (contDiffOn_const (𝕜 := ℝ))).inv
        fun _ hq ↦ (cpow_half_re_pos hq).2.2)).congr fun _ _ ↦ (div_eq_mul_inv _ _).symm).cexp
    exact (((contDiff_snd.comp contDiff_fst).contDiffOn.mul hE_cd).mul
      (hS_cd.inv fun _ hq ↦ (cpow_half_re_pos hq).2.1)).congr fun _ _ ↦
      (div_eq_mul_inv _ _).symm
  have hF_smooth : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℂ ↦ F q.1.1 q.1.2 q.2)
      (Set.univ ×ˢ Metric.ball 0 r₀) :=
    contDiffOn_const.mul (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := loopSquareMeasure)
      (n := (⊤ : ℕ∞)) hwt_int hι_cont hW hK_cd fun x hx p ↦ hQ_ball x.1.1 x.1.2 x.2 hx.2 p)
  have hF_holo : ∀ ϑ φ : ℝ, DifferentiableOn ℂ (F ϑ φ) (Metric.ball 0 r₀) := by
    intro ϑ φ w₀ hw₀
    let u := sphericalUnitVec ϑ φ
    let G : ℂ → LoopSquare → ℂ := fun w p ↦
      ((⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ : ℝ) : ℂ) * awKernel u (γ₁ p.1.1) (γ₂' p.2.1) k w
    let G' : ℂ → LoopSquare → ℂ := fun w p ↦
      ((⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ : ℝ) : ℂ) *
        awKernelDeriv u (γ₁ p.1.1) (γ₂' p.2.1) k w
    have hδ : 0 < (r₀ - ‖w₀‖) / 2 :=
      half_pos (sub_pos.mpr (by simpa using Metric.mem_ball.mp hw₀))
    let δ : ℝ := (r₀ - ‖w₀‖) / 2
    have hsub : Metric.closedBall w₀ δ ⊆ Metric.ball (0 : ℂ) r₀ := fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (w - w₀) w₀
        _ ≤ δ + ‖w₀‖ := by gcongr; rw [Metric.mem_closedBall, dist_eq_norm] at hw; exact hw
        _ < r₀ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hw₀]
    have hwt_c : Continuous fun q : ℂ × LoopSquare ↦
        ((⟪deriv γ₁ q.2.1.1, deriv γ₂' q.2.2.1⟫_ℝ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (((hγ₁.continuous_deriv le_rfl).comp
        (continuous_subtype_val.comp continuous_fst)).inner ((hγ₂.continuous_deriv le_rfl).comp
        (continuous_subtype_val.comp continuous_snd)) |>.comp continuous_snd)
    have hG_cont : ContinuousOn (fun q : ℂ × LoopSquare ↦ G q.1 q.2)
        (Metric.ball (0 : ℂ) r₀ ×ˢ Set.univ) :=
      hwt_c.continuousOn.mul (hK_cd.continuousOn.comp
        ((((continuous_const.prodMk continuous_const).prodMk continuous_fst).prodMk
          (hι_cont.comp continuous_snd)).continuousOn)
        fun q hq ↦ hQ_ball ϑ φ q.1 hq.1 q.2)
    have hG'_cont : ContinuousOn (fun q : ℂ × LoopSquare ↦ G' q.1 q.2)
        (Metric.ball (0 : ℂ) r₀ ×ˢ Set.univ) := by
      have h1 : Continuous fun q : ℂ × LoopSquare ↦ γ₂' q.2.2.1 - γ₁ q.2.1.1 :=
        (hι_cont.snd.sub hι_cont.fst).comp continuous_snd
      have hQ_c : Continuous fun q : ℂ × LoopSquare ↦ awQ u (γ₂' q.2.2.1 - γ₁ q.2.1.1) q.1 :=
        (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.inner h1))).mul continuous_fst)).add
          ((Complex.continuous_ofReal.comp (h1.norm.pow 2)).mul (continuous_fst.pow 2))
      have hS_c : ContinuousOn (fun q : ℂ × LoopSquare ↦
          (awQ u (γ₂' q.2.2.1 - γ₁ q.2.1.1) q.1) ^ ((2 : ℂ)⁻¹))
          (Metric.ball (0 : ℂ) r₀ ×ˢ Set.univ) :=
        hQ_c.continuousOn.cpow continuousOn_const fun q hq ↦ hQ_ball ϑ φ q.1 hq.1 q.2
      have hSm_c : ContinuousOn (fun q : ℂ × LoopSquare ↦
          (awQ u (γ₂' q.2.2.1 - γ₁ q.2.1.1) q.1) ^ (((2 : ℂ)⁻¹) - 1))
          (Metric.ball (0 : ℂ) r₀ ×ˢ Set.univ) :=
        hQ_c.continuousOn.cpow continuousOn_const fun q hq ↦ hQ_ball ϑ φ q.1 hq.1 q.2
      have hQ'_c : Continuous fun q : ℂ × LoopSquare ↦
          ((2 * ⟪u, γ₂' q.2.2.1 - γ₁ q.2.1.1⟫_ℝ : ℝ) : ℂ) +
            2 * ((‖γ₂' q.2.2.1 - γ₁ q.2.1.1‖ ^ 2 : ℝ) : ℂ) * q.1 :=
        (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.inner h1))).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp (h1.norm.pow 2))).mul
            continuous_fst)
      have hS'_c := ((continuousOn_const (c := ((2 : ℂ)⁻¹))).mul hSm_c).mul hQ'_c.continuousOn
      have hN_c : Continuous fun q : ℂ × LoopSquare ↦ Complex.I * (k : ℂ) *
          (((2 * ⟪u, γ₂' q.2.2.1 - γ₁ q.2.1.1⟫_ℝ : ℝ) : ℂ) +
            ((‖γ₂' q.2.2.1 - γ₁ q.2.1.1‖ ^ 2 : ℝ) : ℂ) * q.1) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.inner h1))).add ((Complex.continuous_ofReal.comp
          (h1.norm.pow 2)).mul continuous_fst))
      have hN'_c : Continuous fun q : ℂ × LoopSquare ↦
          Complex.I * (k : ℂ) * ((‖γ₂' q.2.2.1 - γ₁ q.2.1.1‖ ^ 2 : ℝ) : ℂ) :=
        continuous_const.mul (Complex.continuous_ofReal.comp (h1.norm.pow 2))
      have hE_c : ContinuousOn (fun q : ℂ × LoopSquare ↦ Complex.exp (Complex.I * (k : ℂ) *
          (((2 * ⟪u, γ₂' q.2.2.1 - γ₁ q.2.1.1⟫_ℝ : ℝ) : ℂ) +
            ((‖γ₂' q.2.2.1 - γ₁ q.2.1.1‖ ^ 2 : ℝ) : ℂ) * q.1) /
          ((awQ u (γ₂' q.2.2.1 - γ₁ q.2.1.1) q.1) ^ ((2 : ℂ)⁻¹) + 1)))
          (Metric.ball (0 : ℂ) r₀ ×ˢ Set.univ) :=
        (hN_c.continuousOn.div (hS_c.add continuousOn_const) fun q hq ↦
          (cpow_half_re_pos (hQ_ball ϑ φ q.1 hq.1 q.2)).2.2).cexp
      have hA'_c := ((hN'_c.continuousOn.mul
        (hS_c.add (continuousOn_const (c := (1 : ℂ))))).sub
        (hN_c.continuousOn.mul hS'_c)).div
        ((hS_c.add (continuousOn_const (c := (1 : ℂ)))).pow 2)
        fun q hq ↦ pow_ne_zero 2 (cpow_half_re_pos (hQ_ball ϑ φ q.1 hq.1 q.2)).2.2
      exact hwt_c.continuousOn.mul (((hE_c.add (continuous_fst.continuousOn.mul
        (hE_c.mul hA'_c))).mul hS_c).sub ((continuous_fst.continuousOn.mul hE_c).mul hS'_c) |>.div
        (hS_c.pow 2) fun q hq ↦ pow_ne_zero 2 (cpow_half_re_pos (hQ_ball ϑ φ q.1 hq.1 q.2)).2.1)
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall w₀ δ).prod isCompact_univ).exists_bound_of_continuousOn
        (hG'_cont.mono (Set.prod_mono hsub Subset.rfl))
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (G w) loopSquareMeasure := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀] with w hw
      exact (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun p ↦ ⟨hw, Set.mem_univ p⟩).aestronglyMeasurable
    have hG_int : Integrable (G w₀) loopSquareMeasure :=
      (hG_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun p ↦ ⟨hw₀, Set.mem_univ p⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hG'_meas : AEStronglyMeasurable (G' w₀) loopSquareMeasure :=
      (hG'_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun p ↦ ⟨hw₀, Set.mem_univ p⟩).aestronglyMeasurable
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds w₀ hδ) hF_meas hG_int hG'_meas
      (Eventually.of_forall fun p w hw ↦ hC (w, p) ⟨hw, Set.mem_univ p⟩)
      (integrable_const C) (Eventually.of_forall fun p w hw ↦
        (hasDerivAt_awKernel (hQ_ball ϑ φ w (hsub hw) p)).const_mul _)).2
    have hdF : HasDerivAt (F ϑ φ) (((μ₀ / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ p : LoopSquare, G' w₀ p ∂loopSquareMeasure) w₀ := by
      refine (hd.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      simp only [F, G, u, Complex.real_smul]
    exact hdF.differentiableAt.differentiableWithinAt
  have hF0 : ∀ ϑ φ : ℝ, F ϑ φ 0 = 0 := fun ϑ φ ↦ by simp [F, awKernel]
  have hF_eq : ∀ R > 2 * R_b, ∀ ϑ φ : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F ϑ φ (R : ℂ)⁻¹ =
        mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ sphericalVec R ϑ φ + γ₂' φ₂) := by
    intro R hR ϑ φ
    have hR_pos : 0 < R := by linarith
    let G : ℝ → ℝ → ℂ := fun φ₁ φ₂ ↦
      helmholtzGreen k ‖sphericalVec R ϑ φ + (γ₂' φ₂ - γ₁ φ₁)‖ *
        ((⟪deriv γ₁ φ₁, deriv γ₂' φ₂⟫_ℝ : ℝ) : ℂ)
    have hker : Continuous fun p : LoopSquare ↦ G p.1.1 p.2.1 := by
      have hpos : ∀ p : LoopSquare,
          0 < ‖sphericalVec R ϑ φ + (γ₂' p.2.1 - γ₁ p.1.1)‖ := fun p ↦ by
        have h1 :
            R - ‖γ₂' p.2.1 - γ₁ p.1.1‖ ≤ ‖sphericalVec R ϑ φ + (γ₂' p.2.1 - γ₁ p.1.1)‖ := by
          have :=
            norm_sub_le (sphericalVec R ϑ φ + (γ₂' p.2.1 - γ₁ p.1.1)) (γ₂' p.2.1 - γ₁ p.1.1)
          simpa [norm_sphericalVec, abs_of_pos hR_pos] using this
        linarith [hdr_bd p]
      have h1 : Continuous fun p : LoopSquare ↦
          sphericalVec R ϑ φ + (γ₂' p.2.1 - γ₁ p.1.1) :=
        continuous_const.add (hι_cont.snd.sub hι_cont.fst)
      have hg : Continuous fun p : LoopSquare ↦
          helmholtzGreen k ‖sphericalVec R ϑ φ + (γ₂' p.2.1 - γ₁ p.1.1)‖ := by
        simp_rw [helmholtzGreen_def]
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp h1.norm))).div
          (Complex.continuous_ofReal.comp h1.norm)
          fun p ↦ Complex.ofReal_ne_zero.mpr (hpos p).ne'
      have hd : Continuous fun p : LoopSquare ↦
          ((⟪deriv γ₁ p.1.1, deriv γ₂' p.2.1⟫_ℝ : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (((hγ₁.continuous_deriv le_rfl).comp
          (continuous_subtype_val.comp continuous_fst)).inner
          ((hγ₂.continuous_deriv le_rfl).comp (continuous_subtype_val.comp continuous_snd)))
      exact hg.mul hd
    have hint_sq : Integrable (fun p : LoopSquare ↦ G p.1.1 p.2.1) loopSquareMeasure :=
      hker.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsq : (∫ p : LoopSquare, G p.1.1 p.2.1 ∂loopSquareMeasure) =
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ := by
      rw [loopSquareMeasure, MeasureTheory.integral_prod_symm _ hint_sq]
      simp_rw [fun p₂ : LoopInterval ↦ integral_loopInterval_eq (fun φ₁ ↦ G φ₁ p₂.1)]
      exact integral_loopInterval_eq (fun φ₂ ↦ ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂)
    rw [mutualInductanceLoops_def]
    have hcongr : (∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi),
          helmholtzGreen k ‖sphericalVec R ϑ φ + γ₂' φ₂ - γ₁ φ₁‖ *
            ((⟪deriv γ₁ φ₁, deriv (fun φ₂ ↦ sphericalVec R ϑ φ + γ₂' φ₂) φ₂⟫_ℝ : ℝ) : ℂ)) =
        ∫ φ₂ in (0 : ℝ)..(2 * Real.pi), ∫ φ₁ in (0 : ℝ)..(2 * Real.pi), G φ₁ φ₂ := by
      refine intervalIntegral.integral_congr fun φ₂ _ ↦
        intervalIntegral.integral_congr fun φ₁ _ ↦ ?_
      rw [deriv_const_add', add_sub_assoc]
    rw [hcongr, ← hsq]
    dsimp [F]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_left_comm, awKernel_of_real hR_pos (lt_of_le_of_lt (hdr_bd p) hR)]
    dsimp [G]; ring
  let ρ : ℝ := r₀ / 2
  have hρ_pos : 0 < ρ := half_pos hr₀_pos
  let L : ℕ → ℝ → ℝ → ℂ := fun n ϑ φ ↦
    (k : ℂ) ^ n * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (F ϑ φ) 0)
  have hL_cd : ∀ n : ℕ, ContDiff ℝ ∞ (Function.uncurry (L n)) := fun n ↦ by
    have hEq : Function.uncurry (L n) = fun t : ℝ × ℝ ↦
        ((k : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹) *
          ∫ y : LoopInterval, (1 : ℝ) •
            (deriv (circleMap 0 ρ) y.1 • ((1 / (circleMap 0 ρ y.1 - 0) ^ (n + 1)) •
              F t.1 t.2 (circleMap 0 ρ y.1))) ∂loopIntervalMeasure := by
      ext t
      have hc : DifferentiableOn ℂ (F t.1 t.2) (Metric.closedBall 0 ρ) :=
        (hF_holo t.1 t.2).mono fun z hz ↦ by
          rw [mem_ball_zero_iff]
          exact (mem_closedBall_zero_iff.mp hz).trans_lt (half_lt_self hr₀_pos)
      have hcif := hc.circleIntegral_one_div_sub_center_pow_smul hρ_pos n
      rw [circleIntegral] at hcif
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc L n t.1 t.2
          = (k : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹ *
              ((2 * Real.pi * Complex.I / (n.factorial : ℂ)) •
                iteratedDeriv n (F t.1 t.2) 0) := by
            rw [smul_eq_mul]; dsimp [L]; field_simp [hpi, hfac]
        _ = ((k : ℂ) ^ n * (2 * Real.pi * Complex.I)⁻¹) *
              ∫ s in (0 : ℝ)..(2 * Real.pi),
                deriv (circleMap 0 ρ) s • ((1 / (circleMap 0 ρ s - 0) ^ (n + 1)) •
                  F t.1 t.2 (circleMap 0 ρ s)) := by rw [← hcif]
        _ = _ := by
            congr 1
            rw [← integral_loopInterval_eq]
            simp only [one_smul]
    rw [hEq]
    have hcmap : ContDiff ℝ ∞ (fun s : ℝ ↦ circleMap 0 ρ s) := by
      rw [show (fun s : ℝ ↦ circleMap 0 ρ s) = fun s : ℝ ↦
          (ρ : ℂ) * Complex.exp (Complex.ofRealCLM s * Complex.I) from funext fun s ↦ by
        simp [circleMap]]
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    have hderiv_c : ContDiff ℝ ∞ (fun s : ℝ ↦ deriv (circleMap 0 ρ) s) := by
      simp_rw [deriv_circleMap]
      exact hcmap.mul contDiff_const
    have hpow_c : ContDiff ℝ ∞ (fun s : ℝ ↦ (1 / (circleMap 0 ρ s - 0) ^ (n + 1))) := by
      have hden : ContDiff ℝ ∞ (fun s : ℝ ↦ (circleMap 0 ρ s - (0 : ℂ)) ^ (n + 1)) :=
        (hcmap.sub contDiff_const).pow (n + 1)
      exact contDiffOn_univ.mp ((hden.contDiffOn.inv fun s _ ↦
        pow_ne_zero _ (by rw [sub_zero]; exact circleMap_ne_center hρ_pos.ne')).congr
        fun s _ ↦ by simp only [Pi.inv_apply, one_div])
    have hF_comp : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 (circleMap 0 ρ q.2))
        (Set.univ : Set ((ℝ × ℝ) × ℝ)) := by
      refine hF_smooth.comp ((contDiff_fst.prodMk (hcmap.comp contDiff_snd)).contDiffOn) ?_
      intro q _
      refine ⟨Set.mem_univ _, ?_⟩
      dsimp only [Function.comp_apply]
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]
      exact half_lt_self hr₀_pos
    have hG_cd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦
        deriv (circleMap 0 ρ) q.2 • ((1 / (circleMap 0 ρ q.2 - 0) ^ (n + 1)) •
          F q.1.1 q.1.2 (circleMap 0 ρ q.2))) (Set.univ : Set ((ℝ × ℝ) × ℝ)) :=
      ((hderiv_c.comp contDiff_snd).contDiffOn.smul
        (((hpow_c.comp contDiff_snd).contDiffOn).smul hF_comp))
    exact contDiff_const.mul (contDiffOn_univ.mp
      (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := loopIntervalMeasure) (n := (⊤ : ℕ∞))
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hG_cd
        fun _ _ _ ↦ Set.mem_univ _))
  have hL_sum : ∀ R > 2 * R_b, ∀ ϑ φ : ℝ,
      HasSum (fun n : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        L (n + 1) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (n + 1))
        (mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ sphericalVec R ϑ φ + γ₂' φ₂)) := by
    intro R hR ϑ φ
    have hR_pos : 0 < R := by linarith
    have hw_ball : (R : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact inv_strictAnti₀ (by positivity) hR
    have htay := Complex.hasSum_taylorSeries_on_ball (hF_holo ϑ φ) hw_ball
    have htay1 : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (n + 1) (F ϑ φ) 0 * ((R : ℂ)⁻¹) ^ (n + 1)) (F ϑ φ (R : ℂ)⁻¹) := by
      have h1 := (hasSum_nat_add_iff' 1).mpr htay
      rw [Finset.sum_range_one] at h1
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, sub_zero, pow_zero,
        iteratedDeriv_zero, hF0 ϑ φ] at h1
      refine h1.congr_fun fun n ↦ ?_
      simp only [smul_eq_mul]
      ring
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    rw [← hF_eq R hR ϑ φ]
    refine (htay1.mul_left (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)))).congr_fun fun n ↦ ?_
    dsimp [L]
    rw [mul_pow, inv_pow, div_eq_mul_inv, mul_inv]
    field_simp [hkC]
  refine ⟨L, hL_cd, fun ϑ φ ↦ by simp [L, hF0 ϑ φ], hL_sum, fun n hn ϑ φ hsin ↦ ?_⟩
  let u : Euclid3 → ℂ := fun Rvec ↦ mutualInductanceLoops μ₀ k γ₁ (fun φ₂ ↦ Rvec + γ₂' φ₂)
  have hcont_u : ContDiffOn ℝ ∞ u {Rvec : Euclid3 | R_b + R_b < ‖Rvec‖} :=
    contDiffOn_mutualInductanceLoops μ₀ k hγ₁ hγ₂ hb₁ hb₂
  have hopen_u : IsOpen {Rvec : Euclid3 | R_b + R_b < ‖Rvec‖} :=
    isOpen_Ioi.preimage continuous_norm
  have hu_cd : ∀ R > 2 * R_b, ContDiffAt ℝ 2 u (sphericalVec R ϑ φ) := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    have hmem : sphericalVec R ϑ φ ∈ {Rvec : Euclid3 | R_b + R_b < ‖Rvec‖} := by
      simp only [Set.mem_ofPred_eq, norm_sphericalVec, abs_of_pos hR_pos]; linarith
    exact (hcont_u.contDiffAt (hopen_u.mem_nhds hmem)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_helm : ∀ R > 2 * R_b,
      Δ u (sphericalVec R ϑ φ) + ((k : ℂ) ^ 2) * u (sphericalVec R ϑ φ) = 0 := fun R hR ↦ by
    have hR_pos : 0 < R := by linarith
    exact helmholtz_mutualInductanceLoops μ₀ k hγ₁ hγ₂ hb₁ hb₂ (R := sphericalVec R ϑ φ)
      (by rw [norm_sphericalVec, abs_of_pos hR_pos]; linarith)
  have hu_ang : ∀ R > 2 * R_b,
      HasSum (fun m : ℕ ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        angularLaplacian (L (m + 1)) ϑ φ / ((k : ℂ) * (R : ℂ)) ^ (m + 1))
        (angularLaplacian (fun t p ↦ u (sphericalVec R t p)) ϑ φ) := by
    intro R hR
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hR_pos : 0 < R := by linarith
    have hw_ball : (R : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact inv_strictAnti₀ (by positivity) hR
    have hF_t : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ F q.1 φ q.2) (Set.univ ×ˢ Metric.ball 0 r₀) :=
      hF_smooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
        fun q hq ↦ ⟨Set.mem_univ _, hq.2⟩
    have hF_p : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ F ϑ q.1 q.2) (Set.univ ×ˢ Metric.ball 0 r₀) :=
      hF_smooth.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun q hq ↦ ⟨Set.mem_univ _, hq.2⟩
    obtain ⟨ht1, ht2⟩ := cauchy_param_deriv_hasSum hr₀_pos hF_t (fun t ↦ hF_holo t φ)
      (fun t ↦ hF0 t φ) hw_ball ϑ
    obtain ⟨_, hp2⟩ := cauchy_param_deriv_hasSum hr₀_pos hF_p (fun p ↦ hF_holo ϑ p)
      (fun p ↦ hF0 ϑ p) hw_ball φ
    have ht1' : HasSum
        (fun m : ℕ ↦ deriv (fun t ↦ L (m + 1) t φ) ϑ / ((k : ℂ) * (R : ℂ)) ^ (m + 1))
        (deriv (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ) := by
      refine ht1.congr_fun fun m ↦ ?_
      have hfn : (fun t : ℝ ↦ ((m + 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (m + 1) (F t φ) 0 * ((R : ℂ)⁻¹) ^ (m + 1)) = fun t : ℝ ↦
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) t φ := by
        ext t; dsimp [L]; rw [mul_pow, inv_pow]; field_simp [hkC]
      have hder : deriv (fun t ↦ (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) t φ) ϑ =
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * deriv (fun t ↦ L (m + 1) t φ) ϑ :=
        deriv_const_mul_field _
      rw [hfn, hder, div_eq_mul_inv, mul_comm]
    have ht2' : HasSum (fun m : ℕ ↦
          iteratedDeriv 2 (fun t ↦ L (m + 1) t φ) ϑ / ((k : ℂ) * (R : ℂ)) ^ (m + 1))
        (iteratedDeriv 2 (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ) := by
      refine ht2.congr_fun fun m ↦ ?_
      have hfn : (fun t : ℝ ↦ ((m + 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (m + 1) (F t φ) 0 * ((R : ℂ)⁻¹) ^ (m + 1)) = fun t : ℝ ↦
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) t φ := by
        ext t; dsimp [L]; rw [mul_pow, inv_pow]; field_simp [hkC]
      have hder :
          iteratedDeriv 2 (fun t ↦ (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) t φ) ϑ =
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * iteratedDeriv 2 (fun t ↦ L (m + 1) t φ) ϑ :=
        iteratedDeriv_const_mul_field _ _
      rw [hfn, hder, div_eq_mul_inv, mul_comm]
    have hp2' : HasSum (fun m : ℕ ↦
          iteratedDeriv 2 (fun p ↦ L (m + 1) ϑ p) φ / ((k : ℂ) * (R : ℂ)) ^ (m + 1))
        (iteratedDeriv 2 (fun p ↦ F ϑ p (R : ℂ)⁻¹) φ) := by
      refine hp2.congr_fun fun m ↦ ?_
      have hfn : (fun p : ℝ ↦ ((m + 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (m + 1) (F ϑ p) 0 * ((R : ℂ)⁻¹) ^ (m + 1)) = fun p : ℝ ↦
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) ϑ p := by
        ext p; dsimp [L]; rw [mul_pow, inv_pow]; field_simp [hkC]
      have hder :
          iteratedDeriv 2 (fun p ↦ (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * L (m + 1) ϑ p) φ =
          (((k : ℂ) * (R : ℂ)) ^ (m + 1))⁻¹ * iteratedDeriv 2 (fun p ↦ L (m + 1) ϑ p) φ :=
        iteratedDeriv_const_mul_field _ _
      rw [hfn, hder, div_eq_mul_inv, mul_comm]
    have hcomb := ((ht2'.add (ht1'.mul_left ((Real.cos ϑ / Real.sin ϑ : ℝ) : ℂ))).add
      (hp2'.mul_left (((Real.sin ϑ ^ 2)⁻¹ : ℝ) : ℂ))).mul_left
      (Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)))
    have hu_ang_eq : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
        (iteratedDeriv 2 (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ +
          ((Real.cos ϑ / Real.sin ϑ : ℝ) : ℂ) * deriv (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ +
          (((Real.sin ϑ ^ 2)⁻¹ : ℝ) : ℂ) * iteratedDeriv 2 (fun p ↦ F ϑ p (R : ℂ)⁻¹) φ) =
        angularLaplacian (fun t p ↦ u (sphericalVec R t p)) ϑ φ := by
      have hut : (fun t ↦ u (sphericalVec R t φ)) =
          fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F t φ (R : ℂ)⁻¹ :=
        funext fun t ↦ (hF_eq R hR t φ).symm
      have hup : (fun p ↦ u (sphericalVec R ϑ p)) =
          fun p ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F ϑ p (R : ℂ)⁻¹ :=
        funext fun p ↦ (hF_eq R hR ϑ p).symm
      have h1 : iteratedDeriv 2
          (fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F t φ (R : ℂ)⁻¹) ϑ =
          Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
            iteratedDeriv 2 (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ :=
        iteratedDeriv_const_mul_field _ _
      have h2 : deriv
          (fun t ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F t φ (R : ℂ)⁻¹) ϑ =
          Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
            deriv (fun t ↦ F t φ (R : ℂ)⁻¹) ϑ :=
        deriv_const_mul_field _
      have h3 : iteratedDeriv 2
          (fun p ↦ Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) * F ϑ p (R : ℂ)⁻¹) φ =
          Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) *
            iteratedDeriv 2 (fun p ↦ F ϑ p (R : ℂ)⁻¹) φ :=
        iteratedDeriv_const_mul_field _ _
      rw [angularLaplacian_def, hut, hup, h1, h2, h3]
      ring
    rw [hu_ang_eq] at hcomb
    refine hcomb.congr_fun fun m ↦ ?_
    rw [angularLaplacian_def]
    ring
  exact helmholtz_atkinsonWilcox_recurrence hk (2 * R_b) L hsin hu_cd hu_helm
    (fun R hR ↦ hL_sum R hR ϑ φ) hu_ang n hn

end Papers.arxiv_2609_14322

end
