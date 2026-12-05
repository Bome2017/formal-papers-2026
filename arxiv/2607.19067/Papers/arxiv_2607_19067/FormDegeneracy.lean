module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19067.HardyPaleyWiener

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cauchy-Kernel Probes and Form Degeneracy of the BBM Metric

This module constructs the normalized Cauchy-kernel Hardy probes `φ_ε`, evaluates the metric
quadratic form `boundaryMetricForm (φ_ε) = 2(1 - e^{-ε})` together with the residue integral
`∫_ℝ (1 - \cos u) / (u² + ε²) du = (π / ε)(1 - e^{-ε})` and its small-width asymptote
`2ε + O(ε²)`, and proves vanishing unit-sphere infimum and non-coercivity of `η₀ = Δ† Δ` on both
`H²(ℂ⁻)` and the smooth test core `𝓓₀ = C_c^∞(0, ∞)` (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».cauchyProbeFun`, `Papers.«arxiv-2607.19067».cauchyProbeComplex`,
  `Papers.«arxiv-2607.19067».cauchyHalfLineState`, `Papers.«arxiv-2607.19067».cauchyHardyProbe`,
  `Papers.«arxiv-2607.19067».boundaryMetricForm_cauchyHardyProbe`,
  `Papers.«arxiv-2607.19067».integral_one_sub_cos_div_sq_add_sq`: normalized Cauchy-kernel Hardy
  probes `φ_ε`, exact quadratic-form evaluation `2(1 - e^{-ε})`, and residue integral identity.
* `Papers.«arxiv-2607.19067».hardyUnitSphereFormValues`,
  `Papers.«arxiv-2607.19067».testDomainUnitSphereFormValues`,
  `Papers.«arxiv-2607.19067».fourierTestDomainUnitSphereFormValues`,
  `Papers.«arxiv-2607.19067».sInf_hardyUnitSphereFormValues`,
  `Papers.«arxiv-2607.19067».sInf_testDomainUnitSphereFormValues`,
  `Papers.«arxiv-2607.19067».not_coercive_bbmMetricOp`: vanishing unit-sphere infimum on `H²(ℂ⁻)`
  and on `𝓓₀ = C_c^∞(0, ∞)`, and non-coercivity of `η₀`.

## Source correspondence

* Cauchy-kernel probes, residue evaluation, and Theorem S2 (`main.tex` `fig:metric-collapse`,
  `eq:cauchy`, `eq:collapse-form`, `eq:inf0`; `supp.tex` `thm:S-form-degeneracy`,
  `eq:S-inf-zero`, `eq:S-cauchy`, eqs. (146)--(161)): `cauchyProbeFun`, `cauchyProbeComplex`,
  `cauchyHalfLineState`, `cauchyHardyProbe`, `boundaryMetricForm_cauchyHardyProbe`,
  `integral_one_sub_cos_div_sq_add_sq`, `tendsto_boundaryMetricForm_cauchyHardyProbe`,
  `tendsto_two_mul_one_sub_exp_neg_div`, `sInf_hardyUnitSphereFormValues`,
  `sInf_testDomainUnitSphereFormValues`, `sInf_fourierTestDomainUnitSphereFormValues`,
  `not_coercive_bbmMetricOp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology

private theorem integral_norm_sq_Lp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (G : Lp ℂ 2 μ) : ∫ t : α, ‖G t‖ ^ 2 ∂μ = ‖G‖ ^ 2 := by
  have h : ⟪G, G⟫_ℂ = ∫ t : α, ⟪(G : α → ℂ) t, (G : α → ℂ) t⟫_ℂ ∂μ := L2.inner_def G G
  have heq : (fun t : α ↦ ⟪(G : α → ℂ) t, (G : α → ℂ) t⟫_ℂ) =
      fun t : α ↦ ((‖G t‖ ^ 2 : ℝ) : ℂ) := by ext t; simp
  rw [inner_self_eq_norm_sq_to_K, heq, integral_complex_ofReal] at h
  exact Complex.ofReal_inj.1 (by simpa using h.symm)

/-! ### Cauchy-kernel Hardy probes, exact residue evaluation, and form degeneracy -/

/-- Boundary Cauchy-kernel probe `φ_ε(k) = √(ε/π) / (k - 2π - i ε)` on `ℝ`. -/
def cauchyProbeFun (ε : ℝ) (k : ℝ) : ℂ :=
  ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) / ((k : ℂ) - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ))

theorem cauchyProbeFun_def (ε : ℝ) (k : ℝ) :
    cauchyProbeFun ε k =
      ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) /
        ((k : ℂ) - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ)) := (rfl)

/-- Holomorphic Cauchy-kernel probe `φ_ε(z) = √(ε/π) / (z - 2π - i ε)` on `ℂ \ {2π + i ε}`. -/
def cauchyProbeComplex (ε : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) / (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ))

theorem cauchyProbeComplex_def (ε : ℝ) (z : ℂ) :
    cauchyProbeComplex ε z =
      ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) / (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ)) :=
  (rfl)

@[simp]
theorem cauchyProbeComplex_ofReal (ε : ℝ) (k : ℝ) :
    cauchyProbeComplex ε (k : ℂ) = cauchyProbeFun ε k := (rfl)

/-- Half-line exponential profile `ψ_ε(x) = i √(2ε) e^{(2π i - ε)x}` whose Fourier--Laplace
transform is the Cauchy probe `φ_ε`. -/
def cauchyHalfLineStateFun (ε : ℝ) (x : ℝ) : ℂ :=
  Complex.I * ((Real.sqrt (2 * ε) : ℝ) : ℂ) *
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * (x : ℂ))

theorem cauchyHalfLineStateFun_def (ε : ℝ) (x : ℝ) :
    cauchyHalfLineStateFun ε x =
      Complex.I * ((Real.sqrt (2 * ε) : ℝ) : ℂ) *
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * (x : ℂ)) := (rfl)

private theorem norm_cauchyHalfLineStateFun_sq {ε : ℝ} (_hε : 0 < ε) (x : ℝ) :
    ‖cauchyHalfLineStateFun ε x‖ ^ 2 = 2 * ε * Real.exp (-2 * ε * x) := by
  rw [cauchyHalfLineStateFun_def, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp, mul_pow,
    Real.sq_sqrt (by positivity), show ((2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * (x : ℂ)).re =
      -ε * x by simp, ← Real.exp_nat_mul]
  ring_nf

private theorem integrable_cauchyHalfLineStateFun {ε : ℝ} (hε : 0 < ε) :
    Integrable (cauchyHalfLineStateFun ε) halfLineMeasure := by
  rw [halfLineMeasure_def, ← integrable_norm_iff
    (Continuous.aestronglyMeasurable (by rw [funext (cauchyHalfLineStateFun_def ε)]; fun_prop))]
  have heq : (fun x : ℝ ↦ ‖cauchyHalfLineStateFun ε x‖) =
      fun x : ℝ ↦ Real.sqrt (2 * ε) * Real.exp (-ε * x) := by
    ext x
    rw [cauchyHalfLineStateFun_def, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp,
      show ((2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * (x : ℂ)).re = -ε * x by simp]
  rw [heq]; exact (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hε) 0).const_mul _

private theorem memLp_cauchyHalfLineStateFun {ε : ℝ} (hε : 0 < ε) :
    MemLp (cauchyHalfLineStateFun ε) 2 halfLineMeasure := by
  refine (memLp_two_iff_integrable_sq_norm
    (Continuous.aestronglyMeasurable
      (by rw [funext (cauchyHalfLineStateFun_def ε)]; fun_prop))).2 ?_
  rw [halfLineMeasure_def, funext (norm_cauchyHalfLineStateFun_sq hε)]
  exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _

/-- Normalized half-line state `ψ_ε ∈ L²(ℝ₊)` (`ε > 0`) mapped by `paleyWienerLowerEquiv` to the
Cauchy-kernel Hardy probe `φ_ε`. -/
def cauchyHalfLineState (ε : ℝ) (hε : 0 < ε) : HalfLineL2 :=
  (memLp_cauchyHalfLineStateFun hε).toLp (cauchyHalfLineStateFun ε)

/-- `cauchyHalfLineState ε hε` agrees almost everywhere on `(0, ∞)` with
`cauchyHalfLineStateFun ε`. -/
theorem coeFn_cauchyHalfLineState {ε : ℝ} (hε : 0 < ε) :
    (cauchyHalfLineState ε hε : ℝ → ℂ) =ᵐ[halfLineMeasure] cauchyHalfLineStateFun ε :=
  (memLp_cauchyHalfLineStateFun hε).coeFn_toLp

/-- Unit `L²(ℝ₊)` normalization `‖cauchyHalfLineState ε hε‖ = 1` for `ε > 0`. -/
@[simp]
theorem norm_cauchyHalfLineState {ε : ℝ} (hε : 0 < ε) : ‖cauchyHalfLineState ε hε‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [one_pow, ← integral_norm_sq_Lp_eq]
  have hae : (fun x : ℝ ↦ ‖(cauchyHalfLineState ε hε : ℝ → ℂ) x‖ ^ 2) =ᵐ[halfLineMeasure]
      fun x : ℝ ↦ 2 * ε * Real.exp (-2 * ε * x) :=
    (coeFn_cauchyHalfLineState hε).mono fun x hx ↦ by
      dsimp only; rw [hx, norm_cauchyHalfLineStateFun_sq hε]
  rw [integral_congr_ae hae, halfLineMeasure_def, integral_const_mul,
    integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hε.ne']

/-- Unit-norm Cauchy-kernel probe `φ_ε ∈ H²(ℂ⁻)` for `ε > 0`, constructed as the Paley--Wiener
image of `cauchyHalfLineState ε hε`. -/
def cauchyHardyProbe (ε : ℝ) (hε : 0 < ε) : LowerHalfPlaneHardySpace :=
  paleyWienerLowerEquiv (cauchyHalfLineState ε hε)

theorem cauchyHardyProbe_def (ε : ℝ) (hε : 0 < ε) :
    cauchyHardyProbe ε hε = paleyWienerLowerEquiv (cauchyHalfLineState ε hε) := (rfl)

/-- Unit `H²(ℂ⁻)` normalization `‖cauchyHardyProbe ε hε‖ = 1` for `ε > 0`. -/
theorem norm_cauchyHardyProbe {ε : ℝ} (hε : 0 < ε) : ‖cauchyHardyProbe ε hε‖ = 1 := by
  rw [cauchyHardyProbe_def, LinearIsometryEquiv.norm_map, norm_cauchyHalfLineState]

private theorem fourierLaplace_cauchyHalfLineStateFun {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z.im ≤ 0) :
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (∫ x in Set.Ioi (0 : ℝ),
          cauchyHalfLineStateFun ε x * Complex.exp (-Complex.I * z * (x : ℂ))) =
      cauchyProbeComplex ε z := by
  let a : ℂ := -Complex.I * (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ))
  have ha_re : a.re < 0 := by
    have hre : a.re = z.im - ε := by
      dsimp [a]; simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
    linarith
  have hden_ne : z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hfun : (fun x : ℝ ↦ cauchyHalfLineStateFun ε x * Complex.exp (-Complex.I * z * (x : ℂ))) =
      fun x : ℝ ↦ (Complex.I * ((Real.sqrt (2 * ε) : ℝ) : ℂ)) * Complex.exp (a * (x : ℂ)) := by
    ext x; rw [cauchyHalfLineStateFun_def, mul_assoc, ← Complex.exp_add]; congr 2
    dsimp [a]; linear_combination (-(ε : ℂ) * (x : ℂ)) * Complex.I_sq
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ congrFun hfun x, integral_const_mul,
    integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hsqrt_re : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * ε) = Real.sqrt (ε / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).1 ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg hε.le Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hsqrt : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * ε) : ℝ) : ℂ) =
      ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsqrt_re]
  have hfrac : Complex.I * (-(a⁻¹)) = (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ))⁻¹ := by
    dsimp [a]
    have ha_ne : -Complex.I * (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hden_ne
    field_simp [hden_ne, ha_ne, Complex.I_ne_zero]
  rw [cauchyProbeComplex_def]
  calc
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (Complex.I * ((Real.sqrt (2 * ε) : ℝ) : ℂ) * (-1 / a))
      = (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * ε) : ℝ) : ℂ)) *
          (Complex.I * (-(a⁻¹))) := by rw [neg_div, one_div]; ring
    _ = ((Real.sqrt (ε / Real.pi) : ℝ) : ℂ) /
          (z - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ)) := by
            rw [hsqrt, hfrac, ← div_eq_mul_inv]

/-- Boundary representative of `cauchyHardyProbe ε hε` in `L²(ℝ, dk)`. -/
theorem coeFn_cauchyHardyProbe {ε : ℝ} (hε : 0 < ε) :
    ((cauchyHardyProbe ε hε : LowerHalfPlaneHardySpace) : ℝ → ℂ) =ᵐ[volume] cauchyProbeFun ε := by
  have hint : Integrable (cauchyHalfLineState ε hε : ℝ → ℂ) halfLineMeasure :=
    (integrable_cauchyHalfLineStateFun hε).congr (coeFn_cauchyHalfLineState hε).symm
  rw [cauchyHardyProbe_def, coe_paleyWienerLowerEquiv]
  filter_upwards [coeFn_halfLineFourier_of_integrable hint] with k hk
  rw [hk]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (cauchyHalfLineState ε hε : ℝ → ℂ) x =
      ∫ x in Set.Ioi (0 : ℝ),
        cauchyHalfLineStateFun ε x * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) := by
    rw [← halfLineMeasure_def]
    exact integral_congr_ae ((coeFn_cauchyHalfLineState hε).mono fun x hx ↦ by
      dsimp only; rw [hx, mul_comm])
  rw [hcongr, fourierLaplace_cauchyHalfLineStateFun hε (by simp), cauchyProbeComplex_ofReal]

/-- On `ℂ⁻`, the holomorphic extension of `cauchyHardyProbe ε hε` equals
`cauchyProbeComplex ε`. -/
theorem lowerHalfPlaneFun_cauchyHardyProbe {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ lowerHalfPlaneSet) :
    lowerHalfPlaneFun (cauchyHardyProbe ε hε) z = cauchyProbeComplex ε z := by
  rw [cauchyHardyProbe_def, lowerHalfPlaneFun_paleyWienerLowerEquiv _ hz]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      (cauchyHalfLineState ε hε : ℝ → ℂ) x * Complex.exp (-Complex.I * z * (x : ℂ)) =
      ∫ x in Set.Ioi (0 : ℝ),
        cauchyHalfLineStateFun ε x * Complex.exp (-Complex.I * z * (x : ℂ)) := by
    rw [← halfLineMeasure_def]
    exact integral_congr_ae ((coeFn_cauchyHalfLineState hε).mono fun x hx ↦ by
      dsimp only; rw [hx])
  rw [hcongr, fourierLaplace_cauchyHalfLineStateFun hε (mem_lowerHalfPlaneSet_iff.1 hz).le]

/-- Direct `L²(ℝ)` norm identity `∫_ℝ ‖φ_ε(k)‖² dk = 1` for `ε > 0`. -/
theorem integral_norm_cauchyProbeFun_sq {ε : ℝ} (hε : 0 < ε) :
    ∫ k : ℝ, ‖cauchyProbeFun ε k‖ ^ 2 = 1 := by
  have hn : ‖((cauchyHardyProbe ε hε : LowerHalfPlaneHardySpace) :
      Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 = 1 := by
    change ‖cauchyHardyProbe ε hε‖ ^ 2 = 1; rw [norm_cauchyHardyProbe hε, one_pow]
  rw [← hn, ← integral_norm_sq_Lp_eq]
  exact integral_congr_ae ((coeFn_cauchyHardyProbe hε).mono fun k hk ↦ by dsimp only; rw [hk])

/-- Exact evaluation `‖Δ ψ_ε‖_{L²(ℝ₊)}² = 2(1 - e^{-ε})` by splitting
`(0, ∞) = (0, 1] ∪ (1, ∞)`. -/
theorem norm_shiftDiff_cauchyHalfLineState_sq {ε : ℝ} (hε : 0 < ε) :
    ‖shiftDiff (cauchyHalfLineState ε hε)‖ ^ 2 = 2 * (1 - Real.exp (-ε)) := by
  rw [← integral_norm_sq_Lp_eq]
  have hae : (fun x : ℝ ↦ ‖(shiftDiff (cauchyHalfLineState ε hε) : ℝ → ℂ) x‖ ^ 2) =ᵐ[
      halfLineMeasure]
      fun x : ℝ ↦ ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2 := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ x - 1)
        ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))) halfLineMeasure := by
      refine ⟨by measurability, ?_⟩
      ext s hs
      rw [Measure.map_apply (by measurability) hs, halfLineMeasure_def,
        Measure.restrict_apply (hs.preimage (by measurability)), Measure.restrict_apply hs]
      have hset : (fun x : ℝ ↦ x - 1) ⁻¹' s ∩ Set.Ioi 1 =
          (fun x : ℝ ↦ x - 1) ⁻¹' (s ∩ Set.Ioi 0) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
      rw [hset, (measurePreserving_sub_right volume (1 : ℝ)).measure_preimage
        (hs.inter measurableSet_Ioi).nullMeasurableSet]
    have hshift := hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_cauchyHalfLineState hε)
    refine ae_halfLineMeasure_iff.2 ?_
    filter_upwards [ae_halfLineMeasure_iff.1 (coeFn_shiftDiff (cauchyHalfLineState ε hε)),
      ae_halfLineMeasure_iff.1 (coeFn_cauchyHalfLineState hε),
      (ae_restrict_iff' measurableSet_Ioi).1 hshift] with x hx1 hx2 hx3 hx0
    rw [hx1 hx0]
    by_cases hx_gt : 1 < x
    · have hx3' : (cauchyHalfLineState ε hε : ℝ → ℂ) (x - 1) =
          cauchyHalfLineStateFun ε (x - 1) := hx3 hx_gt
      rw [shiftDiffFun_of_gt_one _ hx_gt, shiftDiffFun_of_gt_one _ hx_gt, hx2 hx0, hx3']
    · rw [shiftDiffFun_of_le_one _ (not_lt.1 hx_gt), shiftDiffFun_of_le_one _ (not_lt.1 hx_gt),
        hx2 hx0]
  rw [integral_congr_ae hae, halfLineMeasure_def]
  have hgt_pt {x : ℝ} (hx : 1 < x) :
      ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2 =
        (1 - Real.exp ε) ^ 2 * (2 * ε * Real.exp (-2 * ε * x)) := by
    rw [shiftDiffFun_of_gt_one _ hx]
    have h1 : cauchyHalfLineStateFun ε (x - 1) =
        (Real.exp ε : ℂ) * cauchyHalfLineStateFun ε x := by
      rw [cauchyHalfLineStateFun_def, cauchyHalfLineStateFun_def]
      have hsplit : (2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * ((x - 1 : ℝ) : ℂ) =
          (ε : ℂ) - 2 * (Real.pi : ℂ) * Complex.I +
            (2 * (Real.pi : ℂ) * Complex.I - (ε : ℂ)) * (x : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one, mul_one, Complex.ofReal_exp]
      ring
    rw [h1, show cauchyHalfLineStateFun ε x - (Real.exp ε : ℂ) * cauchyHalfLineStateFun ε x =
      ((1 - Real.exp ε : ℝ) : ℂ) * cauchyHalfLineStateFun ε x by push_cast; ring,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_cauchyHalfLineStateFun_sq hε]
  have hint_exp0 : IntegrableOn (fun x : ℝ ↦ 2 * ε * Real.exp (-2 * ε * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  have hmeas_sd : Measurable (shiftDiffFun (cauchyHalfLineStateFun ε)) := by
    have hc1 : Continuous (cauchyHalfLineStateFun ε) := by
      rw [funext (cauchyHalfLineStateFun_def ε)]; fun_prop
    rw [shiftDiffFun_def, funext (rightShiftFun_def _)]
    exact hc1.measurable.sub (Measurable.ite measurableSet_Ioi
      (hc1.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  have hint_all : IntegrableOn
      (fun x : ℝ ↦ ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2) (Set.Ioi 0) volume := by
    refine (hint_exp0.const_mul (max 1 ((1 - Real.exp ε) ^ 2))).mono'
      (hmeas_sd.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : 1 < x
    · rw [hgt_pt hx]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · rw [shiftDiffFun_of_le_one _ (not_lt.1 hx), norm_cauchyHalfLineStateFun_sq hε]
      exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
  have hIoc : (∫ x in Set.Ioc (0 : ℝ) 1, ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2) =
      1 - Real.exp (-2 * ε) := by
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) 1, ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2 =
        ∫ x in Set.Ioc (0 : ℝ) 1, 2 * ε * Real.exp (-2 * ε * x) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        rw [shiftDiffFun_of_le_one _ hx.2, norm_cauchyHalfLineStateFun_sq hε]
    have hsplit : (∫ x in Set.Ioi (0 : ℝ), 2 * ε * Real.exp (-2 * ε * x)) =
        (∫ x in Set.Ioc (0 : ℝ) 1, 2 * ε * Real.exp (-2 * ε * x)) +
          ∫ x in Set.Ioi (1 : ℝ), 2 * ε * Real.exp (-2 * ε * x) := by
      conv_lhs => rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_exp0.mono_set Set.Ioc_subset_Ioi_self)
        (hint_exp0.mono_set (Set.Ioi_subset_Ioi zero_le_one))
    have hi0 : (∫ x in Set.Ioi (0 : ℝ), 2 * ε * Real.exp (-2 * ε * x)) = 1 := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [hε.ne']
    have hi1 : (∫ x in Set.Ioi (1 : ℝ), 2 * ε * Real.exp (-2 * ε * x)) = Real.exp (-2 * ε) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 1]
      simp only [mul_one]; field_simp [hε.ne']
    rw [hcongr]; linarith
  have hIoi : (∫ x in Set.Ioi (1 : ℝ), ‖shiftDiffFun (cauchyHalfLineStateFun ε) x‖ ^ 2) =
      (1 - Real.exp ε) ^ 2 * Real.exp (-2 * ε) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ hgt_pt hx, integral_const_mul,
      integral_const_mul, integral_exp_mul_Ioi (by linarith) 1]
    simp only [mul_one]; congr 1; field_simp [hε.ne']
  rw [hIoc, hIoi]
  have hexp_mul : Real.exp ε * Real.exp (-ε) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (-2 * ε) = Real.exp (-ε) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : (1 - Real.exp ε) ^ 2 * Real.exp (-ε) ^ 2 = (Real.exp (-ε) - 1) ^ 2 := by
    rw [← mul_pow]; congr 1; linear_combination -hexp_mul
  rw [hexp2, hprod]; ring

/-- Exact evaluation `boundaryMetricForm (φ_ε) = 2(1 - e^{-ε})` of the BBM boundary quadratic form
on the unit Cauchy-kernel Hardy probe `φ_ε`. -/
theorem boundaryMetricForm_cauchyHardyProbe {ε : ℝ} (hε : 0 < ε) :
    boundaryMetricForm (cauchyHardyProbe ε hε) = 2 * (1 - Real.exp (-ε)) := by
  rw [cauchyHardyProbe_def, boundaryMetricForm_paleyWienerLowerEquiv,
    norm_shiftDiff_cauchyHalfLineState_sq hε]

/-- Exact residue integral `∫_ℝ (1 - \cos u) / (u² + ε²) du = (π / ε)(1 - e^{-ε})` for `ε > 0`. -/
theorem integral_one_sub_cos_div_sq_add_sq {ε : ℝ} (hε : 0 < ε) :
    (∫ u : ℝ, (1 - Real.cos u) / (u ^ 2 + ε ^ 2)) = (Real.pi / ε) * (1 - Real.exp (-ε)) := by
  have hform := boundaryMetricForm_cauchyHardyProbe hε
  rw [boundaryMetricForm_def] at hform
  have hae : (fun k : ℝ ↦ bbmBoundarySymbol k *
        ‖((cauchyHardyProbe ε hε : LowerHalfPlaneHardySpace) :
          Lp ℂ 2 (volume : Measure ℝ)) k‖ ^ 2) =ᵐ[volume]
      fun k : ℝ ↦ (2 * ε / Real.pi) *
        ((1 - Real.cos (k - 2 * Real.pi)) / ((k - 2 * Real.pi) ^ 2 + ε ^ 2)) := by
    filter_upwards [coeFn_cauchyHardyProbe hε] with k hk
    rw [hk, cauchyProbeFun_def, norm_div, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hε.le Real.pi_pos.le)]
    have hden : ‖(k : ℂ) - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ)‖ ^ 2 =
        (k - 2 * Real.pi) ^ 2 + ε ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, show (k : ℂ) - 2 * (Real.pi : ℂ) - Complex.I * (ε : ℂ) =
        ((k - 2 * Real.pi : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.normSq_add_mul_I]; ring
    have hcos : Real.cos (k - 2 * Real.pi) = Real.cos k := by
      have h1 := Real.cos_add_two_pi (k - 2 * Real.pi); ring_nf at h1 ⊢; exact h1.symm
    rw [hden, bbmBoundarySymbol_def, hcos]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ (1 - Real.cos u) / (u ^ 2 + ε ^ 2)) (2 * Real.pi)]
    at hform
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  calc
    (∫ u : ℝ, (1 - Real.cos u) / (u ^ 2 + ε ^ 2))
      = (Real.pi / (2 * ε)) * ((2 * ε / Real.pi) *
          ∫ u : ℝ, (1 - Real.cos u) / (u ^ 2 + ε ^ 2)) := by field_simp [hpi, hε0]
    _ = (Real.pi / (2 * ε)) * (2 * (1 - Real.exp (-ε))) := by rw [hform]
    _ = (Real.pi / ε) * (1 - Real.exp (-ε)) := by field_simp [hε0]

/-- Small-width limit `2(1 - e^{-ε}) → 0` as `ε → 0+`. -/
theorem tendsto_two_mul_one_sub_exp_neg :
    Tendsto (fun ε : ℝ ↦ 2 * (1 - Real.exp (-ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ ↦ 2 * (1 - Real.exp (-ε))) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- As `ε → 0+`, the quadratic form `boundaryMetricForm (cauchyHardyProbe ε)` tends to `0`. -/
theorem tendsto_boundaryMetricForm_cauchyHardyProbe :
    Tendsto (fun ε : {ε : ℝ // 0 < ε} ↦ boundaryMetricForm (cauchyHardyProbe ε.1 ε.2))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  rw [show (fun ε : {ε : ℝ // 0 < ε} ↦ boundaryMetricForm (cauchyHardyProbe ε.1 ε.2)) =
    (fun ε : ℝ ↦ 2 * (1 - Real.exp (-ε))) ∘ Subtype.val from
      funext fun ε ↦ boundaryMetricForm_cauchyHardyProbe ε.2]
  exact tendsto_two_mul_one_sub_exp_neg.comp tendsto_comap

/-- Linear vanishing rate `2(1 - e^{-ε}) / ε → 2` in the small-width limit `ε → 0+`. -/
theorem tendsto_two_mul_one_sub_exp_neg_div :
    Tendsto (fun ε : ℝ ↦ 2 * (1 - Real.exp (-ε)) / ε) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hd : HasDerivAt (fun x : ℝ ↦ 2 * (1 - Real.exp (-x))) 2 0 := by
    simpa using
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)).neg.exp).const_mul 2
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right

/-- Set of quadratic-form values `{boundaryMetricForm F | F ∈ H²(ℂ⁻), ‖F‖ = 1}` on the Hardy unit
sphere. -/
def hardyUnitSphereFormValues : Set ℝ :=
  {q : ℝ | ∃ F : LowerHalfPlaneHardySpace, ‖F‖ = 1 ∧ q = boundaryMetricForm F}

theorem hardyUnitSphereFormValues_def :
    hardyUnitSphereFormValues =
      {q : ℝ | ∃ F : LowerHalfPlaneHardySpace, ‖F‖ = 1 ∧ q = boundaryMetricForm F} := (rfl)

@[simp]
theorem mem_hardyUnitSphereFormValues_iff {q : ℝ} :
    q ∈ hardyUnitSphereFormValues ↔
      ∃ F : LowerHalfPlaneHardySpace, ‖F‖ = 1 ∧ q = boundaryMetricForm F := Iff.rfl

/-- The Hardy unit-sphere form-value set is nonempty. -/
theorem nonempty_hardyUnitSphereFormValues : hardyUnitSphereFormValues.Nonempty :=
  ⟨boundaryMetricForm (cauchyHardyProbe 1 zero_lt_one),
    cauchyHardyProbe 1 zero_lt_one, norm_cauchyHardyProbe zero_lt_one, rfl⟩

/-- The Hardy unit-sphere form-value set is bounded below by `0`. -/
theorem bddBelow_hardyUnitSphereFormValues : BddBelow hardyUnitSphereFormValues :=
  ⟨0, fun _ ⟨F, _, hq⟩ ↦ hq ▸ boundaryMetricForm_nonneg F⟩

/-- Form degeneracy on `H²(ℂ⁻)`: the unit-sphere infimum of `boundaryMetricForm` vanishes. -/
theorem sInf_hardyUnitSphereFormValues : sInf hardyUnitSphereFormValues = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_csInf nonempty_hardyUnitSphereFormValues
      fun _ ⟨F, _, hq⟩ ↦ hq ▸ boundaryMetricForm_nonneg F)
  obtain ⟨ε, hε_lt, hε_pos⟩ :=
    ((tendsto_two_mul_one_sub_exp_neg.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  have hmem : 2 * (1 - Real.exp (-ε)) ∈ hardyUnitSphereFormValues :=
    ⟨cauchyHardyProbe ε hε_pos, norm_cauchyHardyProbe hε_pos,
      (boundaryMetricForm_cauchyHardyProbe hε_pos).symm⟩
  linarith [csInf_le bddBelow_hardyUnitSphereFormValues hmem]

/-- Set of quadratic-form values `{Re ⟪ψ, η₀ ψ⟫ | ψ ∈ C_c^∞(0, ∞), ‖ψ‖_{L²(ℝ₊)} = 1}` on `𝓓₀`. -/
def testDomainUnitSphereFormValues : Set ℝ :=
  {q : ℝ | ∃ ψ : TestDomain, ‖testDomainToL2 ψ‖ = 1 ∧
    q = RCLike.re ⟪testDomainToL2 ψ, bbmMetricOp (testDomainToL2 ψ)⟫_ℂ}

theorem testDomainUnitSphereFormValues_def :
    testDomainUnitSphereFormValues =
      {q : ℝ | ∃ ψ : TestDomain, ‖testDomainToL2 ψ‖ = 1 ∧
        q = RCLike.re ⟪testDomainToL2 ψ, bbmMetricOp (testDomainToL2 ψ)⟫_ℂ} := (rfl)

@[simp]
theorem mem_testDomainUnitSphereFormValues_iff {q : ℝ} :
    q ∈ testDomainUnitSphereFormValues ↔
      ∃ ψ : TestDomain, ‖testDomainToL2 ψ‖ = 1 ∧
        q = RCLike.re ⟪testDomainToL2 ψ, bbmMetricOp (testDomainToL2 ψ)⟫_ℂ := Iff.rfl

/-- Set of boundary quadratic-form values on unit vectors in `𝓕 𝓓₀ ⊆ H²(ℂ⁻)`. -/
def fourierTestDomainUnitSphereFormValues : Set ℝ :=
  {q : ℝ | ∃ ψ : TestDomain, ‖paleyWienerLowerEquiv (testDomainToL2 ψ)‖ = 1 ∧
    q = boundaryMetricForm (paleyWienerLowerEquiv (testDomainToL2 ψ))}

theorem fourierTestDomainUnitSphereFormValues_def :
    fourierTestDomainUnitSphereFormValues =
      {q : ℝ | ∃ ψ : TestDomain, ‖paleyWienerLowerEquiv (testDomainToL2 ψ)‖ = 1 ∧
        q = boundaryMetricForm (paleyWienerLowerEquiv (testDomainToL2 ψ))} := (rfl)

@[simp]
theorem mem_fourierTestDomainUnitSphereFormValues_iff {q : ℝ} :
    q ∈ fourierTestDomainUnitSphereFormValues ↔
      ∃ ψ : TestDomain, ‖paleyWienerLowerEquiv (testDomainToL2 ψ)‖ = 1 ∧
        q = boundaryMetricForm (paleyWienerLowerEquiv (testDomainToL2 ψ)) := Iff.rfl

/-- Unitary agreement between the unit-sphere form values on `𝓓₀` and on `𝓕 𝓓₀`. -/
theorem fourierTestDomainUnitSphereFormValues_eq :
    fourierTestDomainUnitSphereFormValues = testDomainUnitSphereFormValues := by
  ext q; simp [inner_bbmMetricOp_eq_boundaryMetricForm]

private theorem re_inner_bbmMetricOp_self (u : HalfLineL2) :
    RCLike.re ⟪u, bbmMetricOp u⟫_ℂ = ‖shiftDiff u‖ ^ 2 := by
  rw [inner_bbmMetricOp_self, RCLike.re_to_complex, Complex.ofReal_re]

/-- The test-domain unit-sphere form-value set is nonempty. -/
theorem nonempty_testDomainUnitSphereFormValues : testDomainUnitSphereFormValues.Nonempty := by
  obtain ⟨c, hc⟩ := exists_ne (0 : BbmCore)
  have hne : testDomainToL2 c.toTestDomain ≠ 0 := fun h0 ↦ hc <|
    norm_eq_zero.1 (by rw [BbmCore.norm_def, h0, map_zero, norm_zero])
  set α : ℂ := ((‖testDomainToL2 c.toTestDomain‖⁻¹ : ℝ) : ℂ)
  have hnorm : ‖testDomainToL2 (α • c.toTestDomain)‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  exact ⟨_, α • c.toTestDomain, hnorm, rfl⟩

/-- The Fourier test-domain unit-sphere form-value set is nonempty. -/
theorem nonempty_fourierTestDomainUnitSphereFormValues :
    fourierTestDomainUnitSphereFormValues.Nonempty :=
  fourierTestDomainUnitSphereFormValues_eq ▸ nonempty_testDomainUnitSphereFormValues

/-- The test-domain unit-sphere form-value set is bounded below by `0`. -/
theorem bddBelow_testDomainUnitSphereFormValues : BddBelow testDomainUnitSphereFormValues :=
  ⟨0, fun _ ⟨ψ, _, hq⟩ ↦ by rw [hq, re_inner_bbmMetricOp_self]; exact sq_nonneg _⟩

/-- The Fourier test-domain unit-sphere form-value set is bounded below by `0`. -/
theorem bddBelow_fourierTestDomainUnitSphereFormValues :
    BddBelow fourierTestDomainUnitSphereFormValues :=
  fourierTestDomainUnitSphereFormValues_eq ▸ bddBelow_testDomainUnitSphereFormValues

/-- By density of `C_c^∞(0, ∞)` in `L²(ℝ₊)` and `‖η₀‖ ≤ 4`, the unit-sphere infimum of
`⟪ψ, η₀ ψ⟫` on `C_c^∞(0, ∞)` vanishes. -/
theorem sInf_testDomainUnitSphereFormValues : sInf testDomainUnitSphereFormValues = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_csInf nonempty_testDomainUnitSphereFormValues fun _ ⟨ψ, _, hq⟩ ↦ by
      rw [hq, re_inner_bbmMetricOp_self]; exact sq_nonneg _)
  obtain ⟨ε, hε_lt, hε_pos⟩ :=
    ((tendsto_two_mul_one_sub_exp_neg.eventually (gt_mem_nhds (half_pos hδ))).and
      self_mem_nhdsWithin).exists
  let u : HalfLineL2 := cauchyHalfLineState ε hε_pos
  have hu_norm : ‖u‖ = 1 := norm_cauchyHalfLineState hε_pos
  let r : ℝ := min (1 / 2) (δ / 32)
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 (denseRange_testDomainToL2 u) r
    (lt_min (by norm_num) (by positivity))
  rw [dist_eq_norm] at hdist
  have hψ_pos : 0 < ‖testDomainToL2 ψ‖ := by
    have hrev := norm_sub_norm_le u (testDomainToL2 ψ)
    have hr1 : r ≤ 1 / 2 := min_le_left _ _
    rw [hu_norm] at hrev; linarith
  set α : ℂ := ((‖testDomainToL2 ψ‖⁻¹ : ℝ) : ℂ)
  let φ : TestDomain := α • ψ
  let v : HalfLineL2 := testDomainToL2 φ
  have hv_norm : ‖v‖ = 1 := by
    change ‖testDomainToL2 (α • ψ)‖ = 1
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hψ_pos.le),
      inv_mul_cancel₀ hψ_pos.ne']
  have hvu : ‖v - u‖ < 2 * r := by
    have hvψ : v - testDomainToL2 ψ = (α - 1) • testDomainToL2 ψ := by
      change testDomainToL2 (α • ψ) - testDomainToL2 ψ = _
      rw [map_smul, sub_smul, one_smul]
    have hvψ_norm : ‖v - testDomainToL2 ψ‖ = |1 - ‖testDomainToL2 ψ‖| := by
      have hα1 : α - 1 = ((‖testDomainToL2 ψ‖⁻¹ - 1 : ℝ) : ℂ) := by
        dsimp only [α]; push_cast; rfl
      rw [hvψ, norm_smul, hα1, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      calc
        |1 - ‖testDomainToL2 ψ‖⁻¹| * ‖testDomainToL2 ψ‖
          = |(1 - ‖testDomainToL2 ψ‖⁻¹) * ‖testDomainToL2 ψ‖| := by
              rw [abs_mul, abs_of_pos hψ_pos]
        _ = |‖testDomainToL2 ψ‖ - 1| := by congr 1; field_simp [hψ_pos.ne']
        _ = |1 - ‖testDomainToL2 ψ‖| := abs_sub_comm _ _
    have habs : |1 - ‖testDomainToL2 ψ‖| ≤ ‖u - testDomainToL2 ψ‖ := by
      rw [← hu_norm]; exact abs_norm_sub_norm_le u (testDomainToL2 ψ)
    calc
      ‖v - u‖ = ‖(v - testDomainToL2 ψ) + (testDomainToL2 ψ - u)‖ := by abel_nf
      _ ≤ ‖v - testDomainToL2 ψ‖ + ‖testDomainToL2 ψ - u‖ := norm_add_le _ _
      _ = |1 - ‖testDomainToL2 ψ‖| + ‖u - testDomainToL2 ψ‖ := by
            rw [hvψ_norm, norm_sub_rev (testDomainToL2 ψ) u]
      _ < 2 * r := by linarith
  have hdiff_form :
      RCLike.re ⟪v, bbmMetricOp v⟫_ℂ - RCLike.re ⟪u, bbmMetricOp u⟫_ℂ ≤ 8 * ‖v - u‖ := by
    have hid : ⟪v, bbmMetricOp v⟫_ℂ - ⟪u, bbmMetricOp u⟫_ℂ =
        ⟪v - u, bbmMetricOp v⟫_ℂ + ⟪u, bbmMetricOp (v - u)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    calc
      RCLike.re ⟪v, bbmMetricOp v⟫_ℂ - RCLike.re ⟪u, bbmMetricOp u⟫_ℂ
        = RCLike.re (⟪v, bbmMetricOp v⟫_ℂ - ⟪u, bbmMetricOp u⟫_ℂ) := (map_sub _ _ _).symm
      _ ≤ ‖⟪v, bbmMetricOp v⟫_ℂ - ⟪u, bbmMetricOp u⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖⟪v - u, bbmMetricOp v⟫_ℂ‖ + ‖⟪u, bbmMetricOp (v - u)⟫_ℂ‖ := by
            rw [hid]; exact norm_add_le _ _
      _ ≤ ‖v - u‖ * ‖bbmMetricOp v‖ + ‖u‖ * ‖bbmMetricOp (v - u)‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖v - u‖ * (4 * ‖v‖) + ‖u‖ * (4 * ‖v - u‖) := by
            gcongr
            · exact (bbmMetricOp.le_opNorm v).trans
                (mul_le_mul_of_nonneg_right norm_bbmMetricOp_le_four (norm_nonneg _))
            · exact (bbmMetricOp.le_opNorm (v - u)).trans
                (mul_le_mul_of_nonneg_right norm_bbmMetricOp_le_four (norm_nonneg _))
      _ = 8 * ‖v - u‖ := by rw [hv_norm, hu_norm]; ring
  have hu_form : RCLike.re ⟪u, bbmMetricOp u⟫_ℂ = 2 * (1 - Real.exp (-ε)) := by
    rw [re_inner_bbmMetricOp_self, norm_shiftDiff_cauchyHalfLineState_sq hε_pos]
  have hr2 : r ≤ δ / 32 := min_le_right _ _
  have hmem : RCLike.re ⟪v, bbmMetricOp v⟫_ℂ ∈ testDomainUnitSphereFormValues :=
    ⟨φ, hv_norm, rfl⟩
  linarith [csInf_le bddBelow_testDomainUnitSphereFormValues hmem]

/-- The unit-sphere infimum of `boundaryMetricForm` on `𝓕 𝓓₀ ⊆ H²(ℂ⁻)` vanishes. -/
theorem sInf_fourierTestDomainUnitSphereFormValues :
    sInf fourierTestDomainUnitSphereFormValues = 0 := by
  rw [fourierTestDomainUnitSphereFormValues_eq, sInf_testDomainUnitSphereFormValues]

/-- The BBM metric operator `η₀ = Δ† Δ` is not coercive on `𝓓₀ = C_c^∞(0, ∞)`. -/
theorem not_coercive_bbmMetricOp :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ ψ : TestDomain,
      c * ‖testDomainToL2 ψ‖ ^ 2 ≤
        RCLike.re ⟪testDomainToL2 ψ, bbmMetricOp (testDomainToL2 ψ)⟫_ℂ := by
  rintro ⟨c, hc, hbound⟩
  have hle : c ≤ sInf testDomainUnitSphereFormValues :=
    le_csInf nonempty_testDomainUnitSphereFormValues fun q ⟨ψ, hnorm, hq⟩ ↦ by
      have h := hbound ψ; rwa [hnorm, one_pow, mul_one, ← hq] at h
  rw [sInf_testDomainUnitSphereFormValues] at hle; linarith

end Papers.arxiv_2607_19067
