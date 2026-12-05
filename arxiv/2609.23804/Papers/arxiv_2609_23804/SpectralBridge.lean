module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2609_23804.MeasureModel
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Spectral Bridge and Essential Spectrum

Operator-theoretic foundations for James Tian, *Normalized Orbit Frames and Essential Spectrum*
(`arXiv:2609.23804`, Sections 2–4):

* Bounded multiplication operators `multZ` by `z` on `Lp ℂ 2 μ`, their Hilbert adjoints,
  normality, powers applied to the constant function `1`, and self-adjointness on `ℝ`.
* Purely atomic measures on the open unit disk `Metric.ball (0 : ℂ) 1`, their normalized
  singleton eigenbasis (`atomONB`, `atomHilbertBasis`), invertibility when bounded away from `0`
  (`isUnit_multZ_of_norm_ge`), and exact essential spectrum
  `closure (Set.range lam) ∩ Metric.sphere (0 : ℂ) 1` when isolated in the open disk
  (`essentialSpectrum_multZ_atomic`).
* Cyclic spectral representation (`scalarSpectralMeasure`, `cyclicSubspace`,
  `cyclicSpectralEquiv`) of a bounded normal operator via the continuous functional calculus
  and Riesz–Markov–Kakutani theorem, totality from a normalized orbit frame, and real support
  in the self-adjoint case.

## Main declarations

* `oneLp`, `multBy`, `multZ`, `isStarNormal_multZ`, `adjoint_multZ`, `multZ_pow_one_ae_eq`,
  `isSelfAdjoint_multZ_of_real`
* `atomicMeasure`, `support_atomicMeasure`, `atomONB`, `atomHilbertBasis`,
  `isUnit_multZ_of_norm_ge`, `essentialSpectrum_multZ_atomic`
* `scalarSpectralMeasure`, `cyclicSubspace`, `cyclicSpectralEquiv`,
  `cyclicSubspace_eq_top_of_isHilbertFrame`,
  `support_scalarSpectralMeasure_subset_real_of_isSelfAdjoint`

## Source correspondence

From `orbit.tex` (`arXiv:2609.23804`):

* Section 1 & Subsection 3.1: `scalarSpectralMeasure`, `cyclicSubspace`,
  `cyclicSpectralEquiv`, `cyclicSubspace_eq_top_of_isHilbertFrame`,
  `support_scalarSpectralMeasure_subset_real_of_isSelfAdjoint`.
* Section 2: `atomicMeasure`, `atomONB`,
  `atomHilbertBasis`, `inner_atomONB_apply`.
* Section 3 Remark (lines 586–592) & Section 4:
  `support_atomicMeasure`, `isUnit_multZ_of_norm_ge`, `essentialSpectrum_multZ_atomic`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate CompactlySupported

namespace Papers.arxiv_2609_23804

/-! ### Multiplication Operators on `Lp ℂ 2 μ` -/

section MultZ

/-- The constant function `1` in `Lp ℂ 2 μ` for a finite measure `μ` on `ℂ`. -/
@[expose] noncomputable def oneLp (μ : Measure ℂ) [IsFiniteMeasure μ] : Lp ℂ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ)

/-- Definitional unfolding of `oneLp`. -/
theorem oneLp_def (μ : Measure ℂ) [IsFiniteMeasure μ] :
    oneLp μ = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) := rfl

/-- Almost everywhere, `oneLp μ` equals `1`. -/
theorem oneLp_ae_eq (μ : Measure ℂ) [IsFiniteMeasure μ] :
    (oneLp μ : ℂ → ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
  rw [oneLp_def]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ _) (c := (1 : ℂ))] with z hz
  rw [hz, Set.indicator_of_mem (Set.mem_univ z)]

/-- Self-inner product of `oneLp μ` equals the total mass `μ.real Set.univ`. -/
theorem inner_oneLp_self (μ : Measure ℂ) [IsFiniteMeasure μ] :
    ⟪oneLp μ, oneLp μ⟫_ℂ = (μ.real Set.univ : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(oneLp μ : ℂ → ℂ) z, (oneLp μ : ℂ → ℂ) z⟫_ℂ) =ᵐ[μ] fun _ ↦ (1 : ℂ) := by
    filter_upwards [oneLp_ae_eq μ] with z hz
    simp [hz]
  rw [integral_congr_ae hae, integral_const, Complex.real_smul, mul_one]

private lemma memLp_mul_of_ae_norm_le {μ : Measure ℂ} {φ : ℂ → ℂ}
    (hφ : Measurable φ) {C : ℝ} (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) (f : Lp ℂ 2 μ) :
    MemLp (fun z ↦ φ z * f z) 2 μ := by
  have hae_meas : AEStronglyMeasurable (fun z ↦ φ z * f z) μ :=
    hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).of_le_mul (c := C) hae_meas ?_
  filter_upwards [hbd] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg (f z))

private noncomputable def multByLinearMap (μ : Measure ℂ) (φ : ℂ → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_mul_of_ae_norm_le hφ hbd f).toLp (fun z ↦ φ z * f z)
  map_add' f g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_mul_of_ae_norm_le hφ hbd (f + g)).coeFn_toLp,
      (memLp_mul_of_ae_norm_le hφ hbd f).coeFn_toLp,
      (memLp_mul_of_ae_norm_le hφ hbd g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul_of_ae_norm_le hφ hbd f).toLp _)
        ((memLp_mul_of_ae_norm_le hφ hbd g).toLp _)] with z h1 h2 h3 hadd1 hadd2
    rw [h1, hadd2, Pi.add_apply, h2, h3, hadd1, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [Lp.ext_iff, RingHom.id_apply]
    filter_upwards [(memLp_mul_of_ae_norm_le hφ hbd (c • f)).coeFn_toLp,
      (memLp_mul_of_ae_norm_le hφ hbd f).coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mul_of_ae_norm_le hφ hbd f).toLp _)] with z h1 h2 hsm1 hsm2
    rw [h1, hsm2, Pi.smul_apply, smul_eq_mul, h2, hsm1, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma norm_multByLinearMap_le (μ : Measure ℂ) (φ : ℂ → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) (f : Lp ℂ 2 μ) :
    ‖multByLinearMap μ φ hφ hbd f‖ ≤ C * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hle : eLpNorm ((multByLinearMap μ φ hφ hbd f : Lp ℂ 2 μ) : ℂ → ℂ) 2 μ ≤
      ENNReal.ofReal C * eLpNorm (f : ℂ → ℂ) 2 μ := by
    calc eLpNorm ((multByLinearMap μ φ hφ hbd f : Lp ℂ 2 μ) : ℂ → ℂ) 2 μ
        = eLpNorm (fun z ↦ φ z * f z) 2 μ :=
            eLpNorm_congr_ae (g := fun z ↦ φ z * f z)
              (memLp_mul_of_ae_norm_le hφ hbd f).coeFn_toLp
      _ ≤ eLpNorm (fun z ↦ C * ‖f z‖) 2 μ := by
          have hmono : ∀ᵐ z ∂μ, ‖φ z * f z‖ ≤ ‖C * ‖f z‖‖ := by
            filter_upwards [hbd] with z hz
            rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
          exact eLpNorm_mono_ae (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) hmono
      _ = ENNReal.ofReal C * eLpNorm (f : ℂ → ℂ) 2 μ := by
          have heq : (fun z ↦ C * ‖f z‖) = C • (fun z ↦ ‖f z‖) := rfl
          rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hC, eLpNorm_norm]
          exact Lp.aestronglyMeasurable f
  calc ENNReal.toReal (eLpNorm _ 2 μ)
      ≤ ENNReal.toReal (ENNReal.ofReal C * eLpNorm (f : ℂ → ℂ) 2 μ) :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
    _ = C * ENNReal.toReal (eLpNorm (f : ℂ → ℂ) 2 μ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- Bounded multiplication operator `f ↦ φ * f` on `Lp ℂ 2 μ` for a measurable `φ` bounded a.e. by
`C ≥ 0`. -/
noncomputable def multBy (μ : Measure ℂ) (φ : ℂ → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (multByLinearMap μ φ hφ hbd).mkContinuous C (norm_multByLinearMap_le μ φ hφ hC hbd)

/-- Almost-everywhere action of `multBy`. -/
theorem multBy_ae_eq (μ : Measure ℂ) (φ : ℂ → ℂ) (hφ : Measurable φ)
    {C : ℝ} (_hC : 0 ≤ C) (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) (f : Lp ℂ 2 μ) :
    (multBy μ φ hφ _hC hbd f : ℂ → ℂ) =ᵐ[μ] fun z ↦ φ z * f z :=
  (memLp_mul_of_ae_norm_le hφ hbd f).coeFn_toLp

/-- Operator norm bound `‖multBy μ φ hφ hC hbd‖ ≤ C`. -/
theorem norm_multBy_le (μ : Measure ℂ) (φ : ℂ → ℂ) (hφ : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) :
    ‖multBy μ φ hφ hC hbd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC (norm_multByLinearMap_le μ φ hφ hC hbd)

/-- The Hilbert adjoint of `multBy μ φ ...` is multiplication by `z ↦ starRingEnd ℂ (φ z)`. -/
theorem adjoint_multBy (μ : Measure ℂ) (φ : ℂ → ℂ) (hφ : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ C) :
    ContinuousLinearMap.adjoint (multBy μ φ hφ hC hbd) =
      multBy μ (fun z ↦ starRingEnd ℂ (φ z)) (Complex.continuous_conj.measurable.comp hφ) hC
        (by filter_upwards [hbd] with z hz; simpa using hz) := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [multBy_ae_eq μ φ hφ hC hbd g,
    multBy_ae_eq μ (fun z ↦ starRingEnd ℂ (φ z))
      (Complex.continuous_conj.measurable.comp hφ) hC
      (by filter_upwards [hbd] with z hz; simpa using hz) f] with z hzg hzf
  simp [hzg, hzf, RCLike.inner_apply, map_mul, mul_comm, mul_left_comm]

private lemma ae_norm_le_of_closedBall_compl {μ : Measure ℂ} {R : ℝ}
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    ∀ᵐ z ∂μ, ‖z‖ ≤ R := by
  rw [ae_iff]
  refine measure_mono_null (fun z hz ↦ ?_) hsupp
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- Multiplication by the coordinate function `z` on `Lp ℂ 2 μ` for a measure `μ`
supported on `Metric.closedBall (0 : ℂ) R`. -/
@[expose] noncomputable def multZ (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  multBy μ id measurable_id hR (by
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) hsupp
    simpa [Metric.mem_closedBall, dist_zero_right] using hz)

/-- Definitional unfolding of `multZ`. -/
theorem multZ_def (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    multZ μ hR hsupp = multBy μ id measurable_id hR (by
      rw [ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hsupp
      simpa [Metric.mem_closedBall, dist_zero_right] using hz) := rfl

/-- Almost everywhere, `multZ μ hR hsupp f` agrees with `z ↦ z * f z`. -/
theorem multZ_ae_eq (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (f : Lp ℂ 2 μ) :
    (multZ μ hR hsupp f : ℂ → ℂ) =ᵐ[μ] fun z ↦ z * f z :=
  multBy_ae_eq μ id measurable_id hR _ f

/-- The Hilbert adjoint of `multZ μ hR hsupp` is multiplication by `starRingEnd ℂ`. -/
theorem adjoint_multZ (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    ContinuousLinearMap.adjoint (multZ μ hR hsupp) =
      multBy μ (starRingEnd ℂ) Complex.continuous_conj.measurable hR
        (by filter_upwards [ae_norm_le_of_closedBall_compl hsupp] with z hz; simpa using hz) :=
  adjoint_multBy μ id measurable_id hR _

/-- Almost everywhere, `(adjoint (multZ μ hR hsupp)) f` agrees with `z ↦ starRingEnd ℂ z * f z`. -/
theorem adjoint_multZ_ae_eq (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (f : Lp ℂ 2 μ) :
    ((ContinuousLinearMap.adjoint (multZ μ hR hsupp)) f : ℂ → ℂ) =ᵐ[μ]
      fun z ↦ starRingEnd ℂ z * f z := by
  rw [adjoint_multZ]
  exact multBy_ae_eq _ _ _ _ _ f

/-- Multiplication by `z` on `Lp ℂ 2 μ` is a normal operator. -/
theorem isStarNormal_multZ (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) :
    IsStarNormal (multZ μ hR hsupp) := by
  refine ⟨?_⟩
  ext f
  change ((ContinuousLinearMap.adjoint (multZ μ hR hsupp)) (multZ μ hR hsupp f) : ℂ → ℂ) =ᵐ[μ]
    (multZ μ hR hsupp ((ContinuousLinearMap.adjoint (multZ μ hR hsupp)) f) : ℂ → ℂ)
  filter_upwards [adjoint_multZ_ae_eq μ hR hsupp (multZ μ hR hsupp f),
    multZ_ae_eq μ hR hsupp f,
    multZ_ae_eq μ hR hsupp ((ContinuousLinearMap.adjoint (multZ μ hR hsupp)) f),
    adjoint_multZ_ae_eq μ hR hsupp f] with z h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- Almost everywhere, `(multZ μ hR hsupp ^ n) f` equals `z ↦ z ^ n * f z`. -/
theorem multZ_pow_ae_eq (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (n : ℕ) (f : Lp ℂ 2 μ) :
    ((multZ μ hR hsupp ^ n) f : ℂ → ℂ) =ᵐ[μ] fun z ↦ z ^ n * f z := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ']
    change ((multZ μ hR hsupp) ((multZ μ hR hsupp ^ n) f) : ℂ → ℂ) =ᵐ[μ] fun z ↦ z ^ (n + 1) * f z
    filter_upwards [multZ_ae_eq μ hR hsupp ((multZ μ hR hsupp ^ n) f), ih] with z h1 h2
    rw [h1, h2, pow_succ', mul_assoc]

/-- Almost everywhere, `(multZ μ hR hsupp ^ n) (oneLp μ)` equals `z ↦ z ^ n`. -/
theorem multZ_pow_one_ae_eq (μ : Measure ℂ) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (n : ℕ) :
    ((multZ μ hR hsupp ^ n) (oneLp μ) : ℂ → ℂ) =ᵐ[μ] fun z ↦ z ^ n := by
  filter_upwards [multZ_pow_ae_eq μ hR hsupp n (oneLp μ), oneLp_ae_eq μ] with z h1 h2
  rw [h1, h2, mul_one]

/-- When `μ` is supported on the real axis (`μ {z : ℂ | z.im ≠ 0} = 0`), `multZ μ hR hsupp` is
self-adjoint. -/
theorem isSelfAdjoint_multZ_of_real (μ : Measure ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : μ (Metric.closedBall (0 : ℂ) R)ᶜ = 0) (hreal : μ {z : ℂ | z.im ≠ 0} = 0) :
    IsSelfAdjoint (multZ μ hR hsupp) := by
  rw [isSelfAdjoint_iff]
  change ContinuousLinearMap.adjoint (multZ μ hR hsupp) = multZ μ hR hsupp
  ext f
  have him : ∀ᵐ z ∂μ, z.im = 0 := by
    rw [ae_iff]
    exact hreal
  filter_upwards [adjoint_multZ_ae_eq μ hR hsupp f, multZ_ae_eq μ hR hsupp f, him] with z h1 h2 hz
  rw [h1, h2]
  have hconj : starRingEnd ℂ z = z := Complex.ext rfl (by simp [hz])
  rw [hconj]

end MultZ

/-! ### Atomic Measures, Eigenbasis, and Essential Spectrum -/

section AtomicDiagonal

/-- Purely atomic measure `∑ j, w j • δ_{lam j}` on `ℂ`. -/
@[expose] noncomputable def atomicMeasure {ι : Type*} (lam : ι → ℂ) (w : ι → ℝ) : Measure ℂ :=
  Measure.sum (fun j : ι ↦ ENNReal.ofReal (w j) • Measure.dirac (lam j))

/-- Definitional unfolding of `atomicMeasure`. -/
theorem atomicMeasure_def {ι : Type*} (lam : ι → ℂ) (w : ι → ℝ) :
    atomicMeasure lam w =
      Measure.sum (fun j : ι ↦ ENNReal.ofReal (w j) • Measure.dirac (lam j)) := rfl

/-- Evaluation of `atomicMeasure lam w` on a measurable set `s`. -/
@[simp]
theorem atomicMeasure_apply {ι : Type*} (lam : ι → ℂ) (w : ι → ℝ) {s : Set ℂ}
    (hs : MeasurableSet s) :
    atomicMeasure lam w s = ∑' j : ι, ENNReal.ofReal (w j) * Measure.dirac (lam j) s := by
  rw [atomicMeasure_def, Measure.sum_apply _ hs]
  simp [smul_eq_mul]

/-- An atomic measure with positive summable weights is a finite measure. -/
theorem isFiniteMeasure_atomicMeasure {ι : Type*} {lam : ι → ℂ} {w : ι → ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) :
    IsFiniteMeasure (atomicMeasure lam w) := by
  refine ⟨?_⟩
  rw [atomicMeasure_apply lam w MeasurableSet.univ]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hw_pos j).le) hw_sum]
  exact ENNReal.ofReal_lt_top

/-- If all atoms lie in `Metric.ball (0 : ℂ) 1`, `atomicMeasure lam w` vanishes outside
`Metric.closedBall (0 : ℂ) 1`. -/
theorem atomicMeasure_closedBall_compl {ι : Type*} {lam : ι → ℂ} {w : ι → ℝ}
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) :
    atomicMeasure lam w (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
  have hmeas : MeasurableSet (Metric.closedBall (0 : ℂ) 1)ᶜ :=
    (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).measurableSet.compl
  rw [atomicMeasure_apply lam w hmeas]
  refine tsum_eq_zero_iff.mpr fun j ↦ ?_
  have hnot : lam j ∉ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [Set.notMem_compl_iff]
    exact Metric.ball_subset_closedBall (hlam j)
  rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hnot, mul_zero]

/-- If all atoms lie in `Metric.ball (0 : ℂ) 1`, `atomicMeasure lam w` assigns zero mass to the
unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem atomicMeasure_sphere {ι : Type*} {lam : ι → ℂ} {w : ι → ℝ}
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) :
    atomicMeasure lam w (Metric.sphere (0 : ℂ) 1) = 0 := by
  have hmeas : MeasurableSet (Metric.sphere (0 : ℂ) 1) :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).measurableSet
  rw [atomicMeasure_apply lam w hmeas]
  refine tsum_eq_zero_iff.mpr fun j ↦ ?_
  have hnot : lam j ∉ Metric.sphere (0 : ℂ) 1 := by
    have hlt := hlam j
    simp only [Metric.mem_ball, dist_zero_right] at hlt
    simp [hlt.ne]
  rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hnot, mul_zero]

/-- The topological support of `atomicMeasure lam w` (for `w j > 0`) is
`closure (Set.range lam)`. -/
theorem support_atomicMeasure {ι : Type*} {lam : ι → ℂ} {w : ι → ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) :
    (atomicMeasure lam w).support = closure (Set.range lam) := by
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  refine Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hnot
    have hmeas := (isClosed_closure (s := Set.range lam)).measurableSet.compl
    have hzero : atomicMeasure lam w (closure (Set.range lam))ᶜ = 0 := by
      rw [atomicMeasure_apply lam w hmeas]
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      have hj : lam j ∉ (closure (Set.range lam))ᶜ :=
        Set.notMem_compl_iff.mpr (subset_closure ⟨j, rfl⟩)
      rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hj, mul_zero]
    apply hz
    rw [eventually_smallSets]
    refine ⟨(closure (Set.range lam))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hnot, ?_⟩
    intro s hs hpos
    exact hpos.ne' (measure_mono_null hs hzero)
  · refine (Measure.isClosed_support (μ := atomicMeasure lam w)).closure_subset_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [Measure.mem_support_iff]
    intro hU
    obtain ⟨W, hW_nhds, hW_zero⟩ := eventually_smallSets.mp hU
    obtain ⟨V, hVW, hVopen, hjV⟩ := mem_nhds_iff.mp hW_nhds
    have hpos : 0 < atomicMeasure lam w V := by
      rw [atomicMeasure_apply lam w hVopen.measurableSet]
      have hle : ENNReal.ofReal (w j) * Measure.dirac (lam j) V ≤
          ∑' k : ι, ENNReal.ofReal (w k) * Measure.dirac (lam k) V :=
        le_tsum (fun k : ι ↦ ENNReal.ofReal (w k) * Measure.dirac (lam k) V) j
      have hterm : 0 < ENNReal.ofReal (w j) * Measure.dirac (lam j) V := by
        rw [Measure.dirac_apply_of_mem hjV, mul_one]
        exact ENNReal.ofReal_pos.mpr (hw_pos j)
      exact lt_of_lt_of_le hterm hle
    exact (hW_zero V hVW) hpos

/-- Single-atom mass `(atomicMeasure lam w) {lam j} = ENNReal.ofReal (w j)` when `lam` is
injective. -/
theorem atomicMeasure_singleton {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    (w : ι → ℝ) (j : ι) :
    atomicMeasure lam w {lam j} = ENNReal.ofReal (w j) := by
  rw [atomicMeasure_apply lam w (MeasurableSet.singleton (lam j)), tsum_eq_single j]
  · simp
  · intro k hkj
    have hnot : lam k ∉ ({lam j} : Set ℂ) := by
      simp [hinj.ne hkj]
    rw [Measure.dirac_apply' (lam k) (MeasurableSet.singleton (lam j)),
      Set.indicator_of_notMem hnot, mul_zero]

/-- Normalized singleton eigenfunction `e_j = w_j⁻¹ᐟ² χ_{λ_j}` in `Lp ℂ 2 (atomicMeasure lam w)`. -/
@[expose] noncomputable def atomONB {ι : Type*} (lam : ι → ℂ) (w : ι → ℝ) (j : ι) :
    Lp ℂ 2 (atomicMeasure lam w) := by
  classical
  exact if h : IsFiniteMeasure (atomicMeasure lam w) then
    indicatorConstLp 2 (MeasurableSet.singleton (lam j)) (measure_ne_top _ _)
      ((Real.sqrt (w j))⁻¹ : ℂ)
  else 0

/-- Almost-everywhere formula for `atomONB lam w j`. -/
theorem atomONB_ae_eq {ι : Type*} {lam : ι → ℂ} {w : ι → ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) (j : ι) :
    (atomONB lam w j : ℂ → ℂ) =ᵐ[atomicMeasure lam w]
      ({lam j} : Set ℂ).indicator fun _ ↦ ((Real.sqrt (w j))⁻¹ : ℂ) := by
  classical
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  simp only [atomONB, hfin, ↓reduceDIte]
  exact indicatorConstLp_coeFn

/-- Inner product `⟪atomONB lam w j, f⟫_ℂ` equals `√(w j) * f (lam j)`. -/
theorem inner_atomONB_apply {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) (j : ι)
    (f : Lp ℂ 2 (atomicMeasure lam w)) :
    ⟪atomONB lam w j, f⟫_ℂ = (Real.sqrt (w j) : ℂ) * (f : ℂ → ℂ) (lam j) := by
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(atomONB lam w j : ℂ → ℂ) z, (f : ℂ → ℂ) z⟫_ℂ) =ᵐ[atomicMeasure lam w]
      ({lam j} : Set ℂ).indicator fun z ↦ ((Real.sqrt (w j))⁻¹ : ℂ) * (f : ℂ → ℂ) z := by
    filter_upwards [atomONB_ae_eq hw_pos hw_sum j] with z hz
    rw [hz]
    by_cases hzj : z ∈ ({lam j} : Set ℂ)
    · simp [hzj, RCLike.inner_apply, mul_comm]
    · simp [hzj]
  rw [integral_congr_ae hae, integral_indicator (MeasurableSet.singleton (lam j)),
    Measure.restrict_singleton, integral_smul_measure, integral_dirac,
    atomicMeasure_singleton hinj w j, ENNReal.toReal_ofReal (hw_pos j).le]
  have hw_eq : (w j : ℂ) = (Real.sqrt (w j) : ℂ) * (Real.sqrt (w j) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (hw_pos j).le).symm
  have hne : (Real.sqrt (w j) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hw_pos j)).ne'
  rw [Complex.real_smul, hw_eq]
  field_simp [hne]

/-- `(atomONB lam w j)_{j : ι}` is an orthonormal family in `Lp ℂ 2 (atomicMeasure lam w)`. -/
theorem orthonormal_atomONB {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) :
    Orthonormal ℂ (atomONB lam w) := by
  classical
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_atomONB_apply hinj hw_pos hw_sum i (atomONB lam w j)]
  have hae := atomONB_ae_eq (lam := lam) hw_pos hw_sum j
  have hpos_sing : 0 < atomicMeasure lam w {lam i} := by
    rw [atomicMeasure_singleton hinj w i]
    exact ENNReal.ofReal_pos.mpr (hw_pos i)
  have hat : (atomONB lam w j : ℂ → ℂ) (lam i) =
      ({lam j} : Set ℂ).indicator (fun _ ↦ ((Real.sqrt (w j))⁻¹ : ℂ)) (lam i) := by
    by_contra hne
    have hnull : atomicMeasure lam w {lam i} = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) hae
      rw [mem_singleton_iff] at hz
      rwa [hz]
    exact hpos_sing.ne' hnull
  rw [hat]
  by_cases hij : i = j
  · subst hij
    have hne : (Real.sqrt (w i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hw_pos i)).ne'
    simp [mul_inv_cancel₀ hne]
  · have hnot : lam i ∉ ({lam j} : Set ℂ) := by simp [hinj.ne hij]
    simp [hij, hnot]

/-- Orthonormal basis `(atomONB lam w j)_{j : ι}` of `Lp ℂ 2 (atomicMeasure lam w)`. -/
@[expose] noncomputable def atomHilbertBasis {ι : Type*} {lam : ι → ℂ}
    (hinj : Function.Injective lam) {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) :
    HilbertBasis ι ℂ (Lp ℂ 2 (atomicMeasure lam w)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_atomONB hinj hw_pos hw_sum) <| by
    have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
    rw [Submodule.eq_bot_iff]
    intro f hf
    rw [Submodule.mem_orthogonal] at hf
    have hfj : ∀ j : ι, (f : ℂ → ℂ) (lam j) = 0 := by
      intro j
      have h0 := hf (atomONB lam w j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [inner_atomONB_apply hinj hw_pos hw_sum j f, mul_eq_zero] at h0
      have hne : (Real.sqrt (w j) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hw_pos j)).ne'
      exact h0.resolve_left hne
    rw [Lp.ext_iff]
    have hf0 : (f : ℂ → ℂ) =ᵐ[atomicMeasure lam w] 0 := by
      have hmeas : MeasurableSet {z : ℂ | (f : ℂ → ℂ) z ≠ 0} :=
        (Lp.stronglyMeasurable f).measurable (MeasurableSet.singleton (0 : ℂ)).compl
      have hset : {z : ℂ | ¬ (f : ℂ → ℂ) z = (0 : ℂ → ℂ) z} = {z : ℂ | (f : ℂ → ℂ) z ≠ 0} := rfl
      rw [Filter.EventuallyEq, ae_iff, hset, atomicMeasure_apply lam w hmeas]
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      have hnot : lam j ∉ {z : ℂ | (f : ℂ → ℂ) z ≠ 0} := by
        simp [hfj j]
      rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hnot, mul_zero]
    exact hf0.trans (Lp.coeFn_zero ℂ 2 (atomicMeasure lam w)).symm

@[simp] theorem atomHilbertBasis_apply {ι : Type*} {lam : ι → ℂ} (hinj : Function.Injective lam)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) (j : ι) :
    atomHilbertBasis hinj hw_pos hw_sum j = atomONB lam w j := by
  rw [atomHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Each `atomONB lam w j` is an eigenvector of `multZ` with eigenvalue `lam j`. -/
theorem multZ_atomONB {ι : Type*} {lam : ι → ℂ} (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) (j : ι) :
    multZ (atomicMeasure lam w) zero_le_one (atomicMeasure_closedBall_compl hlam)
      (atomONB lam w j) = lam j • atomONB lam w j := by
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  rw [Lp.ext_iff]
  filter_upwards [multZ_ae_eq (atomicMeasure lam w) zero_le_one
    (atomicMeasure_closedBall_compl hlam) (atomONB lam w j),
    Lp.coeFn_smul (lam j) (atomONB lam w j), atomONB_ae_eq hw_pos hw_sum j] with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  by_cases hzj : z ∈ ({lam j} : Set ℂ)
  · rw [mem_singleton_iff] at hzj
    subst hzj
    simp
  · simp [hzj]

/-- If the atoms `lam j` are bounded away from `0` (`δ ≤ ‖lam j‖` for some `δ > 0`), then
`multZ` on `Lp ℂ 2 (atomicMeasure lam w)` is invertible (`IsUnit`). -/
theorem isUnit_multZ_of_norm_ge {ι : Type*} [Countable ι] {lam : ι → ℂ}
    (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1) {w : ι → ℝ}
    (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ j, δ ≤ ‖lam j‖) :
    IsUnit (multZ (atomicMeasure lam w) zero_le_one (atomicMeasure_closedBall_compl hlam)) := by
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  classical
  let φ : ℂ → ℂ := fun z ↦ if z ∈ Set.range lam then z⁻¹ else 0
  have hmeas_rng : MeasurableSet (Set.range lam) := (Set.countable_range lam).measurableSet
  have hφ_meas : Measurable φ :=
    Measurable.ite hmeas_rng measurable_inv measurable_const
  have hφ_bd : ∀ᵐ z ∂atomicMeasure lam w, ‖φ z‖ ≤ δ⁻¹ := by
    have hmeas_bd : MeasurableSet {z : ℂ | ¬ ‖φ z‖ ≤ δ⁻¹} :=
      (measurableSet_le hφ_meas.norm measurable_const).compl
    rw [ae_iff, atomicMeasure_apply lam w hmeas_bd]
    refine tsum_eq_zero_iff.mpr fun j ↦ ?_
    have hmem : lam j ∉ {z : ℂ | ¬ ‖φ z‖ ≤ δ⁻¹} := by
      simp only [Set.mem_ofPred_eq, not_not, φ, Set.mem_range_self, ↓reduceIte, norm_inv]
      exact inv_anti₀ hδ (hnorm j)
    rw [Measure.dirac_apply' _ hmeas_bd, Set.indicator_of_notMem hmem, mul_zero]
  let S := multBy (atomicMeasure lam w) φ hφ_meas (inv_nonneg.mpr hδ.le) hφ_bd
  let T := multZ (atomicMeasure lam w) zero_le_one (atomicMeasure_closedBall_compl hlam)
  have h_ae_id : ∀ᵐ z ∂atomicMeasure lam w, z * φ z = 1 := by
    have hmeas_id : MeasurableSet {z : ℂ | ¬ z * φ z = 1} :=
      (measurableSet_eq_fun (measurable_id.mul hφ_meas) measurable_const).compl
    rw [ae_iff, atomicMeasure_apply lam w hmeas_id]
    refine tsum_eq_zero_iff.mpr fun j ↦ ?_
    have hne : lam j ≠ 0 := by
      intro h0
      have := hnorm j
      rw [h0, norm_zero] at this
      linarith
    have hmem : lam j ∉ {z : ℂ | ¬ z * φ z = 1} := by
      simp [φ, mul_inv_cancel₀ hne]
    rw [Measure.dirac_apply' _ hmeas_id, Set.indicator_of_notMem hmem, mul_zero]
  refine ⟨⟨T, S, ?_, ?_⟩, rfl⟩
  · ext f
    change (T (S f) : ℂ → ℂ) =ᵐ[atomicMeasure lam w] (f : ℂ → ℂ)
    filter_upwards [multZ_ae_eq _ zero_le_one (atomicMeasure_closedBall_compl hlam) (S f),
      multBy_ae_eq _ φ hφ_meas (inv_nonneg.mpr hδ.le) hφ_bd f, h_ae_id] with z h1 h2 h3
    rw [h1, h2, ← mul_assoc, h3, one_mul]
  · ext f
    change (S (T f) : ℂ → ℂ) =ᵐ[atomicMeasure lam w] (f : ℂ → ℂ)
    filter_upwards [multBy_ae_eq _ φ hφ_meas (inv_nonneg.mpr hδ.le) hφ_bd (T f),
      multZ_ae_eq _ zero_le_one (atomicMeasure_closedBall_compl hlam) f, h_ae_id] with z h1 h2 h3
    rw [h1, h2, ← mul_assoc, mul_comm (φ z) z, h3, one_mul]

private lemma not_isFredholm_of_orthonormal_tendsto_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {e : ℕ → H} (he : Orthonormal ℂ e)
    (htend : Tendsto (fun k : ℕ ↦ ‖A (e k)‖) atTop (𝓝 0)) :
    ¬ A.IsFredholm := by
  intro hF
  obtain ⟨pkg⟩ := hF.nonempty_fredholmPackage
  have hfin0 : FiniteDimensional ℂ pkg.decDom.X₀ := pkg.decDom.finite_X₀
  let P₀ : H →L[ℂ] pkg.decDom.X₀ :=
    pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm
  let L : H →L[ℂ] H := pkg.quasiInverse
  have hdecomp : ∀ x : H, L (A x) + (P₀ x : H) = x := by
    intro x
    have hsplit : (pkg.decDom.proj x : H) + (P₀ x : H) = x := by
      have h1 := Submodule.projectionL_add_projectionL_eq_self pkg.decDom.isTopCompl x
      simpa [P₀, Submodule.projectionL_apply] using h1
    have hAx : A x = (pkg.equiv (pkg.decDom.proj x) : H) :=
      DFunLike.congr_fun pkg.eq_equiv x
    have hLx : L (A x) = (pkg.decDom.proj x : H) := by
      simp [L, ContinuousLinearMap.FredholmPackage.quasiInverse, hAx]
    rw [hLx, hsplit]
  have hbd : ∀ k : ℕ, P₀ (e k) ∈ Metric.closedBall (0 : pkg.decDom.X₀) ‖P₀‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖P₀ (e k)‖ ≤ ‖P₀‖ * ‖e k‖ := P₀.le_opNorm (e k)
      _ = ‖P₀‖ := by rw [he.1 k, mul_one]
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : pkg.decDom.X₀) ‖P₀‖).tendsto_subseq hbd
  have hLA_lim : Tendsto (fun k : ℕ ↦ L (A (e (φ k)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ L.le_opNorm _) ?_
    simpa using tendsto_const_nhds.mul (htend.comp hφ_mono.tendsto_atTop)
  have hy_lim : Tendsto (fun k : ℕ ↦ e (φ k)) atTop (𝓝 (y : H)) := by
    have hsum := hLA_lim.add (pkg.decDom.X₀.subtypeL.continuous.tendsto y |>.comp hφ_lim)
    rw [zero_add] at hsum
    simpa [hdecomp] using hsum
  have hdiff_lim : Tendsto (fun k : ℕ ↦ ‖e (φ (k + 1)) - e (φ k)‖) atTop (𝓝 0) := by
    have hsub := hy_lim.comp (tendsto_add_atTop_nat 1) |>.sub hy_lim
    rw [sub_self] at hsub
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hconst : ∀ k : ℕ, ‖e (φ (k + 1)) - e (φ k)‖ = Real.sqrt 2 := by
    intro k
    have hne : φ (k + 1) ≠ φ k := (hφ_mono (Nat.lt_succ_self k)).ne'
    have hsq : ‖e (φ (k + 1)) - e (φ k)‖ ^ 2 = 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
        he.2 hne, he.2 hne.symm, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        he.1, he.1]
      norm_num
    have hpos : 0 ≤ ‖e (φ (k + 1)) - e (φ k)‖ := norm_nonneg _
    calc ‖e (φ (k + 1)) - e (φ k)‖ = Real.sqrt (‖e (φ (k + 1)) - e (φ k)‖ ^ 2) :=
          (Real.sqrt_sq hpos).symm
      _ = Real.sqrt 2 := by rw [hsq]
  simp_rw [hconst] at hdiff_lim
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  exact hsqrt_ne (tendsto_nhds_unique hdiff_lim tendsto_const_nhds).symm

/-- **Essential spectrum of atomic diagonal `multZ`**: when `lam` is injective into
`Metric.ball (0 : ℂ) 1` with no accumulation point in `Metric.ball (0 : ℂ) 1`,
`essentialSpectrum ℂ (multZ ...) = closure (Set.range lam) ∩ Metric.sphere (0 : ℂ) 1`. -/
theorem essentialSpectrum_multZ_atomic {ι : Type*} [Countable ι] {lam : ι → ℂ}
    (hinj : Function.Injective lam) (hlam : ∀ j, lam j ∈ Metric.ball (0 : ℂ) 1)
    {w : ι → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : Summable w)
    (hnoacc : ∀ z ∈ Metric.ball (0 : ℂ) 1, ¬ AccPt z (Filter.principal (Set.range lam))) :
    ContinuousLinearMap.essentialSpectrum ℂ
      (multZ (atomicMeasure lam w) zero_le_one (atomicMeasure_closedBall_compl hlam)) =
      closure (Set.range lam) ∩ Metric.sphere (0 : ℂ) 1 := by
  have hfin : IsFiniteMeasure (atomicMeasure lam w) := isFiniteMeasure_atomicMeasure hw_pos hw_sum
  classical
  let μ := atomicMeasure lam w
  let T := multZ μ zero_le_one (atomicMeasure_closedBall_compl hlam)
  ext ζ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff]
  constructor
  · intro hnotF
    by_contra hnot_mem
    have hno_ball : ¬ AccPt ζ (Filter.principal (Set.range lam)) := by
      by_cases hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1
      · exact hnoacc ζ hζ_ball
      · by_cases hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) 1
        · intro hacc
          have hcl : ζ ∈ closure (Set.range lam) :=
            mem_closure_iff_clusterPt.mpr hacc.clusterPt
          exact hnot_mem ⟨hcl, hζ_sph⟩
        · intro hacc
          have hcl : ζ ∈ closure (Set.range lam) :=
            mem_closure_iff_clusterPt.mpr hacc.clusterPt
          have hsub_cb : closure (Set.range lam) ⊆ Metric.closedBall (0 : ℂ) 1 :=
            Metric.isClosed_closedBall.closure_subset_iff.mpr fun _ ⟨j, hj⟩ ↦
              hj ▸ Metric.ball_subset_closedBall (hlam j)
          have hcb := hsub_cb hcl
          rw [← Metric.ball_union_sphere] at hcb
          exact hcb.elim hζ_ball hζ_sph
    rw [accPt_iff_nhds] at hno_ball
    push Not at hno_ball
    obtain ⟨U, hU_nhds, hU_fin⟩ := hno_ball
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
    let F : Set ι := {j : ι | lam j ∈ Metric.ball ζ r}
    have hF_fin : F.Finite := by
      have himg : lam '' F ⊆ {ζ} := by
        rintro _ ⟨j, hj, rfl⟩
        exact Set.mem_singleton_iff.mpr (hU_fin _ ⟨hrU hj, ⟨j, rfl⟩⟩)
      exact ((Set.finite_singleton ζ).subset himg).of_finite_image hinj.injOn
    let φ : ℂ → ℂ := fun z ↦ if z ∈ Set.range lam \ Metric.ball ζ r then (z - ζ)⁻¹ else 0
    have hmeas_set : MeasurableSet (Set.range lam \ Metric.ball ζ r) :=
      (Set.countable_range lam).measurableSet.diff Metric.isOpen_ball.measurableSet
    have hφ_meas : Measurable φ :=
      Measurable.ite hmeas_set (measurable_id.sub measurable_const).inv measurable_const
    have hφ_bd : ∀ᵐ z ∂μ, ‖φ z‖ ≤ r⁻¹ := by
      have hmeas_bd : MeasurableSet {z : ℂ | ¬ ‖φ z‖ ≤ r⁻¹} :=
        (measurableSet_le hφ_meas.norm measurable_const).compl
      rw [ae_iff, atomicMeasure_apply lam w hmeas_bd]
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      have hmem : lam j ∉ {z : ℂ | ¬ ‖φ z‖ ≤ r⁻¹} := by
        simp only [Set.mem_ofPred_eq, not_not, φ]
        by_cases hjF : lam j ∈ Metric.ball ζ r
        · simp [hjF, inv_nonneg.mpr hr_pos.le]
        · simp only [Set.mem_sdiff, Set.mem_range_self, hjF, not_false_eq_true, and_self,
            ↓reduceIte, norm_inv]
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hjF
          exact inv_anti₀ hr_pos hjF
      rw [Measure.dirac_apply' _ hmeas_bd, Set.indicator_of_notMem hmem, mul_zero]
    let S := multBy μ φ hφ_meas (inv_nonneg.mpr hr_pos.le) hφ_bd
    let A := T - ζ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    let V : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (atomONB lam w '' F)
    have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hF_fin.image _)
    have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    let P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := V.starProjection
    have hP_fin : LinearMap.HasFiniteRange P.toLinearMap := by
      have hle : LinearMap.range P.toLinearMap ≤ V := by
        rintro _ ⟨x, rfl⟩
        exact Submodule.starProjection_apply_mem V x
      have : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
        Submodule.finiteDimensional_of_le hle
      exact Module.Finite.iff_fg.mp inferInstance
    have hclm_eq : ∀ L₁ L₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
        (∀ j : ι, L₁ (atomONB lam w j) = L₂ (atomONB lam w j)) → L₁ = L₂ := by
      intro L₁ L₂ hL
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr
          (atomHilbertBasis hinj hw_pos hw_sum).dense_span) ?_
      rintro _ ⟨j, rfl⟩
      rw [atomHilbertBasis_apply]
      exact hL j
    have hS_in : ∀ j ∈ F, S (atomONB lam w j) = 0 := by
      intro j hjF
      rw [Lp.ext_iff]
      filter_upwards [multBy_ae_eq μ φ hφ_meas (inv_nonneg.mpr hr_pos.le) hφ_bd
        (atomONB lam w j), atomONB_ae_eq hw_pos hw_sum j, Lp.coeFn_zero ℂ 2 μ] with z h1 h2 h3
      rw [h1, h2, h3]
      by_cases hzj : z ∈ ({lam j} : Set ℂ)
      · rw [mem_singleton_iff] at hzj
        subst hzj
        have hb : lam j ∈ Metric.ball ζ r := hjF
        simp only [φ, Set.mem_sdiff, Set.mem_range_self, hb, not_true_eq_false, and_false,
          ↓reduceIte, zero_mul, Pi.zero_apply]
      · simp only [Set.indicator_of_notMem hzj, mul_zero, Pi.zero_apply]
    have hS_out : ∀ j ∉ F, S (atomONB lam w j) = (lam j - ζ)⁻¹ • atomONB lam w j := by
      intro j hjF
      rw [Lp.ext_iff]
      filter_upwards [multBy_ae_eq μ φ hφ_meas (inv_nonneg.mpr hr_pos.le) hφ_bd
        (atomONB lam w j), atomONB_ae_eq hw_pos hw_sum j,
        Lp.coeFn_smul ((lam j - ζ)⁻¹) (atomONB lam w j)] with z h1 h2 h3
      rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
      by_cases hzj : z ∈ ({lam j} : Set ℂ)
      · rw [mem_singleton_iff] at hzj
        subst hzj
        have hnb : lam j ∉ Metric.ball ζ r := hjF
        simp only [φ, Set.mem_sdiff, Set.mem_range_self, hnb, not_false_eq_true, and_self,
          ↓reduceIte, Set.indicator_of_mem (Set.mem_singleton (lam j))]
      · simp only [Set.indicator_of_notMem hzj, mul_zero]
    have hSA : S * A = 1 - P := by
      refine hclm_eq (S * A) (1 - P) fun j ↦ ?_
      change S (A (atomONB lam w j)) = atomONB lam w j - P (atomONB lam w j)
      have hAj : A (atomONB lam w j) = (lam j - ζ) • atomONB lam w j := by
        have h1 := multZ_atomONB hlam hw_pos hw_sum j
        simp only [A, sub_apply, smul_apply, one_apply_eq_self, sub_smul]
        exact congrArg (· - ζ • atomONB lam w j) h1
      by_cases hjF : j ∈ F
      · have hmemV : atomONB lam w j ∈ V := Submodule.subset_span ⟨j, hjF, rfl⟩
        have hPj : P (atomONB lam w j) = atomONB lam w j :=
          Submodule.starProjection_eq_self_iff.mpr hmemV
        rw [hPj, sub_self, hAj, map_smul, hS_in j hjF, smul_zero]
      · have horthV : atomONB lam w j ∈ Vᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          induction hu using Submodule.span_induction with
          | mem _ h =>
            rcases h with ⟨k, hkF, rfl⟩
            have hkj : k ≠ j := fun h ↦ hjF (h ▸ hkF)
            exact (orthonormal_atomONB hinj hw_pos hw_sum).2 hkj
          | zero => simp
          | add _ _ _ _ ih1 ih2 => rw [inner_add_left, ih1, ih2, add_zero]
          | smul c _ _ ih => rw [inner_smul_left, ih, mul_zero]
        have hPj : P (atomONB lam w j) = 0 := by
          have h1 : Vᗮ.starProjection (atomONB lam w j) = atomONB lam w j :=
            Submodule.starProjection_eq_self_iff.mpr horthV
          rw [Submodule.starProjection_orthogonal_val] at h1
          exact sub_eq_self.mp h1
        have hne : lam j - ζ ≠ 0 := by
          intro h0
          apply hjF
          simp [F, sub_eq_zero.mp h0, hr_pos]
        rw [hPj, sub_zero, hAj, map_smul, hS_out j hjF, smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hW : (1 - P).IsWeyl := by
      have heq : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) - P = 1 + -P := sub_eq_add_neg _ _
      rw [heq]
      have hneg : LinearMap.range (-P).toLinearMap = LinearMap.range P.toLinearMap := by
        rw [ContinuousLinearMap.toLinearMap_neg, LinearMap.range_neg]
      exact ContinuousLinearMap.IsWeyl.id.add_hasFiniteRange (by
        simpa [LinearMap.HasFiniteRange, hneg] using hP_fin)
    have hSA_F : (S * A).IsFredholm := hSA ▸ hW.isFredholm
    have hcomm : Commute S A := by
      refine hclm_eq (S * A) (A * S) fun j ↦ ?_
      change S (A (atomONB lam w j)) = A (S (atomONB lam w j))
      have hAj : A (atomONB lam w j) = (lam j - ζ) • atomONB lam w j := by
        have h1 := multZ_atomONB hlam hw_pos hw_sum j
        simp only [A, sub_apply, smul_apply, one_apply_eq_self, sub_smul]
        exact congrArg (· - ζ • atomONB lam w j) h1
      rw [hAj, map_smul]
      by_cases hjF : j ∈ F
      · rw [hS_in j hjF, smul_zero, map_zero]
      · rw [hS_out j hjF, map_smul, hAj, smul_smul, smul_smul, mul_comm]
    have hAS_F : (A * S).IsFredholm := by rwa [← hcomm.eq]
    have hker : FiniteDimensional ℂ (LinearMap.ker A.toLinearMap) := by
      have hle : LinearMap.ker A.toLinearMap ≤ LinearMap.ker (S * A).toLinearMap := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        have hx' : A x = 0 := hx
        change S (A x) = 0
        rw [hx', map_zero]
      have : FiniteDimensional ℂ (LinearMap.ker (S * A).toLinearMap) := hSA_F.finite_ker
      exact Submodule.finiteDimensional_of_le hle
    have hrng_ge : LinearMap.range (A * S).toLinearMap ≤ LinearMap.range A.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨S x, rfl⟩
    have hcoker : FiniteDimensional ℂ (Lp ℂ 2 μ ⧸ LinearMap.range A.toLinearMap) := by
      have : FiniteDimensional ℂ (Lp ℂ 2 μ ⧸ LinearMap.range (A * S).toLinearMap) :=
        hAS_F.finite_coker
      exact Module.Finite.of_surjective (Submodule.factor hrng_ge)
        (Submodule.factor_surjective hrng_ge)
    exact hnotF (ContinuousLinearMap.IsFredholm.of_finite_ker_coker A hker hcoker)
  · rintro ⟨hcl, hsph⟩
    have hnot_rng : ζ ∉ Set.range lam := by
      rintro ⟨j, rfl⟩
      have h1 := hlam j
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [Metric.mem_sphere, dist_zero_right] at hsph
      linarith
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨zseq, hzseq_rng, hzseq_lim⟩ := hcl
    choose idx hidx using hzseq_rng
    have hidx_lim : Tendsto (fun k : ℕ ↦ lam (idx k)) atTop (𝓝 ζ) := by
      simpa [hidx] using hzseq_lim
    have hnot_const : ∀ N : ℕ, ∃ m > N, idx m ∉ Finset.image idx (Finset.range (N + 1)) := by
      intro N
      by_contra hall
      push Not at hall
      let Sfin : Finset ℂ := (Finset.image idx (Finset.range (N + 1))).image lam
      have hS_closed : IsClosed (Sfin : Set ℂ) := Sfin.finite_toSet.isClosed
      have hev : ∀ᶠ k in atTop, lam (idx k) ∈ (Sfin : Set ℂ) := by
        filter_upwards [eventually_gt_atTop N] with k hk
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lam (hall k hk))
      have hζ_mem : ζ ∈ (Sfin : Set ℂ) := hS_closed.mem_of_tendsto hidx_lim hev
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hζ_mem)
      exact hnot_rng ⟨j, rfl⟩
    let sub : ℕ → ℕ := Nat.rec 0 fun N prev ↦ Classical.choose (hnot_const prev)
    have hsub_mono : StrictMono sub := by
      refine strictMono_nat_of_lt_succ fun N ↦ ?_
      exact (Classical.choose_spec (hnot_const (sub N))).1
    have hidx_sub_inj : Function.Injective (idx ∘ sub) := by
      intro a b hab
      by_contra hne
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hsub_ge : sub a ≤ sub (a + k) := hsub_mono.monotone (Nat.le_add_right a k)
        exfalso
        apply (Classical.choose_spec (hnot_const (sub (a + k)))).2
        change idx (sub a) = idx (Classical.choose (hnot_const (sub (a + k)))) at hab
        rw [← hab]
        exact Finset.mem_image_of_mem idx (Finset.mem_range.mpr (Nat.lt_succ_of_le hsub_ge))
      · exact hne rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        exfalso
        apply (Classical.choose_spec (hnot_const (sub (b + k)))).2
        change idx (Classical.choose (hnot_const (sub (b + k)))) = idx (sub b) at hab
        rw [hab]
        exact Finset.mem_image_of_mem idx
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub_mono.monotone (Nat.le_add_right b k))))
    let e : ℕ → Lp ℂ 2 μ := fun k ↦ atomONB lam w (idx (sub k))
    have he_orth : Orthonormal ℂ e := (orthonormal_atomONB hinj hw_pos hw_sum).comp _ hidx_sub_inj
    have htend0 :
        Tendsto (fun k : ℕ ↦ ‖(T - ζ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (e k)‖) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ‖(T - ζ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (e k)‖) =
          fun k : ℕ ↦ ‖lam (idx (sub k)) - ζ‖ := by
        ext k
        have hTk : (T - ζ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (e k) =
            (lam (idx (sub k)) - ζ) • e k := by
          have h1 := multZ_atomONB hlam hw_pos hw_sum (idx (sub k))
          change (T - ζ • (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (atomONB lam w (idx (sub k))) =
            (lam (idx (sub k)) - ζ) • atomONB lam w (idx (sub k))
          rw [sub_apply, smul_apply, one_apply_eq_self, h1, sub_smul]
        rw [hTk, norm_smul, he_orth.1 k, mul_one]
      rw [heq, ← tendsto_zero_iff_norm_tendsto_zero]
      have hsub_lim : Tendsto (fun k : ℕ ↦ lam (idx (sub k)) - ζ) atTop (𝓝 (ζ - ζ)) :=
        (hidx_lim.comp hsub_mono.tendsto_atTop).sub (tendsto_const_nhds (x := ζ))
      rwa [sub_self] at hsub_lim
    exact not_isFredholm_of_orthonormal_tendsto_zero he_orth htend0

end AtomicDiagonal

/-! ### Cyclic Spectral Representation of Bounded Normal Operators -/

section CyclicSpectralRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def ofRealSpectrumCMap (T : H →L[ℂ] H) (f : C(spectrum ℂ T, ℝ)) :
    C(spectrum ℂ T, ℂ) where
  toFun x := (f x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp f.continuous

private noncomputable def spectralPositiveFunctional (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    C_c(spectrum ℂ T, ℝ) →ₚ[ℝ] ℝ where
  toFun f := RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
    (ofRealSpectrumCMap T f.toContinuousMap) g⟫_ℂ
  map_add' f₁ f₂ := by
    have hsum : ofRealSpectrumCMap T (f₁ + f₂).toContinuousMap =
        ofRealSpectrumCMap T f₁.toContinuousMap + ofRealSpectrumCMap T f₂.toContinuousMap := by
      ext x; simp [ofRealSpectrumCMap]
    rw [hsum, map_add, add_apply, inner_add_right, map_add]
  map_smul' c f := by
    have hsmul : ofRealSpectrumCMap T (c • f).toContinuousMap =
        (c : ℂ) • ofRealSpectrumCMap T f.toContinuousMap := by
      ext x; simp [ofRealSpectrumCMap]
    rw [hsmul, map_smul, smul_apply, inner_smul_right]
    simp
  monotone' f₁ f₂ hle := by
    rw [← sub_nonneg]
    have hsub_map : ofRealSpectrumCMap T (f₂ - f₁).toContinuousMap =
        ofRealSpectrumCMap T f₂.toContinuousMap - ofRealSpectrumCMap T f₁.toContinuousMap := by
      ext x; simp [ofRealSpectrumCMap]
    have hlin : RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T f₂.toContinuousMap) g⟫_ℂ -
      RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T f₁.toContinuousMap) g⟫_ℂ =
      RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T (f₂ - f₁).toContinuousMap) g⟫_ℂ := by
      rw [hsub_map, map_sub, sub_apply, inner_sub_right, map_sub]
    rw [hlin]
    let sr : C(spectrum ℂ T, ℝ) :=
      ⟨fun x ↦ Real.sqrt ((f₂ - f₁) x), Real.continuous_sqrt.comp (f₂ - f₁).continuous⟩
    let sc : C(spectrum ℂ T, ℂ) := ofRealSpectrumCMap T sr
    have hprod : star sc * sc = ofRealSpectrumCMap T (f₂ - f₁).toContinuousMap := by
      ext x
      have hx : 0 ≤ (f₂ - f₁) x := sub_nonneg.mpr (hle x)
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, sc, ofRealSpectrumCMap,
        ContinuousMap.coe_mk, sr, RCLike.star_def, Complex.conj_ofReal]
      exact_mod_cast Real.mul_self_sqrt hx
    let Φ : C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHom (by infer_instance : IsStarNormal T)
    have hop : Φ (ofRealSpectrumCMap T (f₂ - f₁).toContinuousMap) =
        ContinuousLinearMap.adjoint (Φ sc) * Φ sc := by
      rw [← hprod, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    rw [hop]
    change 0 ≤ RCLike.re ⟪g, ContinuousLinearMap.adjoint (Φ sc) (Φ sc g)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
    exact sq_nonneg _

private noncomputable def spectrumMeasure (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    Measure (spectrum ℂ T) :=
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  RealRMK.rieszMeasure (spectralPositiveFunctional T g)

private instance instIsFiniteMeasureSpectrumMeasure (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    IsFiniteMeasure (spectrumMeasure T g) := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  dsimp [spectrumMeasure]
  infer_instance

private lemma integral_spectrumMeasure_real (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : C(spectrum ℂ T, ℝ)) :
    ∫ x, f x ∂spectrumMeasure T g =
      RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T f) g⟫_ℂ := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let fc : C_c(spectrum ℂ T, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (spectralPositiveFunctional T g) fc

private lemma integral_spectrumMeasure (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (F : C(spectrum ℂ T, ℂ)) :
    ∫ x, F x ∂spectrumMeasure T g =
      ⟪g, cfcHom (by infer_instance : IsStarNormal T) F g⟫_ℂ := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let fre : C(spectrum ℂ T, ℝ) := ⟨fun x ↦ (F x).re, Complex.continuous_re.comp F.continuous⟩
  let fim : C(spectrum ℂ T, ℝ) := ⟨fun x ↦ (F x).im, Complex.continuous_im.comp F.continuous⟩
  have hdecomp : F = ofRealSpectrumCMap T fre + Complex.I • ofRealSpectrumCMap T fim := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ofRealSpectrumCMap,
      ContinuousMap.coe_mk, fre, fim, smul_eq_mul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (F x)).symm
  have hint_re : Integrable (fun x : spectrum ℂ T ↦ (fre x : ℂ)) (spectrumMeasure T g) :=
    (Complex.continuous_ofReal.comp fre.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_im :
      Integrable (fun x : spectrum ℂ T ↦ Complex.I * (fim x : ℂ)) (spectrumMeasure T g) :=
    (continuous_const.mul
      (Complex.continuous_ofReal.comp fim.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h_re_eq : (∫ x, (fre x : ℂ) ∂spectrumMeasure T g) =
      ((∫ x, fre x ∂spectrumMeasure T g : ℝ) : ℂ) :=
    integral_complex_ofReal
  have h_im_eq : (∫ x, (fim x : ℂ) ∂spectrumMeasure T g) =
      ((∫ x, fim x ∂spectrumMeasure T g : ℝ) : ℂ) :=
    integral_complex_ofReal
  have h_re_val : (∫ x, fre x ∂spectrumMeasure T g) =
      RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T fre) g⟫_ℂ :=
    integral_spectrumMeasure_real T g fre
  have h_im_val : (∫ x, fim x ∂spectrumMeasure T g) =
      RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T fim) g⟫_ℂ :=
    integral_spectrumMeasure_real T g fim
  have h_sa : ∀ h : C(spectrum ℂ T, ℝ),
      (⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T h) g⟫_ℂ).im = 0 := by
    intro h
    let Φ : C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHom (by infer_instance : IsStarNormal T)
    have hstar : star (ofRealSpectrumCMap T h) = ofRealSpectrumCMap T h := by
      ext x; simp [ofRealSpectrumCMap]
    have hadj : ContinuousLinearMap.adjoint (Φ (ofRealSpectrumCMap T h)) =
        Φ (ofRealSpectrumCMap T h) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hstar]
    have hconj : starRingEnd ℂ ⟪g, Φ (ofRealSpectrumCMap T h) g⟫_ℂ =
        ⟪g, Φ (ofRealSpectrumCMap T h) g⟫_ℂ := by
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hadj]
    exact Complex.conj_eq_iff_im.mp hconj
  have h_ofReal_re : ∀ h : C(spectrum ℂ T, ℝ),
      ((RCLike.re ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T h) g⟫_ℂ : ℝ) : ℂ) =
      ⟪g, cfcHom (by infer_instance : IsStarNormal T)
        (ofRealSpectrumCMap T h) g⟫_ℂ := by
    intro h
    apply Complex.ext
    · simp
    · simp [h_sa h]
  calc ∫ x, F x ∂spectrumMeasure T g
      = ∫ x, ((fre x : ℂ) + Complex.I * (fim x : ℂ)) ∂spectrumMeasure T g := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          exact congrArg (fun G : C(spectrum ℂ T, ℂ) ↦ G x) hdecomp
    _ = (∫ x, (fre x : ℂ) ∂spectrumMeasure T g) +
          Complex.I * (∫ x, (fim x : ℂ) ∂spectrumMeasure T g) := by
          rw [integral_add hint_re hint_im, integral_const_mul]
    _ = ⟪g, cfcHom (by infer_instance : IsStarNormal T)
          (ofRealSpectrumCMap T fre) g⟫_ℂ +
        Complex.I * ⟪g, cfcHom (by infer_instance : IsStarNormal T)
          (ofRealSpectrumCMap T fim) g⟫_ℂ := by
          rw [h_re_eq, h_im_eq, h_re_val, h_im_val, h_ofReal_re fre, h_ofReal_re fim]
    _ = ⟪g, cfcHom (by infer_instance : IsStarNormal T) F g⟫_ℂ := by
          conv_rhs => rw [hdecomp, map_add, map_smul, add_apply, smul_apply, inner_add_right,
            inner_smul_right]

private lemma norm_cfcHom_apply_sq (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (F : C(spectrum ℂ T, ℂ)) :
    ‖cfcHom (by infer_instance : IsStarNormal T) F g‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 ∂spectrumMeasure T g := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let Φ : C(spectrum ℂ T, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) := cfcHom (by infer_instance : IsStarNormal T)
  have h1 : ((‖Φ F g‖ ^ 2 : ℝ) : ℂ) = ⟪g, Φ (star F * F) g⟫_ℂ := by
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    change ((‖Φ F g‖ ^ 2 : ℝ) : ℂ) = ⟪g, ContinuousLinearMap.adjoint (Φ F) (Φ F g)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : (∫ x, (star F * F) x ∂spectrumMeasure T g) =
      ((∫ x, ‖F x‖ ^ 2 ∂spectrumMeasure T g : ℝ) : ℂ) := by
    have heq : (fun x : spectrum ℂ T ↦ (star F * F) x) =
        fun x : spectrum ℂ T ↦ ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, RCLike.star_def]
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [heq, integral_complex_ofReal]
  have h3 := integral_spectrumMeasure T g (star F * F)
  change ∫ x, (star F * F) x ∂spectrumMeasure T g = ⟪g, Φ (star F * F) g⟫_ℂ at h3
  rw [h2, ← h1] at h3
  exact Complex.ofReal_injective h3.symm

/-- Scalar spectral measure `μ_g` on `ℂ` associated with a bounded normal operator `T` and vector
`g` (`eq:3-8a`). -/
noncomputable def scalarSpectralMeasure (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    Measure ℂ :=
  Measure.map Subtype.val (spectrumMeasure T g)

instance instIsFiniteMeasureScalarSpectralMeasure (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    IsFiniteMeasure (scalarSpectralMeasure T g) :=
  Measure.isFiniteMeasure_map (spectrumMeasure T g) Subtype.val

/-- `scalarSpectralMeasure T g` vanishes outside `Metric.closedBall (0 : ℂ) ‖T‖`. -/
theorem scalarSpectralMeasure_closedBall_compl (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    scalarSpectralMeasure T g (Metric.closedBall (0 : ℂ) ‖T‖)ᶜ = 0 := by
  rw [scalarSpectralMeasure, Measure.map_apply measurable_subtype_coe
    (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := ‖T‖)).measurableSet.compl]
  have hemp : (Subtype.val : spectrum ℂ T → ℂ) ⁻¹' (Metric.closedBall (0 : ℂ) ‖T‖)ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    by_cases hnt : Nontrivial H
    · exact spectrum.subset_closedBall_norm T x.2
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exfalso
      apply x.2
      change IsUnit (x.1 • (1 : H →L[ℂ] H) - T)
      exact ⟨⟨x.1 • 1 - T, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  rw [hemp, measure_empty]

/-- Total mass of `scalarSpectralMeasure T g` equals `‖g‖ ^ 2`. -/
theorem scalarSpectralMeasure_real_univ (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    (scalarSpectralMeasure T g).real Set.univ = ‖g‖ ^ 2 := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  have h1 := norm_cfcHom_apply_sq T g 1
  rw [map_one] at h1
  have h1_int : (∫ x : spectrum ℂ T, ‖(1 : C(spectrum ℂ T, ℂ)) x‖ ^ 2 ∂spectrumMeasure T g) =
      ∫ _ : spectrum ℂ T, (1 : ℝ) ∂spectrumMeasure T g := by
    congr 1
    ext x
    simp
  change ‖g‖ ^ 2 = ∫ x : spectrum ℂ T, ‖(1 : C(spectrum ℂ T, ℂ)) x‖ ^ 2 ∂spectrumMeasure T g at h1
  rw [h1_int, integral_const, smul_eq_mul, mul_one] at h1
  rw [scalarSpectralMeasure, measureReal_def, Measure.map_apply measurable_subtype_coe
    MeasurableSet.univ, Set.preimage_univ]
  exact h1.symm

/-- For a self-adjoint operator `T`, `scalarSpectralMeasure T g` vanishes off the real axis. -/
theorem scalarSpectralMeasure_im_ne_zero (T : H →L[ℂ] H) [IsStarNormal T]
    (hsa : IsSelfAdjoint T) (g : H) :
    scalarSpectralMeasure T g {z : ℂ | z.im ≠ 0} = 0 := by
  rw [scalarSpectralMeasure, Measure.map_apply measurable_subtype_coe
    (isOpen_ne_fun Complex.continuous_im continuous_const).measurableSet]
  have hemp : (Subtype.val : spectrum ℂ T → ℂ) ⁻¹' {z : ℂ | z.im ≠ 0} = ∅ := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
    exact hsa.im_eq_zero_of_mem_spectrum x.2
  rw [hemp, measure_empty]

/-- Smallest closed reducing subspace `H_g` for `T` containing `g` (`eq:3-8a`). -/
@[expose] noncomputable def cyclicSubspace (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    Submodule ℂ H :=
  Submodule.topologicalClosure
    (Submodule.span ℂ (Set.range fun F : C(spectrum ℂ T, ℂ) ↦
      cfcHom (by infer_instance : IsStarNormal T) F g))

/-- The generating vector `g` belongs to `cyclicSubspace T g`. -/
theorem mem_cyclicSubspace_self (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    g ∈ cyclicSubspace T g := by
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, ?_⟩)
  simp

/-- Every iterate `(T ^ n) g` belongs to `cyclicSubspace T g`. -/
theorem mem_cyclicSubspace_pow (T : H →L[ℂ] H) [IsStarNormal T] (g : H) (n : ℕ) :
    (T ^ n) g ∈ cyclicSubspace T g := by
  let z : C(spectrum ℂ T, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨z ^ n, ?_⟩)
  dsimp only
  rw [map_pow, cfcHom_id]

/-- If the normalized orbit `(‖(T ^ n) g‖⁻¹ • (T ^ n) g)` is a Hilbert frame for `H`, then
`cyclicSubspace T g = ⊤`. -/
theorem cyclicSubspace_eq_top_of_isHilbertFrame (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : ℕ ↦ (‖(T ^ n) g‖⁻¹ : ℂ) • (T ^ n) g) A B) :
    cyclicSubspace T g = ⊤ := by
  dsimp only [cyclicSubspace]
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  refine hf.eq_zero_of_forall_inner_eq_zero fun n ↦ ?_
  have hmem : (T ^ n) g ∈ Submodule.span ℂ (Set.range fun F : C(spectrum ℂ T, ℂ) ↦
      cfcHom (by infer_instance : IsStarNormal T) F g) := by
    let z : C(spectrum ℂ T, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
    exact Submodule.subset_span ⟨z ^ n, by dsimp only; rw [map_pow, cfcHom_id]⟩
  rw [inner_smul_left, hy ((T ^ n) g) hmem, mul_zero]

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow ‖u‖ 2
  rw [L2.inner_def] at h1
  have hae : (fun x ↦ ⟪(u : α → ℂ) x, (u : α → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((‖(u : α → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards with x
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [integral_congr_ae hae, integral_complex_ofReal] at h1
  exact Complex.ofReal_injective h1

private lemma norm_toLp_spectrum_sq (T : H →L[ℂ] H) [IsStarNormal T]
    [CompactSpace (spectrum ℂ T)] (g : H) (F : C(spectrum ℂ T, ℂ)) :
    ‖ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ F‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 ∂spectrumMeasure T g := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := spectrumMeasure T g) (𝕜 := ℂ) F] with
    x hx
  rw [hx]

private lemma norm_cfcHom_eq_norm_toLp (T : H →L[ℂ] H) [IsStarNormal T]
    [CompactSpace (spectrum ℂ T)] (g : H) (F : C(spectrum ℂ T, ℂ)) :
    ‖cfcHom (by infer_instance : IsStarNormal T) F g‖ =
      ‖ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ F‖ := by
  have hsq : ‖cfcHom (by infer_instance : IsStarNormal T) F g‖ ^ 2 =
      ‖ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ F‖ ^ 2 :=
    (norm_cfcHom_apply_sq T g F).trans (norm_toLp_spectrum_sq T g F).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def cfcToCyclicLinearMap (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    C(spectrum ℂ T, ℂ) →ₗ[ℂ] cyclicSubspace T g where
  toFun F :=
    ⟨cfcHom (by infer_instance : IsStarNormal T) F g,
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, rfl⟩)⟩
  map_add' F₁ F₂ := by
    ext1
    change cfcHom (by infer_instance : IsStarNormal T) (F₁ + F₂) g =
      cfcHom (by infer_instance : IsStarNormal T) F₁ g +
        cfcHom (by infer_instance : IsStarNormal T) F₂ g
    rw [map_add, add_apply]
  map_smul' c F := by
    ext1
    change cfcHom (by infer_instance : IsStarNormal T) (c • F) g =
      c • cfcHom (by infer_instance : IsStarNormal T) F g
    rw [map_smul, smul_apply]

private noncomputable def spectrumLpToCyclic (T : H →L[ℂ] H) [IsStarNormal T]
    [CompactSpace (spectrum ℂ T)] (g : H) :
    Lp ℂ 2 (spectrumMeasure T g) →ₗᵢ[ℂ] cyclicSubspace T g :=
  have : CompleteSpace ↥(cyclicSubspace T g) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  (cfcToCyclicLinearMap T g).extendOfIsometry
    (ContinuousMap.toLp_denseRange ℂ (spectrumMeasure T g) ℂ (by norm_num))
    (norm_cfcHom_eq_norm_toLp T g)

private lemma spectrumLpToCyclic_toLp (T : H →L[ℂ] H) [IsStarNormal T]
    [CompactSpace (spectrum ℂ T)] (g : H) (F : C(spectrum ℂ T, ℂ)) :
    (spectrumLpToCyclic T g (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ F) : H) =
      cfcHom (by infer_instance : IsStarNormal T) F g := by
  have : CompleteSpace ↥(cyclicSubspace T g) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have heq : spectrumLpToCyclic T g
      ((ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ).toLinearMap F) =
      cfcToCyclicLinearMap T g F := by
    dsimp only [spectrumLpToCyclic]
    exact LinearMap.extendOfIsometry_eq _ _ _ F
  exact congrArg Subtype.val heq

private noncomputable def spectrumToCyclicEquiv (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    Lp ℂ 2 (spectrumMeasure T g) ≃ₗᵢ[ℂ] cyclicSubspace T g := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let ι := spectrumLpToCyclic T g
  have hclosed_rng : IsClosed (Set.range ι) :=
    ι.isometry.isUniformEmbedding.isClosedEmbedding.isClosed_range
  have hsurj : Function.Surjective ι := by
    let R : Submodule ℂ (cyclicSubspace T g) := LinearMap.range ι.toLinearMap
    have hR_closed : IsClosed (R : Set (cyclicSubspace T g)) := hclosed_rng
    let R_H : Submodule ℂ H := R.map (cyclicSubspace T g).subtype
    have hRH_closed : IsClosed (R_H : Set H) :=
      (Submodule.isClosed_topologicalClosure _).isClosedMap_subtype_val _ hR_closed
    have hspan_le : Submodule.span ℂ (Set.range fun F : C(spectrum ℂ T, ℂ) ↦
        cfcHom (by infer_instance : IsStarNormal T) F g) ≤ R_H := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨F, rfl⟩
      refine ⟨ι (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ F), ⟨_, rfl⟩, ?_⟩
      exact spectrumLpToCyclic_toLp T g F
    have htop_le : cyclicSubspace T g ≤ R_H :=
      Submodule.topologicalClosure_minimal _ hspan_le hRH_closed
    intro y
    obtain ⟨w, hwR, hwy⟩ := htop_le y.2
    obtain ⟨x, rfl⟩ := hwR
    exact ⟨x, Subtype.ext hwy⟩
  exact LinearIsometryEquiv.ofSurjective ι hsurj

private lemma spectrumSubtype_measurableEmbedding (T : H →L[ℂ] H) :
    MeasurableEmbedding (Subtype.val : spectrum ℂ T → ℂ) :=
  MeasurableEmbedding.subtype_coe (spectrum.isClosed T).measurableSet

private lemma measurable_extend_spectrum (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : Lp ℂ 2 (spectrumMeasure T g)) :
    Measurable (Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0) :=
  (spectrumSubtype_measurableEmbedding T).measurable_extend
    (Lp.stronglyMeasurable f).measurable measurable_const

private lemma ae_scalarSpectralMeasure_of_ae_spectrumMeasure (T : H →L[ℂ] H) [IsStarNormal T]
    (g : H) {p : ℂ → Prop} (hp : MeasurableSet {z : ℂ | p z})
    (h : ∀ᵐ x ∂spectrumMeasure T g, p (Subtype.val x)) :
    ∀ᵐ z ∂scalarSpectralMeasure T g, p z :=
  (ae_map_iff (spectrumSubtype_measurableEmbedding T).measurable.aemeasurable hp).mpr h

private lemma memLp_extend_spectrum (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : Lp ℂ 2 (spectrumMeasure T g)) :
    MemLp (Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0) 2
      (scalarSpectralMeasure T g) := by
  have hemb := spectrumSubtype_measurableEmbedding T
  have haesm : AEStronglyMeasurable
      (Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0) (scalarSpectralMeasure T g) :=
    (measurable_extend_spectrum T g f).aestronglyMeasurable
  rw [memLp_iff, scalarSpectralMeasure, eLpNorm_map_measure haesm hemb.measurable.aemeasurable]
  have hcomp : Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0 ∘ Subtype.val =
      (f : spectrum ℂ T → ℂ) := by
    ext x; exact hemb.injective.extend_apply _ 0 x
  rw [hcomp]
  exact Lp.eLpNorm_lt_top f

private noncomputable def extendSpectrumLp (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : Lp ℂ 2 (spectrumMeasure T g)) : Lp ℂ 2 (scalarSpectralMeasure T g) :=
  (memLp_extend_spectrum T g f).toLp _

private lemma extendSpectrumLp_ae_eq (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : Lp ℂ 2 (spectrumMeasure T g)) :
    (extendSpectrumLp T g f : ℂ → ℂ) =ᵐ[scalarSpectralMeasure T g]
      Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0 :=
  (memLp_extend_spectrum T g f).coeFn_toLp

private lemma norm_extendSpectrumLp (T : H →L[ℂ] H) [IsStarNormal T] (g : H)
    (f : Lp ℂ 2 (spectrumMeasure T g)) :
    ‖extendSpectrumLp T g f‖ = ‖f‖ := by
  have hemb := spectrumSubtype_measurableEmbedding T
  have haesm : AEStronglyMeasurable
      (Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0) (scalarSpectralMeasure T g) :=
    (measurable_extend_spectrum T g f).aestronglyMeasurable
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (extendSpectrumLp_ae_eq T g f), scalarSpectralMeasure,
    eLpNorm_map_measure haesm hemb.measurable.aemeasurable]
  have hcomp : Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0 ∘ Subtype.val =
      (f : spectrum ℂ T → ℂ) := by
    ext x; exact hemb.injective.extend_apply _ 0 x
  rw [hcomp]

private noncomputable def spectrumLpEquivScalarLp (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    Lp ℂ 2 (spectrumMeasure T g) ≃ₗᵢ[ℂ] Lp ℂ 2 (scalarSpectralMeasure T g) := by
  have hemb := spectrumSubtype_measurableEmbedding T
  let fwd : Lp ℂ 2 (spectrumMeasure T g) →ₗᵢ[ℂ] Lp ℂ 2 (scalarSpectralMeasure T g) :=
    { toFun := extendSpectrumLp T g
      map_add' := fun f₁ f₂ ↦ by
        rw [Lp.ext_iff]
        have hp : MeasurableSet {z : ℂ |
            Function.extend Subtype.val ((f₁ + f₂ : Lp ℂ 2 (spectrumMeasure T g)) :
              spectrum ℂ T → ℂ) 0 z =
            Function.extend Subtype.val (f₁ : spectrum ℂ T → ℂ) 0 z +
              Function.extend Subtype.val (f₂ : spectrum ℂ T → ℂ) 0 z} :=
          measurableSet_eq_fun (measurable_extend_spectrum T g (f₁ + f₂))
            ((measurable_extend_spectrum T g f₁).add (measurable_extend_spectrum T g f₂))
        have hae : ∀ᵐ z ∂scalarSpectralMeasure T g,
            Function.extend Subtype.val ((f₁ + f₂ : Lp ℂ 2 (spectrumMeasure T g)) :
              spectrum ℂ T → ℂ) 0 z =
            Function.extend Subtype.val (f₁ : spectrum ℂ T → ℂ) 0 z +
              Function.extend Subtype.val (f₂ : spectrum ℂ T → ℂ) 0 z := by
          refine ae_scalarSpectralMeasure_of_ae_spectrumMeasure T g hp ?_
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
          simp only [hemb.injective.extend_apply, hx, Pi.add_apply]
        filter_upwards [extendSpectrumLp_ae_eq T g (f₁ + f₂),
          extendSpectrumLp_ae_eq T g f₁, extendSpectrumLp_ae_eq T g f₂,
          Lp.coeFn_add (extendSpectrumLp T g f₁) (extendSpectrumLp T g f₂), hae] with
          z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3, h5]
      map_smul' := fun c f ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have hp : MeasurableSet {z : ℂ |
            Function.extend Subtype.val ((c • f : Lp ℂ 2 (spectrumMeasure T g)) :
              spectrum ℂ T → ℂ) 0 z =
            c • Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0 z} :=
          measurableSet_eq_fun (measurable_extend_spectrum T g (c • f))
            ((measurable_extend_spectrum T g f).const_smul c)
        have hae : ∀ᵐ z ∂scalarSpectralMeasure T g,
            Function.extend Subtype.val ((c • f : Lp ℂ 2 (spectrumMeasure T g)) :
              spectrum ℂ T → ℂ) 0 z =
            c • Function.extend Subtype.val (f : spectrum ℂ T → ℂ) 0 z := by
          refine ae_scalarSpectralMeasure_of_ae_spectrumMeasure T g hp ?_
          filter_upwards [Lp.coeFn_smul c f] with x hx
          simp only [hemb.injective.extend_apply, hx, Pi.smul_apply]
        filter_upwards [extendSpectrumLp_ae_eq T g (c • f),
          extendSpectrumLp_ae_eq T g f, Lp.coeFn_smul c (extendSpectrumLp T g f), hae] with
          z h1 h2 h3 h4
        rw [h1, h3, Pi.smul_apply, h2, h4]
      norm_map' := norm_extendSpectrumLp T g }
  have hsurj : Function.Surjective fwd := by
    intro h
    have hm : MemLp ((h : ℂ → ℂ) ∘ Subtype.val) 2 (spectrumMeasure T g) := by
      rw [memLp_iff,
        ← eLpNorm_map_measure (Lp.aestronglyMeasurable h) hemb.measurable.aemeasurable]
      exact Lp.eLpNorm_lt_top h
    refine ⟨hm.toLp _, ?_⟩
    rw [Lp.ext_iff]
    have hp : MeasurableSet {z : ℂ |
        Function.extend Subtype.val ((hm.toLp _ : Lp ℂ 2 (spectrumMeasure T g)) :
          spectrum ℂ T → ℂ) 0 z = (h : ℂ → ℂ) z} :=
      measurableSet_eq_fun (measurable_extend_spectrum T g (hm.toLp _))
        (Lp.stronglyMeasurable h).measurable
    have hae : ∀ᵐ z ∂scalarSpectralMeasure T g,
        Function.extend Subtype.val ((hm.toLp _ : Lp ℂ 2 (spectrumMeasure T g)) :
          spectrum ℂ T → ℂ) 0 z = (h : ℂ → ℂ) z := by
      refine ae_scalarSpectralMeasure_of_ae_spectrumMeasure T g hp ?_
      filter_upwards [hm.coeFn_toLp] with x hx
      simp only [hemb.injective.extend_apply, hx, Function.comp_apply]
    filter_upwards [extendSpectrumLp_ae_eq T g (hm.toLp _), hae] with z h1 h2
    exact h1.trans h2
  exact LinearIsometryEquiv.ofSurjective fwd hsurj

/-- Unitary cyclic spectral representation
`cyclicSubspace T g ≃ₗᵢ[ℂ] Lp ℂ 2 (scalarSpectralMeasure T g)` intertwining `T` with `multZ`
(`eq:3-8a`). -/
noncomputable def cyclicSpectralEquiv (T : H →L[ℂ] H) [IsStarNormal T] (g : H) :
    cyclicSubspace T g ≃ₗᵢ[ℂ] Lp ℂ 2 (scalarSpectralMeasure T g) :=
  (spectrumToCyclicEquiv T g).symm.trans (spectrumLpEquivScalarLp T g)

/-- `cyclicSpectralEquiv T g` sends `(T ^ n) g` to
`(multZ ^ n) (oneLp (scalarSpectralMeasure T g))`. -/
theorem cyclicSpectralEquiv_pow (T : H →L[ℂ] H) [IsStarNormal T] (g : H) (n : ℕ) :
    cyclicSpectralEquiv T g ⟨(T ^ n) g, mem_cyclicSubspace_pow T g n⟩ =
      (multZ (scalarSpectralMeasure T g) (norm_nonneg T)
        (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp (scalarSpectralMeasure T g)) := by
  have : CompactSpace (spectrum ℂ T) := isCompact_iff_compactSpace.mp (spectrum.isCompact T)
  let z : C(spectrum ℂ T, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ T)
  have h1 : (⟨(T ^ n) g, mem_cyclicSubspace_pow T g n⟩ : cyclicSubspace T g) =
      spectrumToCyclicEquiv T g (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)) := by
    ext1
    change (T ^ n) g =
      (spectrumLpToCyclic T g (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)) : H)
    rw [spectrumLpToCyclic_toLp, map_pow, cfcHom_id]
  rw [cyclicSpectralEquiv, LinearIsometryEquiv.trans_apply, h1,
    LinearIsometryEquiv.symm_apply_apply]
  have hemb := spectrumSubtype_measurableEmbedding T
  rw [Lp.ext_iff]
  have hp : MeasurableSet {w : ℂ | Function.extend Subtype.val
      ((ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n) : Lp ℂ 2 (spectrumMeasure T g)) :
        spectrum ℂ T → ℂ) 0 w = w ^ n} :=
    measurableSet_eq_fun (measurable_extend_spectrum T g
      (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n))) (measurable_id.pow_const n)
  have hae1 : ∀ᵐ w ∂scalarSpectralMeasure T g,
      (extendSpectrumLp T g (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)) : ℂ → ℂ) w =
        w ^ n := by
    have hmap : ∀ᵐ w ∂scalarSpectralMeasure T g, Function.extend Subtype.val
        ((ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n) : Lp ℂ 2 (spectrumMeasure T g)) :
          spectrum ℂ T → ℂ) 0 w = w ^ n := by
      refine ae_scalarSpectralMeasure_of_ae_spectrumMeasure T g hp ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := spectrumMeasure T g) (𝕜 := ℂ)
        (z ^ n)] with x hx
      simp only [hemb.injective.extend_apply, hx, z, ContinuousMap.pow_apply,
        ContinuousMap.restrict_apply, ContinuousMap.id_apply]
    filter_upwards [extendSpectrumLp_ae_eq T g
      (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)), hmap] with w hw1 hw2
    exact hw1.trans hw2
  have heqv : spectrumLpEquivScalarLp T g
      (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)) =
      extendSpectrumLp T g (ContinuousMap.toLp 2 (spectrumMeasure T g) ℂ (z ^ n)) := by
    dsimp only [spectrumLpEquivScalarLp]
    exact congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) _
  rw [heqv]
  filter_upwards [hae1, multZ_pow_one_ae_eq (scalarSpectralMeasure T g) (norm_nonneg T)
    (scalarSpectralMeasure_closedBall_compl T g) n] with w hw1 hw2
  rw [hw1, hw2]

/-- Orbit norm identity `‖(T ^ n) g‖ = √(moment (scalarSpectralMeasure T g) n)`. -/
theorem norm_pow_apply_eq_sqrt_moment (T : H →L[ℂ] H) [IsStarNormal T] (g : H) (n : ℕ) :
    ‖(T ^ n) g‖ = Real.sqrt (moment (scalarSpectralMeasure T g) n) := by
  have heq : ‖(T ^ n) g‖ =
      ‖(multZ (scalarSpectralMeasure T g) (norm_nonneg T)
        (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp (scalarSpectralMeasure T g))‖ := by
    rw [← cyclicSpectralEquiv_pow T g n, LinearIsometryEquiv.norm_map]
    rfl
  rw [heq]
  have hsq : ‖(multZ (scalarSpectralMeasure T g) (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp (scalarSpectralMeasure T g))‖ ^ 2 =
      moment (scalarSpectralMeasure T g) n := by
    rw [lp_norm_sq_eq_integral]
    refine (integral_congr_ae ?_).trans (moment_def _ n).symm
    filter_upwards [multZ_pow_one_ae_eq (scalarSpectralMeasure T g) (norm_nonneg T)
      (scalarSpectralMeasure_closedBall_compl T g) n] with z hz
    simp only [hz, norm_pow]
    ring
  calc ‖(multZ (scalarSpectralMeasure T g) (norm_nonneg T)
          (scalarSpectralMeasure_closedBall_compl T g) ^ n) (oneLp (scalarSpectralMeasure T g))‖
      = Real.sqrt (‖(multZ (scalarSpectralMeasure T g) (norm_nonneg T)
          (scalarSpectralMeasure_closedBall_compl T g) ^ n)
          (oneLp (scalarSpectralMeasure T g))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (moment (scalarSpectralMeasure T g) n) := by rw [hsq]

end CyclicSpectralRepresentation

end Papers.arxiv_2609_23804

end
