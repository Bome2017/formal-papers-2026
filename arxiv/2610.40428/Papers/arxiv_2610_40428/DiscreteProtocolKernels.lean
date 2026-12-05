module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2610_40428.DiscreteProtocol

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Discrete-Time Teleported Kernels, Witnesses, and Continuum Expansions

This module formalizes the Euclidean $C^1$ pushforward-Jacobian bridge, explicit
Dirac-plus-density Radon–Nikodym teleport factors, a non-degenerate shifted-harmonic
Metropolis–Hastings witness on $\mathbb{R}$, and the infinitesimal continuum-limit expansions
and time-reversal specialization from `paper.tex` (Appendix A,
Eq. (30) / ) and `Supplemental.pdf` (Eq. (S4)).

## Main declarations

* `Papers.arxiv_2610_40428.map_withDensity_abs_det_fderiv_volume`,
  `Papers.arxiv_2610_40428.map_withDensity_abs_det_fderiv_euclidean`,
  `Papers.arxiv_2610_40428.map_withDensity_abs_deriv_volume`: Euclidean and 1D $C^1$
  pushforward-Jacobian change-of-variables bridges.
* `Papers.arxiv_2610_40428.diracDensityKernel`,
  `Papers.arxiv_2610_40428.diracDensityKernel_apply`,
  `Papers.arxiv_2610_40428.lintegral_diracDensityKernel`,
  `Papers.arxiv_2610_40428.isMarkovKernel_diracDensityKernel`,
  `Papers.arxiv_2610_40428.diracDensityRatio`,
  `Papers.arxiv_2610_40428.teleportFactor_diracDensity_ae_eq`,
  `Papers.arxiv_2610_40428.teleportFactor_oneSided_diracDensity_ae_eq`: explicit
  Dirac-plus-density Markov kernels and Radon–Nikodym teleport factors.
* `Papers.arxiv_2610_40428.shiftedHarmonicH`,
  `Papers.arxiv_2610_40428.unitShiftEquiv`,
  `Papers.arxiv_2610_40428.gaussianProposalDensity`,
  `Papers.arxiv_2610_40428.gaussianTeleportKernel`,
  `Papers.arxiv_2610_40428.shiftedHarmonicMHKernel`,
  `Papers.arxiv_2610_40428.witness_discrete_jarzynski_ennreal`,
  `Papers.arxiv_2610_40428.witness_discrete_jarzynski_real`: concrete shifted-harmonic witness
  on $\mathbb{R}$ with Gaussian teleportation and Metropolis–Hastings physical dynamics.
* `Papers.arxiv_2610_40428.hasDerivAt_det_one_add_smul`,
  `Papers.arxiv_2610_40428.hasDerivAt_log_abs_det_id_add_smul`,
  `Papers.arxiv_2610_40428.hasDerivAt_escortWorkDensity`,
  `Papers.arxiv_2610_40428.hasDerivAt_noJumpTeleportFactor`,
  `Papers.arxiv_2610_40428.jumpTeleportFactor_log_eq`,
  `Papers.arxiv_2610_40428.timeReversal_jumpTerm_eq_zero`,
  `Papers.arxiv_2610_40428.timeReversal_inflow_integral_eq`: infinitesimal continuum-limit
  expansions and time-reversal specialization.

## Source correspondence

* `paper.tex`:
  * : Appendix A continuum-limit expansion of the discrete trajectory work.
  * : `diracDensityKernel`, `teleportFactor_diracDensity_ae_eq`,
    `hasDerivAt_noJumpTeleportFactor`, `jumpTeleportFactor_log_eq`.
  *  and : `hasDerivAt_escortWorkDensity`,
    `timeReversal_jumpTerm_eq_zero`, `timeReversal_inflow_integral_eq`.
* `Supplemental.pdf`:
  * Eq. (S4): `teleportFactor_oneSided_diracDensity_ae_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient

namespace Papers.arxiv_2610_40428

noncomputable section

section JacobianAndDiracDensity

/-- Euclidean $C^1$ Jacobian bridge: for any everywhere-differentiable bijection
`M : E ≃ E` on a finite-dimensional real normed space with Haar measure `μ` (in particular
`E = EuclideanSpace ℝ (Fin d)` with `μ = volume`), the Jacobian density
`J z = ENNReal.ofReal |(M' z).det|` is measurable and satisfies `(μ.withDensity J).map M = μ`. -/
theorem map_withDensity_abs_det_fderiv_volume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (M : E ≃ E) (M' : E → E →L[ℝ] E)
    (hM : ∀ z, HasFDerivAt M (M' z) z) :
    Measurable (fun z ↦ ENNReal.ofReal |(M' z).det|) ∧
      Measurable (M : E → E) ∧
      Measurable (M.symm : E → E) ∧
      (μ.withDensity (fun z ↦ ENNReal.ofReal |(M' z).det|)).map M = μ := by
  have hM'_eq : M' = fderiv ℝ M := funext fun z ↦ (hM z).fderiv.symm
  have hM_meas : Measurable (M : E → E) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hM z).differentiableAt.continuousAt).measurable
  have hJ_meas : Measurable (fun z ↦ ENNReal.ofReal |(M' z).det|) := by
    rw [hM'_eq]
    have hdet : Continuous (fun L : E →L[ℝ] E ↦ L.det) := ContinuousLinearMap.continuous_det
    simp_rw [← Real.norm_eq_abs]
    exact ((hdet.measurable.comp (measurable_fderiv ℝ (M : E → E))).norm).ennreal_ofReal
  have hMsymm_meas : Measurable (M.symm : E → E) := by
    intro s hs
    have himg : M.symm ⁻¹' s = M '' s := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨M.symm y, hy, M.apply_symm_apply y⟩,
        fun ⟨x, hx, h⟩ ↦ by rw [← h, M.symm_apply_apply]; exact hx⟩
    rw [himg]
    exact measurable_image_of_fderivWithin hs (fun x _ ↦ (hM x).hasFDerivWithinAt)
      M.injective.injOn
  refine ⟨hJ_meas, hM_meas, hMsymm_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hM_meas hs, withDensity_apply _ (hM_meas hs)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hM_meas hs)
    (fun x _ ↦ (hM x).hasFDerivWithinAt) M.injective.injOn (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, M.image_preimage s, setLIntegral_one] at hcov
  exact hcov.symm

/-- Specialization of `map_withDensity_abs_det_fderiv_volume` to `EuclideanSpace ℝ (Fin d)`
with Lebesgue measure `volume`. -/
theorem map_withDensity_abs_det_fderiv_euclidean (d : ℕ)
    (M : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d))
    (M' : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hM : ∀ z, HasFDerivAt M (M' z) z) :
    Measurable (fun z ↦ ENNReal.ofReal |(M' z).det|) ∧
      (volume.withDensity (fun z ↦ ENNReal.ofReal |(M' z).det|)).map M = volume := by
  have h := map_withDensity_abs_det_fderiv_volume
    (volume : Measure (EuclideanSpace ℝ (Fin d))) M M' hM
  exact ⟨h.1, h.2.2.2⟩

/-- One-dimensional $C^1$ Jacobian bridge on `ℝ` with Lebesgue measure `volume`. -/
theorem map_withDensity_abs_deriv_volume (M : ℝ ≃ ℝ) (M' : ℝ → ℝ)
    (hM : ∀ z, HasDerivAt M (M' z) z) :
    Measurable (fun z ↦ ENNReal.ofReal |M' z|) ∧
      Measurable (M : ℝ → ℝ) ∧
      Measurable (M.symm : ℝ → ℝ) ∧
      (volume.withDensity (fun z ↦ ENNReal.ofReal |M' z|)).map M = volume := by
  have hM'_eq : M' = deriv M := funext fun z ↦ (hM z).deriv.symm
  have hM_meas : Measurable (M : ℝ → ℝ) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (hM z).continuousAt).measurable
  have hJ_meas : Measurable (fun z ↦ ENNReal.ofReal |M' z|) := by
    rw [hM'_eq]; simp_rw [← Real.norm_eq_abs]
    exact ((measurable_deriv (M : ℝ → ℝ)).norm).ennreal_ofReal
  have hMsymm_meas : Measurable (M.symm : ℝ → ℝ) := by
    intro s hs
    have himg : M.symm ⁻¹' s = M '' s := by
      ext y; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun hy ↦ ⟨M.symm y, hy, M.apply_symm_apply y⟩,
        fun ⟨x, hx, h⟩ ↦ by rw [← h, M.symm_apply_apply]; exact hx⟩
    rw [himg]
    exact measurable_image_of_fderivWithin hs
      (fun x _ ↦ (hM x).hasFDerivAt.hasFDerivWithinAt) M.injective.injOn
  refine ⟨hJ_meas, hM_meas, hMsymm_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hM_meas hs, withDensity_apply _ (hM_meas hs)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hM_meas hs)
    (fun x _ ↦ (hM x).hasDerivWithinAt) M.injective.injOn (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, M.image_preimage s, setLIntegral_one] at hcov
  exact hcov.symm

/-- Dirac-plus-density teleport kernel
`K(y, dx) = (1 - p(y)) δ_y(dx) + p(y) q(y, x) ν(dx)`. -/
def diracDensityKernel {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (p : E → ℝ≥0∞) (q : E → E → ℝ≥0∞) : Kernel E E :=
  Kernel.withDensity Kernel.id (fun y _ ↦ 1 - p y) +
    Kernel.withDensity (Kernel.const E ν) (fun y x ↦ p y * q y x)

/-- Pointwise evaluation of `diracDensityKernel`. -/
theorem diracDensityKernel_apply {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {p : E → ℝ≥0∞} (hp : Measurable p) {q : E → E → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) (y : E) :
    diracDensityKernel ν p q y =
      (1 - p y) • Measure.dirac y + p y • ν.withDensity (q y) := by
  have h1 : Measurable (Function.uncurry fun y (_ : E) ↦ 1 - p y) :=
    (measurable_const.sub hp).comp measurable_fst
  have h2 : Measurable (Function.uncurry fun y x ↦ p y * q y x) :=
    (hp.comp measurable_fst).mul hq
  rw [diracDensityKernel, add_apply, Kernel.withDensity_apply _ h1 y,
    Kernel.withDensity_apply _ h2 y, Kernel.id_apply, Kernel.const_apply]
  ext s hs
  simp only [add_apply, withDensity_apply _ hs, smul_apply, smul_eq_mul]
  rw [setLIntegral_const, Measure.dirac_apply' y hs,
    ← lintegral_indicator hs, ← lintegral_indicator hs,
    ← lintegral_const_mul _ (hq.of_uncurry_left.indicator hs)]
  refine congrArg ((1 - p y) * s.indicator 1 y + ·) (lintegral_congr fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- Lebesgue integration against `diracDensityKernel`. -/
theorem lintegral_diracDensityKernel {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    {p : E → ℝ≥0∞} (hp : Measurable p) {q : E → E → ℝ≥0∞}
    (hq : Measurable (Function.uncurry q)) {f : E → ℝ≥0∞} (hf : Measurable f) (y : E) :
    ∫⁻ x, f x ∂(diracDensityKernel ν p q y) =
      (1 - p y) * f y + p y * ∫⁻ x, q y x * f x ∂ν := by
  rw [diracDensityKernel_apply ν hp hq y, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' y hf,
    lintegral_withDensity_eq_lintegral_mul ν hq.of_uncurry_left hf, smul_eq_mul, smul_eq_mul]
  rfl

/-- `diracDensityKernel` is a Markov kernel whenever `p ≤ 1` and each landing density `q(y, ·)`
integrates to `1` under `ν`. -/
theorem isMarkovKernel_diracDensityKernel {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SFinite ν] {p : E → ℝ≥0∞} (hp : Measurable p) (hp_le : ∀ y, p y ≤ 1)
    {q : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hq_int : ∀ y, ∫⁻ x, q y x ∂ν = 1) :
    IsMarkovKernel (diracDensityKernel ν p q) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [← lintegral_one, lintegral_diracDensityKernel ν hp hq measurable_const y]
  simp only [mul_one, hq_int y]
  exact tsub_add_cancel_of_le (hp_le y)

/-- Pointwise candidate Radon–Nikodym ratio for a pair of Dirac-plus-density kernels
`(K, B)` at target density `γ`. -/
def diracDensityRatio {E : Type*} (γ p qRev_p : E → ℝ≥0∞)
    (q qRev : E → E → ℝ≥0∞) [DecidableEq E] (yx : E × E) : ℝ≥0∞ :=
  let y := yx.1
  let x := yx.2
  if y = x then (1 - qRev_p y) / (1 - p y)
  else if p y * q y x = 0 then 0
  else (γ x * (qRev_p x * qRev x y)) / (γ y * (p y * q y x))

/-- Exact Radon–Nikodym teleport factor for Dirac-plus-density forward and backward kernels over
an atomless reference measure `ν`: diagonal points yield `(1 - p_rev(y)) / (1 - p(y))` and
off-diagonal jump points yield `(γ(x) p_rev(x) q_rev(x, y)) / (γ(y) p(y) q(y, x))`. -/
theorem teleportFactor_diracDensity_ae_eq {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    [DecidableEq E] (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    (β : ℝ) {H : E → ℝ} (hH : Measurable H) (hZ : partitionFun ν β H ≠ ⊤)
    {p pRev : E → ℝ≥0∞} (hp : Measurable p) (hpRev : Measurable pRev)
    (hp_lt : ∀ y, p y < 1) (hpRev_le : ∀ x, pRev x ≤ 1)
    {q qRev : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hqRev : Measurable (Function.uncurry qRev))
    (hq_top : ∀ y x, q y x ≠ ⊤) (hq_int : ∀ y, ∫⁻ x, q y x ∂ν = 1)
    (hqRev_int : ∀ x, ∫⁻ y, qRev x y ∂ν = 1)
    (hsupp : ∀ y x, y ≠ x → p y * q y x = 0 → pRev x * qRev x y = 0) :
    let K := diracDensityKernel ν p q
    let B := diracDensityKernel ν pRev qRev
    let μ := boltzmannMeasure ν β H
    let r := diracDensityRatio (boltzmannDensity β H) p pRev q qRev
    ((μ ⊗ₘ B).map Prod.swap) ≪ (μ ⊗ₘ K) ∧
      teleportFactor ν β H K B =ᵐ[μ ⊗ₘ K] r := by
  intro K B μ r
  have : IsMarkovKernel K :=
    isMarkovKernel_diracDensityKernel ν hp (fun y ↦ (hp_lt y).le) hq hq_int
  have : IsMarkovKernel B :=
    isMarkovKernel_diracDensityKernel ν hpRev hpRev_le hqRev hqRev_int
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_boltzmannMeasure hZ
  have hγ_meas : Measurable (boltzmannDensity β H) := measurable_boltzmannDensity β hH
  have hr_meas : Measurable r := by
    unfold r diracDensityRatio
    refine Measurable.ite (measurableSet_diagonal (α := E)) ?_ ?_
    · exact (measurable_const.sub (hpRev.comp measurable_fst)).div
        (measurable_const.sub (hp.comp measurable_fst))
    · refine Measurable.ite ?_ measurable_const ?_
      · exact measurableSet_eq_fun ((hp.comp measurable_fst).mul hq) measurable_const
      · refine ((hγ_meas.comp measurable_snd).mul
          ((hpRev.comp measurable_snd).mul (hqRev.comp measurable_swap))).div
            ((hγ_meas.comp measurable_fst).mul ((hp.comp measurable_fst).mul hq))
  have hwd : (μ ⊗ₘ K).withDensity r = (μ ⊗ₘ B).map Prod.swap := by
    ext s hs
    have hswap_meas : Measurable ((Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞)) :=
      measurable_const.indicator (measurable_swap hs)
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      Measure.lintegral_compProd (hr_meas.indicator hs),
      Measure.map_apply measurable_swap hs, ← lintegral_indicator_one (measurable_swap hs),
      Measure.lintegral_compProd hswap_meas]
    have hK_eval : ∀ y : E,
        ∫⁻ x, s.indicator r (y, x) ∂(K y) =
          (1 - p y) * s.indicator r (y, y) + p y * ∫⁻ x, q y x * s.indicator r (y, x) ∂ν :=
      fun y ↦ lintegral_diracDensityKernel ν hp hq
        ((hr_meas.indicator hs).comp (measurable_const.prodMk measurable_id)) y
    have hB_eval : ∀ x : E,
        ∫⁻ y, (Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞) (x, y) ∂(B x) =
          (1 - pRev x) * (Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞) (x, x) +
            pRev x * ∫⁻ y, qRev x y * (Prod.swap ⁻¹' s).indicator 1 (x, y) ∂ν :=
      fun x ↦ lintegral_diracDensityKernel ν hpRev hqRev
        (hswap_meas.comp (measurable_const.prodMk measurable_id)) x
    simp_rw [hK_eval, hB_eval]
    have hdiag_eq : ∀ y : E,
        (1 - p y) * s.indicator r (y, y) =
          (1 - pRev y) * (Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞) (y, y) := fun y ↦ by
      by_cases hy : (y, y) ∈ s
      · have hy' : (y, y) ∈ Prod.swap ⁻¹' s := hy
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy', Pi.one_apply, mul_one]
        have hr_yy : r (y, y) = (1 - pRev y) / (1 - p y) := by simp [r, diracDensityRatio]
        rw [hr_yy]
        exact ENNReal.mul_div_cancel (tsub_pos_iff_lt.mpr (hp_lt y)).ne'
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      · have hy' : (y, y) ∉ Prod.swap ⁻¹' s := hy
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    have hK_add_meas : Measurable (fun y ↦ (1 - p y) * s.indicator r (y, y)) :=
      (measurable_const.sub hp).mul
        ((hr_meas.indicator hs).comp (measurable_id.prodMk measurable_id))
    have hK_jmp_meas : Measurable (fun y ↦ p y * ∫⁻ x, q y x * s.indicator r (y, x) ∂ν) :=
      hp.mul ((hq.mul (hr_meas.indicator hs)).lintegral_prod_right')
    have hB_add_meas :
        Measurable (fun x ↦ (1 - pRev x) * (Prod.swap ⁻¹' s).indicator 1 (x, x)) :=
      (measurable_const.sub hpRev).mul
        ((measurable_const.indicator (measurable_swap hs)).comp
          (measurable_id.prodMk measurable_id))
    have hB_jmp_meas :
        Measurable (fun x ↦ pRev x * ∫⁻ y, qRev x y * (Prod.swap ⁻¹' s).indicator 1 (x, y) ∂ν) :=
      hpRev.mul
        ((hqRev.mul (measurable_const.indicator (measurable_swap hs))).lintegral_prod_right')
    rw [lintegral_add_left hK_add_meas, lintegral_add_left hB_add_meas]
    congr 1
    · exact lintegral_congr hdiag_eq
    · have h_lhs_jmp :
          ∫⁻ y, p y * ∫⁻ x, q y x * s.indicator r (y, x) ∂ν ∂μ =
            ∫⁻ y, ∫⁻ x, boltzmannDensity β H y * p y * q y x * s.indicator r (y, x) ∂ν ∂ν := by
        dsimp only [μ]; rw [boltzmannMeasure_def,
          lintegral_withDensity_eq_lintegral_mul ν hγ_meas hK_jmp_meas]
        refine lintegral_congr fun y ↦ ?_
        have h1 : Measurable fun x : E ↦ q y x * s.indicator r (y, x) :=
          (hq.of_uncurry_left).mul
            ((hr_meas.indicator hs).comp (measurable_const.prodMk measurable_id))
        change boltzmannDensity β H y * (p y * ∫⁻ x, q y x * s.indicator r (y, x) ∂ν) = _
        rw [← mul_assoc, ← lintegral_const_mul _ h1]
        exact lintegral_congr fun x ↦ by ring
      have h_rhs_jmp :
          ∫⁻ x, pRev x * ∫⁻ y, qRev x y * (Prod.swap ⁻¹' s).indicator 1 (x, y) ∂ν ∂μ =
            ∫⁻ y, ∫⁻ x, boltzmannDensity β H x * pRev x * qRev x y *
              s.indicator 1 (y, x) ∂ν ∂ν := by
        dsimp only [μ]; rw [boltzmannMeasure_def,
          lintegral_withDensity_eq_lintegral_mul ν hγ_meas hB_jmp_meas]
        have hswap_int :
            ∫⁻ x, boltzmannDensity β H x *
                (pRev x * ∫⁻ y, qRev x y * (Prod.swap ⁻¹' s).indicator 1 (x, y) ∂ν) ∂ν =
              ∫⁻ x, ∫⁻ y, boltzmannDensity β H x * pRev x * qRev x y *
                s.indicator 1 (y, x) ∂ν ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          have h1 : Measurable fun y : E ↦
              qRev x y * (Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞) (x, y) :=
            (hqRev.of_uncurry_left).mul
              (hswap_meas.comp (measurable_const.prodMk measurable_id))
          rw [← mul_assoc, ← lintegral_const_mul _ h1]
          refine lintegral_congr fun y ↦ ?_
          have hind : (Prod.swap ⁻¹' s).indicator (1 : E × E → ℝ≥0∞) (x, y) =
              s.indicator 1 (y, x) := by by_cases hxy : (y, x) ∈ s <;> simp [hxy]
          rw [hind]; ring
        change ∫⁻ x, boltzmannDensity β H x *
            (pRev x * ∫⁻ y, qRev x y * (Prod.swap ⁻¹' s).indicator 1 (x, y) ∂ν) ∂ν = _
        rw [hswap_int]
        have hm_rhs : Measurable (Function.uncurry fun x y : E ↦
            boltzmannDensity β H x * pRev x * qRev x y * s.indicator (1 : E × E → ℝ≥0∞) (y, x)) :=
          (((hγ_meas.comp measurable_fst).mul (hpRev.comp measurable_fst)).mul hqRev).mul
            ((measurable_const.indicator hs).comp measurable_swap)
        exact lintegral_lintegral_swap hm_rhs.aemeasurable
      rw [h_lhs_jmp, h_rhs_jmp]
      refine lintegral_congr fun y ↦ lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ne ν y] with x hxy
      have hne : y ≠ x := hxy.symm
      by_cases hmem : (y, x) ∈ s
      · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
        by_cases hzero : p y * q y x = 0
        · have hrev0 : pRev x * qRev x y = 0 := hsupp y x hne hzero
          calc boltzmannDensity β H y * p y * q y x * r (y, x)
              = boltzmannDensity β H y * (p y * q y x) * r (y, x) := by ring
            _ = 0 := by rw [hzero, mul_zero, zero_mul]
            _ = boltzmannDensity β H x * (pRev x * qRev x y) := by rw [hrev0, mul_zero]
            _ = boltzmannDensity β H x * pRev x * qRev x y := by ring
        · have hr_yx : r (y, x) =
              (boltzmannDensity β H x * (pRev x * qRev x y)) /
                (boltzmannDensity β H y * (p y * q y x)) := by
            simp [r, diracDensityRatio, hne, hzero]
          have hdenom_ne0 : boltzmannDensity β H y * (p y * q y x) ≠ 0 :=
            mul_ne_zero (boltzmannDensity_ne_zero β H y) hzero
          have hdenom_top : boltzmannDensity β H y * (p y * q y x) ≠ ⊤ :=
            ENNReal.mul_ne_top (boltzmannDensity_ne_top β H y)
              (ENNReal.mul_ne_top (ne_top_of_lt (lt_of_lt_of_le (hp_lt y) le_top)) (hq_top y x))
          calc boltzmannDensity β H y * p y * q y x * r (y, x)
              = (boltzmannDensity β H y * (p y * q y x)) * r (y, x) := by ring
            _ = boltzmannDensity β H x * (pRev x * qRev x y) := by
                rw [hr_yx, ENNReal.mul_div_cancel hdenom_ne0 hdenom_top]
            _ = boltzmannDensity β H x * pRev x * qRev x y := by ring
      · simp [Set.indicator_of_notMem hmem]
  have hAC : ((μ ⊗ₘ B).map Prod.swap) ≪ (μ ⊗ₘ K) := by
    rw [← hwd]; exact withDensity_absolutelyContinuous _ _
  refine ⟨hAC, ?_⟩
  rw [teleportFactor_def, ← hwd]
  exact Measure.rnDeriv_withDensity (μ ⊗ₘ K) hr_meas

/-- One-sided specialization of `teleportFactor_diracDensity_ae_eq` matching the four-branch
formula of Eq. (S4) in `Supplemental.pdf`: forward jumps occur only from `A`, backward jumps occur
only from `B` (`Disjoint A B`) and land inside `A` (`hqRev_supp`), and forward jumps landing
outside `B` receive weight `0`. -/
theorem teleportFactor_oneSided_diracDensity_ae_eq {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    [DecidableEq E] (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    (β : ℝ) {H : E → ℝ} (hH : Measurable H) (hZ : partitionFun ν β H ≠ ⊤)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    {p₀ p₁ : ℝ≥0∞} (hp₀ : p₀ < 1) (hp₁ : p₁ ≤ 1)
    {q qRev : E → E → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    (hqRev : Measurable (Function.uncurry qRev))
    (hq_top : ∀ y x, q y x ≠ ⊤) (hq_int : ∀ y, ∫⁻ x, q y x ∂ν = 1)
    (hqRev_int : ∀ x, ∫⁻ y, qRev x y ∂ν = 1)
    (hq_pos : ∀ y ∈ A, ∀ x ∈ B, 0 < q y x)
    (hqRev_supp : ∀ x ∈ B, ∀ y ∉ A, qRev x y = 0)
    (hp₀_pos : 0 < p₀) :
    let p : E → ℝ≥0∞ := A.indicator (fun _ ↦ p₀)
    let pRev : E → ℝ≥0∞ := B.indicator (fun _ ↦ p₁)
    let K := diracDensityKernel ν p q
    let B_ker := diracDensityKernel ν pRev qRev
    let μ := boltzmannMeasure ν β H
    ((μ ⊗ₘ B_ker).map Prod.swap) ≪ (μ ⊗ₘ K) ∧
      teleportFactor ν β H K B_ker =ᵐ[μ ⊗ₘ K] fun (y, x) ↦
        if y = x then
          if y ∈ A then (1 - p₀)⁻¹ else if y ∈ B then 1 - p₁ else 1
        else
          if y ∈ A ∧ x ∈ B then
            (boltzmannDensity β H x * (p₁ * qRev x y)) /
              (boltzmannDensity β H y * (p₀ * q y x))
          else 0 := by
  intro p pRev K B_ker μ
  have hp_meas : Measurable p := measurable_const.indicator hA
  have hpRev_meas : Measurable pRev := measurable_const.indicator hB
  have hp_lt : ∀ y, p y < 1 := fun y ↦ by by_cases hy : y ∈ A <;> simp [p, hy, hp₀]
  have hpRev_le : ∀ x, pRev x ≤ 1 := fun x ↦ by by_cases hx : x ∈ B <;> simp [pRev, hx, hp₁]
  have hsupp : ∀ y x, y ≠ x → p y * q y x = 0 → pRev x * qRev x y = 0 := by
    intro y x _ h0
    by_cases hxB : x ∈ B
    · by_cases hyA : y ∈ A
      · have hpos : 0 < p y * q y x := by
          simp only [p, Set.indicator_of_mem hyA]
          exact ENNReal.mul_pos hp₀_pos.ne' (hq_pos y hyA x hxB).ne'
        exact absurd h0 hpos.ne'
      · simp [hqRev_supp x hxB y hyA]
    · simp [pRev, hxB]
  obtain ⟨hAC, hae⟩ := teleportFactor_diracDensity_ae_eq ν β hH hZ hp_meas hpRev_meas
    hp_lt hpRev_le hq hqRev hq_top hq_int hqRev_int hsupp
  refine ⟨hAC, hae.trans (Filter.EventuallyEq.of_eq (funext fun ⟨y, x⟩ ↦ ?_))⟩
  dsimp only [diracDensityRatio]
  by_cases hyx : y = x
  · rw [ite_eq_left hyx, ite_eq_left hyx]
    by_cases hyA : y ∈ A
    · have hyB : y ∉ B := Set.disjoint_left.mp hAB hyA
      simp [p, pRev, hyA, hyB, one_div]
    · by_cases hyB : y ∈ B <;> simp [p, pRev, hyA, hyB]
  · rw [ite_eq_right hyx, ite_eq_right hyx]
    by_cases h_and : y ∈ A ∧ x ∈ B
    · have hpos : 0 < p y * q y x := by
        simp only [p, Set.indicator_of_mem h_and.1]
        exact ENNReal.mul_pos hp₀_pos.ne' (hq_pos y h_and.1 x h_and.2).ne'
      rw [ite_eq_right hpos.ne', ite_eq_left h_and]
      simp [p, pRev, h_and.1, h_and.2]
    · rw [ite_eq_right h_and]
      by_cases hyA : y ∈ A
      · have hxB : x ∉ B := fun hxB ↦ h_and ⟨hyA, hxB⟩
        by_cases h0 : p y * q y x = 0 <;> simp [h0, pRev, hxB]
      · have h0 : p y * q y x = 0 := by simp [p, hyA]
        simp [h0]

end JacobianAndDiracDensity

section ShiftedHarmonicWitness

/-- Two-stage shifted harmonic potentials $H_0(z) = z^2 / 2$ and $H_1(z) = (z - 1)^2 / 2$. -/
def shiftedHarmonicH : Fin 2 → ℝ → ℝ :=
  ![fun z ↦ z ^ 2 / 2, fun z ↦ (z - 1) ^ 2 / 2]

/-- Unit translation escort map $M_0(z) = z + 1$ on $\mathbb{R}$. -/
def unitShiftEquiv : ℝ ≃ᵐ ℝ :=
  MeasurableEquiv.addRight (1 : ℝ)

/-- Unit-variance Gaussian teleport proposal density on $\mathbb{R}$. -/
def gaussianProposalDensity (y x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal y 1 x)

/-- Unit-variance Gaussian teleport proposal kernel on $\mathbb{R}$. -/
def gaussianTeleportKernel : Kernel ℝ ℝ :=
  ProbabilityTheory.proposalDensityKernel volume gaussianProposalDensity

/-- Metropolis–Hastings physical dynamics kernel targeting $H_1$ with unit Gaussian proposal. -/
def shiftedHarmonicMHKernel : Kernel ℝ ℝ :=
  ProbabilityTheory.mhKernel volume
    (boltzmannDensity 1 (shiftedHarmonicH 1)) gaussianProposalDensity

private lemma measurable_shiftedHarmonicH (i : Fin 2) : Measurable (shiftedHarmonicH i) := by
  fin_cases i <;> dsimp [shiftedHarmonicH] <;> fun_prop

private lemma measurable_gaussianProposal :
    Measurable (Function.uncurry gaussianProposalDensity) :=
  ENNReal.measurable_ofReal.comp
    (ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

private lemma gaussianProposal_symm (y x : ℝ) :
    gaussianProposalDensity y x = gaussianProposalDensity x y := by
  simp only [gaussianProposalDensity, ProbabilityTheory.gaussianPDFReal_def]
  congr 2; norm_num; ring

private lemma gaussianProposal_lintegral_one (y : ℝ) :
    ∫⁻ x, gaussianProposalDensity y x = 1 :=
  ProbabilityTheory.lintegral_gaussianPDFReal_eq_one y one_ne_zero

private instance instIsMarkovKernelGaussianTeleport : IsMarkovKernel gaussianTeleportKernel :=
  ProbabilityTheory.isMarkovKernel_proposalDensityKernel volume measurable_gaussianProposal
    gaussianProposal_lintegral_one

private instance instIsMarkovKernelShiftedHarmonicMH : IsMarkovKernel shiftedHarmonicMHKernel :=
  ProbabilityTheory.isMarkovKernel_mhKernel volume
    (measurable_boltzmannDensity 1 (measurable_shiftedHarmonicH 1)) measurable_gaussianProposal
    gaussianProposal_lintegral_one

private lemma shiftedHarmonic_partitionFun_aux (μ₀ : ℝ) :
    partitionFun volume 1 (fun z : ℝ ↦ (z - μ₀) ^ 2 / 2) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpdf : ∀ z : ℝ,
      gaussianProposalDensity μ₀ z =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          boltzmannDensity 1 (fun x : ℝ ↦ (x - μ₀) ^ 2 / 2) z := by
    intro z
    simp only [gaussianProposalDensity, ProbabilityTheory.gaussianPDFReal_def,
      boltzmannDensity_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    push_cast; ring_nf
  have h1 :
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
        partitionFun volume 1 (fun z : ℝ ↦ (z - μ₀) ^ 2 / 2) = 1 := by
    rw [partitionFun_def, ← lintegral_const_mul _ (measurable_boltzmannDensity 1 (by fun_prop))]
    simp_rw [← hpdf]
    exact gaussianProposal_lintegral_one μ₀
  calc
    partitionFun volume 1 (fun z : ℝ ↦ (z - μ₀) ^ 2 / 2)
        = (ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹)) *
            partitionFun volume 1 (fun z : ℝ ↦ (z - μ₀) ^ 2 / 2) := by
          rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by rw [mul_assoc, h1, mul_one]

private lemma shiftedHarmonicH_partitionFun (i : Fin 2) :
    partitionFun volume 1 (shiftedHarmonicH i) = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
  fin_cases i
  · dsimp
    have h0 : shiftedHarmonicH 0 = fun z : ℝ ↦ (z - 0) ^ 2 / 2 := by
      ext z; simp [shiftedHarmonicH]
    rw [h0]; exact shiftedHarmonic_partitionFun_aux 0
  · dsimp; exact shiftedHarmonic_partitionFun_aux 1

private lemma shiftedHarmonic_hZ (i : Fin 2) :
    partitionFun volume 1 (shiftedHarmonicH i) ≠ ⊤ := by
  rw [shiftedHarmonicH_partitionFun i]; exact ENNReal.ofReal_ne_top

private lemma shiftedHarmonic_hJ (_ : Fin 1) :
    (volume.withDensity (fun _ ↦ 1)).map unitShiftEquiv = volume := by
  rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  exact (measurePreserving_add_right volume (1 : ℝ)).map_eq

private lemma gaussianProposal_pos (y x : ℝ) : 0 < gaussianProposalDensity y x := by
  rw [gaussianProposalDensity, ENNReal.ofReal_pos]
  exact ProbabilityTheory.gaussianPDFReal_pos y 1 x one_ne_zero

private lemma gaussianTeleport_compProd_withDensity :
    (boltzmannMeasure volume 1 (shiftedHarmonicH 1) ⊗ₘ gaussianTeleportKernel) =
      (volume.prod volume).withDensity (fun p : ℝ × ℝ ↦
        boltzmannDensity 1 (shiftedHarmonicH 1) p.1 * gaussianProposalDensity p.1 p.2) := by
  have hγ_meas : Measurable (boltzmannDensity 1 (shiftedHarmonicH 1)) :=
    measurable_boltzmannDensity 1 (measurable_shiftedHarmonicH 1)
  have hq_meas := measurable_gaussianProposal
  have hμ₁_fin : IsFiniteMeasure (boltzmannMeasure volume 1 (shiftedHarmonicH 1)) :=
    isFiniteMeasure_boltzmannMeasure (shiftedHarmonic_hZ 1)
  have hd_meas : Measurable (fun p : ℝ × ℝ ↦
      boltzmannDensity 1 (shiftedHarmonicH 1) p.1 * gaussianProposalDensity p.1 p.2) :=
    (hγ_meas.comp measurable_fst).mul hq_meas
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
    setLIntegral_prod _ hd_meas.aemeasurable]
  rw [boltzmannMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul volume hγ_meas
    (Kernel.measurable_coe gaussianTeleportKernel hB) hA]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  simp only [Pi.mul_apply, gaussianTeleportKernel,
    ProbabilityTheory.proposalDensityKernel_apply' volume hq_meas y B]
  rw [← lintegral_indicator hB, ← lintegral_indicator hB,
    ← lintegral_const_mul _ (hq_meas.of_uncurry_left.indicator hB)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B <;> simp [hx]

private lemma shiftedHarmonic_hAC (i : Fin 1) :
    ((boltzmannMeasure volume 1 (shiftedHarmonicH i.succ) ⊗ₘ gaussianTeleportKernel).map
      Prod.swap) ≪
    (boltzmannMeasure volume 1 (shiftedHarmonicH i.succ) ⊗ₘ gaussianTeleportKernel) := by
  fin_cases i
  dsimp
  have h_prod_ac : (volume.prod volume : Measure (ℝ × ℝ)).map Prod.swap ≪ volume.prod volume :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).map_eq.le.absolutelyContinuous
  have h_joint_ac :
      ((boltzmannMeasure volume 1 (shiftedHarmonicH 1) ⊗ₘ gaussianTeleportKernel).map
        Prod.swap) ≪ volume.prod volume := by
    rw [gaussianTeleport_compProd_withDensity]
    exact ((withDensity_absolutelyContinuous _ _).map measurable_swap).trans h_prod_ac
  have h_vol_ac :
      (volume.prod volume : Measure (ℝ × ℝ)) ≪
        (boltzmannMeasure volume 1 (shiftedHarmonicH 1) ⊗ₘ gaussianTeleportKernel) := by
    rw [gaussianTeleport_compProd_withDensity]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    have hγ_meas : Measurable (boltzmannDensity 1 (shiftedHarmonicH 1)) :=
      measurable_boltzmannDensity 1 (measurable_shiftedHarmonicH 1)
    have hd_meas : Measurable (fun p : ℝ × ℝ ↦
        boltzmannDensity 1 (shiftedHarmonicH 1) p.1 * gaussianProposalDensity p.1 p.2) :=
      (hγ_meas.comp measurable_fst).mul measurable_gaussianProposal
    rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff hs hd_meas] at h0
    have hpos : ∀ p : ℝ × ℝ,
        0 < boltzmannDensity 1 (shiftedHarmonicH 1) p.1 * gaussianProposalDensity p.1 p.2 :=
      fun p ↦ ENNReal.mul_pos (boltzmannDensity_ne_zero _ _ _) (gaussianProposal_pos p.1 p.2).ne'
    exact measure_eq_zero_iff_ae_notMem.mpr (h0.mono fun p hp hps ↦ (hpos p).ne' (hp hps))
  exact h_joint_ac.trans h_vol_ac

private lemma shiftedHarmonic_hP (i : Fin 1) :
    shiftedHarmonicMHKernel.Invariant (boltzmannMeasure volume 1 (shiftedHarmonicH i.succ)) := by
  fin_cases i; dsimp
  exact ProbabilityTheory.invariant_mhKernel volume
    (measurable_boltzmannDensity 1 (measurable_shiftedHarmonicH 1)) measurable_gaussianProposal
    (fun _ ↦ boltzmannDensity_ne_top _ _ _) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    gaussianProposal_lintegral_one

/-- Non-degenerate shifted-harmonic witness for `discrete_jarzynski_ennreal` on `ℝ` with
$H_0(z) = z^2/2$, $H_1(z) = (z-1)^2/2$, unit shift escort $M_0(z) = z + 1$ ($J_0 \equiv 1$),
unit-variance Gaussian teleportation, and Metropolis–Hastings physical dynamics. -/
theorem witness_discrete_jarzynski_ennreal :
    ∫⁻ ω,
        pathWeight volume 1 1 shiftedHarmonicH (fun _ ↦ unitShiftEquiv) (fun _ _ ↦ 1)
          (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ gaussianTeleportKernel) 1 ω
        ∂(pathMeasure volume 1 1 shiftedHarmonicH (fun _ ↦ unitShiftEquiv)
          (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ shiftedHarmonicMHKernel) 1) = 1 := by
  rw [discrete_jarzynski_ennreal volume 1 1 shiftedHarmonicH measurable_shiftedHarmonicH
    shiftedHarmonic_hZ (fun _ ↦ unitShiftEquiv) (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    shiftedHarmonic_hJ (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ gaussianTeleportKernel)
    (fun _ ↦ shiftedHarmonicMHKernel) shiftedHarmonic_hAC shiftedHarmonic_hP,
    shiftedHarmonicH_partitionFun, shiftedHarmonicH_partitionFun]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  exact ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Non-degenerate shifted-harmonic witness for `discrete_jarzynski_real` on `ℝ`, confirming that
the Bochner expectation of the real-valued path weight equals `1`. -/
theorem witness_discrete_jarzynski_real :
    ∫ ω,
        (pathWeight volume 1 1 shiftedHarmonicH (fun _ ↦ unitShiftEquiv) (fun _ _ ↦ 1)
          (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ gaussianTeleportKernel) 1 ω).toReal
        ∂(pathMeasure volume 1 1 shiftedHarmonicH (fun _ ↦ unitShiftEquiv)
          (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ shiftedHarmonicMHKernel) 1) = 1 := by
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hZ0_pos : 0 < partitionFun volume 1 (shiftedHarmonicH 0) := by
    rw [shiftedHarmonicH_partitionFun 0]; exact ENNReal.ofReal_pos.mpr hpos
  rw [discrete_jarzynski_real volume one_ne_zero 1 shiftedHarmonicH measurable_shiftedHarmonicH
    hZ0_pos shiftedHarmonic_hZ (fun _ ↦ unitShiftEquiv) (fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    shiftedHarmonic_hJ (fun _ ↦ gaussianTeleportKernel) (fun _ ↦ gaussianTeleportKernel)
    (fun _ ↦ shiftedHarmonicMHKernel) shiftedHarmonic_hAC shiftedHarmonic_hP,
    partitionFunReal_def, partitionFunReal_def,
    shiftedHarmonicH_partitionFun, shiftedHarmonicH_partitionFun,
    freeEnergyDiff_def, div_self (ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hpos).ne'
      ENNReal.ofReal_ne_top).ne', Real.log_one, mul_zero, mul_zero, Real.exp_zero]

end ShiftedHarmonicWitness

section ContinuumLimitExpansions

/-- Infinitesimal determinant expansion: the derivative at $\varepsilon = 0$ of
$\varepsilon \mapsto \det(I + \varepsilon A)$ equals $\mathrm{tr}(A)$ for every continuous
endomorphism $A : E \to_L E$ of a finite-dimensional real normed space. -/
theorem hasDerivAt_det_one_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    HasDerivAt (fun ε : ℝ ↦ (1 + ε • A).det) (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) 0 := by
  let b := Module.finBasis ℝ E
  let B := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  have htr : LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) = B.trace :=
    LinearMap.trace_eq_matrix_trace ℝ b (A : E →ₗ[ℝ] E)
  have hdet_eq : (fun ε : ℝ ↦ (1 + ε • A).det) = fun ε : ℝ ↦ (1 + ε • B).det := by
    ext ε
    change ((1 + ε • A : E →L[ℝ] E) : E →ₗ[ℝ] E).det = (1 + ε • B).det
    rw [← LinearMap.det_toMatrix b]
    congr 1
    have hlin : ((1 + ε • A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        (1 : E →ₗ[ℝ] E) + ε • (A : E →ₗ[ℝ] E) := rfl
    rw [hlin, map_add, map_smul, LinearMap.toMatrix_one]
  rw [htr, hdet_eq]
  exact Matrix.hasDerivAt_det_one_add_smul B

/-- Infinitesimal log-Jacobian expansion: the derivative at $\varepsilon = 0$ of
$\varepsilon \mapsto \ln |\det(I + \varepsilon D u(z))|$ equals
$\nabla \cdot u(z) = \mathrm{tr}(D u(z))$. -/
theorem hasDerivAt_log_abs_det_id_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E → E) (z : E) :
    HasDerivAt (fun ε : ℝ ↦ Real.log |(1 + ε • fderiv ℝ u z).det|)
      (LinearMap.trace ℝ E (fderiv ℝ u z : E →ₗ[ℝ] E)) 0 := by
  have h0 : (1 + (0 : ℝ) • fderiv ℝ u z).det = 1 := by
    rw [zero_smul, add_zero]
    exact LinearMap.det_id
  have hd := (hasDerivAt_det_one_add_smul (fderiv ℝ u z)).log (by rw [h0]; exact one_ne_zero)
  rw [h0, div_one] at hd
  have hfun : (fun ε : ℝ ↦ Real.log |(1 + ε • fderiv ℝ u z).det|) =
      fun ε : ℝ ↦ Real.log ((1 + ε • fderiv ℝ u z).det) := by
    ext ε; exact Real.log_abs _
  rw [hfun]
  exact hd

/-- First-factor continuum expansion (Appendix A): the derivative at $\varepsilon = 0$ of the
escort log-ratio $\ln\bigl[\exp(-\beta H(z + \varepsilon u(z), \lambda + \varepsilon))\,
|\det(I + \varepsilon D u(z))| / \exp(-\beta H(z, \lambda))\bigr]$ equals
$-\beta (\partial_\lambda H + u \cdot \nabla H) + \nabla \cdot u$. -/
theorem hasDerivAt_escortWorkDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : ℝ) (H : E → ℝ → ℝ) (u : E → E) (z : E) (lam dHl : ℝ)
    (hH : DifferentiableAt ℝ (Function.uncurry H) (z, lam))
    (hdHl : HasDerivAt (fun l ↦ H z l) dHl lam) :
    HasDerivAt
      (fun ε : ℝ ↦
        Real.log ((Real.exp (-β * H (z + ε • u z) (lam + ε)) *
          |(1 + ε • fderiv ℝ u z).det|) / Real.exp (-β * H z lam)))
      (-β * (dHl + fderiv ℝ (fun w ↦ H w lam) z (u z)) +
        LinearMap.trace ℝ E (fderiv ℝ u z : E →ₗ[ℝ] E)) 0 := by
  have hpath : HasDerivAt (fun ε : ℝ ↦ (z + ε • u z, lam + ε)) (u z, (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ z + ε • u z) (u z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u z)).const_add z
    have h2 : HasDerivAt (fun ε : ℝ ↦ lam + ε) (1 : ℝ) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add lam
    exact h1.prodMk h2
  have hH0 : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (z, lam))
      (z + (0 : ℝ) • u z, lam + 0) := by
    simpa using hH.hasFDerivAt
  have hH_comp : HasDerivAt (fun ε : ℝ ↦ H (z + ε • u z) (lam + ε))
      ((fderiv ℝ (Function.uncurry H) (z, lam)) (u z, (1 : ℝ))) 0 := by
    simpa [Function.comp_def, Function.uncurry_def] using
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hH0 hpath
  have hH_split : (fderiv ℝ (Function.uncurry H) (z, lam)) (u z, (1 : ℝ)) =
      dHl + fderiv ℝ (fun w ↦ H w lam) z (u z) := by
    have hvec : (u z, (1 : ℝ)) = ((0 : E), (1 : ℝ)) + (u z, (0 : ℝ)) := by ext <;> simp
    rw [hvec, map_add]
    congr 1
    · have hp : HasDerivAt (fun l : ℝ ↦ (z, l)) ((0 : E), (1 : ℝ)) lam :=
        (hasDerivAt_const lam z).prodMk (hasDerivAt_id lam)
      have hl_comp : HasDerivAt (fun l : ℝ ↦ H z l)
          ((fderiv ℝ (Function.uncurry H) (z, lam)) ((0 : E), (1 : ℝ))) lam := by
        simpa [Function.comp_def, Function.uncurry_def] using
          HasFDerivAt.comp_hasDerivAt lam hH.hasFDerivAt hp
      exact hl_comp.unique hdHl
    · have hw_fd : HasFDerivAt (fun w : E ↦ (w, lam)) (ContinuousLinearMap.inl ℝ E ℝ) z := by
        simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id z).prodMk (hasFDerivAt_const lam z)
      have hw_comp : HasFDerivAt (fun w ↦ H w lam)
          ((fderiv ℝ (Function.uncurry H) (z, lam)).comp (ContinuousLinearMap.inl ℝ E ℝ)) z := by
        simpa [Function.comp_def, Function.uncurry_def] using
          HasFDerivAt.comp z hH.hasFDerivAt hw_fd
      rw [hw_comp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [hH_split] at hH_comp
  have h0 : (1 + (0 : ℝ) • fderiv ℝ u z).det ≠ 0 := by
    rw [zero_smul, add_zero]
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  have hdet_ne : ∀ᶠ ε : ℝ in nhds (0 : ℝ), (1 + ε • fderiv ℝ u z).det ≠ 0 :=
    (hasDerivAt_det_one_add_smul (fderiv ℝ u z)).continuousAt.eventually_ne h0
  have hev : (fun ε : ℝ ↦
        Real.log ((Real.exp (-β * H (z + ε • u z) (lam + ε)) *
          |(1 + ε • fderiv ℝ u z).det|) / Real.exp (-β * H z lam))) =ᶠ[nhds (0 : ℝ)]
      fun ε : ℝ ↦
        -β * H (z + ε • u z) (lam + ε) +
          Real.log |(1 + ε • fderiv ℝ u z).det| - (-β * H z lam) := by
    filter_upwards [hdet_ne] with ε hε
    have habs_pos : 0 < |(1 + ε • fderiv ℝ u z).det| := abs_pos.mpr hε
    rw [Real.log_div (mul_pos (Real.exp_pos _) habs_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' habs_pos.ne', Real.log_exp, Real.log_exp]
  refine (((hH_comp.const_mul (-β)).add (hasDerivAt_log_abs_det_id_add_smul u z)).sub_const
    (-β * H z lam)).congr_of_eventuallyEq hev

/-- No-jump teleport expansion (Appendix A): the derivative at $\varepsilon = 0$ of
$\varepsilon \mapsto \ln\bigl[(1 - \varepsilon \tilde a) / (1 - \varepsilon a)\bigr]$ equals
$a - \tilde a$, contributing $-(a - \tilde a)\,\delta\lambda$ to $\beta W$. -/
theorem hasDerivAt_noJumpTeleportFactor (a a_rev : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ Real.log ((1 - ε * a_rev) / (1 - ε * a))) (a - a_rev) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ 1 - ε * a_rev) (-a_rev) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a_rev).const_sub 1
  have h2 : HasDerivAt (fun ε : ℝ ↦ 1 - ε * a) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub 1
  have hq : HasDerivAt (fun ε : ℝ ↦ (1 - ε * a_rev) / (1 - ε * a)) (a - a_rev) 0 := by
    convert h1.div h2 (by norm_num) using 1; ring
  simpa using hq.log (by norm_num)

/-- Jump teleport log-weight identity (Appendix A): for a jump $y \to x$ with step
$\varepsilon > 0$ and positive rates/densities,
$\ln[(e^{-\beta H(x)} \varepsilon \tilde a \tilde q) / (e^{-\beta H(y)} \varepsilon a q)]
= -(\beta[H(x) - H(y)] + \ln[(a q)/(\tilde a \tilde q)])$. -/
theorem jumpTeleportFactor_log_eq {E : Type*} (β : ℝ) (H : E → ℝ) (y x : E)
    {ε a q a_rev q_rev : ℝ} (hε : 0 < ε) (ha : 0 < a) (hq : 0 < q)
    (ha_rev : 0 < a_rev) (hq_rev : 0 < q_rev) :
    Real.log ((Real.exp (-β * H x) * (ε * a_rev * q_rev)) /
        (Real.exp (-β * H y) * (ε * a * q))) =
      -(β * (H x - H y) + Real.log ((a * q) / (a_rev * q_rev))) := by
  have haq : 0 < a * q := mul_pos ha hq
  have harev : 0 < a_rev * q_rev := mul_pos ha_rev hq_rev
  have hratio :
      (Real.exp (-β * H x) * (ε * a_rev * q_rev)) / (Real.exp (-β * H y) * (ε * a * q)) =
        Real.exp (-(β * (H x - H y))) * ((a * q) / (a_rev * q_rev))⁻¹ := by
    rw [mul_div_mul_comm, ← Real.exp_sub, inv_div]
    have hexp_arg : -β * H x - -β * H y = -(β * (H x - H y)) := by ring
    rw [hexp_arg]; congr 1
    field_simp [hε.ne', ha.ne', hq.ne', ha_rev.ne', hq_rev.ne']
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr (div_pos haq harev)).ne',
    Real.log_exp, Real.log_inv]
  ring

/-- Time-reversal cancellation of jump work terms (Appendix A): when backward jumps satisfy
$\tilde a\,\tilde q = a\,q\,e^{-\beta H(y)} / e^{-\beta H(x)}$, the jump work contribution
$\beta[H(x) - H(y)] + \ln\bigl[(a q)/(\tilde a \tilde q)\bigr]$ vanishes identically. -/
theorem timeReversal_jumpTerm_eq_zero {E : Type*} (β : ℝ) (H : E → ℝ) (y x : E)
    {a q a_rev q_rev : ℝ} (ha : 0 < a) (hq : 0 < q) (ha_rev : 0 < a_rev) (hq_rev : 0 < q_rev)
    (hrev : a_rev * q_rev = a * q * (Real.exp (-β * H y) / Real.exp (-β * H x))) :
    β * (H x - H y) + Real.log ((a * q) / (a_rev * q_rev)) = 0 := by
  have haq : 0 < a * q := mul_pos ha hq
  have harev : 0 < a_rev * q_rev := mul_pos ha_rev hq_rev
  have hquot : (a * q) / (a_rev * q_rev) = Real.exp (-(β * (H x - H y))) := by
    rw [hrev, ← Real.exp_sub]
    have hmul : (a * q) / (a * q * Real.exp (-β * H y - -β * H x)) =
        (Real.exp (-β * H y - -β * H x))⁻¹ := by
      field_simp [haq.ne', (Real.exp_pos _).ne']
    rw [hmul, ← Real.exp_neg]; congr 1; ring
  rw [hquot, Real.log_exp]; ring

/-- Time-reversal inflow identity (Appendix A): integrating the time-reversed jump kernel
$\tilde a(x)\,\tilde q(y|x) = a(y)\,q(x|y)\,e^{-\beta H(y)} / e^{-\beta H(x)}$ over $y$
recovers $\tilde a(x) = \int a(y)\,q(x|y)\,e^{\beta[H(x) - H(y)]}\,\mathrm{d}\nu(y)$. -/
theorem timeReversal_inflow_integral_eq {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (β : ℝ) (H : E → ℝ) (a a_rev : E → ℝ) (q q_rev : E → E → ℝ) (x : E)
    (hq_int : ∫ y, q_rev x y ∂ν = 1)
    (hrev : ∀ y, a_rev x * q_rev x y =
      a y * q y x * (Real.exp (-β * H y) / Real.exp (-β * H x))) :
    a_rev x = ∫ y, (a y * q y x) * Real.exp (β * (H x - H y)) ∂ν := by
  have hpt : ∀ y : E, a_rev x * q_rev x y = (a y * q y x) * Real.exp (β * (H x - H y)) := by
    intro y; rw [hrev y, ← Real.exp_sub]; congr 2; ring
  calc
    a_rev x = a_rev x * 1 := (mul_one _).symm
    _ = a_rev x * ∫ y, q_rev x y ∂ν := by rw [hq_int]
    _ = ∫ y, a_rev x * q_rev x y ∂ν := (integral_const_mul _ _).symm
    _ = ∫ y, (a y * q y x) * Real.exp (β * (H x - H y)) ∂ν :=
        integral_congr_ae (ae_of_all _ hpt)

end ContinuumLimitExpansions

end

end Papers.arxiv_2610_40428
