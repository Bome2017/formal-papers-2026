module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11308.WaveProblem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Wave Recovery Error Indicators, RMS Natural Norms, and 2D/3D Benchmark Formulations

Formalizes space-time recovery error indicators, instantaneous and RMS natural energy norms, RMS
recovered gradient errors, two-sided reliability/efficiency sandwiches, the 3D (`d = 4`)
homogeneous acoustic wave IBVP, and 2D/3D benchmarks from `arXiv:2601.11308` (§3.2, §4.2):

## Source correspondence

1. **Non-natural indicators & recovered gradient error** (§3.2 `L307-322`, §4.2 `L565`):
   `waveLocalIndicatorSpatial`, `waveLocalIndicatorTemporal`, `waveGlobalIndicator`,
   `waveRecoveredGradError`, cellwise sum-of-squares, and `waveGlobalIndicator_two_sided_sandwich`.
2. **RMS operator, natural norms & RMS indicators** (§3.2 `L323-360`, §4.2 `L557-565`):
   `rmsFinalSlab`, `waveInstantaneousNaturalNorm`, `waveRMSNaturalNorm`, `waveRMSGlobalIndicator`,
   `waveRMSRecoveredGradError`, `waveRMSNaturalNormSq_eq_slab_setIntegral`,
   `waveRMSGlobalIndicator_two_sided_sandwich`, and `waveRMSGlobalIndicator_sq_eq_sum`.
3. **2D/3D benchmarks, 3D wave IBVP & witness** (§4.2 `L567-736`): `waveGaussianPulse2D`,
   `waveHeterogeneousModulus`, `waveHeterogeneousSpeed`, `waveGaussianPulse3D`, `IsWaveSolution3D`,
   `waveStandingSol3D`, and `exists_wave_convergence_and_indicator_witness`.

## Formalization Notes

None. Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff RealInnerProductSpace

namespace Papers.arxiv_2601_11308

/-! ### 1. Non-Natural Spatial and Temporal Recovery Error Indicators -/

/-- Square-integrable 3D vector fields `L^2(Ω; ℝ^3)` on `waveSpaceTimeDomain T`. -/
abbrev WaveGradLp (T : ℝ) :=
  Lp (EuclideanSpace ℝ (Fin 3)) 2
    (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))

/-- First-order Sobolev space `W^{1, 2}(Ω)` on `waveSpaceTimeDomain T`. -/
abbrev WaveW12 (T : ℝ) := TauCeti.Wkp volume (waveSpaceTimeDomain T) 2 1

private lemma memLp_diff_restrict_wave {T : ℝ} {U : Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : U ≤ waveSpaceTimeDomain T) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    MemLp (fun z ↦ G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hmem : MemLp (fun z ↦ G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2
      (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (Lp.memLp G_h).sub (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 u_h))
  simpa [Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)] using
    hmem.restrict (U : Set (EuclideanSpace ℝ (Fin 3)))

private lemma lp_norm_sq_eq_spatial_add_temporal {T : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : MemLp f 2 (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))) :
    ‖hf.toLp f‖ ^ 2 =
      (eLpNorm (fun z ↦ waveSpatialProj (f z)) 2
        (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 2 +
      (eLpNorm (fun z ↦ f z 2) 2
        (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal ^ 2 := by
  have hx := memLp_waveSpatialProj_comp hf; have ht := memLp_temporalCoord_comp hf
  rw [MemLp.norm_toLp_sq, ← Lp.norm_toLp _ hx, MemLp.norm_toLp_sq, ← Lp.norm_toLp _ ht,
    MemLp.norm_toLp_sq,
    ← integral_add (hx.integrable_norm_pow two_ne_zero) (ht.integrable_norm_pow two_ne_zero)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    norm_fin3_sq_eq_spatial_add_temporal (f z))

private lemma setIntegral_waveSpaceTimeDomain_eq_sum {T : ℝ} (hT : 0 < T) {K_x K_t : ℕ}
    (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : IntegrableOn φ (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))) volume) :
    ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))), φ z =
      ∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
        ∫ z in (waveMeshCell T K_x K_t i j n : Set (EuclideanSpace ℝ (Fin 3))), φ z := by
  rw [waveSpaceTimeDomain_def] at hint ⊢
  rw [FiniteElement.setIntegral_openBox_eq_sum_meshCell (M := ![K_x, K_x, K_t])
      (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> first | exact hKx | exact hKt)
      hint, ← Equiv.sum_comp (fin3CellEquiv K_x K_t), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [fin3CellEquiv_apply, waveMeshCell_def]

section NonNaturalIndicators
variable {T : ℝ}

/-- Local spatial recovery indicator `η_{Q_{ij}^n}^x = ‖G_h^x - ∇_x u_h‖_{L^2(Q_{ij}^n)}`. -/
def waveLocalIndicatorSpatial (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t)
    (G_h : WaveGradLp T) (u_h : WaveW12 T) : ℝ :=
  (eLpNorm (fun z ↦ waveSpatialProj (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z)) 2
    (volume.restrict (waveMeshCell T K_x K_t i j n : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveLocalIndicatorSpatial_nonneg (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t)
    (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    0 ≤ waveLocalIndicatorSpatial K_x K_t i j n G_h u_h := ENNReal.toReal_nonneg

/-- Local temporal recovery indicator `η_{Q_{ij}^n}^t = ‖G_h^t - ∂_t u_h‖_{L^2(Q_{ij}^n)}`. -/
def waveLocalIndicatorTemporal (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t)
    (G_h : WaveGradLp T) (u_h : WaveW12 T) : ℝ :=
  (eLpNorm (fun z ↦ (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2) 2
    (volume.restrict (waveMeshCell T K_x K_t i j n : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveLocalIndicatorTemporal_nonneg (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t)
    (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    0 ≤ waveLocalIndicatorTemporal K_x K_t i j n G_h u_h := ENNReal.toReal_nonneg

/-- Global spatial recovery indicator `η_h^x = ‖G_h^x - ∇_x u_h‖_{L^2(Ω)}`. -/
def waveGlobalIndicatorSpatial (G_h : WaveGradLp T) (u_h : WaveW12 T) : ℝ :=
  (eLpNorm (fun z ↦ waveSpatialProj (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z)) 2
    (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveGlobalIndicatorSpatial_nonneg (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    0 ≤ waveGlobalIndicatorSpatial G_h u_h := ENNReal.toReal_nonneg

/-- Global temporal recovery indicator `η_h^t = ‖G_h^t - ∂_t u_h‖_{L^2(Ω)}`. -/
def waveGlobalIndicatorTemporal (G_h : WaveGradLp T) (u_h : WaveW12 T) : ℝ :=
  (eLpNorm (fun z ↦ (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2) 2
    (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveGlobalIndicatorTemporal_nonneg (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    0 ≤ waveGlobalIndicatorTemporal G_h u_h := ENNReal.toReal_nonneg

/-- Global non-natural wave recovery indicator `η_h = ‖G_h - ∇_{x,t} u_h‖_{L^2(Ω)}`. -/
def waveGlobalIndicator (G_h : WaveGradLp T) (u_h : WaveW12 T) : ℝ :=
  FiniteElement.globalErrorIndicator (waveSpaceTimeDomain T) G_h u_h
theorem waveGlobalIndicator_def (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicator G_h u_h =
      FiniteElement.globalErrorIndicator (waveSpaceTimeDomain T) G_h u_h := by rfl
@[simp] theorem waveGlobalIndicator_nonneg (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    0 ≤ waveGlobalIndicator G_h u_h := FiniteElement.globalErrorIndicator_nonneg _ _ _

theorem waveLocalIndicatorSpatial_sq_eq_setIntegral (hT : 0 < T)
    (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveLocalIndicatorSpatial K_x K_t i j n G_h u_h ^ 2 =
      ∫ z in (waveMeshCell T K_x K_t i j n : Set (EuclideanSpace ℝ (Fin 3))),
        ‖waveSpatialProj (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z)‖ ^ 2 := by
  have hmem := memLp_waveSpatialProj_comp
    (memLp_diff_restrict_wave (waveMeshCell_le hT K_x K_t i j n) G_h u_h)
  rw [waveLocalIndicatorSpatial, ← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq]

theorem waveLocalIndicatorTemporal_sq_eq_setIntegral (hT : 0 < T)
    (K_x K_t : ℕ) (i j : Fin K_x) (n : Fin K_t) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveLocalIndicatorTemporal K_x K_t i j n G_h u_h ^ 2 =
      ∫ z in (waveMeshCell T K_x K_t i j n : Set (EuclideanSpace ℝ (Fin 3))),
        ‖(G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2‖ ^ 2 := by
  have hmem := memLp_temporalCoord_comp
    (memLp_diff_restrict_wave (waveMeshCell_le hT K_x K_t i j n) G_h u_h)
  rw [waveLocalIndicatorTemporal, ← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq]

theorem waveGlobalIndicatorSpatial_sq_eq_setIntegral (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicatorSpatial G_h u_h ^ 2 =
      ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
        ‖waveSpatialProj (G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z)‖ ^ 2 := by
  have hmem := memLp_waveSpatialProj_comp (memLp_diff_restrict_wave le_rfl G_h u_h)
  rw [waveGlobalIndicatorSpatial, ← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq]

theorem waveGlobalIndicatorTemporal_sq_eq_setIntegral (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicatorTemporal G_h u_h ^ 2 =
      ∫ z in (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))),
        ‖(G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z) 2‖ ^ 2 := by
  have hmem := memLp_temporalCoord_comp (memLp_diff_restrict_wave le_rfl G_h u_h)
  rw [waveGlobalIndicatorTemporal, ← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq]

/-- Exact spatial/temporal orthogonal splitting `η_h^2 = (η_h^x)^2 + (η_h^t)^2`. -/
theorem waveGlobalIndicator_sq_eq_spatial_add_temporal (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicator G_h u_h ^ 2 =
      waveGlobalIndicatorSpatial G_h u_h ^ 2 + waveGlobalIndicatorTemporal G_h u_h ^ 2 := by
  have hmem := memLp_diff_restrict_wave le_rfl G_h u_h
  have hlp : G_h - TauCeti.Wkp.iteratedGradient 0 u_h = hmem.toLp _ := Lp.ext <|
    (Lp.coeFn_sub G_h (TauCeti.Wkp.iteratedGradient 0 u_h)).trans (MemLp.coeFn_toLp hmem).symm
  rw [waveGlobalIndicator_def, FiniteElement.globalErrorIndicator_def, hlp,
    lp_norm_sq_eq_spatial_add_temporal hmem]; rfl

/-- Cellwise sum-of-squares decomposition of the squared global spatial recovery indicator. -/
theorem waveGlobalIndicatorSpatial_sq_eq_sum (hT : 0 < T) {K_x K_t : ℕ}
    (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicatorSpatial G_h u_h ^ 2 =
      ∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
        waveLocalIndicatorSpatial K_x K_t i j n G_h u_h ^ 2 := by
  have hint := (memLp_waveSpatialProj_comp
    (memLp_diff_restrict_wave le_rfl G_h u_h)).integrable_norm_pow two_ne_zero
  rw [waveGlobalIndicatorSpatial_sq_eq_setIntegral,
    setIntegral_waveSpaceTimeDomain_eq_sum hT hKx hKt hint]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun n _ ↦
      (waveLocalIndicatorSpatial_sq_eq_setIntegral hT K_x K_t i j n G_h u_h).symm

/-- Cellwise sum-of-squares decomposition of the squared global temporal recovery indicator. -/
theorem waveGlobalIndicatorTemporal_sq_eq_sum (hT : 0 < T) {K_x K_t : ℕ}
    (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicatorTemporal G_h u_h ^ 2 =
      ∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
        waveLocalIndicatorTemporal K_x K_t i j n G_h u_h ^ 2 := by
  have hint := (memLp_temporalCoord_comp
    (memLp_diff_restrict_wave le_rfl G_h u_h)).integrable_norm_pow two_ne_zero
  rw [waveGlobalIndicatorTemporal_sq_eq_setIntegral,
    setIntegral_waveSpaceTimeDomain_eq_sum hT hKx hKt hint]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun n _ ↦
      (waveLocalIndicatorTemporal_sq_eq_setIntegral hT K_x K_t i j n G_h u_h).symm

/-- Combined cellwise sum-of-squares decomposition
`η_h^2 = ∑_{i,j,n} (η_{Q_{ij}^n}^x)^2 + ∑_{i,j,n} (η_{Q_{ij}^n}^t)^2`. -/
theorem waveGlobalIndicator_sq_eq_sum_spatial_add_temporal (hT : 0 < T) {K_x K_t : ℕ}
    (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (G_h : WaveGradLp T) (u_h : WaveW12 T) :
    waveGlobalIndicator G_h u_h ^ 2 =
      (∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
        waveLocalIndicatorSpatial K_x K_t i j n G_h u_h ^ 2) +
      (∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
        waveLocalIndicatorTemporal K_x K_t i j n G_h u_h ^ 2) := by
  rw [waveGlobalIndicator_sq_eq_spatial_add_temporal,
    waveGlobalIndicatorSpatial_sq_eq_sum hT hKx hKt G_h u_h,
    waveGlobalIndicatorTemporal_sq_eq_sum hT hKx hKt G_h u_h]

/-- Spatial recovered gradient error `|||\tilde{e}_h^x|||_{L^2(Ω)} = ‖∇_x u - G_h^x‖_{L^2(Ω)}`. -/
def waveRecoveredGradErrorSpatial (u : WaveW12 T) (G_h : WaveGradLp T) : ℝ :=
  (eLpNorm (fun z ↦ waveSpatialProj (TauCeti.Wkp.iteratedGradient 0 u z - G_h z)) 2
    (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveRecoveredGradErrorSpatial_nonneg (u : WaveW12 T) (G_h : WaveGradLp T) :
    0 ≤ waveRecoveredGradErrorSpatial u G_h := ENNReal.toReal_nonneg

/-- Temporal recovered gradient error `|||\tilde{e}_h^t|||_{L^2(Ω)} = ‖∂_t u - G_h^t‖_{L^2(Ω)}`. -/
def waveRecoveredGradErrorTemporal (u : WaveW12 T) (G_h : WaveGradLp T) : ℝ :=
  (eLpNorm (fun z ↦ (TauCeti.Wkp.iteratedGradient 0 u z - G_h z) 2) 2
    (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3))))).toReal
@[simp] theorem waveRecoveredGradErrorTemporal_nonneg (u : WaveW12 T) (G_h : WaveGradLp T) :
    0 ≤ waveRecoveredGradErrorTemporal u G_h := ENNReal.toReal_nonneg

/-- Global non-natural recovered gradient error `|||\tilde{e}_h||| = ‖∇_{x,t} u - G_h‖_{L^2(Ω)}`. -/
def waveRecoveredGradError (u : WaveW12 T) (G_h : WaveGradLp T) : ℝ :=
  FiniteElement.recoveredGradientErrorNorm (waveSpaceTimeDomain T) u G_h
theorem waveRecoveredGradError_def (u : WaveW12 T) (G_h : WaveGradLp T) :
    waveRecoveredGradError u G_h =
      FiniteElement.recoveredGradientErrorNorm (waveSpaceTimeDomain T) u G_h := by rfl
@[simp] theorem waveRecoveredGradError_nonneg (u : WaveW12 T) (G_h : WaveGradLp T) :
    0 ≤ waveRecoveredGradError u G_h := FiniteElement.recoveredGradientErrorNorm_nonneg _ _ _

/-- Orthogonal splitting `|||\tilde{e}_h|||^2 = |||\tilde{e}_h^x|||^2 + |||\tilde{e}_h^t|||^2`. -/
theorem waveRecoveredGradError_sq_eq_spatial_add_temporal (u : WaveW12 T) (G_h : WaveGradLp T) :
    waveRecoveredGradError u G_h ^ 2 =
      waveRecoveredGradErrorSpatial u G_h ^ 2 + waveRecoveredGradErrorTemporal u G_h ^ 2 := by
  have hmem := (Lp.memLp (TauCeti.Wkp.iteratedGradient 0 u)).sub (Lp.memLp G_h)
  have hlp : TauCeti.Wkp.iteratedGradient 0 u - G_h = hmem.toLp _ := Lp.ext <|
    (Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 0 u) G_h).trans (MemLp.coeFn_toLp hmem).symm
  rw [waveRecoveredGradError_def, FiniteElement.recoveredGradientErrorNorm_def, hlp,
    lp_norm_sq_eq_spatial_add_temporal hmem]; rfl

/-- Two-sided error sandwich for the global non-natural wave recovery indicator `η_h`. -/
theorem waveGlobalIndicator_two_sided_sandwich (u u_h : WaveW12 T) (G_h : WaveGradLp T) :
    -waveRecoveredGradError u G_h + waveGlobalIndicator G_h u_h ≤ waveNonNaturalNorm (u - u_h) ∧
      waveNonNaturalNorm (u - u_h) ≤
        waveRecoveredGradError u G_h + waveGlobalIndicator G_h u_h := by
  rw [waveRecoveredGradError_def, waveGlobalIndicator_def,
    waveNonNaturalNorm_sub_eq_gradientErrorNorm]
  exact FiniteElement.errorIndicator_two_sided_sandwich (waveSpaceTimeDomain T) u u_h G_h

/-- Reverse-triangle bound `|η_h - |||u - u_h|||| ≤ |||\tilde{e}_h|||` in the non-natural norm. -/
theorem abs_waveGlobalIndicator_sub_nonNaturalNorm_le (u u_h : WaveW12 T) (G_h : WaveGradLp T) :
    |waveGlobalIndicator G_h u_h - waveNonNaturalNorm (u - u_h)| ≤
      waveRecoveredGradError u G_h := by
  obtain ⟨hlow, hupp⟩ := waveGlobalIndicator_two_sided_sandwich u u_h G_h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end NonNaturalIndicators

/-! ### 2. Final-Time-Slab RMS Natural Norm and RMS Recovery Indicators -/

/-- Final-time-slab Root Mean Square (RMS) operator
`overline{F} = ((1 / (r Δt)) ∫_{T - r Δt}^T F(τ)^2 dτ)^{1/2}`, where `Δt = T / (N_t + 1)`. -/
def rmsFinalSlab (T : ℝ) (r N_t : ℕ) (F : ℝ → ℝ) : ℝ :=
  √((1 / ((r : ℝ) * waveTimeStep T N_t)) *
    ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T, (F τ) ^ 2)
theorem rmsFinalSlab_def (T : ℝ) (r N_t : ℕ) (F : ℝ → ℝ) : rmsFinalSlab T r N_t F =
    √((1 / ((r : ℝ) * waveTimeStep T N_t)) *
      ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T, (F τ) ^ 2) := by rfl
@[simp] theorem rmsFinalSlab_nonneg (T : ℝ) (r N_t : ℕ) (F : ℝ → ℝ) :
    0 ≤ rmsFinalSlab T r N_t F := Real.sqrt_nonneg _

theorem rmsFinalSlab_sq {T : ℝ} (hT : 0 < T) {r N_t : ℕ} (hr : 1 ≤ r) (F : ℝ → ℝ) :
    rmsFinalSlab T r N_t F ^ 2 =
      (1 / ((r : ℝ) * waveTimeStep T N_t)) *
        ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T, (F τ) ^ 2 := by
  have hdt : 0 < (r : ℝ) * waveTimeStep T N_t :=
    mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)
  rw [rmsFinalSlab_def, Real.sq_sqrt]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)

/-- Spatial cell `Q_{ij} ⊆ (0, 1)^2` of the auxiliary `K_x × K_x` spatial partition. -/
abbrev waveSpatialCell (K_x : ℕ) (i j : Fin K_x) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  poissonMeshCell K_x i j

/-- Final space-time slab `U × (T - r Δt, T) ⊆ ℝ^3` over a spatial open box `U = openBox a b`. -/
def waveFinalSlabBox (a b : Fin 2 → ℝ) (T : ℝ) (r N_t : ℕ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.openBox ![a 0, a 1, T - (r : ℝ) * waveTimeStep T N_t] ![b 0, b 1, T]
theorem waveFinalSlabBox_def (a b : Fin 2 → ℝ) (T : ℝ) (r N_t : ℕ) :
    waveFinalSlabBox a b T r N_t =
      FiniteElement.openBox ![a 0, a 1, T - (r : ℝ) * waveTimeStep T N_t] ![b 0, b 1, T] := by
  rfl

private def spaceTimeMeasEquiv : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
      ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv)).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm).trans
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toMeasurableEquiv))

private lemma spaceTimeMeasEquiv_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceTimeMeasEquiv p = waveSpaceTimePoint p.2 p.1 := by
  ext k
  have hk : (spaceTimeMeasEquiv p) k = Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) 2 p.1 p.2.ofLp k :=
    rfl
  rw [hk]; fin_cases k
  · rw [Fin.zero_eta, waveSpaceTimePoint_zero]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 p.1 p.2.ofLp 0
  · rw [Fin.mk_one, waveSpaceTimePoint_one]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 p.1 p.2.ofLp 1
  · simp

private lemma volume_preserving_spaceTimeMeasEquiv :
    MeasurePreserving spaceTimeMeasEquiv (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.comp
      ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))))

private lemma preimage_spaceTimeMeasEquiv_openBox (a b : Fin 2 → ℝ) (t₀ t₁ : ℝ) :
    spaceTimeMeasEquiv ⁻¹'
      (FiniteElement.openBox ![a 0, a 1, t₀] ![b 0, b 1, t₁] :
        Set (EuclideanSpace ℝ (Fin 3))) =
      Ioo t₀ t₁ ×ˢ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext ⟨τ, x⟩
  simp only [Set.mem_preimage, Set.mem_prod, spaceTimeMeasEquiv_apply, SetLike.mem_coe,
    FiniteElement.mem_openBox_iff, Set.mem_Ioo]
  refine ⟨fun h ↦ ⟨by simpa using h 2, fun k ↦ ?_⟩, fun ⟨ht, hx⟩ k ↦ ?_⟩
  · fin_cases k <;> [simpa using h 0; simpa using h 1]
  · fin_cases k <;> [simpa using hx 0; simpa using hx 1; simpa using ht]

private lemma setIntegral_slab_eq_intervalIntegral {a b : Fin 2 → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : IntegrableOn φ
      (FiniteElement.openBox ![a 0, a 1, t₀] ![b 0, b 1, t₁] :
        Set (EuclideanSpace ℝ (Fin 3))) volume) :
    ∫ z in (FiniteElement.openBox ![a 0, a 1, t₀] ![b 0, b 1, t₁] :
        Set (EuclideanSpace ℝ (Fin 3))), φ z =
      ∫ τ in t₀..t₁,
        ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
          φ (waveSpaceTimePoint x τ) := by
  have hmp := volume_preserving_spaceTimeMeasEquiv
  have hemb := spaceTimeMeasEquiv.measurableEmbedding
  have hpre := preimage_spaceTimeMeasEquiv_openBox a b t₀ t₁
  have hcomp_int : IntegrableOn (fun p ↦ φ (spaceTimeMeasEquiv p))
      (Ioo t₀ t₁ ×ˢ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.prod volume) := by rw [← hpre]; exact (hmp.integrableOn_comp_preimage hemb).mpr hφ
  rw [← hmp.setIntegral_preimage_emb hemb φ _, hpre,
    MeasureTheory.setIntegral_prod (fun p ↦ φ (spaceTimeMeasEquiv p)) hcomp_int,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦
    setIntegral_congr_fun (FiniteElement.openBox a b).isOpen.measurableSet fun x _ ↦ by
      simp only [spaceTimeMeasEquiv_apply]

/-- Pointwise 3D space-time vector field `ℝ^3 → ℝ^3`. -/
abbrev WaveGradField := EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)

section SliceNorms
variable (U : Opens (EuclideanSpace ℝ (Fin 2))) (grad_fn : WaveGradField) (τ : ℝ)

/-- Instantaneous spatial `L^2(U)` slice `‖∇_x e(·, τ)‖_{L^2(U)}` at time `τ`. -/
def waveSpatialSliceNorm : ℝ :=
  √(∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
    ‖waveSpatialProj (grad_fn (waveSpaceTimePoint x τ))‖ ^ 2)
@[simp] theorem waveSpatialSliceNorm_nonneg : 0 ≤ waveSpatialSliceNorm U grad_fn τ :=
  Real.sqrt_nonneg _

/-- Instantaneous temporal `L^2(U)` slice `‖∂_t e(·, τ)‖_{L^2(U)}` at time `τ`. -/
def waveTemporalSliceNorm : ℝ :=
  √(∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), ‖grad_fn (waveSpaceTimePoint x τ) 2‖ ^ 2)
@[simp] theorem waveTemporalSliceNorm_nonneg : 0 ≤ waveTemporalSliceNorm U grad_fn τ :=
  Real.sqrt_nonneg _

private lemma waveSpatialSliceNorm_sq : waveSpatialSliceNorm U grad_fn τ ^ 2 =
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
      ‖waveSpatialProj (grad_fn (waveSpaceTimePoint x τ))‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma waveTemporalSliceNorm_sq : waveTemporalSliceNorm U grad_fn τ ^ 2 =
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), ‖grad_fn (waveSpaceTimePoint x τ) 2‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

end SliceNorms

section InstNorm
variable (grad_err : WaveGradField) (τ : ℝ)

/-- Squared instantaneous natural wave norm at time `τ`:
`|||e(·, τ)|||^2 = ‖∂_t e(·, τ)‖_{L^2((0,1)^2)}^2 + ‖∇_x e(·, τ)‖_{L^2((0,1)^2)}^2`. -/
def waveInstantaneousNaturalNormSq : ℝ :=
  waveTemporalSliceNorm unitSquare grad_err τ ^ 2 + waveSpatialSliceNorm unitSquare grad_err τ ^ 2
theorem waveInstantaneousNaturalNormSq_def : waveInstantaneousNaturalNormSq grad_err τ =
    waveTemporalSliceNorm unitSquare grad_err τ ^ 2 +
      waveSpatialSliceNorm unitSquare grad_err τ ^ 2 := by rfl
@[simp] theorem waveInstantaneousNaturalNormSq_nonneg :
    0 ≤ waveInstantaneousNaturalNormSq grad_err τ := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Instantaneous natural wave norm `|||e(·, τ)|||` at time `τ`. -/
def waveInstantaneousNaturalNorm : ℝ := √(waveInstantaneousNaturalNormSq grad_err τ)
@[simp] theorem waveInstantaneousNaturalNorm_nonneg :
    0 ≤ waveInstantaneousNaturalNorm grad_err τ := Real.sqrt_nonneg _
theorem waveInstantaneousNaturalNorm_sq :
    waveInstantaneousNaturalNorm grad_err τ ^ 2 = waveInstantaneousNaturalNormSq grad_err τ :=
  Real.sq_sqrt (waveInstantaneousNaturalNormSq_nonneg grad_err τ)

end InstNorm

section RMSNorm
variable (T : ℝ) (r N_t : ℕ) (grad_err : WaveGradField)

/-- Squared RMS natural wave norm on `(T - r Δt, T)`:
`overline{|||e|||}^2 = overline{‖∂_t e‖_{L^2((0,1)^2)}}^2 + overline{‖∇_x e‖_{L^2((0,1)^2)}}^2`. -/
def waveRMSNaturalNormSq : ℝ :=
  rmsFinalSlab T r N_t (waveTemporalSliceNorm unitSquare grad_err) ^ 2 +
    rmsFinalSlab T r N_t (waveSpatialSliceNorm unitSquare grad_err) ^ 2
theorem waveRMSNaturalNormSq_def : waveRMSNaturalNormSq T r N_t grad_err =
    rmsFinalSlab T r N_t (waveTemporalSliceNorm unitSquare grad_err) ^ 2 +
      rmsFinalSlab T r N_t (waveSpatialSliceNorm unitSquare grad_err) ^ 2 := by rfl
@[simp] theorem waveRMSNaturalNormSq_nonneg :
    0 ≤ waveRMSNaturalNormSq T r N_t grad_err := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- RMS natural wave norm `overline{|||e|||}` over the final time slab `(T - r Δt, T)`. -/
def waveRMSNaturalNorm : ℝ := √(waveRMSNaturalNormSq T r N_t grad_err)
theorem waveRMSNaturalNorm_def :
    waveRMSNaturalNorm T r N_t grad_err = √(waveRMSNaturalNormSq T r N_t grad_err) := by rfl
@[simp] theorem waveRMSNaturalNorm_nonneg : 0 ≤ waveRMSNaturalNorm T r N_t grad_err :=
  Real.sqrt_nonneg _
theorem waveRMSNaturalNorm_sq :
    waveRMSNaturalNorm T r N_t grad_err ^ 2 = waveRMSNaturalNormSq T r N_t grad_err :=
  Real.sq_sqrt (waveRMSNaturalNormSq_nonneg T r N_t grad_err)

end RMSNorm

/-- Exact identity `rmsFinalSlab T r N_t (waveInstantaneousNaturalNorm grad_err) ^ 2 =
waveRMSNaturalNormSq T r N_t grad_err`. -/
theorem waveRMSNaturalNormSq_eq_rmsFinalSlab_instantaneous {T : ℝ} (hT : 0 < T) {r N_t : ℕ}
    (hr : 1 ≤ r) (grad_err : WaveGradField)
    (ht : IntervalIntegrable (fun τ ↦ waveTemporalSliceNorm unitSquare grad_err τ ^ 2)
      volume (T - (r : ℝ) * waveTimeStep T N_t) T)
    (hx : IntervalIntegrable (fun τ ↦ waveSpatialSliceNorm unitSquare grad_err τ ^ 2)
      volume (T - (r : ℝ) * waveTimeStep T N_t) T) :
    rmsFinalSlab T r N_t (waveInstantaneousNaturalNorm grad_err) ^ 2 =
      waveRMSNaturalNormSq T r N_t grad_err := by
  have hsq : ∀ τ : ℝ, waveInstantaneousNaturalNorm grad_err τ ^ 2 =
      waveTemporalSliceNorm unitSquare grad_err τ ^ 2 +
        waveSpatialSliceNorm unitSquare grad_err τ ^ 2 := fun τ ↦ by
    rw [waveInstantaneousNaturalNorm_sq, waveInstantaneousNaturalNormSq_def]
  rw [rmsFinalSlab_sq hT hr, waveRMSNaturalNormSq_def, rmsFinalSlab_sq hT hr, rmsFinalSlab_sq hT hr]
  simp_rw [hsq]; rw [intervalIntegral.integral_add ht hx, mul_add]

/-- Squared local spatial RMS recovery indicator on `Q_{ij}`. -/
def waveRMSLocalIndicatorSpatialSq (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) : ℝ :=
  (1 / ((r : ℝ) * waveTimeStep T N_t)) * ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
    ∫ x in (waveSpatialCell K_x i j : Set (EuclideanSpace ℝ (Fin 2))),
      ‖waveSpatialProj (G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ))‖ ^ 2

/-- Local spatial RMS recovery indicator `overline{η^x_{Q_{ij}}}` on `Q_{ij}`. -/
def waveRMSLocalIndicatorSpatial (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) : ℝ :=
  √(waveRMSLocalIndicatorSpatialSq T K_x r N_t i j G_fn grad_uh)
@[simp] theorem waveRMSLocalIndicatorSpatial_nonneg (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) :
    0 ≤ waveRMSLocalIndicatorSpatial T K_x r N_t i j G_fn grad_uh := Real.sqrt_nonneg _

/-- Squared local temporal RMS recovery indicator on `Q_{ij}`. -/
def waveRMSLocalIndicatorTemporalSq (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) : ℝ :=
  (1 / ((r : ℝ) * waveTimeStep T N_t)) * ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
    ∫ x in (waveSpatialCell K_x i j : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ)) 2‖ ^ 2

/-- Local temporal RMS recovery indicator `overline{η^t_{Q_{ij}}}` on `Q_{ij}`. -/
def waveRMSLocalIndicatorTemporal (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) : ℝ :=
  √(waveRMSLocalIndicatorTemporalSq T K_x r N_t i j G_fn grad_uh)
@[simp] theorem waveRMSLocalIndicatorTemporal_nonneg (T : ℝ) (K_x r N_t : ℕ) (i j : Fin K_x)
    (G_fn grad_uh : WaveGradField) :
    0 ≤ waveRMSLocalIndicatorTemporal T K_x r N_t i j G_fn grad_uh := Real.sqrt_nonneg _

/-- Squared global spatial RMS recovery indicator `overline{η_h^x}^2` on final time slab. -/
def waveRMSGlobalIndicatorSpatialSq (T : ℝ) (r N_t : ℕ) (G_fn grad_uh : WaveGradField) : ℝ :=
  (1 / ((r : ℝ) * waveTimeStep T N_t)) * ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
    ∫ x in (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ‖waveSpatialProj (G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ))‖ ^ 2

/-- Squared global temporal RMS recovery indicator `overline{η_h^t}^2` on final time slab. -/
def waveRMSGlobalIndicatorTemporalSq (T : ℝ) (r N_t : ℕ) (G_fn grad_uh : WaveGradField) : ℝ :=
  (1 / ((r : ℝ) * waveTimeStep T N_t)) * ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
    ∫ x in (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
      ‖(G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ)) 2‖ ^ 2

/-- Global RMS recovery indicator `overline{η_h} = √(overline{η_h^t}^2 + overline{η_h^x}^2)`. -/
def waveRMSGlobalIndicator (T : ℝ) (r N_t : ℕ) (G_fn grad_uh : WaveGradField) : ℝ :=
  √(waveRMSGlobalIndicatorTemporalSq T r N_t G_fn grad_uh +
    waveRMSGlobalIndicatorSpatialSq T r N_t G_fn grad_uh)
@[simp] theorem waveRMSGlobalIndicator_nonneg (T : ℝ) (r N_t : ℕ) (G_fn grad_uh : WaveGradField) :
    0 ≤ waveRMSGlobalIndicator T r N_t G_fn grad_uh := Real.sqrt_nonneg _

private lemma slab_avg_nonneg {T : ℝ} (hT : 0 < T) {r N_t : ℕ} (hr : 1 ≤ r)
    (U : Opens (EuclideanSpace ℝ (Fin 2))) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ (1 / ((r : ℝ) * waveTimeStep T N_t)) * ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), (g τ x) ^ 2 := by
  have hdt : 0 < (r : ℝ) * waveTimeStep T N_t :=
    mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

theorem waveRMSLocalIndicatorSpatial_sq {T : ℝ} (hT : 0 < T) {K_x r N_t : ℕ} (hr : 1 ≤ r)
    (i j : Fin K_x) (G_fn grad_uh : WaveGradField) :
    waveRMSLocalIndicatorSpatial T K_x r N_t i j G_fn grad_uh ^ 2 =
      waveRMSLocalIndicatorSpatialSq T K_x r N_t i j G_fn grad_uh := by
  rw [waveRMSLocalIndicatorSpatial, waveRMSLocalIndicatorSpatialSq]
  exact Real.sq_sqrt (slab_avg_nonneg hT hr _ _)

theorem waveRMSLocalIndicatorTemporal_sq {T : ℝ} (hT : 0 < T) {K_x r N_t : ℕ} (hr : 1 ≤ r)
    (i j : Fin K_x) (G_fn grad_uh : WaveGradField) :
    waveRMSLocalIndicatorTemporal T K_x r N_t i j G_fn grad_uh ^ 2 =
      waveRMSLocalIndicatorTemporalSq T K_x r N_t i j G_fn grad_uh := by
  rw [waveRMSLocalIndicatorTemporal, waveRMSLocalIndicatorTemporalSq]
  exact Real.sq_sqrt (slab_avg_nonneg hT hr _ _)

theorem waveRMSGlobalIndicator_sq {T : ℝ} (hT : 0 < T) {r N_t : ℕ} (hr : 1 ≤ r)
    (G_fn grad_uh : WaveGradField) :
    waveRMSGlobalIndicator T r N_t G_fn grad_uh ^ 2 =
      waveRMSGlobalIndicatorTemporalSq T r N_t G_fn grad_uh +
        waveRMSGlobalIndicatorSpatialSq T r N_t G_fn grad_uh := by
  rw [waveRMSGlobalIndicator, waveRMSGlobalIndicatorTemporalSq, waveRMSGlobalIndicatorSpatialSq]
  exact Real.sq_sqrt (add_nonneg (slab_avg_nonneg hT hr _ _) (slab_avg_nonneg hT hr _ _))

section RMSRecoveredErr
variable (T : ℝ) (r N_t : ℕ) (grad_u G_fn : WaveGradField)

/-- Squared spatial RMS recovered gradient error `overline{‖\tilde{e}_h^x‖}^2` on
`(0, 1)^2 × (T - r Δt, T)`. -/
def waveRMSRecoveredGradErrorSpatialSq : ℝ :=
  rmsFinalSlab T r N_t (waveSpatialSliceNorm unitSquare (grad_u - G_fn)) ^ 2
@[simp] theorem waveRMSRecoveredGradErrorSpatialSq_nonneg :
    0 ≤ waveRMSRecoveredGradErrorSpatialSq T r N_t grad_u G_fn := sq_nonneg _

/-- Squared temporal RMS recovered gradient error `overline{‖\tilde{e}_h^t‖}^2` on
`(0, 1)^2 × (T - r Δt, T)`. -/
def waveRMSRecoveredGradErrorTemporalSq : ℝ :=
  rmsFinalSlab T r N_t (waveTemporalSliceNorm unitSquare (grad_u - G_fn)) ^ 2
@[simp] theorem waveRMSRecoveredGradErrorTemporalSq_nonneg :
    0 ≤ waveRMSRecoveredGradErrorTemporalSq T r N_t grad_u G_fn := sq_nonneg _

/-- RMS recovered gradient error `overline{|||\tilde{e}_h|||}` on `(0, 1)^2 × (T - r Δt, T)`. -/
def waveRMSRecoveredGradError : ℝ :=
  √(waveRMSRecoveredGradErrorTemporalSq T r N_t grad_u G_fn +
    waveRMSRecoveredGradErrorSpatialSq T r N_t grad_u G_fn)
@[simp] theorem waveRMSRecoveredGradError_nonneg :
    0 ≤ waveRMSRecoveredGradError T r N_t grad_u G_fn := Real.sqrt_nonneg _
theorem waveRMSRecoveredGradError_sq : waveRMSRecoveredGradError T r N_t grad_u G_fn ^ 2 =
    waveRMSRecoveredGradErrorTemporalSq T r N_t grad_u G_fn +
      waveRMSRecoveredGradErrorSpatialSq T r N_t grad_u G_fn :=
  Real.sq_sqrt (add_nonneg (waveRMSRecoveredGradErrorTemporalSq_nonneg _ _ _ _ _)
    (waveRMSRecoveredGradErrorSpatialSq_nonneg _ _ _ _ _))
theorem waveRMSRecoveredGradError_eq_waveRMSNaturalNorm :
    waveRMSRecoveredGradError T r N_t grad_u G_fn =
      waveRMSNaturalNorm T r N_t (grad_u - G_fn) := by rfl

end RMSRecoveredErr

/-- Exact Fubini representation of `waveRMSNaturalNormSq` as the time-slab-averaged 3D `L^2` norm
over `(0, 1)^2 × (T - r Δt, T)`. -/
theorem waveRMSNaturalNormSq_eq_slab_setIntegral {T : ℝ} (hT : 0 < T) {r N_t : ℕ} (hr : 1 ≤ r)
    {grad_err : WaveGradField} (hmem : MemLp grad_err 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))))) :
    waveRMSNaturalNormSq T r N_t grad_err = (1 / ((r : ℝ) * waveTimeStep T N_t)) *
      ∫ z in (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))), ‖grad_err z‖ ^ 2 := by
  have hdt : 0 < (r : ℝ) * waveTimeStep T N_t :=
    mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)
  have hint_x := (memLp_waveSpatialProj_comp hmem).integrable_norm_pow two_ne_zero
  have hint_t := (memLp_temporalCoord_comp hmem).integrable_norm_pow two_ne_zero
  rw [waveRMSNaturalNormSq_def, rmsFinalSlab_sq hT hr, rmsFinalSlab_sq hT hr]
  simp_rw [waveSpatialSliceNorm_sq, waveTemporalSliceNorm_sq, unitSquare_def]
  rw [waveFinalSlabBox_def] at hint_x hint_t ⊢
  simp only [Pi.zero_apply, Pi.one_apply] at hint_x hint_t
  rw [← setIntegral_slab_eq_intervalIntegral (a := (0 : Fin 2 → ℝ)) (b := 1) (by linarith) hint_x,
    ← setIntegral_slab_eq_intervalIntegral (a := (0 : Fin 2 → ℝ)) (b := 1) (by linarith) hint_t]
  simp only [Pi.zero_apply, Pi.one_apply]; rw [← mul_add, ← integral_add hint_t hint_x]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    (add_comm _ _).trans (norm_fin3_sq_eq_spatial_add_temporal (grad_err z)).symm))

theorem waveRMSGlobalIndicator_eq_waveRMSNaturalNorm {T : ℝ} (hT : 0 < T) {r N_t : ℕ}
    (hr : 1 ≤ r) (G_fn grad_uh : WaveGradField) :
    waveRMSGlobalIndicator T r N_t G_fn grad_uh =
      waveRMSNaturalNorm T r N_t (G_fn - grad_uh) := by
  rw [waveRMSGlobalIndicator, waveRMSNaturalNorm_def, waveRMSNaturalNormSq_def,
    rmsFinalSlab_sq hT hr, rmsFinalSlab_sq hT hr]
  simp_rw [waveTemporalSliceNorm_sq, waveSpatialSliceNorm_sq]; rfl

private lemma waveRMSNaturalNorm_eq_sqrt_inv_mul_norm_toLp {T : ℝ} (hT : 0 < T) {r N_t : ℕ}
    (hr : 1 ≤ r) {f : WaveGradField} (hf : MemLp f 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))))) :
    waveRMSNaturalNorm T r N_t f = √(1 / ((r : ℝ) * waveTimeStep T N_t)) * ‖hf.toLp f‖ := by
  have hdt : 0 < (r : ℝ) * waveTimeStep T N_t :=
    mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)
  have hsq : waveRMSNaturalNorm T r N_t f ^ 2 =
      (√(1 / ((r : ℝ) * waveTimeStep T N_t)) * ‖hf.toLp f‖) ^ 2 := by
    rw [waveRMSNaturalNorm_sq, waveRMSNaturalNormSq_eq_slab_setIntegral hT hr hf,
      ← MemLp.norm_toLp_sq hf, mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (waveRMSNaturalNorm_nonneg T r N_t f)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Two-sided triangle-inequality sandwich relating `waveRMSNaturalNorm`, `waveRMSGlobalIndicator`,
and `waveRMSRecoveredGradError`. -/
theorem waveRMSGlobalIndicator_two_sided_sandwich {T : ℝ} (hT : 0 < T) {r N_t : ℕ} (hr : 1 ≤ r)
    {grad_u grad_uh G_fn : WaveGradField}
    (h_rec : MemLp (grad_u - G_fn) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3)))))
    (h_ind : MemLp (G_fn - grad_uh) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))))) :
    -waveRMSRecoveredGradError T r N_t grad_u G_fn +
        waveRMSGlobalIndicator T r N_t G_fn grad_uh ≤
      waveRMSNaturalNorm T r N_t (grad_u - grad_uh) ∧
    waveRMSNaturalNorm T r N_t (grad_u - grad_uh) ≤
      waveRMSRecoveredGradError T r N_t grad_u G_fn +
        waveRMSGlobalIndicator T r N_t G_fn grad_uh := by
  have h_err : MemLp (grad_u - grad_uh) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3)))) := by
    simpa [sub_add_sub_cancel] using h_rec.add h_ind
  have heq_lp : h_err.toLp (grad_u - grad_uh) =
      h_rec.toLp (grad_u - G_fn) + h_ind.toLp (G_fn - grad_uh) := by
    apply Lp.ext; filter_upwards [MemLp.coeFn_toLp h_err,
      Lp.coeFn_add (h_rec.toLp (grad_u - G_fn)) (h_ind.toLp (G_fn - grad_uh)),
      MemLp.coeFn_toLp h_rec, MemLp.coeFn_toLp h_ind] with z hz hadd h1 h2
    simp only [hz, hadd, Pi.add_apply, h1, h2, Pi.sub_apply, sub_add_sub_cancel]
  have hc_nn : 0 ≤ √(1 / ((r : ℝ) * waveTimeStep T N_t)) := Real.sqrt_nonneg _
  rw [waveRMSRecoveredGradError_eq_waveRMSNaturalNorm,
    waveRMSGlobalIndicator_eq_waveRMSNaturalNorm hT hr,
    waveRMSNaturalNorm_eq_sqrt_inv_mul_norm_toLp hT hr h_err,
    waveRMSNaturalNorm_eq_sqrt_inv_mul_norm_toLp hT hr h_rec,
    waveRMSNaturalNorm_eq_sqrt_inv_mul_norm_toLp hT hr h_ind, heq_lp]
  have hupp := mul_le_mul_of_nonneg_left
    (norm_add_le (h_rec.toLp (grad_u - G_fn)) (h_ind.toLp (G_fn - grad_uh))) hc_nn
  have hlow_n := norm_sub_le
    (h_rec.toLp (grad_u - G_fn) + h_ind.toLp (G_fn - grad_uh)) (h_rec.toLp (grad_u - G_fn))
  rw [add_sub_cancel_left] at hlow_n
  have hlow := mul_le_mul_of_nonneg_left hlow_n hc_nn
  rw [mul_add] at hupp hlow; exact ⟨by linarith, hupp⟩

/-- Reverse-triangle inequality in the RMS natural wave norm:
`|overline{|||grad_u - grad_uh|||} - overline{η_h}| ≤ overline{|||\tilde{e}_h|||}`. -/
theorem abs_waveRMSGlobalIndicator_sub_naturalNorm_le {T : ℝ} (hT : 0 < T) {r N_t : ℕ}
    (hr : 1 ≤ r) {grad_u grad_uh G_fn : WaveGradField}
    (h_rec : MemLp (grad_u - G_fn) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3)))))
    (h_ind : MemLp (G_fn - grad_uh) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))))) :
    |waveRMSNaturalNorm T r N_t (grad_u - grad_uh) -
        waveRMSGlobalIndicator T r N_t G_fn grad_uh| ≤
      waveRMSRecoveredGradError T r N_t grad_u G_fn := by
  obtain ⟨hlow, hupp⟩ := waveRMSGlobalIndicator_two_sided_sandwich hT hr h_rec h_ind
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma setIntegral_slab_eq_sum_cells {T : ℝ} (hT : 0 < T) {K_x r N_t : ℕ}
    (hKx : 1 ≤ K_x) (hr : 1 ≤ r) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ : IntegrableOn φ
      (FiniteElement.openBox ![0, 0, T - (r : ℝ) * waveTimeStep T N_t] ![1, 1, T] :
        Set (EuclideanSpace ℝ (Fin 3))) volume) :
    ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
        ∫ x in (unitSquare : Set (EuclideanSpace ℝ (Fin 2))), φ (waveSpaceTimePoint x τ) =
      ∑ i : Fin K_x, ∑ j : Fin K_x,
        ∫ τ in (T - (r : ℝ) * waveTimeStep T N_t)..T,
          ∫ x in (waveSpatialCell K_x i j : Set (EuclideanSpace ℝ (Fin 2))),
            φ (waveSpaceTimePoint x τ) := by
  have hdt : 0 < (r : ℝ) * waveTimeStep T N_t :=
    mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)
  have hside : ∀ k : Fin 3, (![0, 0, T - (r : ℝ) * waveTimeStep T N_t] : Fin 3 → ℝ) k <
      (![1, 1, T] : Fin 3 → ℝ) k := fun k ↦ by
    fin_cases k <;> first | exact zero_lt_one | exact sub_lt_self T hdt
  have hmesh := FiniteElement.setIntegral_openBox_eq_sum_meshCell
    (a := ![0, 0, T - (r : ℝ) * waveTimeStep T N_t]) (b := ![1, 1, T]) (M := ![K_x, K_x, 1])
    hside (fun k ↦ by fin_cases k <;> first | exact hKx | exact le_rfl) hφ
  have hset0 : (FiniteElement.openBox ![((0 : Fin 2 → ℝ) 0), ((0 : Fin 2 → ℝ) 1),
        T - (r : ℝ) * waveTimeStep T N_t] ![((1 : Fin 2 → ℝ) 0), ((1 : Fin 2 → ℝ) 1), T] :
        Set (EuclideanSpace ℝ (Fin 3))) =
      (FiniteElement.openBox ![0, 0, T - (r : ℝ) * waveTimeStep T N_t] ![1, 1, T] :
        Set (EuclideanSpace ℝ (Fin 3))) := by simp only [Pi.zero_apply, Pi.one_apply]
  rw [unitSquare_def, ← setIntegral_slab_eq_intervalIntegral (by linarith) (hset0 ▸ hφ), hset0,
    hmesh, ← Equiv.sum_comp (fin3CellEquiv K_x 1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fin.sum_univ_one]
  let a_ij := FiniteElement.cellLower (0 : Fin 2 → ℝ) 1 (fun _ ↦ K_x) ![i, j]
  let b_ij := FiniteElement.cellUpper (0 : Fin 2 → ℝ) 1 (fun _ ↦ K_x) ![i, j]
  have hcell_set : (FiniteElement.meshCell ![0, 0, T - (r : ℝ) * waveTimeStep T N_t] ![1, 1, T]
        ![K_x, K_x, 1] (fin3CellEquiv K_x 1 (i, j, 0)) : Set (EuclideanSpace ℝ (Fin 3))) =
      (FiniteElement.openBox ![a_ij 0, a_ij 1, T - (r : ℝ) * waveTimeStep T N_t]
        ![b_ij 0, b_ij 1, T] : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext z
    simp only [SetLike.mem_coe, FiniteElement.mem_meshCell_iff, FiniteElement.mem_openBox_iff]
    exact forall_congr' fun k ↦ by fin_cases k <;> simp [a_ij, b_ij, FiniteElement.cellLower_apply,
      FiniteElement.cellUpper_apply, FiniteElement.coarseKnot1D_apply]
  rw [hcell_set]; dsimp only [waveSpatialCell]; rw [poissonMeshCell_def, FiniteElement.meshCell_def,
    ← setIntegral_slab_eq_intervalIntegral (by linarith)
      (hφ.mono_set (hcell_set ▸ SetLike.coe_subset_coe.mpr (FiniteElement.meshCell_le hside _)))]

/-- Exact spatial cellwise additivity linking `waveRMSGlobalIndicator` to the sum over `Q_{ij}` of
local squared spatial and temporal RMS indicators:
`overline{η_h}^2 = ∑_{i,j} overline{η^t_{Q_{ij}}}^2 + ∑_{i,j} overline{η^x_{Q_{ij}}}^2`. -/
theorem waveRMSGlobalIndicator_sq_eq_sum {T : ℝ} (hT : 0 < T) {K_x r N_t : ℕ}
    (hKx : 1 ≤ K_x) (hr : 1 ≤ r) {G_fn grad_uh : WaveGradField}
    (hmem : MemLp (fun z ↦ G_fn z - grad_uh z) 2
      (volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))))) :
    waveRMSGlobalIndicator T r N_t G_fn grad_uh ^ 2 =
      (∑ i : Fin K_x, ∑ j : Fin K_x,
        waveRMSLocalIndicatorTemporal T K_x r N_t i j G_fn grad_uh ^ 2) +
      (∑ i : Fin K_x, ∑ j : Fin K_x,
        waveRMSLocalIndicatorSpatial T K_x r N_t i j G_fn grad_uh ^ 2) := by
  have hbox_eq : (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3))) =
      (FiniteElement.openBox ![0, 0, T - (r : ℝ) * waveTimeStep T N_t] ![1, 1, T] :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [waveFinalSlabBox_def]; simp only [Pi.zero_apply, Pi.one_apply]
  have hint_t : IntegrableOn (fun z ↦ ‖(G_fn z - grad_uh z) 2‖ ^ 2) _ volume :=
    hbox_eq ▸ (memLp_temporalCoord_comp hmem).integrable_norm_pow two_ne_zero
  have hint_x : IntegrableOn (fun z ↦ ‖waveSpatialProj (G_fn z - grad_uh z)‖ ^ 2) _ volume :=
    hbox_eq ▸ (memLp_waveSpatialProj_comp hmem).integrable_norm_pow two_ne_zero
  rw [waveRMSGlobalIndicator_sq hT hr]
  simp_rw [waveRMSLocalIndicatorTemporal_sq hT hr, waveRMSLocalIndicatorSpatial_sq hT hr]
  rw [waveRMSGlobalIndicatorTemporalSq, waveRMSGlobalIndicatorSpatialSq,
    setIntegral_slab_eq_sum_cells hT hKx hr hint_t,
    setIntegral_slab_eq_sum_cells hT hKx hr hint_x, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; rfl

/-! ### 3. Benchmark Data, 3D Homogeneous Wave IBVP, and Non-Vacuity Witnesses -/

/-- Two-dimensional Gaussian pulse initial condition
`f(x₁, x₂) = exp(-((x₁ - 1/4)^2 + (x₂ - 1/2)^2) / (1/200))`. -/
def waveGaussianPulse2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(((x 0 - 1 / 4) ^ 2 + (x 1 - 1 / 2) ^ 2) / (1 / 200)))
@[simp] theorem waveGaussianPulse2D_apply (x : EuclideanSpace ℝ (Fin 2)) : waveGaussianPulse2D x =
    Real.exp (-(((x 0 - 1 / 4) ^ 2 + (x 1 - 1 / 2) ^ 2) / (1 / 200))) := by rfl
theorem waveGaussianPulse2D_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < waveGaussianPulse2D x := Real.exp_pos _

theorem contDiff_waveGaussianPulse2D : ContDiff ℝ (⊤ : ℕ∞) waveGaussianPulse2D := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  have heq : waveGaussianPulse2D = fun x ↦
      Real.exp (-(((p 0 x - 1 / 4) ^ 2 + (p 1 x - 1 / 2) ^ 2) / (1 / 200))) := by
    ext x; simp [waveGaussianPulse2D_apply, p]
  rw [heq]; fun_prop

/-- Heterogeneous bulk modulus `μ(x₁, x₂)` (`1` for `x₁ ≤ 1/2`, `1/2` for `x₁ > 1/2`). -/
def waveHeterogeneousModulus (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 ≤ 1 / 2 then 1 else 1 / 2
@[simp] theorem waveHeterogeneousModulus_apply (x : EuclideanSpace ℝ (Fin 2)) :
    waveHeterogeneousModulus x = if x 0 ≤ 1 / 2 then 1 else 1 / 2 := by rfl
theorem waveHeterogeneousModulus_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    1 / 2 ≤ waveHeterogeneousModulus x ∧ waveHeterogeneousModulus x ≤ 1 := by
  rw [waveHeterogeneousModulus_apply]; split_ifs <;> norm_num

/-- Wave speed `c(x₁, x₂) = √μ(x₁, x₂)` for `ρ = 1` (`1` on `x₁ ≤ 1/2`, `1/√2` on `x₁ > 1/2`). -/
def waveHeterogeneousSpeed (x : EuclideanSpace ℝ (Fin 2)) : ℝ := √(waveHeterogeneousModulus x)
theorem waveHeterogeneousSpeed_eq (x : EuclideanSpace ℝ (Fin 2)) :
    waveHeterogeneousSpeed x = if x 0 ≤ 1 / 2 then 1 else 1 / √2 := by
  rw [waveHeterogeneousSpeed, waveHeterogeneousModulus_apply]
  split_ifs; · simp
  · rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Three-dimensional Gaussian pulse initial condition
`f(x₁, x₂, x₃) = exp(-((x₁ - 1/2)^2 + (x₂ - 1/2)^2 + (x₃ - 1/2)^2) / (1/100))`. -/
def waveGaussianPulse3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2) / (1 / 100)))
@[simp] theorem waveGaussianPulse3D_apply (x : EuclideanSpace ℝ (Fin 3)) : waveGaussianPulse3D x =
    Real.exp (-(((x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 + (x 2 - 1 / 2) ^ 2) / (1 / 100))) := by
  rfl
theorem waveGaussianPulse3D_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < waveGaussianPulse3D x := Real.exp_pos _

theorem contDiff_waveGaussianPulse3D : ContDiff ℝ (⊤ : ℕ∞) waveGaussianPulse3D := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  have heq : waveGaussianPulse3D = fun x ↦
      Real.exp (-(((p 0 x - 1 / 2) ^ 2 + (p 1 x - 1 / 2) ^ 2 + (p 2 x - 1 / 2) ^ 2) /
        (1 / 100))) := by ext x; simp [waveGaussianPulse3D_apply, p]
  rw [heq]; fun_prop

/-- Open unit cube `(0, 1)^3 ⊆ ℝ^3`. -/
abbrev unitCube : Opens (EuclideanSpace ℝ (Fin 3)) :=
  FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
theorem unitCube_def : unitCube = FiniteElement.openBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) := by rfl
theorem mem_unitCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCube ↔ ∀ k : Fin 3, 0 < x k ∧ x k < 1 := by
  rw [unitCube_def, FiniteElement.mem_openBox_iff]; simp
theorem mem_frontier_unitCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))) ↔
      (∀ k : Fin 3, 0 ≤ x k ∧ x k ≤ 1) ∧ ¬ (∀ k : Fin 3, 0 < x k ∧ x k < 1) := by
  have hside : ∀ k : Fin 3, (0 : Fin 3 → ℝ) k < (1 : Fin 3 → ℝ) k := fun _ ↦ zero_lt_one
  rw [frontier, unitCube.isOpen.interior_eq, Set.mem_sdiff, SetLike.mem_coe, unitCube_def,
    FiniteElement.closure_openBox hside, ← unitCube_def, mem_unitCube_iff]; simp

/-- 3D space-time open cylinder `Ω = (0, 1)^3 × (0, T) ⊆ ℝ^4` (`d = 4`). -/
abbrev waveSpaceTimeDomain3D (T : ℝ) : Opens (EuclideanSpace ℝ (Fin 4)) :=
  FiniteElement.openBox (0 : Fin 4 → ℝ) ![1, 1, 1, T]
theorem waveSpaceTimeDomain3D_def (T : ℝ) :
    waveSpaceTimeDomain3D T = FiniteElement.openBox (0 : Fin 4 → ℝ) ![1, 1, 1, T] := by rfl

/-- Space-time embedding `(x, t) ↦ (x₁, x₂, x₃, t) ∈ ℝ^4` for `x ∈ ℝ^3` and `t ∈ ℝ`. -/
def waveSpaceTimePoint3D (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, t]
@[simp] theorem waveSpaceTimePoint3D_zero (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    waveSpaceTimePoint3D x t 0 = x 0 := by rfl
@[simp] theorem waveSpaceTimePoint3D_one (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    waveSpaceTimePoint3D x t 1 = x 1 := by rfl
@[simp] theorem waveSpaceTimePoint3D_two (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    waveSpaceTimePoint3D x t 2 = x 2 := by rfl
@[simp] theorem waveSpaceTimePoint3D_three (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    waveSpaceTimePoint3D x t 3 = t := by rfl

/-- Standard basis vector `e_k` in `EuclideanSpace ℝ (Fin 4)`. -/
def waveBasisVec4D (k : Fin 4) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
@[simp] theorem waveBasisVec4D_apply (k j : Fin 4) :
    waveBasisVec4D k j = Pi.single (M := fun _ : Fin 4 ↦ ℝ) k (1 : ℝ) j := by rfl

/-- Classical 3D spatial Laplacian `Δ_x v(x) = ∂₁²v(x) + ∂₂²v(x) + ∂₃²v(x)` on `ℝ^3`. -/
def laplacian3D (v : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ v y (waveBasisVec3D k)) x (waveBasisVec3D k)
@[simp] theorem laplacian3D_apply (v : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : laplacian3D v x =
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ v y (waveBasisVec3D k)) x (waveBasisVec3D k) := by rfl

/-- Classical temporal first derivative `∂_t u(z)` along coordinate `3` in `ℝ^4`. -/
def waveTimeDeriv3D (u : EuclideanSpace ℝ (Fin 4) → ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fderiv ℝ u z (waveBasisVec4D 3)
@[simp] theorem waveTimeDeriv3D_apply (u : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) : waveTimeDeriv3D u z = fderiv ℝ u z (waveBasisVec4D 3) := by rfl

/-- Constant-speed acoustic wave d'Alembertian `(∂_t^2 - Δ_x) u(z)` on `ℝ^4` (time index `3`). -/
def waveOperator3D (u : EuclideanSpace ℝ (Fin 4) → ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec4D 3)) z (waveBasisVec4D 3) -
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec4D k.castSucc)) z
      (waveBasisVec4D k.castSucc)
@[simp] theorem waveOperator3D_apply (u : EuclideanSpace ℝ (Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 4)) : waveOperator3D u z =
    fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec4D 3)) z (waveBasisVec4D 3) -
      ∑ k : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ u y (waveBasisVec4D k.castSucc)) z
        (waveBasisVec4D k.castSucc) := by rfl

/-- Classical solution predicate for the 3D homogeneous-Dirichlet wave IBVP on
`Ω = (0, 1)^3 × (0, T)` (`T > 0`): `∂_t^2 u - Δ_x u = 0` in `Ω`, `u = 0` on
`∂((0, 1)^3) × [0, T]`, `u(·, 0) = f`, and `∂_t u(·, 0) = g` on `(0, 1)^3`. -/
def IsWaveSolution3D (T : ℝ) (u : EuclideanSpace ℝ (Fin 4) → ℝ)
    (f g : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < T ∧ ContinuousOn u (closure (waveSpaceTimeDomain3D T : Set (EuclideanSpace ℝ (Fin 4)))) ∧
    ContDiffOn ℝ 2 u (waveSpaceTimeDomain3D T : Set (EuclideanSpace ℝ (Fin 4))) ∧
    (∀ x ∈ unitCube, DifferentiableAt ℝ u (waveSpaceTimePoint3D x 0)) ∧
    (∀ z ∈ waveSpaceTimeDomain3D T, waveOperator3D u z = 0) ∧
    (∀ x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ t ∈ Set.Icc (0 : ℝ) T, u (waveSpaceTimePoint3D x t) = 0) ∧
    (∀ x ∈ unitCube, u (waveSpaceTimePoint3D x 0) = f x) ∧
    (∀ x ∈ unitCube, waveTimeDeriv3D u (waveSpaceTimePoint3D x 0) = g x)
@[simp] theorem isWaveSolution3D_iff {T : ℝ} {u : EuclideanSpace ℝ (Fin 4) → ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} : IsWaveSolution3D T u f g ↔
      0 < T ∧ ContinuousOn u (closure (waveSpaceTimeDomain3D T : Set (EuclideanSpace ℝ (Fin 4)))) ∧
        ContDiffOn ℝ 2 u (waveSpaceTimeDomain3D T : Set (EuclideanSpace ℝ (Fin 4))) ∧
        (∀ x ∈ unitCube, DifferentiableAt ℝ u (waveSpaceTimePoint3D x 0)) ∧
        (∀ z ∈ waveSpaceTimeDomain3D T, waveOperator3D u z = 0) ∧
        (∀ x ∈ frontier (unitCube : Set (EuclideanSpace ℝ (Fin 3))),
          ∀ t ∈ Set.Icc (0 : ℝ) T, u (waveSpaceTimePoint3D x t) = 0) ∧
        (∀ x ∈ unitCube, u (waveSpaceTimePoint3D x 0) = f x) ∧
        (∀ x ∈ unitCube, waveTimeDeriv3D u (waveSpaceTimePoint3D x 0) = g x) := by rfl

/-- Exact 3D standing-wave solution
`u(x₁, x₂, x₃, t) = sin(π x₁) sin(π x₂) sin(π x₃) cos(√3 π t)` on `(0, 1)^3 × (0, T)`. -/
def waveStandingSol3D (z : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
    Real.sin (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3)
@[simp] theorem waveStandingSol3D_apply (z : EuclideanSpace ℝ (Fin 4)) : waveStandingSol3D z =
    Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
      Real.sin (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3) := by rfl

/-- Initial displacement `f(x₁, x₂, x₃) = sin(π x₁) sin(π x₂) sin(π x₃)` for `waveStandingSol3D`.
-/
def waveStandingInitPos3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2)
@[simp] theorem waveStandingInitPos3D_apply (x : EuclideanSpace ℝ (Fin 3)) :
    waveStandingInitPos3D x =
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) * Real.sin (Real.pi * x 2) := by rfl

theorem contDiff_waveStandingSol3D : ContDiff ℝ (⊤ : ℕ∞) waveStandingSol3D := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  have heq : waveStandingSol3D = fun z ↦
      Real.sin (Real.pi * p 0 z) * Real.sin (Real.pi * p 1 z) *
        Real.sin (Real.pi * p 2 z) * Real.cos (√3 * Real.pi * p 3 z) := by
    ext z; simp [waveStandingSol3D_apply, p]
  rw [heq]; fun_prop

private lemma hasFDerivAt_waveStandingSol3D (z : EuclideanSpace ℝ (Fin 4)) :
    let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
    HasFDerivAt waveStandingSol3D
      ((Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.sin (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3)) • p 0 +
       (Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) *
          Real.sin (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3)) • p 1 +
       (Real.pi * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.cos (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3)) • p 2 +
       (-(√3 * Real.pi * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.sin (Real.pi * z 2) * Real.sin (√3 * Real.pi * z 3))) • p 3) z := by
  intro p
  have hs : ∀ k : Fin 4, HasFDerivAt (fun x ↦ Real.sin (Real.pi * p k x)) _ z :=
    fun k ↦ ((p k).hasFDerivAt (x := z) |>.const_mul Real.pi).sin
  have hc3 := ((p 3).hasFDerivAt (x := z) |>.const_mul (√3 * Real.pi)).cos
  refine ((((hs 0).fun_mul (hs 1)).fun_mul (hs 2)).fun_mul hc3).congr_fderiv ?_
  ext w; simp [p]; ring

theorem waveOperator3D_waveStandingSol3D (z : EuclideanSpace ℝ (Fin 4)) :
    waveOperator3D waveStandingSol3D z = 0 := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  have hfd := fun y ↦ (hasFDerivAt_waveStandingSol3D y).fderiv
  have hs : ∀ k : Fin 4, HasFDerivAt (fun x ↦ Real.sin (Real.pi * p k x)) _ z :=
    fun k ↦ ((p k).hasFDerivAt (x := z) |>.const_mul Real.pi).sin
  have hc : ∀ k : Fin 4, HasFDerivAt (fun x ↦ Real.cos (Real.pi * p k x)) _ z :=
    fun k ↦ ((p k).hasFDerivAt (x := z) |>.const_mul Real.pi).cos
  have hs3 := ((p 3).hasFDerivAt (x := z) |>.const_mul (√3 * Real.pi)).sin
  have hc3 := ((p 3).hasFDerivAt (x := z) |>.const_mul (√3 * Real.pi)).cos
  have hdd0 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 0)) z
      (waveBasisVec4D 0) = -(Real.pi ^ 2) * waveStandingSol3D z := by
    rw [show (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 0)) = fun y ↦ Real.pi *
        Real.cos (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) * Real.sin (Real.pi * p 2 y) *
        Real.cos (√3 * Real.pi * p 3 y) from funext fun y ↦ by simp [hfd y, p, waveBasisVec4D],
      (((((hc 0).const_mul Real.pi).fun_mul (hs 1)).fun_mul (hs 2)).fun_mul hc3).fderiv]
    simp [p, waveBasisVec4D, waveStandingSol3D_apply]; ring
  have hdd1 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 1)) z
      (waveBasisVec4D 1) = -(Real.pi ^ 2) * waveStandingSol3D z := by
    rw [show (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 1)) = fun y ↦ Real.pi *
        Real.sin (Real.pi * p 0 y) * Real.cos (Real.pi * p 1 y) * Real.sin (Real.pi * p 2 y) *
        Real.cos (√3 * Real.pi * p 3 y) from funext fun y ↦ by simp [hfd y, p, waveBasisVec4D],
      (((((hs 0).const_mul Real.pi).fun_mul (hc 1)).fun_mul (hs 2)).fun_mul hc3).fderiv]
    simp [p, waveBasisVec4D, waveStandingSol3D_apply]; ring
  have hdd2 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 2)) z
      (waveBasisVec4D 2) = -(Real.pi ^ 2) * waveStandingSol3D z := by
    rw [show (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 2)) = fun y ↦ Real.pi *
        Real.sin (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) * Real.cos (Real.pi * p 2 y) *
        Real.cos (√3 * Real.pi * p 3 y) from funext fun y ↦ by simp [hfd y, p, waveBasisVec4D],
      (((((hs 0).const_mul Real.pi).fun_mul (hs 1)).fun_mul (hc 2)).fun_mul hc3).fderiv]
    simp [p, waveBasisVec4D, waveStandingSol3D_apply]; ring
  have hdd3 : fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 3)) z
      (waveBasisVec4D 3) = -(3 * Real.pi ^ 2) * waveStandingSol3D z := by
    rw [show (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 3)) = fun y ↦ -(√3 * Real.pi) *
        Real.sin (Real.pi * p 0 y) * Real.sin (Real.pi * p 1 y) * Real.sin (Real.pi * p 2 y) *
        Real.sin (√3 * Real.pi * p 3 y) from funext fun y ↦ by simp [hfd y, p, waveBasisVec4D],
      (((((hs 0).const_mul (-(√3 * Real.pi))).fun_mul (hs 1)).fun_mul (hs 2)).fun_mul hs3).fderiv]
    simp [p, waveBasisVec4D, waveStandingSol3D_apply]
    have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (Real.pi ^ 2 * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
      Real.sin (Real.pi * z 2) * Real.cos (√3 * Real.pi * z 3)) * hsq3
  rw [waveOperator3D_apply, Fin.sum_univ_three]
  change fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 3)) z (waveBasisVec4D 3) -
      (fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 0)) z (waveBasisVec4D 0) +
       fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 1)) z (waveBasisVec4D 1) +
       fderiv ℝ (fun y ↦ fderiv ℝ waveStandingSol3D y (waveBasisVec4D 2)) z (waveBasisVec4D 2)) = 0
  rw [hdd0, hdd1, hdd2, hdd3]; ring

/-- `waveStandingSol3D` solves the homogeneous-Dirichlet 3D wave IBVP on `(0, 1)^3 × (0, T)` for
every `T > 0`. -/
theorem isWaveSolution3D_waveStandingSol3D {T : ℝ} (hT : 0 < T) :
    IsWaveSolution3D T waveStandingSol3D waveStandingInitPos3D 0 := by
  rw [isWaveSolution3D_iff]
  refine ⟨hT, contDiff_waveStandingSol3D.continuous.continuousOn,
    (contDiff_waveStandingSol3D.of_le (by simp)).contDiffOn,
    fun x _ ↦ contDiff_waveStandingSol3D.differentiable (by simp) _,
    fun z _ ↦ waveOperator3D_waveStandingSol3D z,
    fun x hx t _ ↦ ?_, fun x _ ↦ by simp [waveStandingSol3D_apply], fun x _ ↦ ?_⟩
  · rw [mem_frontier_unitCube_iff] at hx
    have hbdy : ∃ k : Fin 3, x k = 0 ∨ x k = 1 := by
      by_contra! h
      exact hx.2 fun k ↦ ⟨lt_of_le_of_ne (hx.1 k).1 (h k).1.symm, lt_of_le_of_ne (hx.1 k).2 (h k).2⟩
    rcases hbdy with ⟨k, hk⟩
    have hbdy' : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 ∨ x 2 = 0 ∨ x 2 = 1 := by
      fin_cases k <;> tauto
    rw [waveStandingSol3D_apply]; rcases hbdy' with h | h | h | h | h | h <;> simp [h]
  · rw [waveTimeDeriv3D_apply, (hasFDerivAt_waveStandingSol3D (waveSpaceTimePoint3D x 0)).fderiv]
    simp [waveBasisVec4D]

private lemma waveFDInterp_ne_zero_of_node_ne_zero {T : ℝ} (hT : 0 < T)
    {N_x N_t K_x K_t r : ℕ} (hKx : 1 ≤ K_x) (hKt : 1 ≤ K_t) (hr : 1 ≤ r)
    (hdiv_x : N_x + 1 = r * K_x) (hdiv_t : N_t + 1 = r * K_t)
    {u_fd : ℕ → ℕ → ℕ → ℝ} (i j : Fin (r * K_x + 1)) (n : Fin (r * K_t + 1))
    (hne : u_fd i.1 j.1 n.1 ≠ 0) :
    waveFDInterp hT K_x K_t r hKx hKt hr u_fd ≠ 0 := fun huh0 ↦ by
  have hM : ∀ k : Fin 3, 1 ≤ (![K_x, K_x, K_t] : Fin 3 → ℕ) k :=
    fun k ↦ by fin_cases k <;> assumption
  have hcont : Continuous (waveFDInterpFun T K_x K_t r u_fd) := by
    rw [funext (waveFDInterpFun_apply T K_x K_t r u_fd)]
    exact (FiniteElement.exists_lipschitzWith_tensorLagrangeFun
      (waveSpaceTimeDomain_side_lt hT) hM hr _).choose_spec.continuous
  have hv := value_waveFDInterp_ae hT K_x K_t r hKx hKt hr u_fd
  rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := waveSpaceTimeDomain T) (p := 2) 1,
    huh0, map_zero] at hv
  have hae0 : ∀ᵐ w ∂volume.restrict (waveSpaceTimeDomain T : Set _),
      waveFDInterpFun T K_x K_t r u_fd w = 0 := hv.symm.trans (Lp.coeFn_zero _ _ _)
  have hsub : (waveSpaceTimeDomain T : Set _) ⊆ (waveFDInterpFun T K_x K_t r u_fd) ⁻¹' {0} :=
    fun z hz ↦ by
      by_contra hnz
      have hpos := ((waveSpaceTimeDomain T).isOpen.inter
        (isOpen_ne.preimage hcont)).measure_pos volume ⟨z, hz, hnz⟩
      rw [ae_restrict_iff' (waveSpaceTimeDomain T).isOpen.measurableSet] at hae0
      exact hpos.ne' (by simpa [ae_iff, not_imp, Set.inter_def] using hae0)
  have h0 : waveFDInterpFun T K_x K_t r u_fd (waveGridPoint N_x N_t T i.1 j.1 n.1) = 0 :=
    closure_minimal hsub (isClosed_singleton.preimage hcont)
      (waveGridPoint_mem_closure hT (N_x := N_x) (N_t := N_t) (i := i.1) (j := j.1) (n := n.1)
        (by omega) (by omega) (by omega))
  exact hne (by rwa [waveFDInterpFun_gridPoint hT hKx hKt hr hdiv_x hdiv_t u_fd i j n] at h0)

/-- Concrete non-vacuity witness on `(0, 1)^2 × (0, 1)` (`T = 1`, `N_x = N_t = 3`, `r = 1`,
`K_x = K_t = 4`, `h = 1 / 4`, `γ = 1`) instantiating 2D/3D wave solutions, `O(h^r)` convergence,
and two-sided non-natural and RMS indicator sandwiches with `u_h ≠ 0` and positive indicators. -/
theorem exists_wave_convergence_and_indicator_witness :
    let T : ℝ := 1
    let hT : 0 < T := zero_lt_one
    let N_x : ℕ := 3
    let N_t : ℕ := 3
    let r : ℕ := 1
    let K_x : ℕ := 4
    let K_t : ℕ := 4
    let hKx : 1 ≤ K_x := by decide
    let hKt : 1 ≤ K_t := by decide
    let hr : 1 ≤ r := le_rfl
    let u_fd : ℕ → ℕ → ℕ → ℝ := fun i j n ↦ waveStandingSol (waveGridPoint N_x N_t T i j n)
    let u_h := waveFDInterp hT K_x K_t r hKx hKt hr u_fd
    let u_ref := FiniteElement.lowerOrderN (waveSpaceTimeDomain T) (Nat.le_add_left 1 r)
      (waveStandingWkp T 2)
    ∃ (G_h : WaveGradLp T) (grad_u G_fn grad_uh : WaveGradField) (C : ℝ),
      0 < C ∧ IsWaveSolution T waveStandingSol waveStandingInitPos 0 ∧
      IsWaveSolution3D T waveStandingSol3D waveStandingInitPos3D 0 ∧ u_h ≠ 0 ∧
      waveNonNaturalNorm (u_ref - u_h) ≤ C * (waveMeshSize N_x N_t r T) ^ r ∧
      0 < waveGlobalIndicatorSpatial G_h u_h ∧ 0 < waveGlobalIndicatorTemporal G_h u_h ∧
      0 < waveGlobalIndicator G_h u_h ∧
      waveGlobalIndicator G_h u_h ^ 2 =
        (∑ i, ∑ j, ∑ n, waveLocalIndicatorSpatial K_x K_t i j n G_h u_h ^ 2) +
        (∑ i, ∑ j, ∑ n, waveLocalIndicatorTemporal K_x K_t i j n G_h u_h ^ 2) ∧
      |waveGlobalIndicator G_h u_h - waveNonNaturalNorm (u_ref - u_h)| ≤
        waveRecoveredGradError u_ref G_h ∧
      0 < waveRMSGlobalIndicator T r N_t G_fn grad_uh ∧
      waveRMSGlobalIndicator T r N_t G_fn grad_uh ^ 2 =
        (∑ i, ∑ j, waveRMSLocalIndicatorTemporal T K_x r N_t i j G_fn grad_uh ^ 2) +
        (∑ i, ∑ j, waveRMSLocalIndicatorSpatial T K_x r N_t i j G_fn grad_uh ^ 2) ∧
      |waveRMSNaturalNorm T r N_t (grad_u - grad_uh) -
          waveRMSGlobalIndicator T r N_t G_fn grad_uh| ≤
        waveRMSRecoveredGradError T r N_t grad_u G_fn := by
  intro T hT N_x N_t r K_x K_t hKx hKt hr u_fd u_h u_ref
  have hpde := isWaveSolution_waveStandingSol hT
  obtain ⟨C, hC, hconv⟩ := wave_convergence_bounds_of_cfl hT hr (γ := 1) le_rfl
    (waveStandingWkp T 2) waveStandingSol waveStandingInitPos 0 hpde
    (value_waveStandingWkp_ae T 2) (C₁ := 1) (C₂ := 1) zero_lt_one zero_lt_one
  have hcfl : waveMeshSize N_x N_t r T ≤
      1 * min ((r : ℝ) / ((N_x : ℝ) + 1)) ((r : ℝ) * T / ((N_t : ℝ) + 1)) := by
    norm_num [waveMeshSize_apply, N_x, N_t, r, T]
  have hbound := hconv hKx hKt (by decide) (by decide) hcfl u_fd fun i _ j _ n _ ↦ by
    dsimp only [u_fd]; rw [sub_self, abs_zero]
    norm_num [waveSpatialStep_apply, waveTimeStep_apply, N_x, N_t, r, T]
  have hnode_ne : u_fd 2 2 0 ≠ 0 := by
    dsimp only [u_fd, N_x, N_t, T]
    rw [waveStandingSol_apply, waveGridPoint_zero, waveGridPoint_one, waveGridPoint_two]; push_cast
    rw [show (2 : ℝ) / ((3 : ℝ) + 1) = 1 / 2 by norm_num, mul_one_div, Real.sin_pi_div_two]
    norm_num
  have huh_ne := waveFDInterp_ne_zero_of_node_ne_zero (N_x := N_x) (N_t := N_t) hT hKx hKt hr
    (by decide) (by decide) ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ hnode_ne
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  let μΩ := volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))
  have hfinΩ : IsFiniteMeasure μΩ := ⟨by
    rw [Measure.restrict_apply_univ, volume_waveSpaceTimeDomain hT.le]; exact ENNReal.ofReal_lt_top⟩
  let cLp : WaveGradLp T := (memLp_const c₀).toLp (fun _ ↦ c₀)
  let G_h := TauCeti.Wkp.iteratedGradient 0 u_h + cLp
  have hdiff_ae : ∀ᵐ z ∂μΩ, G_h z - TauCeti.Wkp.iteratedGradient 0 u_h z = c₀ := by
    filter_upwards [Lp.coeFn_add (TauCeti.Wkp.iteratedGradient 0 u_h) cLp,
      MemLp.coeFn_toLp (memLp_const c₀)] with z hadd hc
    rw [hadd, Pi.add_apply, hc, add_sub_cancel_left]
  have hvolΩ : μΩ.real Set.univ = 1 := by
    rw [measureReal_restrict_apply_univ, measureReal_def, volume_waveSpaceTimeDomain hT.le]
    simp [T]
  have hind_x_sq : waveGlobalIndicatorSpatial G_h u_h ^ 2 = 1 := by
    rw [waveGlobalIndicatorSpatial_sq_eq_setIntegral,
      integral_congr_ae (hdiff_ae.mono fun _ hz ↦ by rw [hz]),
      integral_const, hvolΩ, one_smul, norm_waveSpatialProj_sq]; norm_num [c₀]
  have hind_t_sq : waveGlobalIndicatorTemporal G_h u_h ^ 2 = 1 := by
    rw [waveGlobalIndicatorTemporal_sq_eq_setIntegral,
      integral_congr_ae (hdiff_ae.mono fun _ hz ↦ by rw [hz]), integral_const, hvolΩ, one_smul]
    norm_num [c₀]
  let grad_u : WaveGradField := fun _ ↦ WithLp.toLp 2 ![2, 0, 1]
  let G_fn : WaveGradField := fun _ ↦ c₀
  let grad_uh : WaveGradField := fun _ ↦ 0
  let μS := volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3)))
  have hfinSlab : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ, waveFinalSlabBox_def]
    exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
  have hmem_rec : MemLp (grad_u - G_fn) 2 μS := memLp_const (WithLp.toLp 2 ![2, 0, 1] - c₀)
  have hmem_rms : MemLp (fun z ↦ G_fn z - grad_uh z) 2 μS := memLp_const (c₀ - 0)
  have hvolU : (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))).real Set.univ = 1 :=
    by rw [measureReal_restrict_apply_univ, measureReal_def, volume_unitSquare, ENNReal.toReal_one]
  have hrms_sq : waveRMSGlobalIndicator T r N_t G_fn grad_uh ^ 2 = 2 := by
    rw [waveRMSGlobalIndicator_sq hT hr, waveRMSGlobalIndicatorTemporalSq,
      waveRMSGlobalIndicatorSpatialSq]
    have hcx : ∀ τ : ℝ, ∫ x in (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        ‖waveSpatialProj (G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ))‖ ^ 2 =
        1 := fun _ ↦ by
      simp only [G_fn, grad_uh, sub_zero, integral_const, hvolU, one_smul, norm_waveSpatialProj_sq]
      norm_num [c₀]
    have hct : ∀ τ : ℝ, ∫ x in (unitSquare : Set (EuclideanSpace ℝ (Fin 2))),
        ‖(G_fn (waveSpaceTimePoint x τ) - grad_uh (waveSpaceTimePoint x τ)) 2‖ ^ 2 = 1 :=
      fun _ ↦ by simp only [G_fn, grad_uh, sub_zero, integral_const, hvolU, one_smul]; norm_num [c₀]
    simp_rw [hcx, hct, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hdt_ne : (r : ℝ) * waveTimeStep T N_t ≠ 0 :=
      (mul_pos (by exact_mod_cast hr) (waveTimeStep_pos hT N_t)).ne'
    rw [show T - (T - (r : ℝ) * waveTimeStep T N_t) = (r : ℝ) * waveTimeStep T N_t by ring,
      one_div, inv_mul_cancel₀ hdt_ne]; norm_num
  exact ⟨G_h, grad_u, G_fn, grad_uh, C, hC, hpde, isWaveSolution3D_waveStandingSol3D hT, huh_ne,
    hbound, by nlinarith [waveGlobalIndicatorSpatial_nonneg G_h u_h, hind_x_sq],
    by nlinarith [waveGlobalIndicatorTemporal_nonneg G_h u_h, hind_t_sq],
    by nlinarith [waveGlobalIndicator_nonneg G_h u_h,
      waveGlobalIndicator_sq_eq_spatial_add_temporal G_h u_h, hind_x_sq, hind_t_sq],
    waveGlobalIndicator_sq_eq_sum_spatial_add_temporal hT hKx hKt G_h u_h,
    abs_waveGlobalIndicator_sub_nonNaturalNorm_le u_ref u_h G_h,
    by nlinarith [waveRMSGlobalIndicator_nonneg T r N_t G_fn grad_uh, hrms_sq],
    waveRMSGlobalIndicator_sq_eq_sum hT hKx hr hmem_rms,
    abs_waveRMSGlobalIndicator_sub_naturalNorm_le hT hr hmem_rec hmem_rms⟩

end Papers.arxiv_2601_11308
end
