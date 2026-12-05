module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, "Bohr phenomenon for analytic and harmonic mappings on shifted disks",
   arXiv:2603.16834 (arXiv:2603.16834v1), https://arxiv.org/abs/2603.16834. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import Papers.arxiv_2603_16834.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Subdisk Area Bridges, Harmonic Dilatation Bridges, and Extremal Mappings

Analytic-geometric area bridges, planar harmonic mapping characterizations, and extremal shifted
Möbius and harmonic mappings under standard Lean axioms for Vasudevarao Allu, Raju Biswas, and
Rajib Mandal, *Bohr phenomenon for analytic and harmonic mappings on shifted disks*
(`arXiv:2603.16834v1` / `arXiv:2603.16834`):

1. **Subdisk area functionals and geometric Lebesgue image area bridges**: multiplicity-counted
   Jacobian integral `shiftedSubdiskArea γ f ρ`, planar Lebesgue image area
   `shiftedImageArea γ f ρ`, and unit-disk image area `unitDiskImageArea f r`, together with
   pullback identities to `Complex.discSubdiskArea`, Parseval series formulas, real Fréchet
   determinant identity `(fderiv ℝ f z).det = Complex.complexJacobian f z`, and Lebesgue
   change-of-variables inequalities and univalent equalities.
2. **Harmonic mappings, local univalence, sense-preserving, and quasiconformal dilatation bridges**:
   `IsLocallyUnivalentOn`, Lewy-type nonvanishing-Jacobian local univalence and sense-preserving
   equivalences, canonical decomposition `exists_canonical_decomp_shiftedDisk` with uniqueness, and
   the equivalence between `Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)` and
   analytic dilatation bounds.
3. **Extremal shifted Möbius and harmonic mappings**: shifted-center extremals
   `shiftedMoebiusExtremal`, `shiftedHarmonicCoAnalytic`, and `shiftedHarmonicExtremal` (with
   global planar univalence on `shiftedDisk γ` for `k ∈ [0, 1)`), and origin-centered shifted-disk
   extremals `originShiftedMoebius`, together with closed-form Taylor series, majorants, $L^2$
   tails, and subdisk/image areas.

## Main declarations

* `Papers.arxiv_2603_16834.shiftedSubdiskArea`, `Papers.arxiv_2603_16834.shiftedImageArea`,
  `Papers.arxiv_2603_16834.unitDiskImageArea`,
  `Papers.arxiv_2603_16834.shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk`,
  `Papers.arxiv_2603_16834.shiftedSubdiskArea_add_conj_div_pi_eq_tsum_succ`,
  `Papers.arxiv_2603_16834.shiftedImageArea_add_conj_le_shiftedSubdiskArea`,
  `Papers.arxiv_2603_16834.shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn`,
  `Papers.arxiv_2603_16834.unitDiskImageArea_le_discSubdiskArea`,
  `Papers.arxiv_2603_16834.unitDiskImageArea_eq_discSubdiskArea_of_injOn`.
* `Papers.arxiv_2603_16834.IsLocallyUnivalentOn`,
  `Papers.arxiv_2603_16834.isLocallyUnivalentOn_and_isSensePreservingOn_iff_complexJacobian_pos`,
  `Papers.arxiv_2603_16834.isSensePreservingOn_add_conj_iff_dilatation_lt_one`,
  `Papers.arxiv_2603_16834.isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff`,
  `Papers.arxiv_2603_16834.exists_canonical_decomp_shiftedDisk`.
* `Papers.arxiv_2603_16834.shiftedMoebiusExtremal`,
  `Papers.arxiv_2603_16834.shiftedHarmonicCoAnalytic`,
  `Papers.arxiv_2603_16834.shiftedHarmonicExtremal`,
  `Papers.arxiv_2603_16834.originShiftedMoebius`,
  `Papers.arxiv_2603_16834.discSubdiskArea_originShiftedMoebius_div_pi`,
  `Papers.arxiv_2603_16834.unitDiskImageArea_originShiftedMoebius_div_pi`.

## Source correspondence

In `P1_Allu_Biswas_Mandal.tex`:

* Section 1 (`Introduction and Preliminaries`, lines 119–162): `unitDiskImageArea`,
  `IsLocallyUnivalentOn`, `isLocallyUnivalentOn_of_complexJacobian_ne_zero`,
  `isLocallyUnivalentOn_and_isSensePreservingOn_iff_complexJacobian_pos`,
  `isSensePreservingOn_add_conj_iff_dilatation_lt_one`,
  `isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff`,
  `exists_canonical_decomp_shiftedDisk`, `originShiftedMoebius`.
* Section 2 (`Main results`, lines 218–234): `shiftedSubdiskArea`, `shiftedImageArea`.
* Section 3 (`Proofs of the main results`, lines 235–432): `shiftedMoebiusExtremal`,
  `shiftedHarmonicCoAnalytic`, `shiftedHarmonicExtremal`, and their power-series, majorant, and
  subdisk/image area evaluations.

## Formalization Notes

See `README.md#formalization-notes` for full analysis of surveyed and main-section statements;
all definitions in this module use genuine complex-analytic and measure-theoretic carriers.
-/

@[expose] public section

namespace Papers.arxiv_2603_16834

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

/-! ### 1. Subdisk Area Functionals and Geometric Lebesgue Image Bridges -/

section SubdiskAreaBridges

/-- Multiplicity-counted Jacobian subdisk area functional
$S_\rho^\gamma(f) = \int_{\Omega_{\gamma, \rho}} J_f(z)\,\mathrm{d}A(z)$ on `shiftedSubdisk γ ρ`. -/
noncomputable def shiftedSubdiskArea (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  ∫ z in shiftedSubdisk γ ρ, Complex.complexJacobian f z

/-- Definitional formula for `shiftedSubdiskArea`. -/
theorem shiftedSubdiskArea_def (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedSubdiskArea γ f ρ = ∫ z in shiftedSubdisk γ ρ, Complex.complexJacobian f z := rfl

/-- For $\gamma < 1$ and $\rho \le 0$, `shiftedSubdiskArea γ f ρ = 0`. -/
theorem shiftedSubdiskArea_of_nonpos {γ ρ : ℝ} (hγ : γ < 1) (f : ℂ → ℂ) (hρ : ρ ≤ 0) :
    shiftedSubdiskArea γ f ρ = 0 := by
  rw [shiftedSubdiskArea_def, shiftedSubdisk_of_nonpos hγ hρ, setIntegral_empty]

/-- Geometric planar Lebesgue area $\mathrm{Area}(f(\Omega_{\gamma, \rho}))$ of the image of
`shiftedSubdisk γ ρ` under `f`. -/
noncomputable def shiftedImageArea (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume (f '' shiftedSubdisk γ ρ)

/-- Definitional formula for `shiftedImageArea`. -/
theorem shiftedImageArea_def (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedImageArea γ f ρ =
      MeasureTheory.Measure.real MeasureTheory.volume (f '' shiftedSubdisk γ ρ) := rfl

/-- `shiftedImageArea γ f ρ` is always nonnegative. -/
theorem shiftedImageArea_nonneg (γ : ℝ) (f : ℂ → ℂ) (ρ : ℝ) :
    0 ≤ shiftedImageArea γ f ρ :=
  MeasureTheory.measureReal_nonneg

/-- At $\gamma = 0$, `shiftedImageArea 0 f ρ` is the planar Lebesgue area of
`f '' Metric.ball (0 : ℂ) ρ`. -/
@[simp]
theorem shiftedImageArea_zero_left (f : ℂ → ℂ) (ρ : ℝ) :
    shiftedImageArea 0 f ρ =
      MeasureTheory.Measure.real MeasureTheory.volume (f '' Metric.ball (0 : ℂ) ρ) := by
  rw [shiftedImageArea_def, shiftedSubdisk_zero_left]

/-- For $\gamma < 1$ and $\rho \le 0$, `shiftedImageArea γ f ρ = 0`. -/
theorem shiftedImageArea_of_nonpos {γ ρ : ℝ} (hγ : γ < 1) (f : ℂ → ℂ) (hρ : ρ ≤ 0) :
    shiftedImageArea γ f ρ = 0 := by
  rw [shiftedImageArea_def, shiftedSubdisk_of_nonpos hγ hρ, image_empty,
    MeasureTheory.measureReal_empty]

/-- Geometric planar Lebesgue area $\mathrm{Area}(f(\mathbb{D}_r))$ of the image of
`Metric.ball (0 : ℂ) r` under `f`. -/
noncomputable def unitDiskImageArea (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume (f '' Metric.ball (0 : ℂ) r)

/-- Definitional formula for `unitDiskImageArea`. -/
theorem unitDiskImageArea_def (f : ℂ → ℂ) (r : ℝ) :
    unitDiskImageArea f r =
      MeasureTheory.Measure.real MeasureTheory.volume (f '' Metric.ball (0 : ℂ) r) := rfl

/-- Identification of `unitDiskImageArea f r` with `shiftedImageArea 0 f r`. -/
theorem unitDiskImageArea_eq_shiftedImageArea_zero (f : ℂ → ℂ) (r : ℝ) :
    unitDiskImageArea f r = shiftedImageArea 0 f r := by
  rw [shiftedImageArea_zero_left, unitDiskImageArea_def]

/-- `unitDiskImageArea f r` is always nonnegative. -/
theorem unitDiskImageArea_nonneg (f : ℂ → ℂ) (r : ℝ) :
    0 ≤ unitDiskImageArea f r :=
  MeasureTheory.measureReal_nonneg

/-- For $r \le 0$, `unitDiskImageArea f r = 0`. -/
theorem unitDiskImageArea_of_nonpos (f : ℂ → ℂ) {r : ℝ} (hr : r ≤ 0) :
    unitDiskImageArea f r = 0 := by
  rw [unitDiskImageArea_eq_shiftedImageArea_zero, shiftedImageArea_of_nonpos zero_lt_one f hr]

/-- For $h$ holomorphic on `shiftedDisk γ` ($\gamma < 1$) and $\rho \le 1$,
`shiftedSubdiskArea γ h ρ = ∫ z in shiftedSubdisk γ ρ, ‖deriv h z‖ ^ 2`. -/
theorem shiftedSubdiskArea_eq_integral_norm_deriv_sq {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ : ρ ≤ 1) :
    shiftedSubdiskArea γ h ρ = ∫ z in shiftedSubdisk γ ρ, ‖deriv h z‖ ^ 2 := by
  rw [shiftedSubdiskArea_def]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
  have hz_disk : z ∈ shiftedDisk γ := shiftedSubdisk_subset_shiftedDisk hγ hρ hz
  exact Complex.complexJacobian_of_differentiableAt
    (hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_disk))

/-- Affine change-of-variables identity: for $\gamma < 1$, $\rho \le 1$, and $h$ holomorphic on
`shiftedDisk γ`, `shiftedSubdiskArea γ h ρ = Complex.discSubdiskArea (h ∘ fromUnitDisk γ) ρ`. -/
theorem shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ : ρ ≤ 1) :
    shiftedSubdiskArea γ h ρ = Complex.discSubdiskArea (h ∘ fromUnitDisk γ) ρ := by
  rw [shiftedSubdiskArea_def, ← image_fromUnitDisk_ball hγ ρ,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun ξ _ ↦ differentiable_fromUnitDisk γ ξ) isOpen_ball.measurableSet
      (shiftedAffineHomeomorph γ hγ.ne).injective.injOn (Complex.complexJacobian h),
    Complex.discSubdiskArea_def]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ ?_
  have hξ_unit : ξ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ hξ
  have hz_disk : fromUnitDisk γ ξ ∈ shiftedDisk γ := mapsTo_fromUnitDisk_shiftedDisk hγ hξ_unit
  have hh_at : DifferentiableAt ℂ h (fromUnitDisk γ ξ) :=
    hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_disk)
  rw [smul_eq_mul, Complex.complexJacobian_of_differentiableAt hh_at,
    deriv_comp ξ hh_at (differentiable_fromUnitDisk γ ξ), norm_mul, mul_pow, mul_comm]

/-- At $\gamma = 0$, `shiftedSubdiskArea 0 h ρ = Complex.discSubdiskArea h ρ` for $h$ holomorphic on
$\mathbb{D}$ and $\rho \le 1$. -/
theorem shiftedSubdiskArea_zero_left {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) {ρ : ℝ} (hρ : ρ ≤ 1) :
    shiftedSubdiskArea 0 h ρ = Complex.discSubdiskArea h ρ := by
  have hh0 : DifferentiableOn ℂ h (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  simpa [Function.comp_def, fromUnitDisk_zero_left] using
    shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk zero_lt_one hh0 hρ

/-- Parseval series formula (`n + 1` indexing) for `shiftedSubdiskArea γ h ρ / π` when $\gamma < 1$,
$0 \le \rho < 1$, and $h$ is holomorphic on `shiftedDisk γ`. -/
theorem shiftedSubdiskArea_div_pi_eq_tsum_succ {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ h ρ / Real.pi =
      ∑' n : ℕ, (n + 1 : ℝ) *
        (‖shiftedTaylorCoeff γ h (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 * ρ ^ (2 * (n + 1)) := by
  have hcomp : DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  rw [shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ1.le,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hcomp hρ0 hρ1]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh (n + 1)]

/-- Parseval series formula for `shiftedSubdiskArea γ h ρ / π` when $\gamma < 1$, $0 \le \rho < 1$,
and $h$ is holomorphic on `shiftedDisk γ`. -/
theorem shiftedSubdiskArea_div_pi_eq_tsum {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ h ρ / Real.pi =
      ∑' n : ℕ, (n : ℝ) * (‖shiftedTaylorCoeff γ h n‖ / (1 - γ) ^ n) ^ 2 * ρ ^ (2 * n) := by
  have hcomp : DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  rw [shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ1.le,
    Complex.discSubdiskArea_div_pi_eq_tsum hcomp hρ0 hρ1]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh n]

/-- Nonnegativity of `shiftedSubdiskArea γ h ρ` for $h$ holomorphic on `shiftedDisk γ`
($\gamma < 1$, $\rho \le 1$). -/
theorem shiftedSubdiskArea_holomorphic_nonneg {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ : ρ ≤ 1) :
    0 ≤ shiftedSubdiskArea γ h ρ := by
  rw [shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ hh hρ]
  exact Complex.discSubdiskArea_nonneg _ _

/-- Harmonic decomposition area identity: for $\gamma < 1$, $\rho < 1$, and $h, g$ holomorphic on
`shiftedDisk γ`, `shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ` equals
`Complex.discSubdiskArea (h ∘ fromUnitDisk γ) ρ - Complex.discSubdiskArea (g ∘ fromUnitDisk γ) ρ`.
-/
theorem shiftedSubdiskArea_add_conj_eq_sub {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {ρ : ℝ} (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ =
      Complex.discSubdiskArea (h ∘ fromUnitDisk γ) ρ -
        Complex.discSubdiskArea (g ∘ fromUnitDisk γ) ρ := by
  let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hh_comp : DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hg_comp : DifferentiableOn ℂ (g ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hg.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  rw [shiftedSubdiskArea_def, ← image_fromUnitDisk_ball hγ ρ,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun ξ _ ↦ differentiable_fromUnitDisk γ ξ) isOpen_ball.measurableSet
      (shiftedAffineHomeomorph γ hγ.ne).injective.injOn (Complex.complexJacobian f)]
  have hcongr : ∫ ξ in Metric.ball (0 : ℂ) ρ,
      ‖deriv (fromUnitDisk γ) ξ‖ ^ 2 • Complex.complexJacobian f (fromUnitDisk γ ξ) =
      ∫ ξ in Metric.ball (0 : ℂ) ρ,
        (‖deriv (h ∘ fromUnitDisk γ) ξ‖ ^ 2 - ‖deriv (g ∘ fromUnitDisk γ) ξ‖ ^ 2) := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ hξ ↦ ?_
    have hξ_unit : ξ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ1.le hξ
    have hz_disk : fromUnitDisk γ ξ ∈ shiftedDisk γ := mapsTo_fromUnitDisk_shiftedDisk hγ hξ_unit
    have hh_at : DifferentiableAt ℂ h (fromUnitDisk γ ξ) :=
      hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_disk)
    have hg_at : DifferentiableAt ℂ g (fromUnitDisk γ ξ) :=
      hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_disk)
    rw [smul_eq_mul, Complex.complexJacobian_add_conj hh_at hg_at, mul_sub,
      deriv_comp ξ hh_at (differentiable_fromUnitDisk γ ξ),
      deriv_comp ξ hg_at (differentiable_fromUnitDisk γ ξ),
      norm_mul, norm_mul, mul_pow, mul_pow]
    ring
  rw [hcongr, integral_sub (Complex.integrableOn_norm_deriv_sq_ball hh_comp hρ1)
    (Complex.integrableOn_norm_deriv_sq_ball hg_comp hρ1),
    Complex.discSubdiskArea_def, Complex.discSubdiskArea_def]

/-- Exact Parseval series formula (`n + 1` indexing) for the harmonic subdisk area
`shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / π` when $\gamma < 1$ and $0 \le \rho < 1$. -/
theorem shiftedSubdiskArea_add_conj_div_pi_eq_tsum_succ {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi =
      ∑' n : ℕ, (n + 1 : ℝ) *
        ((‖shiftedTaylorCoeff γ h (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2 -
          (‖shiftedTaylorCoeff γ g (n + 1)‖ / (1 - γ) ^ (n + 1)) ^ 2) *
        ρ ^ (2 * (n + 1)) := by
  have hh_comp : DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hg_comp : DifferentiableOn ℂ (g ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hg.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hρ_abs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh hg hρ1, sub_div,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hh_comp hρ0 hρ1,
    Complex.discSubdiskArea_div_pi_eq_tsum_succ hg_comp hρ0 hρ1,
    ← (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hh_comp hρ_abs).tsum_sub
      (Complex.summable_mul_norm_taylorCoeffAtZero_succ_sq_mul_pow hg_comp hρ_abs)]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh (n + 1),
    norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg (n + 1)]
  ring

/-- Exact Parseval series formula for the harmonic subdisk area
`shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / π` when $\gamma < 1$ and $0 \le \rho < 1$. -/
theorem shiftedSubdiskArea_add_conj_div_pi_eq_tsum {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ / Real.pi =
      ∑' n : ℕ, (n : ℝ) *
        ((‖shiftedTaylorCoeff γ h n‖ / (1 - γ) ^ n) ^ 2 -
          (‖shiftedTaylorCoeff γ g n‖ / (1 - γ) ^ n) ^ 2) *
        ρ ^ (2 * n) := by
  have hh_comp : DifferentiableOn ℂ (h ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hh.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hg_comp : DifferentiableOn ℂ (g ∘ fromUnitDisk γ) (Metric.ball (0 : ℂ) 1) :=
    hg.comp (differentiable_fromUnitDisk γ).differentiableOn (mapsTo_fromUnitDisk_shiftedDisk hγ)
  have hρ_abs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  rw [shiftedSubdiskArea_add_conj_eq_sub hγ hh hg hρ1, sub_div,
    Complex.discSubdiskArea_div_pi_eq_tsum hh_comp hρ0 hρ1,
    Complex.discSubdiskArea_div_pi_eq_tsum hg_comp hρ0 hρ1,
    ← (Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hh_comp hρ_abs).tsum_sub
      (Complex.summable_mul_norm_taylorCoeffAtZero_sq_mul_pow hg_comp hρ_abs)]
  refine tsum_congr fun n ↦ ?_
  rw [norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hh n,
    norm_taylorCoeffAtZero_comp_fromUnitDisk hγ hg n]
  ring

private lemma det_fderiv_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = Complex.complexJacobian f z := by
  rw [ContinuousLinearMap.det, LinearMap.det_complex]
  simp only [ContinuousLinearMap.coe_coe,
    Complex.fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
    Complex.complexJacobian_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    map_one, mul_one, Complex.conj_I, mul_neg, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

/-- For any function continuous on `shiftedDisk γ` ($\gamma < 1$) and $\rho < 1$, the image of
`shiftedSubdisk γ ρ` has finite planar Lebesgue measure. -/
theorem volume_image_shiftedSubdisk_lt_top {γ ρ : ℝ} (hγ : γ < 1) (hρ1 : ρ < 1) {f : ℂ → ℂ}
    (hf : ContinuousOn f (shiftedDisk γ)) :
    MeasureTheory.volume (f '' shiftedSubdisk γ ρ) < ⊤ := by
  have hcb_sub : Metric.closedBall (shiftedCenter γ) (ρ / (1 - γ)) ⊆ shiftedDisk γ :=
    Metric.closedBall_subset_ball (div_lt_div_of_pos_right hρ1 (sub_pos.mpr hγ))
  have hcomp : IsCompact (f '' Metric.closedBall (shiftedCenter γ) (ρ / (1 - γ))) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hf.mono hcb_sub)
  exact (MeasureTheory.measure_mono (Set.image_mono Metric.ball_subset_closedBall)).trans_lt
    hcomp.isBounded.measure_lt_top

private lemma lintegral_abs_det_fderiv_add_conj_eq_ofReal_shiftedSubdiskArea {γ ρ : ℝ}
    (hγ : γ < 1) (hρ1 : ρ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖) :
    let f : ℂ → ℂ := fun z ↦ h z + conj (g z)
    (∀ z ∈ shiftedSubdisk γ ρ, HasFDerivWithinAt f (fderiv ℝ f z) (shiftedSubdisk γ ρ) z) ∧
      0 ≤ shiftedSubdiskArea γ f ρ ∧
      (∫⁻ z in shiftedSubdisk γ ρ, ENNReal.ofReal |(fderiv ℝ f z).det|) =
        ENNReal.ofReal (shiftedSubdiskArea γ f ρ) := by
  intro f
  have hsub : shiftedSubdisk γ ρ ⊆ shiftedDisk γ := shiftedSubdisk_subset_shiftedDisk hγ hρ1.le
  have hcb_sub : Metric.closedBall (shiftedCenter γ) (ρ / (1 - γ)) ⊆ shiftedDisk γ :=
    Metric.closedBall_subset_ball (div_lt_div_of_pos_right hρ1 (sub_pos.mpr hγ))
  have hf_within : ∀ z ∈ shiftedSubdisk γ ρ,
      HasFDerivWithinAt f (fderiv ℝ f z) (shiftedSubdisk γ ρ) z := fun z hz ↦ by
    have hz_d : z ∈ shiftedDisk γ := hsub hz
    have hh_at := hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_d)
    have hg_at := hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz_d)
    have hf_at : DifferentiableAt ℝ f z :=
      (hh_at.restrictScalars ℝ).add
        (Complex.conjCLE.differentiableAt.comp z (hg_at.restrictScalars ℝ))
    exact hf_at.hasFDerivAt.hasFDerivWithinAt
  have hJ_eq : ∀ z ∈ shiftedDisk γ,
      Complex.complexJacobian f z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 := fun z hz ↦
    Complex.complexJacobian_add_conj
      (hh.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
      (hg.differentiableAt ((isOpen_shiftedDisk γ).mem_nhds hz))
  have hJ_nonneg : ∀ z ∈ shiftedDisk γ, 0 ≤ Complex.complexJacobian f z := fun z hz ↦ by
    rw [hJ_eq z hz, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdil z hz) 2
  have hcont_diff : ContinuousOn (fun z ↦ ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2) (shiftedDisk γ) :=
    (((hh.analyticOnNhd (isOpen_shiftedDisk γ)).deriv.continuousOn.norm.pow 2).sub
      ((hg.analyticOnNhd (isOpen_shiftedDisk γ)).deriv.continuousOn.norm.pow 2))
  have hint_diff : IntegrableOn (fun z ↦ ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2)
      (shiftedSubdisk γ ρ) :=
    ((hcont_diff.mono hcb_sub).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hint_J : IntegrableOn (Complex.complexJacobian f) (shiftedSubdisk γ ρ) :=
    hint_diff.congr_fun (fun z hz ↦ (hJ_eq z (hsub hz)).symm) isOpen_ball.measurableSet
  have harea_nonneg : 0 ≤ shiftedSubdiskArea γ f ρ :=
    setIntegral_nonneg isOpen_ball.measurableSet fun z hz ↦ hJ_nonneg z (hsub hz)
  refine ⟨hf_within, harea_nonneg, ?_⟩
  rw [shiftedSubdiskArea_def, ofReal_integral_eq_lintegral_ofReal hint_J
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz ↦ hJ_nonneg z (hsub hz))]
  refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
  rw [det_fderiv_eq_complexJacobian, abs_of_nonneg (hJ_nonneg z (hsub hz))]

/-- Geometric image-area upper bound for harmonic decompositions: when $\gamma < 1$, $\rho < 1$,
$h, g$ are holomorphic on `shiftedDisk γ`, and `‖deriv g z‖ ≤ ‖deriv h z‖` on `shiftedDisk γ`,
`shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ` is bounded above by the multiplicity-counted
integral `shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ`. -/
theorem shiftedImageArea_add_conj_le_shiftedSubdiskArea {γ : ℝ} (hγ : γ < 1) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖) {ρ : ℝ} (hρ1 : ρ < 1) :
    shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ ≤
      shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ := by
  obtain ⟨hf_within, harea_nonneg, hlint⟩ :=
    lintegral_abs_det_fderiv_add_conj_eq_ofReal_shiftedSubdiskArea hγ hρ1 hh hg hdil
  have hvol_le :
      MeasureTheory.volume ((fun z ↦ h z + conj (g z)) '' shiftedSubdisk γ ρ) ≤
        ENNReal.ofReal (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ) :=
    (MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv MeasureTheory.volume
      isOpen_ball.measurableSet hf_within).trans_eq hlint
  rw [shiftedImageArea_def, MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
    (ENNReal.toReal_ofReal harea_nonneg)

/-- Holomorphic specialization of `shiftedImageArea_add_conj_le_shiftedSubdiskArea`. -/
theorem shiftedImageArea_holomorphic_le_shiftedSubdiskArea {γ : ℝ} (hγ : γ < 1) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ1 : ρ < 1) :
    shiftedImageArea γ h ρ ≤ shiftedSubdiskArea γ h ρ := by
  simpa using shiftedImageArea_add_conj_le_shiftedSubdiskArea hγ hh (differentiableOn_const 0)
    (fun z _ ↦ by simp) hρ1

/-- Exact geometric image-area equality for univalent harmonic decompositions: when additionally
`fun z ↦ h z + conj (g z)` is injective on `shiftedSubdisk γ ρ`,
`shiftedImageArea` coincides with `shiftedSubdiskArea`. -/
theorem shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn {γ : ℝ} (hγ : γ < 1)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h (shiftedDisk γ))
    (hg : DifferentiableOn ℂ g (shiftedDisk γ))
    (hdil : ∀ z ∈ shiftedDisk γ, ‖deriv g z‖ ≤ ‖deriv h z‖) {ρ : ℝ} (hρ1 : ρ < 1)
    (hinj : Set.InjOn (fun z ↦ h z + conj (g z)) (shiftedSubdisk γ ρ)) :
    shiftedImageArea γ (fun z ↦ h z + conj (g z)) ρ =
      shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ := by
  obtain ⟨hf_within, harea_nonneg, hlint⟩ :=
    lintegral_abs_det_fderiv_add_conj_eq_ofReal_shiftedSubdiskArea hγ hρ1 hh hg hdil
  have hvol_eq :
      MeasureTheory.volume ((fun z ↦ h z + conj (g z)) '' shiftedSubdisk γ ρ) =
        ENNReal.ofReal (shiftedSubdiskArea γ (fun z ↦ h z + conj (g z)) ρ) :=
    (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image₀ MeasureTheory.volume
      isOpen_ball.measurableSet.nullMeasurableSet hf_within hinj).symm.trans hlint
  rw [shiftedImageArea_def, MeasureTheory.measureReal_def, hvol_eq,
    ENNReal.toReal_ofReal harea_nonneg]

/-- Holomorphic specialization of `shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn`. -/
theorem shiftedImageArea_holomorphic_eq_shiftedSubdiskArea_of_injOn {γ : ℝ} (hγ : γ < 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (shiftedDisk γ)) {ρ : ℝ} (hρ1 : ρ < 1)
    (hinj : Set.InjOn h (shiftedSubdisk γ ρ)) :
    shiftedImageArea γ h ρ = shiftedSubdiskArea γ h ρ := by
  simpa using shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn hγ hh
    (differentiableOn_const 0) (fun z _ ↦ by simp) hρ1 (by simpa using hinj)

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and $r < 1$, `unitDiskImageArea f r` is bounded
above by the multiplicity-counted integral `Complex.discSubdiskArea f r`. -/
theorem unitDiskImageArea_le_discSubdiskArea {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r < 1) :
    unitDiskImageArea f r ≤ Complex.discSubdiskArea f r := by
  have hf0 : DifferentiableOn ℂ f (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  rw [unitDiskImageArea_eq_shiftedImageArea_zero, ← shiftedSubdiskArea_zero_left hf hr.le]
  exact shiftedImageArea_holomorphic_le_shiftedSubdiskArea zero_lt_one hf0 hr

/-- For `f` holomorphic on `Metric.ball (0 : ℂ) 1` and injective on `Metric.ball (0 : ℂ) r`
($r < 1$), `unitDiskImageArea f r` coincides with `Complex.discSubdiskArea f r`. -/
theorem unitDiskImageArea_eq_discSubdiskArea_of_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r < 1)
    (hinj : Set.InjOn f (Metric.ball (0 : ℂ) r)) :
    unitDiskImageArea f r = Complex.discSubdiskArea f r := by
  have hf0 : DifferentiableOn ℂ f (shiftedDisk 0) := by rwa [shiftedDisk_zero]
  have hinj0 : Set.InjOn f (shiftedSubdisk 0 r) := by rwa [shiftedSubdisk_zero_left]
  rw [unitDiskImageArea_eq_shiftedImageArea_zero, ← shiftedSubdiskArea_zero_left hf hr.le]
  exact shiftedImageArea_holomorphic_eq_shiftedSubdiskArea_of_injOn zero_lt_one hf0 hr hinj0

end SubdiskAreaBridges

/-! ### 2. Harmonic Mappings, Local Univalence, Sense-Preserving & $K$-Quasiconformal Bridges -/

section HarmonicBridges

/-- Local univalence of `f : ℂ → ℂ` on $\Omega$: every $z \in \Omega$ admits an open neighborhood
on which `f` is injective. -/
def IsLocallyUnivalentOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U

/-- Definitional formula for `IsLocallyUnivalentOn`. -/
theorem isLocallyUnivalentOn_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    IsLocallyUnivalentOn Ω f = (∀ z ∈ Ω, ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U) := rfl

/-- Equivalence characterization of `IsLocallyUnivalentOn`. -/
@[simp, grind =]
theorem isLocallyUnivalentOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsLocallyUnivalentOn Ω f ↔ ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, IsOpen U ∧ Set.InjOn f U := Iff.rfl

/-- Domain monotonicity of `IsLocallyUnivalentOn`. -/
theorem IsLocallyUnivalentOn.mono {Ω₁ Ω₂ : Set ℂ} {f : ℂ → ℂ}
    (hf : IsLocallyUnivalentOn Ω₂ f) (hsub : Ω₁ ⊆ Ω₂) : IsLocallyUnivalentOn Ω₁ f :=
  fun z hz ↦ hf z (hsub hz)

/-- Every planar harmonic mapping with nowhere-vanishing complex Jacobian on $\Omega$ is locally
univalent on $\Omega$. -/
theorem isLocallyUnivalentOn_of_complexJacobian_ne_zero {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f Ω)
    (hJ : ∀ z ∈ Ω, Complex.complexJacobian f z ≠ 0) :
    IsLocallyUnivalentOn Ω f :=
  fun z hz ↦ Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero (hf z hz) (hJ z hz)

/-- A planar harmonic mapping on $\Omega$ is locally univalent and sense-preserving on $\Omega$ if
and only if its complex Jacobian is strictly positive everywhere on $\Omega$. -/
theorem isLocallyUnivalentOn_and_isSensePreservingOn_iff_complexJacobian_pos {Ω : Set ℂ}
    {f : ℂ → ℂ} (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    (IsLocallyUnivalentOn Ω f ∧ Complex.IsSensePreservingOn f Ω) ↔
      ∀ z ∈ Ω, 0 < Complex.complexJacobian f z :=
  ⟨fun ⟨_, hsense⟩ ↦ Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsense,
    fun hpos ↦ ⟨isLocallyUnivalentOn_of_complexJacobian_ne_zero hf fun z hz ↦ (hpos z hz).ne',
      Complex.isSensePreservingOn_iff_complexJacobian_pos.mpr hpos⟩⟩

/-- Dilatation characterization of sense-preserving harmonic decompositions on an open domain
$\Omega$: $h + \overline{g}$ is sense-preserving on $\Omega$ if and only if $h'(z) \ne 0$ and
$|g'(z) / h'(z)| < 1$ for all $z \in \Omega$. -/
theorem isSensePreservingOn_add_conj_iff_dilatation_lt_one {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {h g : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω) :
    Complex.IsSensePreservingOn (fun z ↦ h z + conj (g z)) Ω ↔
      ∀ z ∈ Ω, deriv h z ≠ 0 ∧ ‖deriv g z / deriv h z‖ < 1 := by
  rw [Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ hh.differentiableAt (hΩ.mem_nhds hz))
    (fun z hz ↦ hg.differentiableAt (hΩ.mem_nhds hz))]
  refine forall₂_congr fun z _ ↦ ⟨fun hlt ↦ ?_, fun ⟨hne, hdiv⟩ ↦ ?_⟩
  · have hpos : 0 < ‖deriv h z‖ := (norm_nonneg _).trans_lt hlt
    exact ⟨norm_pos_iff.mp hpos, by rw [norm_div]; exact (div_lt_one hpos).mpr hlt⟩
  · rw [norm_div] at hdiv
    exact (div_lt_one (norm_pos_iff.mpr hne)).mp hdiv

/-- Dilatation characterization of `Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)`
for $k \in [0, 1)$ and complex-analytic components $h, g$ on $\Omega$. -/
theorem isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff {k : ℝ}
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {Ω : Set ℂ} {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h Ω) (hg : AnalyticOnNhd ℂ g Ω) :
    Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)
      (fun z ↦ h z + conj (g z)) Ω ↔
      ∀ z ∈ Ω, deriv h z ≠ 0 ∧ ‖deriv g z / deriv h z‖ ≤ k := by
  have h1mk : 0 < 1 - k := sub_pos.mpr hk.2
  have hK1 : 1 ≤ Complex.maximalDilatation k :=
    Complex.one_le_maximalDilatation ⟨hk.1, hk.2⟩
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ h z + conj (g z)) Ω :=
    Complex.harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  rw [Complex.isQuasiregularHarmonicOn_iff,
    Complex.isSensePreservingOn_add_conj_iff (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ (hg z hz).differentiableAt)]
  constructor
  · rintro ⟨-, hsense, -, hstretch⟩ z hz
    have hlt : ‖deriv g z‖ < ‖deriv h z‖ := hsense z hz
    have hpos : 0 < ‖deriv h z‖ := (norm_nonneg _).trans_lt hlt
    have hst := hstretch z hz
    rw [Complex.maxDirectionalStretch_add_conj (hh z hz).differentiableAt
        (hg z hz).differentiableAt,
      Complex.minDirectionalStretch_add_conj (hh z hz).differentiableAt
        (hg z hz).differentiableAt,
      abs_of_nonneg (sub_nonneg.mpr hlt.le), Complex.maximalDilatation_def,
      div_mul_eq_mul_div, le_div_iff₀ h1mk] at hst
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    rw [norm_div, div_le_iff₀ hpos]
    linarith
  · intro hdil
    refine ⟨hK1, fun z hz ↦ ?_, hharm, fun z hz ↦ ?_⟩
    · obtain ⟨hne, hdiv⟩ := hdil z hz
      have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr hne
      rw [norm_div, div_le_iff₀ hpos] at hdiv
      exact hdiv.trans_lt ((mul_lt_iff_lt_one_left hpos).mpr hk.2)
    · obtain ⟨hne, hdiv⟩ := hdil z hz
      have hpos : 0 < ‖deriv h z‖ := norm_pos_iff.mpr hne
      rw [norm_div, div_le_iff₀ hpos] at hdiv
      have hlt : ‖deriv g z‖ < ‖deriv h z‖ :=
        hdiv.trans_lt ((mul_lt_iff_lt_one_left hpos).mpr hk.2)
      rw [Complex.maxDirectionalStretch_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt,
        Complex.minDirectionalStretch_add_conj (hh z hz).differentiableAt
          (hg z hz).differentiableAt,
        abs_of_nonneg (sub_nonneg.mpr hlt.le), Complex.maximalDilatation_def,
        div_mul_eq_mul_div, le_div_iff₀ h1mk]
      linarith

/-- Open-domain `DifferentiableOn` variant of
`isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff`. -/
theorem isQuasiregularHarmonicOn_add_conj_of_differentiableOn_iff {k : ℝ}
    (hk : k ∈ Set.Ico (0 : ℝ) 1) {Ω : Set ℂ} (hΩ : IsOpen Ω) {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h Ω) (hg : DifferentiableOn ℂ g Ω) :
    Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)
      (fun z ↦ h z + conj (g z)) Ω ↔
      ∀ z ∈ Ω, deriv h z ≠ 0 ∧ ‖deriv g z / deriv h z‖ ≤ k :=
  isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff hk (hh.analyticOnNhd hΩ)
    (hg.analyticOnNhd hΩ)

/-- Canonical decomposition with uniqueness on `shiftedDisk γ` ($\gamma < 1$): every harmonic
mapping $f$ on `shiftedDisk γ` decomposes uniquely on `shiftedDisk γ` as $f = h + \overline{g}$
with $h, g$ analytic on `shiftedDisk γ` and $g(c_\gamma) = 0$. -/
theorem exists_canonical_decomp_shiftedDisk {γ : ℝ} (hγ : γ < 1) {f : ℂ → ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f (shiftedDisk γ)) :
    ∃ h g : ℂ → ℂ, AnalyticOnNhd ℂ h (shiftedDisk γ) ∧ AnalyticOnNhd ℂ g (shiftedDisk γ) ∧
      g (shiftedCenter γ) = 0 ∧ (∀ z ∈ shiftedDisk γ, f z = h z + conj (g z)) ∧
      ∀ h' g' : ℂ → ℂ, AnalyticOnNhd ℂ h' (shiftedDisk γ) → AnalyticOnNhd ℂ g' (shiftedDisk γ) →
        g' (shiftedCenter γ) = 0 → (∀ z ∈ shiftedDisk γ, f z = h' z + conj (g' z)) →
        Set.EqOn h' h (shiftedDisk γ) ∧ Set.EqOn g' g (shiftedDisk γ) := by
  obtain ⟨h, g, hh, hg, hg0, hfeq⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  refine ⟨h, g, hh, hg, hg0, hfeq, fun h' g' hh' hg' hg'0 hf'eq ↦ ?_⟩
  exact Complex.eqOn_of_add_conj_eqOn_ball (div_pos one_pos (sub_pos.mpr hγ)) hh' hg' hh hg
    (hg'0.trans hg0.symm) fun z hz ↦ (hf'eq z hz).symm.trans (hfeq z hz)

end HarmonicBridges

/-! ### 3. Extremal Shifted Möbius and Harmonic Mappings -/

section ExtremalMappings

private lemma one_sub_ofReal_ne_zero {γ : ℝ} (hγ : γ ≠ 1) : (1 : ℂ) - (γ : ℂ) ≠ 0 := by
  have hsub : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  exact_mod_cast hsub

private lemma one_sub_ofReal_mul_ne_zero {a : ℝ} (ha : |a| < 1) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) : 1 - (a : ℂ) * ξ ≠ 0 := by
  intro h0
  have hlt : ‖(a : ℂ) * ξ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg a) (mem_ball_zero_iff.mp hξ).le).trans_lt ha
  rw [sub_eq_zero] at h0
  rw [← h0, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma bohrExtremal_involution {a : ℝ} (ha : |a| < 1) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    Complex.bohrExtremal a (Complex.bohrExtremal a ξ) = ξ := by
  have h1 : 1 - (a : ℂ) * ξ ≠ 0 := one_sub_ofReal_mul_ne_zero ha hξ
  have h2 : 1 - (a : ℂ) * Complex.bohrExtremal a ξ ≠ 0 :=
    one_sub_ofReal_mul_ne_zero ha ((Complex.isUnitDiscSelfMap_bohrExtremal ha).mapsTo hξ)
  have ha2 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have hreal : (1 : ℝ) - a ^ 2 ≠ 0 := by
      have hsq : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
      linarith
    exact_mod_cast hreal
  rw [Complex.bohrExtremal_apply] at h2 ⊢
  rw [Complex.bohrExtremal_apply]
  field_simp [h1, h2]
  have hnum : ((a : ℂ) * (1 - (a : ℂ) * ξ) - ((a : ℂ) - ξ)) = ((1 : ℂ) - (a : ℂ) ^ 2) * ξ := by
    ring
  have hden : (1 - (a : ℂ) * ξ - (a : ℂ) * ((a : ℂ) - ξ)) = (1 : ℂ) - (a : ℂ) ^ 2 := by ring
  rw [hnum, hden]
  exact mul_div_cancel_left₀ ξ ha2

private lemma injOn_bohrExtremal {a : ℝ} (ha : |a| < 1) :
    Set.InjOn (Complex.bohrExtremal a) (Metric.ball (0 : ℂ) 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ heq
  calc
    ξ₁ = Complex.bohrExtremal a (Complex.bohrExtremal a ξ₁) :=
      (bohrExtremal_involution ha hξ₁).symm
    _ = Complex.bohrExtremal a (Complex.bohrExtremal a ξ₂) := by rw [heq]
    _ = ξ₂ := bohrExtremal_involution ha hξ₂

private lemma deriv_bohrExtremal_ne_zero {a : ℝ} (ha : |a| < 1) {ξ : ℂ}
    (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) : deriv (Complex.bohrExtremal a) ξ ≠ 0 := by
  have hden : 1 - (a : ℂ) * ξ ≠ 0 := one_sub_ofReal_mul_ne_zero ha hξ
  have hnum_hd : HasDerivAt (fun w : ℂ ↦ (a : ℂ) - w) (-1) ξ := by
    simpa using (hasDerivAt_id ξ).const_sub (a : ℂ)
  have hden_hd : HasDerivAt (fun w : ℂ ↦ 1 - (a : ℂ) * w) (-(a : ℂ)) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (a : ℂ)).const_sub 1
  have hd : deriv (Complex.bohrExtremal a) ξ =
      -((1 - a ^ 2 : ℝ) : ℂ) / (1 - (a : ℂ) * ξ) ^ 2 := by
    rw [Complex.bohrExtremal_def]
    exact ((hnum_hd.div hden_hd hden).congr_deriv (by push_cast; ring)).deriv
  rw [hd]
  have ha2 : -((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have hsq : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith))
  exact div_ne_zero ha2 (pow_ne_zero 2 hden)

/-- Shifted-center extremal Möbius automorphism
$h_{\gamma, a}(z) = \varphi_a(\gamma + (1 - \gamma)z)$ mapping `shiftedDisk γ` onto $\mathbb{D}$. -/
noncomputable def shiftedMoebiusExtremal (γ a : ℝ) (z : ℂ) : ℂ :=
  Complex.bohrExtremal a (toUnitDisk γ z)

/-- Function-level formula for `shiftedMoebiusExtremal`. -/
theorem shiftedMoebiusExtremal_def (γ a : ℝ) :
    shiftedMoebiusExtremal γ a = fun z : ℂ ↦ Complex.bohrExtremal a (toUnitDisk γ z) := rfl

/-- Pointwise evaluation of `shiftedMoebiusExtremal`. -/
@[simp, grind =]
theorem shiftedMoebiusExtremal_apply (γ a : ℝ) (z : ℂ) :
    shiftedMoebiusExtremal γ a z = Complex.bohrExtremal a (toUnitDisk γ z) := rfl

/-- Pullback identity `shiftedMoebiusExtremal γ a ∘ fromUnitDisk γ = Complex.bohrExtremal a` for
$\gamma \ne 1$. -/
theorem shiftedMoebiusExtremal_comp_fromUnitDisk {γ : ℝ} (hγ : γ ≠ 1) (a : ℝ) :
    shiftedMoebiusExtremal γ a ∘ fromUnitDisk γ = Complex.bohrExtremal a := by
  ext ξ
  simp only [Function.comp_apply, shiftedMoebiusExtremal_apply, toUnitDisk_fromUnitDisk hγ]

/-- Co-analytic component $g_{\gamma, a, k}(z) = k (h_{\gamma, a}(z) - a)$ of the shifted extremal
harmonic mapping. -/
noncomputable def shiftedHarmonicCoAnalytic (γ a k : ℝ) (z : ℂ) : ℂ :=
  (k : ℂ) * (shiftedMoebiusExtremal γ a z - (a : ℂ))

/-- Function-level formula for `shiftedHarmonicCoAnalytic`. -/
theorem shiftedHarmonicCoAnalytic_def (γ a k : ℝ) :
    shiftedHarmonicCoAnalytic γ a k =
      fun z : ℂ ↦ (k : ℂ) * (shiftedMoebiusExtremal γ a z - (a : ℂ)) := rfl

/-- Pointwise evaluation of `shiftedHarmonicCoAnalytic`. -/
@[simp, grind =]
theorem shiftedHarmonicCoAnalytic_apply (γ a k : ℝ) (z : ℂ) :
    shiftedHarmonicCoAnalytic γ a k z =
      (k : ℂ) * (shiftedMoebiusExtremal γ a z - (a : ℂ)) := rfl

/-- Shifted extremal harmonic mapping
$f_{\gamma, a, k}(z) = h_{\gamma, a}(z) + \overline{g_{\gamma, a, k}(z)}$. -/
noncomputable def shiftedHarmonicExtremal (γ a k : ℝ) (z : ℂ) : ℂ :=
  shiftedMoebiusExtremal γ a z + conj (shiftedHarmonicCoAnalytic γ a k z)

/-- Function-level formula for `shiftedHarmonicExtremal`. -/
theorem shiftedHarmonicExtremal_def (γ a k : ℝ) :
    shiftedHarmonicExtremal γ a k =
      fun z : ℂ ↦ shiftedMoebiusExtremal γ a z + conj (shiftedHarmonicCoAnalytic γ a k z) := rfl

/-- Pointwise evaluation of `shiftedHarmonicExtremal`. -/
@[simp, grind =]
theorem shiftedHarmonicExtremal_apply (γ a k : ℝ) (z : ℂ) :
    shiftedHarmonicExtremal γ a k z =
      shiftedMoebiusExtremal γ a z + conj (shiftedHarmonicCoAnalytic γ a k z) := rfl

/-- For $\gamma < 1$ and $|a| < 1$, `shiftedMoebiusExtremal γ a` belongs to
`IsBoundedAnalyticOn (shiftedDisk γ)`. -/
theorem isBoundedAnalyticOn_shiftedMoebiusExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) :
    IsBoundedAnalyticOn (shiftedDisk γ) (shiftedMoebiusExtremal γ a) := by
  rw [← isBoundedByOneOnDisc_comp_fromUnitDisk_iff hγ,
    shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne]
  exact (Complex.isUnitDiscSelfMap_bohrExtremal ha).isBoundedByOneOnDisc

/-- For $\gamma < 1$ and $|a| < 1$, `‖shiftedMoebiusExtremal γ a z‖ < 1` for all
$z \in \Omega_\gamma$. -/
theorem norm_shiftedMoebiusExtremal_lt_one {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) : ‖shiftedMoebiusExtremal γ a z‖ < 1 :=
  (Complex.isUnitDiscSelfMap_bohrExtremal ha).norm_lt_one (mapsTo_toUnitDisk_unitDisk hγ hz)

/-- For $\gamma < 1$ and $|a| < 1$, `shiftedMoebiusExtremal γ a` is injective on `shiftedDisk γ`. -/
theorem injOn_shiftedMoebiusExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) :
    Set.InjOn (shiftedMoebiusExtremal γ a) (shiftedDisk γ) :=
  (injOn_bohrExtremal ha).comp (shiftedAffineHomeomorph γ hγ.ne).symm.injective.injOn
    (mapsTo_toUnitDisk_unitDisk hγ)

/-- For $\gamma < 1$ and $|a| < 1$, `deriv (shiftedMoebiusExtremal γ a) z ≠ 0` throughout
`shiftedDisk γ`. -/
theorem deriv_shiftedMoebiusExtremal_ne_zero {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) : deriv (shiftedMoebiusExtremal γ a) z ≠ 0 := by
  have hξ : toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_toUnitDisk_unitDisk hγ hz
  have hbohr_at : DifferentiableAt ℂ (Complex.bohrExtremal a) (toUnitDisk γ z) :=
    (Complex.isUnitDiscSelfMap_bohrExtremal ha).differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hξ)
  change deriv (Complex.bohrExtremal a ∘ toUnitDisk γ) z ≠ 0
  rw [deriv_comp z hbohr_at (differentiable_toUnitDisk γ z), deriv_toUnitDisk]
  exact mul_ne_zero (deriv_bohrExtremal_ne_zero ha hξ) (one_sub_ofReal_ne_zero hγ.ne)

/-- Analyticity of `shiftedMoebiusExtremal γ a` on neighborhoods of `shiftedDisk γ` ($\gamma < 1$,
$|a| < 1$). -/
theorem analyticOnNhd_shiftedMoebiusExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) :
    AnalyticOnNhd ℂ (shiftedMoebiusExtremal γ a) (shiftedDisk γ) :=
  (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn.analyticOnNhd
    (isOpen_shiftedDisk γ)

/-- Analyticity of `shiftedHarmonicCoAnalytic γ a k` on neighborhoods of `shiftedDisk γ`
($\gamma < 1$, $|a| < 1$). -/
theorem analyticOnNhd_shiftedHarmonicCoAnalytic {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) (k : ℝ) :
    AnalyticOnNhd ℂ (shiftedHarmonicCoAnalytic γ a k) (shiftedDisk γ) := by
  rw [shiftedHarmonicCoAnalytic_def]
  exact analyticOnNhd_const.mul
    ((analyticOnNhd_shiftedMoebiusExtremal hγ ha).sub analyticOnNhd_const)

/-- Harmonicity of `shiftedHarmonicExtremal γ a k` on neighborhoods of `shiftedDisk γ`
($\gamma < 1$, $|a| < 1$). -/
theorem harmonicOnNhd_shiftedHarmonicExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) (k : ℝ) :
    InnerProductSpace.HarmonicOnNhd (shiftedHarmonicExtremal γ a k) (shiftedDisk γ) :=
  Complex.harmonicOnNhd_add_conj_of_analyticOnNhd
    (analyticOnNhd_shiftedMoebiusExtremal hγ ha)
    (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k)

/-- Normalization `shiftedHarmonicCoAnalytic γ a k (shiftedCenter γ) = 0` for $\gamma \ne 1$. -/
theorem shiftedHarmonicCoAnalytic_shiftedCenter {γ : ℝ} (hγ : γ ≠ 1) (a k : ℝ) :
    shiftedHarmonicCoAnalytic γ a k (shiftedCenter γ) = 0 := by
  rw [shiftedHarmonicCoAnalytic_apply, shiftedMoebiusExtremal_apply, toUnitDisk_shiftedCenter hγ,
    Complex.bohrExtremal_apply_zero, sub_self, mul_zero]

/-- Pointwise derivative modulus identity
`‖deriv (shiftedHarmonicCoAnalytic γ a k) z‖ = k * ‖deriv (shiftedMoebiusExtremal γ a) z‖` for
$k \ge 0$. -/
theorem norm_deriv_shiftedHarmonicCoAnalytic_eq {k : ℝ} (hk : 0 ≤ k) (γ a : ℝ) (z : ℂ) :
    ‖deriv (shiftedHarmonicCoAnalytic γ a k) z‖ =
      k * ‖deriv (shiftedMoebiusExtremal γ a) z‖ := by
  rw [shiftedHarmonicCoAnalytic_def, deriv_const_mul_field, deriv_sub_const, norm_mul,
    Complex.norm_of_nonneg hk]

/-- For $\gamma < 1$, $|a| < 1$, and $k \in [0, 1)$, `shiftedHarmonicExtremal γ a k` is
sense-preserving on `shiftedDisk γ`. -/
theorem isSensePreservingOn_shiftedHarmonicExtremal {γ a k : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    Complex.IsSensePreservingOn (shiftedHarmonicExtremal γ a k) (shiftedDisk γ) := by
  rw [shiftedHarmonicExtremal_def, Complex.isSensePreservingOn_add_conj_iff
    (fun z hz ↦ (analyticOnNhd_shiftedMoebiusExtremal hγ ha z hz).differentiableAt)
    (fun z hz ↦ (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k z hz).differentiableAt)]
  intro z hz
  rw [norm_deriv_shiftedHarmonicCoAnalytic_eq hk.1]
  exact (mul_lt_iff_lt_one_left
    (norm_pos_iff.mpr (deriv_shiftedMoebiusExtremal_ne_zero hγ ha hz))).mpr hk.2

/-- For $\gamma < 1$, $|a| < 1$, and $k \in [0, 1)$, `shiftedHarmonicExtremal γ a k` is
`Complex.maximalDilatation k`-quasiregular harmonic on `shiftedDisk γ`. -/
theorem isQuasiregularHarmonicOn_shiftedHarmonicExtremal {γ a k : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    Complex.IsQuasiregularHarmonicOn (Complex.maximalDilatation k)
      (shiftedHarmonicExtremal γ a k) (shiftedDisk γ) := by
  rw [shiftedHarmonicExtremal_def,
    isQuasiregularHarmonicOn_add_conj_maximalDilatation_iff hk
      (analyticOnNhd_shiftedMoebiusExtremal hγ ha)
      (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k)]
  intro z hz
  have hne := deriv_shiftedMoebiusExtremal_ne_zero hγ ha hz
  refine ⟨hne, ?_⟩
  rw [norm_div, norm_deriv_shiftedHarmonicCoAnalytic_eq hk.1,
    mul_div_cancel_right₀ _ (norm_pos_iff.mpr hne).ne']

/-- Global univalence of `shiftedHarmonicExtremal γ a k` on `shiftedDisk γ` for $\gamma < 1$,
$|a| < 1$, and $k \in [0, 1)$. -/
theorem injOn_shiftedHarmonicExtremal {γ a k : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) :
    Set.InjOn (shiftedHarmonicExtremal γ a k) (shiftedDisk γ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  rw [shiftedHarmonicExtremal_apply, shiftedHarmonicExtremal_apply,
    shiftedHarmonicCoAnalytic_apply, shiftedHarmonicCoAnalytic_apply] at heq
  set w₁ : ℂ := shiftedMoebiusExtremal γ a z₁
  set w₂ : ℂ := shiftedMoebiusExtremal γ a z₂
  have hshear : w₁ - w₂ = -((k : ℂ) * conj (w₁ - w₂)) := by
    simp only [map_mul, map_sub, Complex.conj_ofReal] at heq ⊢
    linear_combination heq
  have hnorm : ‖w₁ - w₂‖ = k * ‖w₁ - w₂‖ := by
    calc
      ‖w₁ - w₂‖ = ‖-((k : ℂ) * conj (w₁ - w₂))‖ := congrArg norm hshear
      _ = k * ‖w₁ - w₂‖ := by
        rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hk.1]
  have hw_zero : ‖w₁ - w₂‖ = 0 := by nlinarith [hk.2, norm_nonneg (w₁ - w₂)]
  exact injOn_shiftedMoebiusExtremal hγ ha hz₁ hz₂ (sub_eq_zero.mp (norm_eq_zero.mp hw_zero))

/-- Zeroth shifted Taylor coefficient of `shiftedMoebiusExtremal γ a` ($\gamma \ne 1$). -/
theorem shiftedTaylorCoeff_shiftedMoebiusExtremal_zero {γ : ℝ} (hγ : γ ≠ 1) (a : ℝ) :
    shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) 0 = (a : ℂ) := by
  rw [shiftedTaylorCoeff_zero, shiftedMoebiusExtremal_apply, toUnitDisk_shiftedCenter hγ,
    Complex.bohrExtremal_apply_zero]

/-- Higher shifted Taylor coefficients of `shiftedMoebiusExtremal γ a` ($\gamma < 1$, $|a| < 1$). -/
theorem shiftedTaylorCoeff_shiftedMoebiusExtremal_succ {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (n : ℕ) :
    shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) (n + 1) =
      -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ n * (1 - (γ : ℂ)) ^ (n + 1) := by
  have hdiff := (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn
  have htc := taylorCoeffAtZero_comp_fromUnitDisk hγ hdiff (n + 1)
  rw [shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne,
    Complex.taylorCoeffAtZero_bohrExtremal_succ ha n] at htc
  have hpow_ne : ((1 : ℂ) - (γ : ℂ)) ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (one_sub_ofReal_ne_zero hγ.ne)
  exact ((eq_div_iff hpow_ne).mp htc).symm

/-- Modulus of the $(n + 1)$-st shifted Taylor coefficient of `shiftedMoebiusExtremal γ a` for
$\gamma < 1$ and $a \in [0, 1)$. -/
theorem norm_shiftedTaylorCoeff_shiftedMoebiusExtremal_succ {γ a : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    ‖shiftedTaylorCoeff γ (shiftedMoebiusExtremal γ a) (n + 1)‖ =
      (1 - a ^ 2) * a ^ n * (1 - γ) ^ (n + 1) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [shiftedTaylorCoeff_shiftedMoebiusExtremal_succ hγ ha_abs n, norm_mul, norm_mul, norm_neg,
    norm_pow, norm_pow, show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by nlinarith [ha.1, ha.2]), Complex.norm_of_nonneg ha.1,
    Complex.norm_of_nonneg (sub_pos.mpr hγ).le]

/-- Zeroth shifted Taylor coefficient of `shiftedHarmonicCoAnalytic γ a k` ($\gamma \ne 1$). -/
theorem shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_zero {γ : ℝ} (hγ : γ ≠ 1) (a k : ℝ) :
    shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) 0 = 0 := by
  rw [shiftedTaylorCoeff_zero, shiftedHarmonicCoAnalytic_shiftedCenter hγ]

/-- Higher shifted Taylor coefficients of `shiftedHarmonicCoAnalytic γ a k` ($\gamma < 1$,
$|a| < 1$). -/
theorem shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_succ {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (k : ℝ) (n : ℕ) :
    shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1) =
      -(k : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ n * (1 - (γ : ℂ)) ^ (n + 1) := by
  have hg_diff := (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k).differentiableOn
  have hcomp : shiftedHarmonicCoAnalytic γ a k ∘ fromUnitDisk γ =
      fun ξ : ℂ ↦ (k : ℂ) * (Complex.bohrExtremal a ξ - (a : ℂ)) := by
    ext ξ
    simp only [Function.comp_apply, shiftedHarmonicCoAnalytic_apply, shiftedMoebiusExtremal_apply,
      toUnitDisk_fromUnitDisk hγ.ne]
  have htc_g := taylorCoeffAtZero_comp_fromUnitDisk hγ hg_diff (n + 1)
  have hsum : ∀ ξ ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ ((k : ℂ) *
        (if m = 0 then 0 else Complex.taylorCoeffAtZero (Complex.bohrExtremal a) m)) * ξ ^ m)
        ((k : ℂ) * (Complex.bohrExtremal a ξ - (a : ℂ))) := by
    intro ξ hξ
    have hb := Complex.hasSum_taylorCoeffAtZero_mul_pow
      (Complex.isUnitDiscSelfMap_bohrExtremal ha).differentiableOn hξ
    have hshift : HasSum
        (fun m : ℕ ↦ (if m = 0 then 0
          else Complex.taylorCoeffAtZero (Complex.bohrExtremal a) m) * ξ ^ m)
        (Complex.bohrExtremal a ξ - (a : ℂ)) := by
      have h0 : HasSum (fun m : ℕ ↦ (if m = 0 then (a : ℂ) else 0) * ξ ^ m) (a : ℂ) := by
        refine (hasSum_ite_eq 0 (a : ℂ)).congr_fun fun m ↦ ?_
        rcases m with _ | m <;> simp
      refine (hb.sub h0).congr_fun fun m ↦ ?_
      rcases m with _ | m <;> simp
    exact (hshift.mul_left (k : ℂ)).congr_fun fun m ↦ by ring
  have htc0 := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk hsum).2 (n + 1)
  rw [hcomp, htc0, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    Complex.taylorCoeffAtZero_bohrExtremal_succ ha n] at htc_g
  have hpow_ne : ((1 : ℂ) - (γ : ℂ)) ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (one_sub_ofReal_ne_zero hγ.ne)
  have hmul := (eq_div_iff hpow_ne).mp htc_g
  linear_combination -hmul

/-- Modulus of the $(n + 1)$-st shifted Taylor coefficient of `shiftedHarmonicCoAnalytic γ a k`
for $\gamma < 1$, $a \in [0, 1)$, and $k \ge 0$. -/
theorem norm_shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_succ {γ a k : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hk : 0 ≤ k) (n : ℕ) :
    ‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ =
      k * (1 - a ^ 2) * a ^ n * (1 - γ) ^ (n + 1) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_succ hγ ha_abs k n,
    norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow,
    show (1 : ℂ) - (γ : ℂ) = ((1 - γ : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg hk, Complex.norm_of_nonneg (by nlinarith [ha.1, ha.2]),
    Complex.norm_of_nonneg ha.1, Complex.norm_of_nonneg (sub_pos.mpr hγ).le]

/-- Explicit shifted power series expansion of `shiftedMoebiusExtremal γ a` on `shiftedDisk γ`
($\gamma < 1$, $|a| < 1$). -/
theorem hasSum_shiftedMoebiusExtremal {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then (a : ℂ)
          else -((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) * (1 - (γ : ℂ)) ^ n) *
          (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n)
      (shiftedMoebiusExtremal γ a z) := by
  refine (hasSum_shiftedTaylorCoeff_add
    (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn hz).congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp [shiftedTaylorCoeff_shiftedMoebiusExtremal_zero hγ.ne]
  · simp [shiftedTaylorCoeff_shiftedMoebiusExtremal_succ hγ ha n]

/-- Explicit shifted power series expansion of `shiftedHarmonicCoAnalytic γ a k` on `shiftedDisk γ`
($\gamma < 1$, $|a| < 1$). -/
theorem hasSum_shiftedHarmonicCoAnalytic {γ a : ℝ} (hγ : γ < 1) (ha : |a| < 1) (k : ℝ) {z : ℂ}
    (hz : z ∈ shiftedDisk γ) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then 0
          else -(k : ℂ) * ((1 - a ^ 2 : ℝ) : ℂ) * (a : ℂ) ^ (n - 1) * (1 - (γ : ℂ)) ^ n) *
          (z + (γ : ℂ) / (1 - (γ : ℂ))) ^ n)
      (shiftedHarmonicCoAnalytic γ a k z) := by
  refine (hasSum_shiftedTaylorCoeff_add
    (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k).differentiableOn hz).congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp [shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_zero hγ.ne]
  · simp [shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_succ hγ ha k n]

/-- Closed form of `shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ` for $\gamma < 1$,
$a \in [0, 1)$, and $0 \le \rho < 1$. -/
theorem shiftedMajorant_shiftedMoebiusExtremal {γ a ρ : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedMajorant γ (shiftedMoebiusExtremal γ a) ρ = a + (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  rw [shiftedMajorant_eq_bohrMajorant_comp_fromUnitDisk hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha_abs).differentiableOn,
    shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne,
    Complex.bohrMajorant_bohrExtremal ha hρ0 hρ1]

/-- Closed form of `shiftedMajorant γ (shiftedHarmonicCoAnalytic γ a k) ρ` for $\gamma < 1$,
$a \in [0, 1)$, $k \ge 0$, and $0 \le \rho < 1$. -/
theorem shiftedMajorant_shiftedHarmonicCoAnalytic {γ a k ρ : ℝ} (hγ : γ < 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hk : 0 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedMajorant γ (shiftedHarmonicCoAnalytic γ a k) ρ =
      k * (1 - a ^ 2) * ρ / (1 - a * ρ) := by
  have ha_abs : |a| < 1 := by rw [abs_of_nonneg ha.1]; exact ha.2
  have hsum := summable_shiftedMajorant hγ
    (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha_abs k).differentiableOn hρ0 hρ1
  have hden_pos : 0 < 1 - γ := sub_pos.mpr hγ
  rw [shiftedMajorant_def, hsum.tsum_eq_zero_add,
    shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_zero hγ.ne, norm_zero, zero_div, zero_mul,
    zero_add]
  have hrew : (fun n : ℕ ↦
      (‖shiftedTaylorCoeff γ (shiftedHarmonicCoAnalytic γ a k) (n + 1)‖ /
        (1 - γ) ^ (n + 1)) * ρ ^ (n + 1)) =
      fun n : ℕ ↦ (k * (1 - a ^ 2) * ρ) * (a * ρ) ^ n := by
    ext n
    rw [norm_shiftedTaylorCoeff_shiftedHarmonicCoAnalytic_succ hγ ha hk n,
      mul_div_cancel_right₀ _ (pow_ne_zero (n + 1) hden_pos.ne'), pow_succ ρ, mul_pow]
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg ha.1 hρ0)
    ((mul_le_of_le_one_right ha.1 hρ1.le).trans_lt ha.2), div_eq_mul_inv]

/-- Closed form of `shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / π` for $\gamma < 1$,
$|a| < 1$, and $0 \le \rho < 1$. -/
theorem shiftedSubdiskArea_shiftedMoebiusExtremal_div_pi {γ a ρ : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi =
      ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  rw [shiftedSubdiskArea_eq_discSubdiskArea_comp_fromUnitDisk hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn hρ1.le,
    shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne,
    Complex.discSubdiskArea_bohrExtremal_div_pi ha hρ0 hρ1]

/-- Closed form of `shiftedImageArea γ (shiftedMoebiusExtremal γ a) ρ / π` for $\gamma < 1$,
$|a| < 1$, and $0 \le \rho < 1$. -/
theorem shiftedImageArea_shiftedMoebiusExtremal_div_pi {γ a ρ : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedImageArea γ (shiftedMoebiusExtremal γ a) ρ / Real.pi =
      ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  rw [shiftedImageArea_holomorphic_eq_shiftedSubdiskArea_of_injOn hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn hρ1
      ((injOn_shiftedMoebiusExtremal hγ ha).mono (shiftedSubdisk_subset_shiftedDisk hγ hρ1.le)),
    shiftedSubdiskArea_shiftedMoebiusExtremal_div_pi hγ ha hρ0 hρ1]

/-- Closed form of `shiftedSubdiskArea γ (shiftedHarmonicExtremal γ a k) ρ / π` for $\gamma < 1$,
$|a| < 1$, $k \ge 0$, and $0 \le \rho < 1$. -/
theorem shiftedSubdiskArea_shiftedHarmonicExtremal_div_pi {γ a k ρ : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hk : 0 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedSubdiskArea γ (shiftedHarmonicExtremal γ a k) ρ / Real.pi =
      (1 - k ^ 2) * ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  have hg_area : Complex.discSubdiskArea (shiftedHarmonicCoAnalytic γ a k ∘ fromUnitDisk γ) ρ =
      k ^ 2 * Complex.discSubdiskArea (Complex.bohrExtremal a) ρ := by
    have hcomp : shiftedHarmonicCoAnalytic γ a k ∘ fromUnitDisk γ =
        fun ξ : ℂ ↦ (k : ℂ) * (Complex.bohrExtremal a ξ - (a : ℂ)) := by
      ext ξ
      simp only [Function.comp_apply, shiftedHarmonicCoAnalytic_apply, shiftedMoebiusExtremal_apply,
        toUnitDisk_fromUnitDisk hγ.ne]
    rw [hcomp, Complex.discSubdiskArea_def, Complex.discSubdiskArea_def, ← integral_const_mul]
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ _ ↦ ?_
    rw [deriv_const_mul_field, deriv_sub_const, norm_mul, Complex.norm_of_nonneg hk, mul_pow]
  rw [shiftedHarmonicExtremal_def,
    shiftedSubdiskArea_add_conj_eq_sub hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn
      (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k).differentiableOn hρ1,
    shiftedMoebiusExtremal_comp_fromUnitDisk hγ.ne, hg_area]
  have hfac : (Complex.discSubdiskArea (Complex.bohrExtremal a) ρ -
      k ^ 2 * Complex.discSubdiskArea (Complex.bohrExtremal a) ρ) / Real.pi =
      (1 - k ^ 2) * (Complex.discSubdiskArea (Complex.bohrExtremal a) ρ / Real.pi) := by ring
  rw [hfac, Complex.discSubdiskArea_bohrExtremal_div_pi ha hρ0 hρ1]
  ring

/-- Closed form of `shiftedImageArea γ (shiftedHarmonicExtremal γ a k) ρ / π` for $\gamma < 1$,
$|a| < 1$, $k \in [0, 1)$, and $0 \le \rho < 1$. -/
theorem shiftedImageArea_shiftedHarmonicExtremal_div_pi {γ a k ρ : ℝ} (hγ : γ < 1) (ha : |a| < 1)
    (hk : k ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    shiftedImageArea γ (shiftedHarmonicExtremal γ a k) ρ / Real.pi =
      (1 - k ^ 2) * ρ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * ρ ^ 2) ^ 2 := by
  have hdil : ∀ z ∈ shiftedDisk γ,
      ‖deriv (shiftedHarmonicCoAnalytic γ a k) z‖ ≤ ‖deriv (shiftedMoebiusExtremal γ a) z‖ := by
    intro z _
    rw [norm_deriv_shiftedHarmonicCoAnalytic_eq hk.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hk.2.le
  rw [shiftedHarmonicExtremal_def,
    shiftedImageArea_add_conj_eq_shiftedSubdiskArea_of_injOn hγ
      (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ ha).differentiableOn
      (analyticOnNhd_shiftedHarmonicCoAnalytic hγ ha k).differentiableOn hdil hρ1
      ((injOn_shiftedHarmonicExtremal hγ ha hk).mono (shiftedSubdisk_subset_shiftedDisk hγ hρ1.le)),
    ← shiftedHarmonicExtremal_def,
    shiftedSubdiskArea_shiftedHarmonicExtremal_div_pi hγ ha hk.1 hρ0 hρ1]

/-- Origin-centered extremal Möbius automorphism on `shiftedDisk γ`:
$F_{\gamma, a}(z) = a - \frac{(1 - a^2)/(1 + \gamma)\, z}{1 - ((a + \gamma)/(1 + \gamma))\, z}$. -/
noncomputable def originShiftedMoebius (γ a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) - (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z / (1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z)

/-- Function-level formula for `originShiftedMoebius`. -/
theorem originShiftedMoebius_def (γ a : ℝ) :
    originShiftedMoebius γ a = fun z : ℂ ↦
      (a : ℂ) - (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z /
        (1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z) := rfl

/-- Pointwise evaluation of `originShiftedMoebius`. -/
@[simp, grind =]
theorem originShiftedMoebius_apply (γ a : ℝ) (z : ℂ) :
    originShiftedMoebius γ a z =
      (a : ℂ) - (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z /
        (1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z) := rfl

private lemma originShiftedParam_mem_Ico {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    (a + γ) / (1 + a * γ) ∈ Set.Ico (0 : ℝ) 1 := by
  have hden : 0 < 1 + a * γ := by nlinarith [hγ.1, ha.1]
  refine ⟨div_nonneg (by linarith [hγ.1, ha.1]) hden.le, (div_lt_one hden).mpr ?_⟩
  nlinarith [hγ.2, ha.2]

/-- Identification of `originShiftedMoebius γ a` on `shiftedDisk γ` ($\gamma, a \in [0, 1)$) with
`shiftedMoebiusExtremal γ ((a + γ) / (1 + a * γ))`. -/
theorem originShiftedMoebius_eq_bohrExtremal_comp_toUnitDisk {γ a : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    ((a + γ) / (1 + a * γ) ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ z ∈ shiftedDisk γ,
        originShiftedMoebius γ a z =
          Complex.bohrExtremal ((a + γ) / (1 + a * γ)) (toUnitDisk γ z) := by
  set b : ℝ := (a + γ) / (1 + a * γ)
  have hb : b ∈ Set.Ico (0 : ℝ) 1 := originShiftedParam_mem_Ico hγ ha
  have hb_abs : |b| < 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  refine ⟨hb, fun z hz ↦ ?_⟩
  have hξ : toUnitDisk γ z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_toUnitDisk_unitDisk hγ.2 hz
  have hden_b : 1 - (b : ℂ) * toUnitDisk γ z ≠ 0 := one_sub_ofReal_mul_ne_zero hb_abs hξ
  have h1ag : (1 : ℂ) + (a : ℂ) * (γ : ℂ) ≠ 0 := by
    have hr : (1 : ℝ) + a * γ ≠ 0 := by nlinarith [hγ.1, ha.1]
    exact_mod_cast hr
  have h1pg : (1 : ℂ) + (γ : ℂ) ≠ 0 := by
    have hr : (1 : ℝ) + γ ≠ 0 := by linarith [hγ.1]
    exact_mod_cast hr
  have hden_rel : ((1 : ℂ) + (a : ℂ) * (γ : ℂ)) * (1 - (b : ℂ) * toUnitDisk γ z) =
      (1 - (γ : ℂ)) * (1 + (γ : ℂ)) * (1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z) := by
    simp only [b, toUnitDisk_apply]
    push_cast
    field_simp [h1ag, h1pg]
    ring
  have hden_z : 1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden_rel
    exact mul_ne_zero h1ag hden_b hden_rel
  set D : ℂ := (1 : ℂ) + (γ : ℂ) - ((a : ℂ) + (γ : ℂ)) * z
  have hD_eq : 1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * z = D / (1 + (γ : ℂ)) := by
    dsimp only [D]
    push_cast
    field_simp [h1pg]
  have hD_ne : D ≠ 0 := fun h0 ↦ hden_z (by rw [hD_eq, h0, zero_div])
  have horig : originShiftedMoebius γ a z =
      ((a : ℂ) * D - ((1 - a ^ 2 : ℝ) : ℂ) * z) / D := by
    rw [eq_div_iff hD_ne, originShiftedMoebius_apply, hD_eq]
    push_cast
    field_simp [h1pg, hD_ne]
  rw [horig, Complex.bohrExtremal_apply, div_eq_div_iff hD_ne hden_b]
  dsimp only [D, b]
  rw [toUnitDisk_apply]
  push_cast
  field_simp [h1ag]
  ring

/-- For $\gamma, a \in [0, 1)$, `originShiftedMoebius γ a` belongs to
`IsBoundedAnalyticOn (shiftedDisk γ)`. -/
theorem isBoundedAnalyticOn_originShiftedMoebius {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    IsBoundedAnalyticOn (shiftedDisk γ) (originShiftedMoebius γ a) := by
  obtain ⟨hb, heq⟩ := originShiftedMoebius_eq_bohrExtremal_comp_toUnitDisk hγ ha
  have hb_abs : |(a + γ) / (1 + a * γ)| < 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  exact (isBoundedAnalyticOn_shiftedMoebiusExtremal hγ.2 hb_abs).congr fun z hz ↦ (heq z hz).symm

/-- For $\gamma, a \in [0, 1)$, `‖originShiftedMoebius γ a z‖ < 1` throughout `shiftedDisk γ`. -/
theorem norm_originShiftedMoebius_lt_one {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ shiftedDisk γ) :
    ‖originShiftedMoebius γ a z‖ < 1 := by
  obtain ⟨hb, heq⟩ := originShiftedMoebius_eq_bohrExtremal_comp_toUnitDisk hγ ha
  have hb_abs : |(a + γ) / (1 + a * γ)| < 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  rw [heq z hz]
  exact norm_shiftedMoebiusExtremal_lt_one hγ.2 hb_abs hz

/-- For $\gamma, a \in [0, 1)$, `originShiftedMoebius γ a` is injective on `shiftedDisk γ`. -/
theorem injOn_originShiftedMoebius {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    Set.InjOn (originShiftedMoebius γ a) (shiftedDisk γ) := by
  obtain ⟨hb, heq⟩ := originShiftedMoebius_eq_bohrExtremal_comp_toUnitDisk hγ ha
  have hb_abs : |(a + γ) / (1 + a * γ)| < 1 := by rw [abs_of_nonneg hb.1]; exact hb.2
  exact (injOn_shiftedMoebiusExtremal hγ.2 hb_abs).congr fun z hz ↦ (heq z hz).symm

/-- Maclaurin expansion of `originShiftedMoebius γ a` on `Metric.ball (0 : ℂ) 1` for
$\gamma, a \in [0, 1)$. -/
theorem hasSum_originShiftedMoebius_unitDisk {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then (a : ℂ)
          else -(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * (((a + γ) / (1 + γ) : ℝ) : ℂ) ^ (n - 1)) *
          z ^ n)
      (originShiftedMoebius γ a z) := by
  set q : ℝ := (a + γ) / (1 + γ)
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have hq0 : 0 ≤ q := div_nonneg (by linarith [ha.1, hγ.1]) h1pg.le
  have hq1 : q < 1 := (div_lt_one h1pg).mpr (by linarith [ha.2])
  have hqz : ‖(q : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hq0]
    exact (mul_le_of_le_one_right hq0 (mem_ball_zero_iff.mp hz).le).trans_lt hq1
  have hden : 1 - (q : ℂ) * z ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero] at h0
    rw [← h0, norm_one] at hqz
    exact lt_irrefl 1 hqz
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then (a : ℂ) else -(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * (q : ℂ) ^ (n - 1)
  have hshift : HasSum (fun m : ℕ ↦ c (m + 1) * z ^ (m + 1))
      (originShiftedMoebius γ a z - (a : ℂ)) := by
    have hval : (-(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z) * (1 - (q : ℂ) * z)⁻¹ =
        originShiftedMoebius γ a z - (a : ℂ) := by
      rw [originShiftedMoebius_apply]
      dsimp only [q]
      field_simp [hden]
      ring
    rw [← hval]
    refine ((hasSum_geometric_of_norm_lt_one hqz).mul_left
      (-(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * z)).congr_fun fun m ↦ ?_
    simp only [c, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_pow, pow_succ]
    ring
  exact (hasSum_nat_add_iff' (f := fun n ↦ c n * z ^ n) 1).mp
    (by simpa [c, Finset.sum_range_one] using hshift)

/-- Zeroth Maclaurin coefficient of `originShiftedMoebius γ a`. -/
theorem taylorCoeffAtZero_originShiftedMoebius_zero (γ a : ℝ) :
    Complex.taylorCoeffAtZero (originShiftedMoebius γ a) 0 = (a : ℂ) := by
  simp [originShiftedMoebius_apply]

/-- Higher Maclaurin coefficients of `originShiftedMoebius γ a` for $\gamma, a \in [0, 1)$. -/
theorem taylorCoeffAtZero_originShiftedMoebius_succ {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1) =
      -(((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * (((a + γ) / (1 + γ) : ℝ) : ℂ) ^ n := by
  have h := (differentiableOn_and_taylorCoeffAtZero_eq_of_hasSum_unitDisk
    (fun z hz ↦ hasSum_originShiftedMoebius_unitDisk hγ ha hz)).2 (n + 1)
  simpa using h

/-- Modulus of the $(n + 1)$-st Maclaurin coefficient of `originShiftedMoebius γ a` for
$\gamma, a \in [0, 1)$. -/
theorem norm_taylorCoeffAtZero_originShiftedMoebius_succ {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    ‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ =
      ((1 - a ^ 2) / (1 + γ)) * ((a + γ) / (1 + γ)) ^ n := by
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  have hc0 : 0 ≤ (1 - a ^ 2) / (1 + γ) := div_nonneg (by nlinarith [ha.1, ha.2]) h1pg.le
  have hq0 : 0 ≤ (a + γ) / (1 + γ) := div_nonneg (by linarith [ha.1, hγ.1]) h1pg.le
  rw [taylorCoeffAtZero_originShiftedMoebius_succ hγ ha n, norm_mul, norm_neg, norm_pow,
    Complex.norm_of_nonneg hc0, Complex.norm_of_nonneg hq0]

/-- Closed form of `Complex.bohrMajorant (originShiftedMoebius γ a) ρ` for $\gamma, a \in [0, 1)$
and $0 \le \rho < 1$. -/
theorem bohrMajorant_originShiftedMoebius {γ a ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Complex.bohrMajorant (originShiftedMoebius γ a) ρ =
      a + (1 - a ^ 2) * ρ / (1 + γ - (a + γ) * ρ) := by
  have hf_unit : DifferentiableOn ℂ (originShiftedMoebius γ a) (Metric.ball (0 : ℂ) 1) :=
    ((isBoundedAnalyticOn_originShiftedMoebius hγ ha).mono (unitDisk_subset_shiftedDisk hγ)).1
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  set q : ℝ := (a + γ) / (1 + γ)
  have hq0 : 0 ≤ q := div_nonneg (by linarith [ha.1, hγ.1]) h1pg.le
  have hq1 : q < 1 := (div_lt_one h1pg).mpr (by linarith [ha.2])
  have hqr_lt : q * ρ < 1 := (mul_le_of_le_one_right hq0 hρ1.le).trans_lt hq1
  rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hf_unit (by rwa [abs_of_nonneg hρ0]),
    originShiftedMoebius_apply]
  have hz0 : (a : ℂ) - (((1 - a ^ 2) / (1 + γ) : ℝ) : ℂ) * 0 /
      (1 - (((a + γ) / (1 + γ) : ℝ) : ℂ) * 0) = (a : ℂ) := by simp
  rw [hz0, Complex.norm_of_nonneg ha.1]
  congr 1
  have hrew : (fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (k + 1)‖ *
      ρ ^ (k + 1)) = fun k : ℕ ↦ (((1 - a ^ 2) / (1 + γ)) * ρ) * (q * ρ) ^ k := by
    ext k
    rw [norm_taylorCoeffAtZero_originShiftedMoebius_succ hγ ha k, pow_succ ρ, mul_pow]
    dsimp only [q]
    ring
  have hden_ne : 1 + γ - (a + γ) * ρ ≠ 0 := by
    have hpos : 0 < (1 + γ) * (1 - q * ρ) := mul_pos h1pg (sub_pos.mpr hqr_lt)
    have hid : (1 + γ) * (1 - q * ρ) = 1 + γ - (a + γ) * ρ := by
      dsimp only [q]; field_simp [h1pg.ne']
    linarith
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hq0 hρ0) hqr_lt]
  have h1mqr : 1 - q * ρ ≠ 0 := (sub_pos.mpr hqr_lt).ne'
  dsimp only [q] at h1mqr ⊢
  field_simp [h1pg.ne', h1mqr, hden_ne]

/-- Closed form of `unitDiskL2Tail (originShiftedMoebius γ a) ρ` for $\gamma, a \in [0, 1)$ and
$0 \le \rho < 1$. -/
theorem unitDiskL2Tail_originShiftedMoebius {γ a ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    unitDiskL2Tail (originShiftedMoebius γ a) ρ =
      (1 - a ^ 2) ^ 2 * ρ ^ 2 / ((1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2) := by
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  set q : ℝ := (a + γ) / (1 + γ) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith [ha.1, hγ.1]) h1pg.le
  have hq1 : q < 1 := (div_lt_one h1pg).mpr (by linarith [ha.2])
  have hqr2_lt : (q * ρ) ^ 2 < 1 :=
    pow_lt_one₀ (mul_nonneg hq0 hρ0) ((mul_le_of_le_one_right hq0 hρ1.le).trans_lt hq1) two_ne_zero
  rw [unitDiskL2Tail_def]
  have hrew : (fun n : ℕ ↦
      ‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (n + 1)‖ ^ 2 * ρ ^ (2 * (n + 1))) =
      fun n : ℕ ↦ (((1 - a ^ 2) / (1 + γ)) ^ 2 * ρ ^ 2) * ((q * ρ) ^ 2) ^ n := by
    ext n
    rw [norm_taylorCoeffAtZero_originShiftedMoebius_succ hγ ha n, ← hq,
      mul_pow ((1 - a ^ 2) / (1 + γ)) (q ^ n) 2, ← pow_mul q n 2, mul_comm n 2, pow_mul q 2 n,
      mul_add 2 n 1, mul_one, pow_add ρ (2 * n) 2, pow_mul ρ 2 n, mul_pow q ρ 2,
      mul_pow (q ^ 2) (ρ ^ 2) n]
    ring
  have h1mqr2 : 1 - (q * ρ) ^ 2 ≠ 0 := (sub_pos.mpr hqr2_lt).ne'
  have hden_ne : (1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2 ≠ 0 := by
    have hpos : 0 < (1 + γ) ^ 2 * (1 - (q * ρ) ^ 2) :=
      mul_pos (sq_pos_of_pos h1pg) (sub_pos.mpr hqr2_lt)
    have hid : (1 + γ) ^ 2 * (1 - (q * ρ) ^ 2) = (1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2 := by
      dsimp only [q]; field_simp [h1pg.ne']
    linarith
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hqr2_lt]
  dsimp only [q] at h1mqr2 ⊢
  field_simp [h1pg.ne', h1mqr2, hden_ne]

/-- Closed form of `Complex.discSubdiskArea (originShiftedMoebius γ a) ρ / π` for
$\gamma, a \in [0, 1)$ and $0 \le \rho < 1$. -/
theorem discSubdiskArea_originShiftedMoebius_div_pi {γ a ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Complex.discSubdiskArea (originShiftedMoebius γ a) ρ / Real.pi =
      (1 - a ^ 2) ^ 2 * (1 + γ) ^ 2 * ρ ^ 2 / ((1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2) ^ 2 := by
  have hf_unit : DifferentiableOn ℂ (originShiftedMoebius γ a) (Metric.ball (0 : ℂ) 1) :=
    ((isBoundedAnalyticOn_originShiftedMoebius hγ ha).mono (unitDisk_subset_shiftedDisk hγ)).1
  have h1pg : 0 < 1 + γ := by linarith [hγ.1]
  set q : ℝ := (a + γ) / (1 + γ) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith [ha.1, hγ.1]) h1pg.le
  have hq1 : q < 1 := (div_lt_one h1pg).mpr (by linarith [ha.2])
  have hqr2_lt : ‖(q * ρ) ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (mul_nonneg hq0 hρ0)
      ((mul_le_of_le_one_right hq0 hρ1.le).trans_lt hq1) two_ne_zero
  rw [Complex.discSubdiskArea_div_pi_eq_tsum_succ hf_unit hρ0 hρ1]
  have hrew : (fun k : ℕ ↦ (k + 1 : ℝ) *
      ‖Complex.taylorCoeffAtZero (originShiftedMoebius γ a) (k + 1)‖ ^ 2 * ρ ^ (2 * (k + 1))) =
      fun k : ℕ ↦ (((1 - a ^ 2) / (1 + γ)) ^ 2 * ρ ^ 2) *
        ((k + 1).choose 1 * ((q * ρ) ^ 2) ^ k) := by
    ext k
    rw [norm_taylorCoeffAtZero_originShiftedMoebius_succ hγ ha k, ← hq, Nat.choose_one_right,
      Nat.cast_add, Nat.cast_one, mul_pow ((1 - a ^ 2) / (1 + γ)) (q ^ k) 2,
      ← pow_mul q k 2, mul_comm k 2, pow_mul q 2 k, mul_add 2 k 1, mul_one,
      pow_add ρ (2 * k) 2, pow_mul ρ 2 k, mul_pow q ρ 2, mul_pow (q ^ 2) (ρ ^ 2) k]
    ring
  have hid : (1 + γ) ^ 2 * (1 - (q * ρ) ^ 2) = (1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2 := by
    dsimp only [q]; field_simp [h1pg.ne']
  have hqr2_lt' : (q * ρ) ^ 2 < 1 := by
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hqr2_lt
  have h1m_ne : 1 - (q * ρ) ^ 2 ≠ 0 := (sub_pos.mpr hqr2_lt').ne'
  have hden_ne : (1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2 ≠ 0 := by
    have hpos : 0 < (1 + γ) ^ 2 * (1 - (q * ρ) ^ 2) :=
      mul_pos (sq_pos_of_pos h1pg) (sub_pos.mpr hqr2_lt')
    linarith
  rw [hrew, tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 1 hqr2_lt, mul_one_div,
    (by rfl : 1 + 1 = 2), div_eq_div_iff (pow_ne_zero 2 h1m_ne) (pow_ne_zero 2 hden_ne)]
  dsimp only [q]
  field_simp [h1pg.ne']

/-- Closed form of `unitDiskImageArea (originShiftedMoebius γ a) ρ / π` for
$\gamma, a \in [0, 1)$ and $0 \le \rho < 1$. -/
theorem unitDiskImageArea_originShiftedMoebius_div_pi {γ a ρ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    unitDiskImageArea (originShiftedMoebius γ a) ρ / Real.pi =
      (1 - a ^ 2) ^ 2 * (1 + γ) ^ 2 * ρ ^ 2 / ((1 + γ) ^ 2 - (a + γ) ^ 2 * ρ ^ 2) ^ 2 := by
  have hf_unit : DifferentiableOn ℂ (originShiftedMoebius γ a) (Metric.ball (0 : ℂ) 1) :=
    ((isBoundedAnalyticOn_originShiftedMoebius hγ ha).mono (unitDisk_subset_shiftedDisk hγ)).1
  have hinj_sub : Set.InjOn (originShiftedMoebius γ a) (Metric.ball (0 : ℂ) ρ) :=
    (injOn_originShiftedMoebius hγ ha).mono
      ((Metric.ball_subset_ball hρ1.le).trans (unitDisk_subset_shiftedDisk hγ))
  rw [unitDiskImageArea_eq_discSubdiskArea_of_injOn hf_unit hρ1 hinj_sub,
    discSubdiskArea_originShiftedMoebius_div_pi hγ ha hρ0 hρ1]

end ExtremalMappings

end Papers.arxiv_2603_16834
