module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "The $L^2$-Norm of the Cauchy
   transform on circular annuli", arXiv:2602.13734, https://arxiv.org/abs/2602.13734, DOI:
   https://doi.org/10.1112/mtk.70114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13734.AnnulusEigenvalues
public import Papers.arxiv_2602_13734.BesselPrufer
public import Papers.arxiv_2602_13734.CauchyLowerBound
public import Papers.arxiv_2602_13734.Defs
public import Papers.arxiv_2602_13734.FourierModes
public import Papers.arxiv_2602_13734.HardyOps
public import Papers.arxiv_2602_13734.HardySturmLiouville

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Spectrum.Basic

/-!
# Main Theorems for the $L^2$-Norm of the Cauchy Transform on Circular Annuli

This module assembles the headline results of David Kalaj, *"The $L^2$-Norm of the Cauchy
transform on circular annuli"* (`arXiv:2602.13734`), together with the explicit Bessel extremizer,
dilation scaling, the limiting Anderson–Hinkkanen disk theorem, and a concrete joint non-vacuity
witness on $A(1/2, 2)$.

## Main declarations

* `Papers.«arxiv-2602.13734».thm_norm_annulus`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_characterization`:
  Theorem `thm:norm-annulus`, establishing $\|C_{A(r, R)}\|_{L^2 \to L^2} = 2/\kappa_1$ where
  $\kappa_1$ is the smallest positive root of $J_1(\kappa r) Y_0(\kappa R) - Y_1(\kappa r)
  J_0(\kappa R) = 0$.
* `Papers.«arxiv-2602.13734».thm_intro_main`:
  Theorem `thm:intro-main`, identifying $\|C_{A(r, R)}\|_{L^2 \to L^2} = 2/\sqrt{\mu_1^{ND}(r, R)}$
  with the first mixed Neumann–Dirichlet Laplacian eigenvalue $\mu_1^{ND}(r, R) = \kappa_1^2$ (both
  classical and weak on `TauCeti.mixedSubmodule`).
* `Papers.«arxiv-2602.13734».extremizerProfile`,
  `Papers.«arxiv-2602.13734».hasDerivAt_extremizerProfile`,
  `Papers.«arxiv-2602.13734».annulusCauchyOp_extremizer_eq`,
  `Papers.«arxiv-2602.13734».annulusCauchyOp_extremizer_attains_norm`:
  Remark `rem:extremizer-annulus` and the explicit norm-attaining Bessel extremizer
  $f(\rho e^{i\theta}) = -F'(\rho) e^{i\theta}$.
* `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_scale`,
  `Papers.«arxiv-2602.13734».tendsto_norm_annulusCauchyOp_nhdsGT_zero`:
  Remark `rem:graph-scaling`, establishing dilation scaling
  $\|C_{A(r, R)}\| = R \|C_{A(r/R, 1)}\|$ and the $r \to 0^+$ limit $2/j_{0,1}$.
* `Papers.«arxiv-2602.13734».norm_unitDiskCauchyOp`,
  `Papers.«arxiv-2602.13734».unitDiskFirstDirichletEigenvalue_eq`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_lt_unitDisk`:
  the Anderson–Hinkkanen disk theorem $\|C_{\mathbb{D}}\| = 2/j_{0,1}$, equality in the
  Introduction Proposition on $\mathbb{D}$, and strict monotonicity
  $\|C_{A(r, 1)}\| < \|C_{\mathbb{D}}\|$ for $0 < r < 1$.
* `Papers.«arxiv-2602.13734».nonvacuity_annulus_half_two`:
  joint intended-domain non-vacuity witness on $A(1/2, 2)$.

## Source correspondence

* `main.tex` (`arXiv:2602.13734`):
  - Introduction (`\label{thm:intro-main}` and unit-disk discussion): `thm_intro_main`,
    `norm_unitDiskCauchyOp`, `unitDiskFirstDirichletEigenvalue_eq`,
    `unitDisk_cauchyLowerBound_equality`.
  - Section 2 (`\label{thm:norm-annulus}`, `\label{rem:extremizer-annulus}`,
    `\label{rem:graph-scaling}`): `thm_norm_annulus`, `norm_annulusCauchyOp_characterization`,
    `extremizerProfile`, `hasDerivAt_extremizerProfile`, `annulusCauchyOp_extremizer_eq`,
    `annulusCauchyOp_extremizer_attains_norm`, `norm_annulusCauchyOp_scale`,
    `tendsto_norm_annulusCauchyOp_nhdsGT_zero`,
    `tendsto_norm_normalizedDirichletCauchyOp_nhdsGT_zero`.

## Formalization notes

* Proof of Theorem `thm:norm-annulus` (`main.tex:449`): for
  $f(\rho e^{i\theta}) = -F'(\rho) e^{i\theta}$ with $F(R) = 0$, Lemma `lem:mode-action` yields
  $(C_A f)(\rho e^{i\theta}) = -2 F(\rho)$ (not $+2 F(\rho)$); proved verbatim in
  `annulusCauchyOp_extremizer_eq`. The extremizer norm-attainment conclusion remains valid since
  $|-2 F| = 2 |F|$. See `Papers/arxiv-2602.13734/README.md`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2602_13734

/-! ### Theorem `thm:norm-annulus` and Theorem `thm:intro-main` -/

/-- **Theorem `thm:norm-annulus`**: For every $0 < r < R$, the exact $L^2(A(r, R)) \to L^2(A(r, R))$
operator norm of the Cauchy transform is $\|C_{A(r, R)}\| = 2 / \kappa_1$, where
$\kappa_1 = \text{kappaFirst } 1\, r\, R$ is the smallest positive root of
$J_1(\kappa r) Y_0(\kappa R) - Y_1(\kappa r) J_0(\kappa R) = 0$. -/
theorem thm_norm_annulus {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = 2 / kappaFirst 1 r R :=
  norm_annulusCauchyOp_eq_two_div_kappaFirst_one hr hR

/-- Full characterization accompanying Theorem `thm:norm-annulus`: exact norm identity together
with positivity, vanishing of the $m = 1$ Bessel determinant at $\kappa_1$, and minimality among
all positive roots. -/
theorem norm_annulusCauchyOp_characterization {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = 2 / kappaFirst 1 r R ∧
      0 < kappaFirst 1 r R ∧
      besselMixedDet 1 r R (kappaFirst 1 r R) = 0 ∧
      ∀ κ : ℝ, 0 < κ → besselMixedDet 1 r R κ = 0 → kappaFirst 1 r R ≤ κ :=
  ⟨thm_norm_annulus hr hR, kappaFirst_pos le_rfl hr hR, besselMixedDet_kappaFirst le_rfl hr hR,
    fun _ hκ h0 ↦ kappaFirst_le_of_besselMixedDet_eq_zero le_rfl hr hR hκ h0⟩

/-- **Theorem `thm:intro-main`**: For every $0 < r < R$,
$\|C_{A(r, R)}\|_{L^2 \to L^2} = 2 / \sqrt{\mu_1^{ND}(r, R)}$ with
$\mu_1^{ND}(r, R) = \kappa_1^2$, where $\mu_1^{ND}(r, R)$ is the first eigenvalue of the mixed
Neumann–Dirichlet Laplacian on $A(r, R)$ (attained both classically and weakly on
`TauCeti.mixedSubmodule`). -/
theorem thm_intro_main {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = 2 / Real.sqrt (firstMixedNDEigenvalue r R) ∧
      firstMixedNDEigenvalue r R = kappaFirst 1 r R ^ 2 ∧
      IsMixedNDEigenvalue r R (firstMixedNDEigenvalue r R) ∧
      IsWeakMixedNDEigenvalue r R (firstMixedNDEigenvalue r R) ∧
      ∀ μ : ℝ, IsWeakMixedNDEigenvalue r R μ → firstMixedNDEigenvalue r R ≤ μ := by
  have hμ : firstMixedNDEigenvalue r R = kappaFirst 1 r R ^ 2 :=
    firstMixedNDEigenvalue_eq_kappaFirst_sq hr hR
  have hκ : 0 < kappaFirst 1 r R := kappaFirst_pos le_rfl hr hR
  refine ⟨?_, hμ, hμ ▸ isMixedNDEigenvalue_kappaFirst_sq hr hR,
    hμ ▸ isWeakMixedNDEigenvalue_kappaFirst_sq hr hR, fun μ hμw ↦ ?_⟩
  · rw [thm_norm_annulus hr hR, hμ, Real.sqrt_sq hκ.le]
  · rw [hμ]; exact kappaFirst_sq_le_of_isWeakMixedNDEigenvalue hr hR hμw

/-! ### Explicit Bessel Extremizer (`rem:extremizer-annulus`) -/

/-- The explicit radial Bessel profile
$F(\rho) = c\,(Y_0(\kappa_1 R) J_0(\kappa_1 \rho) - J_0(\kappa_1 R) Y_0(\kappa_1 \rho))$
from Remark `rem:extremizer-annulus` (`main.tex:456`). -/
def extremizerProfile (r R c ρ : ℝ) : ℝ :=
  c * (Real.besselYInt 0 (kappaFirst 1 r R * R) * Real.besselJ 0 (kappaFirst 1 r R * ρ) -
    Real.besselJ 0 (kappaFirst 1 r R * R) * Real.besselYInt 0 (kappaFirst 1 r R * ρ))

/-- Unfolding formula for `extremizerProfile`. -/
lemma extremizerProfile_def (r R c ρ : ℝ) :
    extremizerProfile r R c ρ =
      c * (Real.besselYInt 0 (kappaFirst 1 r R * R) * Real.besselJ 0 (kappaFirst 1 r R * ρ) -
        Real.besselJ 0 (kappaFirst 1 r R * R) * Real.besselYInt 0 (kappaFirst 1 r R * ρ)) := by rfl

/-- Outer Dirichlet boundary condition $F(R) = 0$ for `extremizerProfile`. -/
@[simp]
theorem extremizerProfile_right (r R c : ℝ) : extremizerProfile r R c R = 0 := by
  rw [extremizerProfile_def]; ring

/-- Explicit derivative identity from Remark `rem:extremizer-annulus` (`main.tex:464–470`):
$F'(\rho) = c \kappa_1 (J_0(\kappa_1 R) Y_1(\kappa_1 \rho) - Y_0(\kappa_1 R) J_1(\kappa_1 \rho))$.
-/
theorem hasDerivAt_extremizerProfile {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (extremizerProfile r R c)
      (c * kappaFirst 1 r R *
        (Real.besselJ 0 (kappaFirst 1 r R * R) * Real.besselYInt 1 (kappaFirst 1 r R * ρ) -
          Real.besselYInt 0 (kappaFirst 1 r R * R) * Real.besselJ 1 (kappaFirst 1 r R * ρ))) ρ := by
  set κ := kappaFirst 1 r R
  have hκ : 0 < κ := kappaFirst_pos le_rfl hr hR
  have hκρ : 0 < κ * ρ := mul_pos hκ hρ
  have hlin : HasDerivAt (fun t : ℝ ↦ κ * t) κ ρ := by
    simpa using (hasDerivAt_id ρ).const_mul κ
  have hJ0 : HasDerivAt (fun x : ℝ ↦ Real.besselJ 0 x) (-Real.besselJ 1 (κ * ρ)) (κ * ρ) :=
    Real.hasDerivAt_besselJ_zero (κ * ρ)
  have hY0 : HasDerivAt (fun x : ℝ ↦ Real.besselYInt 0 x) (-Real.besselYInt 1 (κ * ρ)) (κ * ρ) :=
    Real.hasDerivAt_besselYInt_zero hκρ
  have hJ : HasDerivAt (fun t : ℝ ↦ Real.besselJ 0 (κ * t))
      ((-Real.besselJ 1 (κ * ρ)) * κ) ρ := hJ0.comp ρ hlin
  have hY : HasDerivAt (fun t : ℝ ↦ Real.besselYInt 0 (κ * t))
      ((-Real.besselYInt 1 (κ * ρ)) * κ) ρ := hY0.comp ρ hlin
  have hcomb := ((hJ.const_mul (Real.besselYInt 0 (κ * R))).sub
    (hY.const_mul (Real.besselJ 0 (κ * R)))).const_mul c
  refine hcomb.congr_deriv ?_
  ring

/-- Inner Neumann boundary condition $F'(r) = 0$ for `extremizerProfile`, directly from
`besselMixedDet 1 r R (kappaFirst 1 r R) = 0` (`main.tex:474–479`). -/
theorem hasDerivAt_extremizerProfile_left {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ) :
    HasDerivAt (extremizerProfile r R c) 0 r := by
  have h := hasDerivAt_extremizerProfile hr hR c hr
  have hdet := besselMixedDet_kappaFirst le_rfl hr hR
  rw [besselMixedDet_one] at hdet
  refine h.congr_deriv ?_
  have hsub : Real.besselJ 0 (kappaFirst 1 r R * R) * Real.besselYInt 1 (kappaFirst 1 r R * r) -
      Real.besselYInt 0 (kappaFirst 1 r R * R) * Real.besselJ 1 (kappaFirst 1 r R * r) = 0 := by
    linarith
  rw [hsub, mul_zero]

/-- Explicit nonzero constant $c_0 = -(Y_1(\kappa_1 r) Y_0(\kappa_1 R) + J_1(\kappa_1 r)
J_0(\kappa_1 R))$ ensuring `extremizerProfile r R c₀` is a strictly positive multiple of
`mixedBesselProfile 1 r (kappaFirst 1 r R)` on $[r, R)$. -/
private def extremizerScale (r R : ℝ) : ℝ :=
  -(Real.besselYInt 1 (kappaFirst 1 r R * r) * Real.besselYInt 0 (kappaFirst 1 r R * R) +
    Real.besselJ 1 (kappaFirst 1 r R * r) * Real.besselJ 0 (kappaFirst 1 r R * R))

private lemma extremizerProfile_eq_mul_mixedBesselProfile {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (ρ : ℝ) :
    extremizerProfile r R (extremizerScale r R) ρ =
      (Real.besselYInt 0 (kappaFirst 1 r R * R) ^ 2 +
          Real.besselJ 0 (kappaFirst 1 r R * R) ^ 2) *
        mixedBesselProfile 1 r (kappaFirst 1 r R) ρ := by
  set κ := kappaFirst 1 r R
  have hdet : Real.besselJ 1 (κ * r) * Real.besselYInt 0 (κ * R) =
      Real.besselYInt 1 (κ * r) * Real.besselJ 0 (κ * R) := by
    have h := besselMixedDet_kappaFirst le_rfl hr hR
    rw [besselMixedDet_one] at h
    linarith
  have hmix : mixedBesselProfile 1 r κ ρ =
      Real.besselJ 1 (κ * r) * Real.besselYInt 0 (κ * ρ) -
        Real.besselYInt 1 (κ * r) * Real.besselJ 0 (κ * ρ) := by
    rw [mixedBesselProfile_def]; simp
  rw [extremizerProfile_def, extremizerScale, hmix]
  linear_combination -(Real.besselYInt 0 (κ * R) * Real.besselYInt 0 (κ * ρ) +
    Real.besselJ 0 (κ * R) * Real.besselJ 0 (κ * ρ)) * hdet

private lemma besselY0_sq_add_besselJ0_sq_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.besselYInt 0 x ^ 2 + Real.besselJ 0 x ^ 2 := by
  have hw := Real.besselJ_add_one_mul_besselYInt_sub 0 hx
  have hne : Real.besselYInt 0 x ≠ 0 ∨ Real.besselJ 0 x ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hY, hJ⟩
    have hw' : (0 : ℝ) = 2 / (Real.pi * x) := by
      simpa [hY, hJ] using hw
    have hpos : 0 < 2 / (Real.pi * x) := by positivity
    linarith
  rcases hne with hY | hJ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hY) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hJ)

/-- Existence of $c \ne 0$ making `extremizerProfile r R c` strictly positive on $[r, R)$
(`main.tex:459`). -/
theorem exists_extremizerProfile_pos {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ ρ ∈ Ico r R, 0 < extremizerProfile r R c ρ := by
  have hκ : 0 < kappaFirst 1 r R := kappaFirst_pos le_rfl hr hR
  have hRpos : 0 < R := hr.trans hR
  have hsq : 0 < Real.besselYInt 0 (kappaFirst 1 r R * R) ^ 2 +
      Real.besselJ 0 (kappaFirst 1 r R * R) ^ 2 :=
    besselY0_sq_add_besselJ0_sq_pos (mul_pos hκ hRpos)
  refine ⟨extremizerScale r R, ?_, fun ρ hρ ↦ ?_⟩
  · intro hc0
    have hval := extremizerProfile_eq_mul_mixedBesselProfile hr hR r
    rw [hc0, extremizerProfile_def, zero_mul] at hval
    have hpos : 0 < (Real.besselYInt 0 (kappaFirst 1 r R * R) ^ 2 +
        Real.besselJ 0 (kappaFirst 1 r R * R) ^ 2) *
        mixedBesselProfile 1 r (kappaFirst 1 r R) r :=
      mul_pos hsq (mixedBesselProfile_kappaFirst_pos le_rfl hr hR ⟨le_rfl, hR⟩)
    linarith
  · rw [extremizerProfile_eq_mul_mixedBesselProfile hr hR ρ]
    exact mul_pos hsq (mixedBesselProfile_kappaFirst_pos le_rfl hr hR hρ)

private lemma continuousOn_deriv_extremizerProfile {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ) :
    ContinuousOn (deriv (extremizerProfile r R c)) (Icc r R) := by
  set κ := kappaFirst 1 r R
  have hκ : 0 < κ := kappaFirst_pos le_rfl hr hR
  have hY : ContinuousOn (fun ρ : ℝ ↦ Real.besselYInt 1 (κ * ρ)) (Icc r R) := fun ρ hρ ↦
    ((Real.contDiffAt_besselYInt 1 (mul_pos hκ (hr.trans_le hρ.1))).continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  have hJ : ContinuousOn (fun ρ : ℝ ↦ Real.besselJ 1 (κ * ρ)) (Icc r R) := by
    have hc : Continuous (fun x : ℝ ↦ Real.besselJ ((1 : ℤ) : ℝ) x) :=
      Real.continuous_besselJ_int 1
    exact ((by simpa using hc : Continuous (fun x : ℝ ↦ Real.besselJ 1 x)).comp
      (continuous_const.mul continuous_id)).continuousOn
  have hrhs : ContinuousOn
      (fun ρ : ℝ ↦ c * κ * (Real.besselJ 0 (κ * R) * Real.besselYInt 1 (κ * ρ) -
        Real.besselYInt 0 (κ * R) * Real.besselJ 1 (κ * ρ))) (Icc r R) :=
    continuousOn_const.mul ((continuousOn_const.mul hY).sub (continuousOn_const.mul hJ))
  exact hrhs.congr fun ρ hρ ↦ (hasDerivAt_extremizerProfile hr hR c (hr.trans_le hρ.1)).deriv

/-- Radial $L^2$ membership of $-F'(\rho)$ for the extremizer profile `extremizerProfile`. -/
theorem memLp_radial_neg_deriv_extremizer {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ) :
    MemLp (fun ρ : ℝ ↦ ((-(deriv (extremizerProfile r R c) ρ) : ℝ) : ℂ)) 2 (radialMeasure r R) := by
  have : IsFiniteMeasure (radialMeasure r R) := isFiniteMeasure_radialMeasure r R
  have hcont : ContinuousOn (fun ρ : ℝ ↦ ((-(deriv (extremizerProfile r R c) ρ) : ℝ) : ℂ))
      (Icc r R) :=
    Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_deriv_extremizerProfile hr hR c).neg (mapsTo_univ _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable
      (fun ρ : ℝ ↦ ((-(deriv (extremizerProfile r R c) ρ) : ℝ) : ℂ)) (radialMeasure r R) := by
    obtain ⟨g', hg', hfg⟩ := (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact ⟨g', hg', (ae_radialMeasure_iff hr.le).2 hfg⟩
  exact MemLp.of_bound hmeas M ((ae_radialMeasure_iff hr.le).2
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun ρ hρ ↦ hM ρ (Ioo_subset_Icc_self hρ))))

/-- Radial $L^2$ membership of $-2 F(\rho)$ for the extremizer profile `extremizerProfile`. -/
theorem memLp_radial_neg_two_extremizer {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ) :
    MemLp (fun ρ : ℝ ↦ (-2 : ℂ) * (extremizerProfile r R c ρ : ℂ)) 2 (radialMeasure r R) := by
  have : IsFiniteMeasure (radialMeasure r R) := isFiniteMeasure_radialMeasure r R
  have hcont : ContinuousOn (fun ρ : ℝ ↦ (-2 : ℂ) * (extremizerProfile r R c ρ : ℂ)) (Icc r R) := by
    have hF : ContinuousOn (extremizerProfile r R c) (Icc r R) := fun ρ hρ ↦
      (hasDerivAt_extremizerProfile hr hR c (hr.trans_le hρ.1)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp hF (mapsTo_univ _ _))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun ρ : ℝ ↦ (-2 : ℂ) * (extremizerProfile r R c ρ : ℂ))
      (radialMeasure r R) := by
    obtain ⟨g', hg', hfg⟩ := (hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    exact ⟨g', hg', (ae_radialMeasure_iff hr.le).2 hfg⟩
  exact MemLp.of_bound hmeas M ((ae_radialMeasure_iff hr.le).2
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun ρ hρ ↦ hM ρ (Ioo_subset_Icc_self hρ))))

/-- Exact action of $C_{A(r, R)}$ on the mode-1 extremizer $f(\rho e^{i\theta}) = -F'(\rho)
e^{i\theta}$: Lemma `lem:mode-action` yields $(C_A f)(\rho e^{i\theta}) = -2 F(\rho)$ (documenting
the sign correction to `main.tex:449`; see `Papers/arxiv-2602.13734/README.md`). -/
theorem annulusCauchyOp_extremizer_eq {r R : ℝ} (hr : 0 < r) (hR : r < R) (c : ℝ) :
    annulusCauchyOp r R
        (modeProfile r R hr hR 1
          ((memLp_radial_neg_deriv_extremizer hr hR c).toLp _)) =
      modeProfile r R hr hR 0
        ((memLp_radial_neg_two_extremizer hr hR c).toLp _) := by
  have hmem_g := memLp_radial_neg_deriv_extremizer hr hR c
  have hmem_F := memLp_radial_neg_two_extremizer hr hR c
  rw [annulusCauchyOp_modeProfile_pos hr hR (m := 1) le_rfl]
  simp only [Int.toNat_one]
  congr 1
  apply Lp.ext
  filter_upwards [hardyOpPos_apply_ae hr hR 1 (hmem_g.toLp _), hmem_F.coeFn_toLp,
    (ae_radialMeasure_iff hr.le).2 (ae_restrict_mem measurableSet_Ioo)] with ρ hT hF hρ
  rw [hT, hF, hardyFunPos_eq_intervalIntegral 1 _ hρ.2.le]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, sub_self, zpow_zero]
  have hcongr : ∫ t in ρ..R, (hmem_g.toLp _ : ℝ → ℂ) t =
      ∫ t in ρ..R, ((-(deriv (extremizerProfile r R c) t) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hρ.2.le, intervalIntegral.integral_of_le hρ.2.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hρ.1.le)
      ((ae_radialMeasure_iff hr.le).1 hmem_g.coeFn_toLp))
  rw [hcongr]
  have hint_real : IntervalIntegrable (fun t ↦ -(deriv (extremizerProfile r R c) t))
      volume ρ R :=
    ((continuousOn_deriv_extremizerProfile hr hR c).neg.mono
      (Icc_subset_Icc_left hρ.1.le)).intervalIntegrable_of_Icc hρ.2.le
  have hreal : ∫ t in ρ..R, -(deriv (extremizerProfile r R c) t) =
      extremizerProfile r R c ρ := by
    have hderiv : ∀ t ∈ uIcc ρ R,
        HasDerivAt (fun s ↦ -extremizerProfile r R c s)
          (-(deriv (extremizerProfile r R c) t)) t := fun t ht ↦ by
      rw [uIcc_of_le hρ.2.le] at ht
      have hhd := hasDerivAt_extremizerProfile hr hR c (hr.trans (hρ.1.trans_le ht.1))
      rw [hhd.deriv]
      exact hhd.neg
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_real
    rw [extremizerProfile_right] at hres
    linarith
  have hcast := Complex.ofRealCLM.intervalIntegral_comp_comm hint_real
  simp only [Complex.ofRealCLM_apply] at hcast
  rw [hcast, hreal]

/-- **Remark `rem:extremizer-annulus`**: For the strictly positive radial eigenfunction
$F(\rho) = c (Y_0(\kappa_1 R) J_0(\kappa_1 \rho) - J_0(\kappa_1 R) Y_0(\kappa_1 \rho))$,
the mode-1 function $f(\rho e^{i\theta}) = -F'(\rho) e^{i\theta}$ is nonzero in $L^2(A(r, R))$
and attains the sharp operator norm $\|C_{A(r, R)} f\| = \|C_{A(r, R)}\| \|f\|$. -/
theorem annulusCauchyOp_extremizer_attains_norm {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ ρ ∈ Ico r R, 0 < extremizerProfile r R c ρ) ∧
      let f := modeProfile r R hr hR 1 ((memLp_radial_neg_deriv_extremizer hr hR c).toLp _)
      f ≠ 0 ∧ ‖annulusCauchyOp r R f‖ = ‖annulusCauchyOp r R‖ * ‖f‖ := by
  obtain ⟨c, hc, hpos⟩ := exists_extremizerProfile_pos hr hR
  refine ⟨c, hc, hpos, ?_⟩
  set g : RadialL2 r R := (memLp_radial_neg_deriv_extremizer hr hR c).toLp _
  set h : RadialL2 r R := (memLp_radial_neg_two_extremizer hr hR c).toLp _
  set f : AnnulusL2 r R := modeProfile r R hr hR 1 g
  set κ := kappaFirst 1 r R
  have hκ : 0 < κ := kappaFirst_pos le_rfl hr hR
  have hscale : ∃ α : ℝ, α ≠ 0 ∧ ∀ ρ, extremizerProfile r R c ρ =
      α * mixedBesselProfile 1 r κ ρ := by
    have hrel := extremizerProfile_eq_mul_mixedBesselProfile hr hR
    set s := extremizerScale r R
    have hs : s ≠ 0 := by
      intro hs0
      have hval := hrel r
      rw [hs0, extremizerProfile_def, zero_mul] at hval
      have hpos' := mul_pos (besselY0_sq_add_besselJ0_sq_pos (mul_pos hκ (hr.trans hR)))
        (mixedBesselProfile_kappaFirst_pos le_rfl hr hR ⟨le_rfl, hR⟩)
      linarith
    refine ⟨c / s * (Real.besselYInt 0 (κ * R) ^ 2 + Real.besselJ 0 (κ * R) ^ 2), ?_, fun ρ ↦ ?_⟩
    · exact mul_ne_zero (div_ne_zero hc hs)
        (besselY0_sq_add_besselJ0_sq_pos (mul_pos hκ (hr.trans hR))).ne'
    · have heq_c : extremizerProfile r R c ρ = (c / s) * extremizerProfile r R s ρ := by
        simp only [extremizerProfile_def]; field_simp [hs]
      rw [heq_c, hrel ρ]; ring
  obtain ⟨α, hα, hF_eq⟩ := hscale
  have hfun : extremizerProfile r R c = fun t ↦ α * mixedBesselProfile 1 r κ t := funext hF_eq
  have hsl := isSturmLiouvilleSolOn_mixedBesselProfile (R := R) le_rfl hr hκ
  have hibp : ∫ ρ in Ioo r R, (deriv (extremizerProfile r R c) ρ) ^ 2 * ρ =
      κ ^ 2 * ∫ ρ in Ioo r R, (extremizerProfile r R c ρ) ^ 2 * ρ := by
    have hcontF : ContinuousOn (extremizerProfile r R c) (Icc r R) := fun ρ hρ ↦
      (hasDerivAt_extremizerProfile hr hR c (hr.trans_le hρ.1)).continuousAt.continuousWithinAt
    have hcontF' : ContinuousOn (deriv (extremizerProfile r R c)) (Icc r R) :=
      continuousOn_deriv_extremizerProfile hr hR c
    have hprod_deriv : ∀ t ∈ Ioo r R,
        HasDerivAt (fun s ↦ s * deriv (extremizerProfile r R c) s * extremizerProfile r R c s)
          (deriv (extremizerProfile r R c) t ^ 2 * t -
            κ ^ 2 * extremizerProfile r R c t ^ 2 * t) t := fun t ht ↦ by
      have h1w := hsl.hasDerivWithinAt_right (Ioo_subset_Icc_self ht)
      have h1_base : HasDerivAt (fun s ↦ s * deriv (mixedBesselProfile 1 r κ) s)
          (-(κ ^ 2 * t * mixedBesselProfile 1 r κ t)) t := by
        have hnhds : Icc r R ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
        simpa only [Nat.mul_one, Nat.reduceSub, pow_one] using h1w.hasDerivAt hnhds
      have h1 : HasDerivAt (fun s ↦ s * deriv (extremizerProfile r R c) s)
          (-(κ ^ 2 * t * extremizerProfile r R c t)) t := by
        have hcongr_f : (fun s ↦ s * deriv (extremizerProfile r R c) s) =
            fun s ↦ α * (s * deriv (mixedBesselProfile 1 r κ) s) := by
          ext s; rw [hfun, deriv_const_mul_field]; ring
        rw [hcongr_f]
        refine (h1_base.const_mul α).congr_deriv ?_
        rw [hF_eq t]; ring
      have h2 := hasDerivAt_extremizerProfile hr hR c (hr.trans ht.1)
      have h2' : HasDerivAt (extremizerProfile r R c) (deriv (extremizerProfile r R c) t) t := by
        rw [h2.deriv]; exact h2
      refine (h1.mul h2').congr_deriv ?_; ring
    have hcont_prod : ContinuousOn
        (fun s ↦ s * deriv (extremizerProfile r R c) s * extremizerProfile r R c s) (Icc r R) :=
      (continuousOn_id.mul hcontF').mul hcontF
    have hint_rhs : IntervalIntegrable
        (fun t ↦ deriv (extremizerProfile r R c) t ^ 2 * t -
          κ ^ 2 * extremizerProfile r R c t ^ 2 * t) volume r R :=
      (((hcontF'.pow 2).mul continuousOn_id).sub
        ((continuousOn_const.mul (hcontF.pow 2)).mul continuousOn_id)).intervalIntegrable_of_Icc
        hR.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcont_prod
      hprod_deriv hint_rhs
    have hR_zero : R * deriv (extremizerProfile r R c) R * extremizerProfile r R c R = 0 := by
      rw [extremizerProfile_right, mul_zero]
    have hr_zero : r * deriv (extremizerProfile r R c) r * extremizerProfile r R c r = 0 := by
      rw [(hasDerivAt_extremizerProfile_left hr hR c).deriv]; ring
    rw [hR_zero, hr_zero, sub_self, intervalIntegral.integral_of_le hR.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hftc
    have hint1 : IntegrableOn (fun t ↦ deriv (extremizerProfile r R c) t ^ 2 * t) (Ioo r R) :=
      ((hcontF'.pow 2).mul continuousOn_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun t ↦ κ ^ 2 * extremizerProfile r R c t ^ 2 * t) (Ioo r R) :=
      ((continuousOn_const.mul (hcontF.pow 2)).mul continuousOn_id).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [integral_sub hint1 hint2] at hftc
    have hpull : ∫ t in Ioo r R, κ ^ 2 * extremizerProfile r R c t ^ 2 * t =
        κ ^ 2 * ∫ t in Ioo r R, extremizerProfile r R c t ^ 2 * t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    linarith
  have hnorm_g : ‖g‖ ^ 2 = ∫ ρ in Ioo r R, deriv (extremizerProfile r R c) ρ ^ 2 * ρ := by
    rw [norm_sq_radialL2_eq hr.le]
    refine integral_congr_ae ?_
    filter_upwards [(ae_radialMeasure_iff hr.le).1
      (memLp_radial_neg_deriv_extremizer hr hR c).coeFn_toLp] with ρ hρ
    rw [hρ, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
  have hnorm_h : ‖h‖ ^ 2 = 4 * ∫ ρ in Ioo r R, extremizerProfile r R c ρ ^ 2 * ρ := by
    rw [norm_sq_radialL2_eq hr.le, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(ae_radialMeasure_iff hr.le).1
      (memLp_radial_neg_two_extremizer hr hR c).coeFn_toLp] with ρ hρ
    rw [hρ, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hF_int_pos : 0 < ∫ ρ in Ioo r R, extremizerProfile r R c ρ ^ 2 * ρ := by
    have hcont : ContinuousOn (fun ρ ↦ extremizerProfile r R c ρ ^ 2 * ρ) (Icc r R) := by
      have hF : ContinuousOn (extremizerProfile r R c) (Icc r R) := fun ρ hρ ↦
        (hasDerivAt_extremizerProfile hr hR c (hr.trans_le hρ.1)).continuousAt.continuousWithinAt
      exact (hF.pow 2).mul continuousOn_id
    have hint : IntegrableOn (fun ρ ↦ extremizerProfile r R c ρ ^ 2 * ρ) (Ioo r R) :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpos_all : ∀ ρ ∈ Ioo r R, 0 < extremizerProfile r R c ρ ^ 2 * ρ := fun ρ hρ ↦
      mul_pos (sq_pos_of_pos (hpos ρ ⟨hρ.1.le, hρ.2⟩)) (hr.trans hρ.1)
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun ρ hρ ↦ (hpos_all ρ hρ).le))
      hint).2 (by
        have hsub : Ioo r R ⊆ Function.support (fun ρ ↦ extremizerProfile r R c ρ ^ 2 * ρ) ∩
            Ioo r R := fun ρ hρ ↦ ⟨(hpos_all ρ hρ).ne', hρ⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hR))
          (measure_mono hsub))
  have hg_pos : 0 < ‖g‖ := by
    have hsq_pos : 0 < ‖g‖ ^ 2 := by rw [hnorm_g, hibp]; exact mul_pos (sq_pos_of_pos hκ) hF_int_pos
    nlinarith [norm_nonneg g]
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hnf : ‖f‖ = 0 := by rw [hf0, norm_zero]
    have h2 := norm_modeProfile hr hR 1 g
    rw [hnf] at h2
    have hpos_f : 0 < Real.sqrt (2 * Real.pi) * ‖g‖ :=
      mul_pos (Real.sqrt_pos.2 (by positivity)) hg_pos
    linarith
  refine ⟨hf_ne, ?_⟩
  have hact : annulusCauchyOp r R f = modeProfile r R hr hR 0 h :=
    annulusCauchyOp_extremizer_eq hr hR c
  rw [hact, thm_norm_annulus hr hR, norm_modeProfile hr hR 0 h, norm_modeProfile hr hR 1 g]
  have hrel : ‖h‖ = 2 / κ * ‖g‖ := by
    have hsq : ‖h‖ ^ 2 = (2 / κ * ‖g‖) ^ 2 := by
      rw [hnorm_h, mul_pow, hnorm_g, hibp]
      field_simp [hκ.ne']
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg h),
      Real.sqrt_sq (mul_nonneg (div_nonneg zero_le_two hκ.le) (norm_nonneg g))] at h1
  rw [hrel]; ring

/-! ### Scaling and Limiting Unit-Disk Theorem (`rem:graph-scaling`, Anderson–Hinkkanen) -/

/-- **Remark `rem:graph-scaling` (scaling)**: For every $0 < r < R$,
$\|C_{A(r, R)}\| = R \|C_{A(r/R, 1)}\|$ and $\kappa_{1,1}(r, R) = \kappa_{1,1}(r/R, 1) / R$. -/
theorem norm_annulusCauchyOp_scale {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = R * ‖annulusCauchyOp (r / R) 1‖ ∧
      kappaFirst 1 r R = kappaFirst 1 (r / R) 1 / R := by
  have hRpos : 0 < R := hr.trans hR
  have hrR : 0 < r / R := div_pos hr hRpos
  have hrR1 : r / R < 1 := (div_lt_one hRpos).2 hR
  have hκ := kappaFirst_scale le_rfl hr hR
  refine ⟨?_, hκ⟩
  rw [thm_norm_annulus hr hR, thm_norm_annulus hrR hrR1, hκ]
  field_simp [hRpos.ne', (kappaFirst_pos le_rfl hrR hrR1).ne']

/-- **Remark `rem:graph-scaling` (disk limit)**: As $r \to 0^+$,
$\|C_{A(r, 1)}\|_{L^2 \to L^2} \to 2 / j_{0,1}$. -/
theorem tendsto_norm_annulusCauchyOp_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ ‖annulusCauchyOp r 1‖) (𝓝[>] 0) (𝓝 (2 / Real.besselJNatZero 0 1)) := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hlim : Tendsto (fun r : ℝ ↦ 2 / kappaFirst 1 r 1) (𝓝[>] 0)
      (𝓝 (2 / Real.besselJNatZero 0 1)) :=
    tendsto_const_nhds.div tendsto_kappaFirst_one_nhdsGT_zero hjpos.ne'
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (thm_norm_annulus hr.1 hr.2).symm

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ as `Opens ℂ`. -/
abbrev openUnitDiskOpens : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The bounded planar Cauchy transform $C_{\mathbb{D}} : L^2(\mathbb{D}) \to L^2(\mathbb{D})$. -/
def unitDiskCauchyOp : DomainL2 (Metric.ball 0 1) →L[ℂ] DomainL2 (Metric.ball 0 1) :=
  cauchyTransformL2 (Metric.ball 0 1) Metric.isOpen_ball.measurableSet Metric.isBounded_ball

/-- Unfolding formula for `unitDiskCauchyOp`. -/
lemma unitDiskCauchyOp_def :
    unitDiskCauchyOp =
      cauchyTransformL2 (Metric.ball 0 1) Metric.isOpen_ball.measurableSet
        Metric.isBounded_ball := by rfl

private lemma opensToEuclidean_openUnitDisk :
    opensToEuclidean openUnitDiskOpens = TauCeti.PDE.openUnitDisk := by
  ext p
  change p ∈ opensToEuclidean openUnitDiskOpens ↔ p ∈ TauCeti.PDE.openUnitDisk
  rw [mem_opensToEuclidean, TauCeti.PDE.mem_openUnitDisk]
  simp only [openUnitDiskOpens, Opens.mem_mk, Metric.mem_ball, dist_zero_right,
    complexToEuclidean.symm.norm_map]

private lemma unitDiskFirstDirichletEigenvalue_le :
    domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball ≤
      Real.besselJNatZero 0 1 ^ 2 := by
  have h := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded
    (isBounded_opensToEuclidean (Ω := openUnitDiskOpens) Metric.isBounded_ball)
  rw [domainFirstDirichletEigenvalue_eq openUnitDiskOpens Metric.isBounded_ball
    h.choose h.choose_spec]
  have heig : TauCeti.PDE.IsDirichletEigenvalue volume (opensToEuclidean openUnitDiskOpens)
      (fun _ ↦ 1) 0 0 (Real.besselJNatZero 0 1 ^ 2) := by
    rw [opensToEuclidean_openUnitDisk]
    exact TauCeti.PDE.isDirichletEigenvalue_laplacian_openUnitDisk 0 le_rfl
  rw [TauCeti.PDE.isDirichletEigenvalue_iff] at heig
  obtain ⟨u, hu_ne, hu_eq⟩ := heig
  have hval_ne : TauCeti.W1p.value (u : TauCeti.W1p volume (opensToEuclidean openUnitDiskOpens) 2) ≠
      0 := by
    intro h0
    have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume (opensToEuclidean openUnitDiskOpens) 2) =
        0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    exact hu_ne (Subtype.ext (TauCeti.W1p.ext_value (h0.trans hval0.symm)))
  have hle := TauCeti.PDE.firstDirichletEigenvalue_mul_norm_value_sq_le h.choose h.choose_spec
    (fun v w ↦ by rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner,
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_comm]) u
  have heq : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (u : TauCeti.W1p volume (opensToEuclidean openUnitDiskOpens) 2)
      (u : TauCeti.W1p volume (opensToEuclidean openUnitDiskOpens) 2) =
      Real.besselJNatZero 0 1 ^ 2 *
        ‖TauCeti.W1p.value
          (u : TauCeti.W1p volume (opensToEuclidean openUnitDiskOpens) 2)‖ ^ 2 := by
    rw [hu_eq u, real_inner_self_eq_norm_sq]
  rw [heq] at hle
  exact le_of_mul_le_mul_right hle (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hval_ne))

private lemma norm_unitDiskCauchyOp_le :
    ‖unitDiskCauchyOp‖ ≤ 2 / Real.besselJNatZero 0 1 := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  let D : Set ℂ := Metric.ball 0 1
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hcut_mem : ∀ r : ℝ, MemLp ((Complex.openAnnulus r 1).indicator f) 2 (volume.restrict D) :=
    fun r ↦ (Lp.memLp f).indicator
      (Complex.isOpen_openAnnulus r 1).measurableSet.nullMeasurableSet
  have hsub_D : ∀ {r : ℝ}, 0 < r → Complex.openAnnulus r 1 ⊆ D := fun hr z hz ↦ by
    simpa [D, Metric.mem_ball, dist_zero_right] using hz.2
  have hnorm_ann_le : ∀ {δ r : ℝ}, 0 < r → r ≤ δ → δ < 1 →
      ∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp ((hcut_mem r).toLp _)) z‖ ^ 2 ≤
        (2 / Real.besselJNatZero 0 1 * ‖f‖) ^ 2 := by
    intro δ r hr hrδ hδ1
    have hr1 : r < 1 := hrδ.trans_lt hδ1
    have hgr_mem : MemLp (f : ℂ → ℂ) 2 (volume.restrict (Complex.openAnnulus r 1)) :=
      (Lp.memLp f).mono_measure (Measure.restrict_mono (hsub_D hr) le_rfl)
    set gr : AnnulusL2 r 1 := hgr_mem.toLp f
    have hgr_norm : ‖gr‖ ≤ ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub_D hr) le_rfl))
    have hae_eq : ∀ᵐ z ∂volume.restrict (Complex.openAnnulus r 1),
        (unitDiskCauchyOp ((hcut_mem r).toLp _)) z = (annulusCauchyOp r 1 gr) z := by
      have h1 := ae_restrict_of_ae_restrict_of_subset (hsub_D hr)
        (cauchyTransformL2_toLp_apply_ae hDm Metric.isBounded_ball (hcut_mem r))
      have h2 := cauchyTransformL2_toLp_apply_ae (Complex.isOpen_openAnnulus r 1).measurableSet
        (Complex.isBounded_openAnnulus r 1) hgr_mem
      filter_upwards [h1, h2] with z hz1 hz2
      rw [unitDiskCauchyOp_def, hz1, annulusCauchyOp_def, hz2]
      refine congrFun (TauCeti.cauchyTransform_congr_ae (F := ℂ) ?_) z
      filter_upwards with w
      by_cases hw : w ∈ Complex.openAnnulus r 1
      · simp [hw, hsub_D hr hw]
      · simp [hw]
    have hsub_ann : Complex.openAnnulus δ 1 ⊆ Complex.openAnnulus r 1 := fun z hz ↦
      ⟨hrδ.trans_lt hz.1, hz.2⟩
    have hsq_r : ∫ z in Complex.openAnnulus r 1, ‖(annulusCauchyOp r 1 gr) z‖ ^ 2 =
        ‖annulusCauchyOp r 1 gr‖ ^ 2 := by
      have h := L2.inner_def (𝕜 := ℂ) (annulusCauchyOp r 1 gr) (annulusCauchyOp r 1 gr)
      rw [inner_self_eq_norm_sq_to_K] at h
      have hre : ‖annulusCauchyOp r 1 gr‖ ^ 2 =
          (∫ z in Complex.openAnnulus r 1,
            ⟪(annulusCauchyOp r 1 gr) z, (annulusCauchyOp r 1 gr) z⟫_ℂ).re := by
        simpa [← Complex.ofReal_pow] using congrArg Complex.re h
      rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        (L2.integrable_inner _ _)]
      refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).symm
      simp [← Complex.ofReal_pow]
    have hle1 : ∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp ((hcut_mem r).toLp _)) z‖ ^ 2 ≤
        ∫ z in Complex.openAnnulus r 1, ‖(annulusCauchyOp r 1 gr) z‖ ^ 2 := by
      rw [integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub_ann hae_eq).mono
        fun z hz ↦ by rw [hz])]
      exact setIntegral_mono_set (Lp.memLp (annulusCauchyOp r 1 gr)).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) hsub_ann.eventuallySubset
    have hle2 : ‖annulusCauchyOp r 1 gr‖ ≤ 2 / Real.besselJNatZero 0 1 * ‖f‖ := by
      calc ‖annulusCauchyOp r 1 gr‖
          ≤ ‖annulusCauchyOp r 1‖ * ‖gr‖ := ContinuousLinearMap.le_opNorm _ _
        _ = 2 / kappaFirst 1 r 1 * ‖gr‖ := by rw [thm_norm_annulus hr hr1]
        _ ≤ 2 / Real.besselJNatZero 0 1 * ‖f‖ := by
            have hk := besselJNatZero_lt_kappaFirst_one hr hr1
            exact mul_le_mul (div_le_div_of_nonneg_left zero_le_two hjpos hk.le) hgr_norm
              (norm_nonneg _) (by positivity)
    calc ∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp ((hcut_mem r).toLp _)) z‖ ^ 2
        ≤ ‖annulusCauchyOp r 1 gr‖ ^ 2 := hle1.trans_eq hsq_r
      _ ≤ (2 / Real.besselJNatZero 0 1 * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle2 2
  have hnorm_sq_domain : ∀ h : DomainL2 D, ‖h‖ ^ 2 = ∫ z in D, ‖h z‖ ^ 2 := fun h ↦ by
    have hi := L2.inner_def (𝕜 := ℂ) h h
    rw [inner_self_eq_norm_sq_to_K] at hi
    have hre : ‖h‖ ^ 2 = (∫ z in D, ⟪h z, h z⟫_ℂ).re := by
      simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
    rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
      (L2.integrable_inner h h)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [← Complex.ofReal_pow]
  have hae_ne_zero : ∀ᵐ z : ℂ ∂volume.restrict D, z ≠ 0 := by
    have h0 : volume ({0} : Set ℂ) = 0 := measure_singleton 0
    have h0' : volume.restrict D ({0} : Set ℂ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using h0'
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp f) z‖ ^ 2 ≤
        (2 / Real.besselJNatZero 0 1 * ‖f‖) ^ 2 := by
    intro δ hδ hδ1
    set seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
    have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos hδ (by positivity)
    have hseq_le : ∀ n, seq n ≤ δ := fun n ↦ div_le_self hδ.le (by linarith)
    have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hf_conv : Tendsto (fun n ↦ (hcut_mem (seq n)).toLp _) atTop (𝓝 f) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun n ↦ ‖(hcut_mem (seq n)).toLp _ - f‖ ^ 2) atTop (𝓝 0) := by
        have hpt_eq : ∀ n, ‖(hcut_mem (seq n)).toLp _ - f‖ ^ 2 =
            ∫ z in D, (Metric.closedBall (0 : ℂ) (seq n)).indicator
              (fun w ↦ ‖f w‖ ^ 2) z := fun n ↦ by
          rw [hnorm_sq_domain]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ((hcut_mem (seq n)).toLp _) f,
            (hcut_mem (seq n)).coeFn_toLp, ae_restrict_mem hDm] with z hsub hto hzD
          rw [hsub, Pi.sub_apply, hto]
          have hz1 : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hzD
          by_cases hzr : ‖z‖ ≤ seq n
          · have hnot : z ∉ Complex.openAnnulus (seq n) 1 := fun h ↦ not_lt.2 hzr h.1
            have hmem : z ∈ Metric.closedBall (0 : ℂ) (seq n) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hzr
            simp [hnot, hmem]
          · have hmem : z ∈ Complex.openAnnulus (seq n) 1 := ⟨lt_of_not_ge hzr, hz1⟩
            have hnot : z ∉ Metric.closedBall (0 : ℂ) (seq n) := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hzr
            simp [hmem, hnot]
        simp_rw [hpt_eq]
        have hzero : (0 : ℝ) = ∫ _ in D, (0 : ℝ) := by simp
        rw [hzero]
        refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖ ^ 2) ?_
          (Lp.memLp f).norm.integrable_sq ?_ ?_
        · intro n
          exact ((Lp.memLp f).norm.aestronglyMeasurable.pow 2).indicator
            Metric.isClosed_closedBall.measurableSet
        · intro n
          filter_upwards with z
          rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)]
          exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) z
        · filter_upwards [hae_ne_zero] with z hz
          have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hseq_tendsto.eventually (gt_mem_nhds hzpos)] with n hn
          have hnot : z ∉ Metric.closedBall (0 : ℂ) (seq n) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using not_le.2 hn
          simp [hnot]
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
      simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
      exact hsqrt
    have hCf_conv : Tendsto (fun n ↦ unitDiskCauchyOp ((hcut_mem (seq n)).toLp _))
        atTop (𝓝 (unitDiskCauchyOp f)) :=
      (unitDiskCauchyOp.continuous.tendsto f).comp hf_conv
    have hsub_δ : Complex.openAnnulus δ 1 ⊆ D := hsub_D hδ
    let restr : DomainL2 D → ℝ := fun h ↦
      Real.sqrt (∫ z in Complex.openAnnulus δ 1, ‖h z‖ ^ 2)
    have hrestr_cont : Continuous restr := by
      have hnorm_restr : ∀ h : DomainL2 D,
          restr h = ‖((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_δ le_rfl)).toLp h‖ := by
        intro h
        set hδLp : AnnulusL2 δ 1 :=
          ((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_δ le_rfl)).toLp h
        have hsq : ‖hδLp‖ ^ 2 = ∫ z in Complex.openAnnulus δ 1, ‖h z‖ ^ 2 := by
          have hi := L2.inner_def (𝕜 := ℂ) hδLp hδLp
          rw [inner_self_eq_norm_sq_to_K] at hi
          have hre : ‖hδLp‖ ^ 2 =
              (∫ z in Complex.openAnnulus δ 1, ⟪hδLp z, hδLp z⟫_ℂ).re := by
            simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
          rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
            (L2.integrable_inner hδLp hδLp)]
          refine integral_congr_ae ?_
          filter_upwards [((Lp.memLp h).mono_measure
            (Measure.restrict_mono hsub_δ le_rfl)).coeFn_toLp] with z hz
          have hz' : hδLp z = h z := hz
          rw [hz']
          simp [← Complex.ofReal_pow]
        change Real.sqrt (∫ z in Complex.openAnnulus δ 1, ‖h z‖ ^ 2) = ‖hδLp‖
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      refine Metric.continuous_iff.2 fun h ε hε ↦ ⟨ε, hε, fun h' hh' ↦ ?_⟩
      rw [Real.dist_eq, hnorm_restr h', hnorm_restr h]
      set R₁ : AnnulusL2 δ 1 :=
        ((Lp.memLp h').mono_measure (Measure.restrict_mono hsub_δ le_rfl)).toLp h'
      set R₂ : AnnulusL2 δ 1 :=
        ((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_δ le_rfl)).toLp h
      have hdiff : ‖R₁ - R₂‖ ≤ ‖h' - h‖ := by
        have hsub_ae : ⇑(R₁ - R₂) =ᵐ[volume.restrict (Complex.openAnnulus δ 1)] ⇑(h' - h) := by
          filter_upwards [Lp.coeFn_sub R₁ R₂,
            ((Lp.memLp h').mono_measure (Measure.restrict_mono hsub_δ le_rfl)).coeFn_toLp,
            ((Lp.memLp h).mono_measure (Measure.restrict_mono hsub_δ le_rfl)).coeFn_toLp,
            ae_restrict_of_ae_restrict_of_subset hsub_δ (Lp.coeFn_sub h' h)] with z h1 h2 h3 h4
          have h2' : R₁ z = h' z := h2
          have h3' : R₂ z = h z := h3
          rw [h1, Pi.sub_apply, h2', h3', h4, Pi.sub_apply]
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsub_ae]
        exact ENNReal.toReal_mono (Lp.memLp (h' - h)).eLpNorm_lt_top.ne
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_δ le_rfl))
      exact (abs_norm_sub_norm_le R₁ R₂).trans_lt
        (hdiff.trans_lt (by simpa [dist_eq_norm] using hh'))
    have hlim_rhs : ∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp f) z‖ ^ 2 =
        restr (unitDiskCauchyOp f) ^ 2 := by
      simp only [restr, Real.sq_sqrt (setIntegral_nonneg
        (Complex.isOpen_openAnnulus δ 1).measurableSet fun _ _ ↦ sq_nonneg _)]
    have hlim : Tendsto (fun n ↦ ∫ z in Complex.openAnnulus δ 1,
        ‖(unitDiskCauchyOp ((hcut_mem (seq n)).toLp _)) z‖ ^ 2) atTop
        (𝓝 (∫ z in Complex.openAnnulus δ 1, ‖(unitDiskCauchyOp f) z‖ ^ 2)) := by
      rw [hlim_rhs]
      have hsq_tend := ((continuous_pow 2).tendsto _).comp
        ((hrestr_cont.tendsto _).comp hCf_conv)
      refine hsq_tend.congr fun n ↦ ?_
      simp only [Function.comp_def, restr,
        Real.sq_sqrt (setIntegral_nonneg (Complex.isOpen_openAnnulus δ 1).measurableSet
          fun _ _ ↦ sq_nonneg _)]
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
      hnorm_ann_le (hseq_pos n) (hseq_le n) hδ1)
  set δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hδseq_pos : ∀ n, 0 < δseq n := fun n ↦ div_pos zero_lt_one (by positivity)
  have hδseq_lt : ∀ n, δseq n < 1 := fun n ↦ by
    rw [div_lt_one (by positivity)]; linarith
  have hδseq_tendsto : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hfinal_tend : Tendsto (fun n ↦ ∫ z in Complex.openAnnulus (δseq n) 1,
      ‖(unitDiskCauchyOp f) z‖ ^ 2) atTop (𝓝 (‖unitDiskCauchyOp f‖ ^ 2)) := by
    rw [hnorm_sq_domain]
    have hrew : ∀ n, ∫ z in Complex.openAnnulus (δseq n) 1, ‖(unitDiskCauchyOp f) z‖ ^ 2 =
        ∫ z in D, (Complex.openAnnulus (δseq n) 1).indicator
          (fun w ↦ ‖(unitDiskCauchyOp f) w‖ ^ 2) z := fun n ↦ by
      rw [setIntegral_indicator (Complex.isOpen_openAnnulus (δseq n) 1).measurableSet,
        inter_eq_right.2 (hsub_D (hδseq_pos n))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖(unitDiskCauchyOp f) z‖ ^ 2) ?_
      (Lp.memLp (unitDiskCauchyOp f)).norm.integrable_sq ?_ ?_
    · intro n
      exact ((Lp.memLp (unitDiskCauchyOp f)).norm.aestronglyMeasurable.pow 2).indicator
        (Complex.isOpen_openAnnulus (δseq n) 1).measurableSet
    · intro n
      filter_upwards with z
      rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) z)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) z
    · filter_upwards [hae_ne_zero, ae_restrict_mem hDm] with z hz hzD
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
      have hz1 : ‖z‖ < 1 := by simpa [D, Metric.mem_ball, dist_zero_right] using hzD
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδseq_tendsto.eventually (gt_mem_nhds hzpos)] with n hn
      have hmem : z ∈ Complex.openAnnulus (δseq n) 1 := ⟨hn, hz1⟩
      simp [hmem]
  have hsq_le : ‖unitDiskCauchyOp f‖ ^ 2 ≤ (2 / Real.besselJNatZero 0 1 * ‖f‖) ^ 2 :=
    le_of_tendsto hfinal_tend (Eventually.of_forall fun n ↦
      hδ_bound (δseq n) (hδseq_pos n) (hδseq_lt n))
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

/-- **Anderson–Hinkkanen Theorem** (`main.tex:116–128, 536–540`): The exact $L^2(\mathbb{D}) \to
L^2(\mathbb{D})$ operator norm of the Cauchy transform on the unit disk is $2 / j_{0,1}$. -/
theorem norm_unitDiskCauchyOp :
    ‖unitDiskCauchyOp‖ = 2 / Real.besselJNatZero 0 1 := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hlow := cauchyTransformL2_norm_ge_two_div_sqrt openUnitDiskOpens Metric.isBounded_ball
    ⟨0, by simp [Metric.mem_ball]⟩
  have hlam_pos := domainFirstDirichletEigenvalue_pos openUnitDiskOpens Metric.isBounded_ball
    ⟨0, by simp [Metric.mem_ball]⟩
  have hge : 2 / Real.besselJNatZero 0 1 ≤ ‖unitDiskCauchyOp‖ := by
    have hsqrt : Real.sqrt (domainFirstDirichletEigenvalue openUnitDiskOpens
        Metric.isBounded_ball) ≤ Real.besselJNatZero 0 1 := by
      rw [← Real.sqrt_sq hjpos.le]
      exact Real.sqrt_le_sqrt unitDiskFirstDirichletEigenvalue_le
    exact (div_le_div_of_nonneg_left zero_le_two (Real.sqrt_pos.2 hlam_pos) hsqrt).trans hlow
  exact le_antisymm norm_unitDiskCauchyOp_le hge

/-- The first Dirichlet eigenvalue of $-\Delta$ on the open unit disk is $\lambda_1(\mathbb{D}) =
j_{0,1}^2$ (`main.tex:124`). -/
theorem unitDiskFirstDirichletEigenvalue_eq :
    domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball =
      Real.besselJNatZero 0 1 ^ 2 := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hlow : (domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball)⁻¹ ≤
      (1 / 4 : ℝ) * ‖unitDiskCauchyOp‖ ^ 2 :=
    cauchyTransformL2_norm_sq_div_four_ge openUnitDiskOpens Metric.isBounded_ball
      ⟨0, by simp [Metric.mem_ball]⟩
  have hlam_pos := domainFirstDirichletEigenvalue_pos openUnitDiskOpens Metric.isBounded_ball
    ⟨0, by simp [Metric.mem_ball]⟩
  rw [norm_unitDiskCauchyOp] at hlow
  have hge : Real.besselJNatZero 0 1 ^ 2 ≤
      domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball := by
    have h1 : (domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball)⁻¹ ≤
        (Real.besselJNatZero 0 1 ^ 2)⁻¹ := by
      calc (domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball)⁻¹
          ≤ 1 / 4 * (2 / Real.besselJNatZero 0 1) ^ 2 := hlow
        _ = (Real.besselJNatZero 0 1 ^ 2)⁻¹ := by field_simp [hjpos.ne']; norm_num
    exact (inv_le_inv₀ hlam_pos (sq_pos_of_pos hjpos)).1 h1
  exact le_antisymm unitDiskFirstDirichletEigenvalue_le hge

/-- Equality holds in the Introduction Proposition on the unit disk (`main.tex:125–127`):
$\frac{1}{4}\|C_{\mathbb{D}}\|^2 = \frac{1}{\lambda_1(\mathbb{D})}$. -/
theorem unitDisk_cauchyLowerBound_equality :
    (1 / 4 : ℝ) * ‖unitDiskCauchyOp‖ ^ 2 =
      (domainFirstDirichletEigenvalue openUnitDiskOpens Metric.isBounded_ball)⁻¹ := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  rw [norm_unitDiskCauchyOp, unitDiskFirstDirichletEigenvalue_eq]
  field_simp [hjpos.ne']
  norm_num

/-- Equivalent squared-norm form of the Anderson–Hinkkanen unit-disk theorem (`main.tex:122`):
$\frac{1}{4}\|C_{\mathbb{D}}\|^2 = 1 / j_{0,1}^2$. -/
theorem unitDiskCauchyOp_norm_sq_div_four :
    (1 / 4 : ℝ) * ‖unitDiskCauchyOp‖ ^ 2 = (Real.besselJNatZero 0 1 ^ 2)⁻¹ := by
  rw [unitDisk_cauchyLowerBound_equality, unitDiskFirstDirichletEigenvalue_eq]

/-- Strict monotonicity relative to the unit disk: for every $0 < r < 1$,
$\|C_{A(r, 1)}\|_{L^2 \to L^2} < \|C_{\mathbb{D}}\|_{L^2 \to L^2}$. -/
theorem norm_annulusCauchyOp_lt_unitDisk {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ‖annulusCauchyOp r 1‖ < ‖unitDiskCauchyOp‖ := by
  rw [thm_norm_annulus hr hr1, norm_unitDiskCauchyOp]
  exact div_lt_div_of_pos_left zero_lt_two (Real.besselJNatZero_pos 0 le_rfl)
    (besselJNatZero_lt_kappaFirst_one hr hr1)

/-- Section 3 limit as $r \to 0^+$ (Figure 2, `main.tex:601–612`):
$\|(-4)\mathcal{C}_{A(r, 1)}\|_{L^2 \to L^2} \to 2 / j_{0,1}$. -/
theorem tendsto_norm_normalizedDirichletCauchyOp_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦
        ‖normalizedDirichletCauchyOp (openAnnulusOpens r 1) (Complex.isBounded_openAnnulus r 1)‖)
      (𝓝[>] 0) (𝓝 (2 / Real.besselJNatZero 0 1)) := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hlim : Tendsto (fun r : ℝ ↦ 2 / dirichletBesselRoot r 1) (𝓝[>] 0)
      (𝓝 (2 / Real.besselJNatZero 0 1)) :=
    tendsto_const_nhds.div tendsto_dirichletBesselRoot_nhdsGT_zero hjpos.ne'
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (norm_normalizedDirichletCauchyOp_annulus hr.1 hr.2).symm

/-- Section 3 literal Dirichlet–Cauchy limit as $r \to 0^+$:
$\|\mathcal{C}_{A(r, 1)}\|_{L^2 \to L^2} \to 1 / (2 j_{0,1})$. -/
theorem tendsto_norm_dirichletCauchyOp_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦
        ‖dirichletCauchyOp (openAnnulusOpens r 1) (Complex.isBounded_openAnnulus r 1)‖)
      (𝓝[>] 0) (𝓝 (1 / (2 * Real.besselJNatZero 0 1))) := by
  have hjpos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hlim : Tendsto (fun r : ℝ ↦ 1 / (2 * dirichletBesselRoot r 1)) (𝓝[>] 0)
      (𝓝 (1 / (2 * Real.besselJNatZero 0 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_dirichletBesselRoot_nhdsGT_zero)
      (mul_ne_zero two_ne_zero hjpos.ne')
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (norm_dirichletCauchyOp_annulus hr.1 hr.2).symm

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness on the concrete circular annulus $A(1/2, 2)$:
all main hypotheses and theorems of the paper hold simultaneously and non-trivially. -/
theorem nonvacuity_annulus_half_two :
    0 < kappaFirst 1 (1 / 2) 2 ∧
      0 < dirichletBesselRoot (1 / 2) 2 ∧
      0 < ‖annulusCauchyOp (1 / 2) 2‖ ∧
      ‖annulusCauchyOp (1 / 2) 2‖ = 2 / kappaFirst 1 (1 / 2) 2 ∧
      ‖annulusCauchyOp (1 / 2) 2‖ = 2 / Real.sqrt (firstMixedNDEigenvalue (1 / 2) 2) ∧
      ‖dirichletCauchyOp (openAnnulusOpens (1 / 2) 2)
          (Complex.isBounded_openAnnulus (1 / 2) 2)‖ =
        1 / (2 * dirichletBesselRoot (1 / 2) 2) ∧
      ‖dirichletCauchyOp (openAnnulusOpens (1 / 2) 2)
          (Complex.isBounded_openAnnulus (1 / 2) 2)‖ ≠
        2 / dirichletBesselRoot (1 / 2) 2 := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) < 2 := by norm_num
  have hκ : 0 < kappaFirst 1 (1 / 2) 2 := kappaFirst_pos le_rfl hr hR
  have hk : 0 < dirichletBesselRoot (1 / 2) 2 := dirichletBesselRoot_pos hr hR
  have hmain := thm_intro_main hr hR
  refine ⟨hκ, hk, ?_, thm_norm_annulus hr hR, hmain.1,
    norm_dirichletCauchyOp_annulus hr hR, norm_dirichletCauchyOp_annulus_ne_two_div hr hR⟩
  rw [thm_norm_annulus hr hR]
  exact div_pos zero_lt_two hκ

end Papers.arxiv_2602_13734
