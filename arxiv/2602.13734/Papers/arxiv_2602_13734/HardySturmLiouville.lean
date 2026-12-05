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

public import Papers.arxiv_2602_13734.Defs
public import Papers.arxiv_2602_13734.HardyOps
public import Papers.arxiv_2602_13734.FourierModes
public import Papers.arxiv_2602_13734.BesselPrufer

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Weighted Hardy Rayleigh Quotient, 1D Picone Inequality, and Mode Monotonicity

This module formalizes the variational Sturm–Liouville reduction, exact Hardy operator norms
$\|T_m\| = 2/\kappa_{m,1}$, mode monotonicity $\mu_1 \le \mu_m$, and the sharp annular Cauchy
transform norm $\|C_{A(r, R)}\| = 2/\kappa_{1,1}(r, R)$ from David Kalaj,
*"The $L^2$-Norm of the Cauchy transform on circular annuli"* (`arXiv:2602.13734`).

## Main declarations

* `Papers.«arxiv-2602.13734».hardyPrimitive`, `Papers.«arxiv-2602.13734».hasDerivAt_hardyPrimitive`,
  `Papers.«arxiv-2602.13734».norm_sq_hardyOpPos_eq_rayleigh_num`,
  `Papers.«arxiv-2602.13734».hardy_rayleigh_quotient_eq`:
  weighted primitive $F(\rho) = \int_\rho^R g(t) t^{1-m}\,dt$ and exact Rayleigh quotient identity
  (`lem:hardy-m`).
* `Papers.«arxiv-2602.13734».slEnergy`, `Papers.«arxiv-2602.13734».hasDerivAt_slEnergy_variation`,
  `Papers.«arxiv-2602.13734».isSLEigenfunction_of_first_variation_zero`:
  first variation of the Sturm–Liouville energy functional and Euler–Lagrange derivation of
  (`eq:SL-m`) with natural Neumann condition $F'(r) = 0$.
* `Papers.«arxiv-2602.13734».picone_ineq_real`, `Papers.«arxiv-2602.13734».picone_ineq_complex`,
  `Papers.«arxiv-2602.13734».norm_hardyOpPos_eq_two_div_kappaFirst`,
  `Papers.«arxiv-2602.13734».norm_hardyOpPos_eq_two_div_sqrt_firstSLEigenvalue`,
  `Papers.«arxiv-2602.13734».norm_hardyOpNonpos_eq_two_div_kappaFirst`:
  ground-state Picone inequality and exact operator norms $\|T_m\| = 2/\kappa_{m,1}$ and
  $\|S_m\| = 2/\kappa_{1-m,1}$ (`lem:hardy-m`, `lem:bessel-m`).
* `Papers.«arxiv-2602.13734».radial_weighted_energy_transform`,
  `Papers.«arxiv-2602.13734».firstSLEigenvalue_one_le`,
  `Papers.«arxiv-2602.13734».kappaFirst_one_le`,
  `Papers.«arxiv-2602.13734».norm_hardyOpPos_le_one`,
  `Papers.«arxiv-2602.13734».iSup_norm_hardyOpPos_eq_one`,
  `Papers.«arxiv-2602.13734».norm_annulusCauchyOp_eq_two_div_kappaFirst_one`:
  weighted energy transformation, mode monotonicity (`lem:monotone`), and sharp annular Cauchy
  norm (`thm:norm-annulus`).

## Source correspondence

* `main.tex` (`arXiv:2602.13734`), Section 2:
  `\label{lem:hardy-m}`, `\label{lem:bessel-m}`, `\label{lem:monotone}`, `\label{thm:norm-annulus}`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology ContDiff InnerProductSpace

namespace Papers.arxiv_2602_13734

/-! ### Part 1: Weighted Hardy Rayleigh Quotient & Euler–Lagrange Variation (`lem:hardy-m`) -/

/-- Weighted primitive $F(\rho) = \int_\rho^R g(t)\,t^{1-m}\,dt$ associated with the Hardy
operator $T_m$. -/
def hardyPrimitive (R : ℝ) (m : ℕ) (g : ℝ → ℂ) (ρ : ℝ) : ℂ :=
  ∫ t in ρ..R, g t * ((t : ℂ) ^ (1 - (m : ℤ)))

/-- Unfolding formula for `hardyPrimitive`. -/
lemma hardyPrimitive_def (R : ℝ) (m : ℕ) (g : ℝ → ℂ) (ρ : ℝ) :
    hardyPrimitive R m g ρ = ∫ t in ρ..R, g t * ((t : ℂ) ^ (1 - (m : ℤ))) := by rfl

/-- Boundary vanishing $F(R) = 0$ of `hardyPrimitive`. -/
theorem hardyPrimitive_right (R : ℝ) (m : ℕ) (g : ℝ → ℂ) :
    hardyPrimitive R m g R = 0 := by
  rw [hardyPrimitive_def, intervalIntegral.integral_same]

/-- Derivative of `hardyPrimitive` at interior points `ρ ∈ (r, R)` for `g` continuous on
`[r, R]`. -/
theorem hasDerivAt_hardyPrimitive {r R : ℝ} (hr : 0 < r) (m : ℕ)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc r R)) {ρ : ℝ} (hρ : ρ ∈ Ioo r R) :
    HasDerivAt (hardyPrimitive R m g) (-(g ρ * ((ρ : ℂ) ^ (1 - (m : ℤ))))) ρ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ g t * ((t : ℂ) ^ (1 - (m : ℤ)))) (Icc r R) :=
    hg.mul (Complex.continuous_ofReal.continuousOn.zpow₀ _
      fun t ht ↦ Or.inl (Complex.ofReal_ne_zero.2 (hr.trans_le ht.1).ne'))
  exact intervalIntegral.integral_hasDerivAt_left
    ((hcont.mono (Icc_subset_Icc_left hρ.1.le)).intervalIntegrable_of_Icc hρ.2.le)
    ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo ρ hρ)
    (hcont.continuousAt (Icc_mem_nhds hρ.1 hρ.2))

private lemma contDiffOn_hardyPrimitive {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℕ)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc r R)) :
    ContDiffOn ℝ 1 (hardyPrimitive R m g) (Icc r R) := by
  set h : ℝ → ℂ := fun t ↦ g t * ((t : ℂ) ^ (1 - (m : ℤ)))
  have hh_c : ContinuousOn h (Icc r R) :=
    hg.mul (Complex.continuous_ofReal.continuousOn.zpow₀ _
      fun t ht ↦ Or.inl (Complex.ofReal_ne_zero.2 (hr.trans_le ht.1).ne'))
  set hExt : ℝ → ℂ := fun t ↦ h (max r (min R t))
  have hhExt_c : Continuous hExt := hh_c.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩
  have hFExt_d : ∀ ρ : ℝ, HasDerivAt (fun x ↦ ∫ t in x..R, hExt t) (-hExt ρ) ρ := fun ρ ↦
    intervalIntegral.integral_hasDerivAt_left (hhExt_c.intervalIntegrable ρ R)
      hhExt_c.aestronglyMeasurable.stronglyMeasurableAtFilter hhExt_c.continuousAt
  refine (contDiff_one_iff_deriv.2 ⟨fun ρ ↦ (hFExt_d ρ).differentiableAt,
    hhExt_c.neg.congr fun ρ ↦ ((hFExt_d ρ).deriv).symm⟩).contDiffOn.congr fun ρ hρ ↦ ?_
  rw [hardyPrimitive_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hρ.2] at ht; dsimp only [hExt]
  rw [min_eq_right ht.2, max_eq_right (hρ.1.trans ht.1)]

/-- Weighted Hardy numerator identity:
$\|T_m g\|_{L^2((r,R),\rho\,d\rho)}^2 = 4 \int_r^R |F(\rho)|^2 \rho^{2m-1}\,d\rho$. -/
theorem norm_sq_hardyOpPos_eq_rayleigh_num {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) (g : RadialL2 r R) :
    ‖hardyOpPos r R hr hR m g‖ ^ 2 =
      4 * ∫ ρ in Ioo r R, ‖hardyPrimitive R m g ρ‖ ^ 2 * ρ ^ (2 * m - 1) := by
  rw [norm_sq_radialL2_eq hr.le, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(ae_radialMeasure_iff hr.le).1 (hardyOpPos_apply_ae hr hR m g),
    ae_restrict_mem measurableSet_Ioo] with ρ hρ_eq hρ
  rw [hρ_eq, hardyFunPos_eq_intervalIntegral m g hρ.2.le, ← hardyPrimitive_def,
    norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (hr.trans hρ.1).le, mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc,
    show ρ ^ ((m - 1) * 2) * (‖hardyPrimitive R m g ρ‖ ^ 2 * ρ) =
      ‖hardyPrimitive R m g ρ‖ ^ 2 * ρ ^ (2 * m - 1) by
      rw [mul_left_comm, ← pow_succ, show (m - 1) * 2 + 1 = 2 * m - 1 by omega]]
  ring

private lemma norm_sq_hardyOpPos_toLp_continuousOn {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc r R))
    (hg_mem : MemLp g 2 (radialMeasure r R)) :
    ‖hardyOpPos r R hr hR m (hg_mem.toLp g)‖ ^ 2 =
      4 * ∫ ρ in Ioo r R, ‖hardyPrimitive R m g ρ‖ ^ 2 * ρ ^ (2 * m - 1) ∧
    ‖hg_mem.toLp g‖ ^ 2 =
      ∫ ρ in Ioo r R, ‖deriv (hardyPrimitive R m g) ρ‖ ^ 2 * ρ ^ (2 * m - 1) := by
  refine ⟨?_, ?_⟩
  · rw [norm_sq_hardyOpPos_eq_rayleigh_num hr hR hm (hg_mem.toLp g)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hprim : hardyPrimitive R m (hg_mem.toLp g) ρ = hardyPrimitive R m g ρ := by
      simp only [hardyPrimitive_def, intervalIntegral.integral_of_le hρ.2.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hρ.1.le)
        ((ae_radialMeasure_iff hr.le).1 hg_mem.coeFn_toLp)] with t ht
      rw [ht]
    rw [hprim]
  · rw [norm_sq_radialL2_eq hr.le]
    refine integral_congr_ae ?_
    filter_upwards [(ae_radialMeasure_iff hr.le).1 hg_mem.coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with ρ hρ_eq hρ
    rw [hρ_eq, (hasDerivAt_hardyPrimitive hr m hg hρ).deriv, norm_neg, norm_mul, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg (hr.trans hρ.1).le, mul_pow, mul_assoc,
      show (ρ ^ (1 - (m : ℤ))) ^ 2 * ρ ^ (2 * m - 1) = ρ by
        rw [← zpow_natCast ρ (2 * m - 1), ← zpow_natCast (ρ ^ (1 - (m : ℤ))) 2, ← zpow_mul,
          ← zpow_add₀ (hr.trans hρ.1).ne',
          show (1 - (m : ℤ)) * (2 : ℕ) + ((2 * m - 1 : ℕ) : ℤ) = 1 by omega, zpow_one]]

/-- Exact Hardy Rayleigh quotient identity (`lem:hardy-m`) for continuous profiles `g` on
`Icc r R`. -/
theorem hardy_rayleigh_quotient_eq {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℂ} (hg : ContinuousOn g (Icc r R))
    (hg_mem : MemLp g 2 (radialMeasure r R)) :
    ‖hardyOpPos r R hr hR m (hg_mem.toLp g)‖ ^ 2 / ‖hg_mem.toLp g‖ ^ 2 =
      (4 * ∫ ρ in Ioo r R, ‖hardyPrimitive R m g ρ‖ ^ 2 * ρ ^ (2 * m - 1)) /
        (∫ ρ in Ioo r R, ‖deriv (hardyPrimitive R m g) ρ‖ ^ 2 * ρ ^ (2 * m - 1)) := by
  obtain ⟨hnum, hden⟩ := norm_sq_hardyOpPos_toLp_continuousOn hr hR hm hg hg_mem
  rw [hnum, hden]

/-- Sturm–Liouville energy functional
$\mathcal{J}[F] = \int_r^R (F'(\rho)^2 - \mu F(\rho)^2)\,\rho^{2m-1}\,d\rho$. -/
def slEnergy (r R : ℝ) (m : ℕ) (μ : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ ρ in r..R, (deriv F ρ ^ 2 - μ * F ρ ^ 2) * ρ ^ (2 * m - 1)

/-- Unfolding formula for `slEnergy`. -/
lemma slEnergy_def (r R : ℝ) (m : ℕ) (μ : ℝ) (F : ℝ → ℝ) :
    slEnergy r R m μ F = ∫ ρ in r..R, (deriv F ρ ^ 2 - μ * F ρ ^ 2) * ρ ^ (2 * m - 1) := by rfl

/-- First variation of `slEnergy` along $F_\varepsilon = F + \varepsilon\varphi$ with
$\varphi(R) = 0$ (`main.tex:268–293`), using the one-sided boundary derivative
`derivWithin F (Icc r R) r` at the left endpoint `r`. -/
theorem hasDerivAt_slEnergy_variation {r R : ℝ} (hR : r < R) (m : ℕ) (μ : ℝ)
    {F φ : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (Icc r R))
    (hφ : ContDiffOn ℝ 1 φ (Icc r R)) (hφR : φ R = 0) :
    HasDerivAt (fun ε : ℝ ↦ slEnergy r R m μ (fun ρ ↦ F ρ + ε * φ ρ))
      (2 * (-(r ^ (2 * m - 1) * derivWithin F (Icc r R) r * φ r) -
        ∫ ρ in r..R,
          (deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ + μ * ρ ^ (2 * m - 1) * F ρ) * φ ρ))
      0 := by
  have hud := uniqueDiffOn_Icc hR
  set w : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * m - 1)
  set F' : ℝ → ℝ := derivWithin F (Icc r R)
  set φ' : ℝ → ℝ := derivWithin φ (Icc r R)
  set u : ℝ → ℝ := fun ρ ↦ w ρ * F' ρ
  set u' : ℝ → ℝ := derivWithin u (Icc r R)
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hF'_c1 : ContDiffOn ℝ 1 F' (Icc r R) := hF.derivWithin hud (by norm_num)
  have hφ'_c : ContinuousOn φ' (Icc r R) := (hφ.derivWithin (m := 0) hud (by norm_num)).continuousOn
  have hu_c1 : ContDiffOn ℝ 1 u (Icc r R) := (contDiffOn_id.pow _).mul hF'_c1
  have hu'_c : ContinuousOn u' (Icc r R) :=
    (hu_c1.derivWithin (m := 0) hud (by norm_num)).continuousOn
  have hu_ioo : ∀ ρ ∈ Ioo r R, deriv (fun t ↦ w t * deriv F t) ρ = u' ρ := fun ρ hρ ↦ by
    have hev : (fun t ↦ w t * deriv F t) =ᶠ[𝓝 ρ] u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun t ht ↦ by
        dsimp only [u, F']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    dsimp only [u']; rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  set A : ℝ := ∫ ρ in r..R, (F' ρ ^ 2 - μ * F ρ ^ 2) * w ρ
  set B : ℝ := ∫ ρ in r..R, (F' ρ * φ' ρ - μ * F ρ * φ ρ) * w ρ
  set C : ℝ := ∫ ρ in r..R, (φ' ρ ^ 2 - μ * φ ρ ^ 2) * w ρ
  have hiA : IntervalIntegrable (fun ρ ↦ (F' ρ ^ 2 - μ * F ρ ^ 2) * w ρ) volume r R :=
    (((hF'_c1.continuousOn.pow 2).sub (continuousOn_const.mul (hF.continuousOn.pow 2))).mul hw_c
      ).intervalIntegrable_of_Icc hR.le
  have hiB : IntervalIntegrable (fun ρ ↦ (F' ρ * φ' ρ - μ * F ρ * φ ρ) * w ρ) volume r R :=
    (((hF'_c1.continuousOn.mul hφ'_c).sub
      ((continuousOn_const.mul hF.continuousOn).mul hφ.continuousOn)).mul hw_c
      ).intervalIntegrable_of_Icc hR.le
  have hiC : IntervalIntegrable (fun ρ ↦ (φ' ρ ^ 2 - μ * φ ρ ^ 2) * w ρ) volume r R :=
    (((hφ'_c.pow 2).sub (continuousOn_const.mul (hφ.continuousOn.pow 2))).mul hw_c
      ).intervalIntegrable_of_Icc hR.le
  have hpoly : ∀ ε : ℝ, slEnergy r R m μ (fun ρ ↦ F ρ + ε * φ ρ) = A + 2 * ε * B + ε ^ 2 * C := by
    intro ε; rw [slEnergy_def]
    have hcongr : ∫ ρ in r..R,
        (deriv (fun t ↦ F t + ε * φ t) ρ ^ 2 - μ * (F ρ + ε * φ ρ) ^ 2) * w ρ =
        ∫ ρ in r..R, ((F' ρ ^ 2 - μ * F ρ ^ 2) * w ρ +
          (2 * ε) * ((F' ρ * φ' ρ - μ * F ρ * φ ρ) * w ρ) +
          ε ^ 2 * ((φ' ρ ^ 2 - μ * φ ρ ^ 2) * w ρ)) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hR.le fun ρ hρ ↦ ?_
      have hdF : HasDerivAt F (F' ρ) ρ :=
        ((hF.differentiableOn (by norm_num) ρ (Ioo_subset_Icc_self hρ)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2)
      have hdφ : HasDerivAt φ (φ' ρ) ρ :=
        ((hφ.differentiableOn (by norm_num) ρ (Ioo_subset_Icc_self hρ)).hasDerivWithinAt
          ).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2)
      have hds : deriv (fun t ↦ F t + ε * φ t) ρ = F' ρ + ε * φ' ρ :=
        (hdF.add (hdφ.const_mul ε)).deriv
      rw [hds]; ring
    rw [hcongr, intervalIntegral.integral_add (hiA.add (hiB.const_mul _)) (hiC.const_mul _),
      intervalIntegral.integral_add hiA (hiB.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hd_poly : HasDerivAt (fun ε : ℝ ↦ slEnergy r R m μ (fun ρ ↦ F ρ + ε * φ ρ)) (2 * B) 0 := by
    simp_rw [hpoly]
    have h1 : HasDerivAt (fun ε : ℝ ↦ A + 2 * ε * B + ε ^ 2 * C)
        (0 + 2 * 1 * B + 2 * 0 ^ 1 * C) 0 :=
      (((hasDerivAt_const (0 : ℝ) A).add
        (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const B)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C))
    simpa using h1
  have hibp : ∫ ρ in r..R, u ρ * φ' ρ = u R * φ R - u r * φ r - ∫ ρ in r..R, u' ρ * φ ρ := by
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
      (hu'_c.intervalIntegrable_of_Icc hR.le) (hφ'_c.intervalIntegrable_of_Icc hR.le)
    · rw [uIcc_of_le hR.le] at hρ ⊢
      exact (hu_c1.differentiableOn (by norm_num) ρ hρ).hasDerivWithinAt
    · rw [uIcc_of_le hR.le] at hρ ⊢
      exact (hφ.differentiableOn (by norm_num) ρ hρ).hasDerivWithinAt
  have hi1 : IntervalIntegrable (fun ρ ↦ u ρ * φ' ρ) volume r R :=
    (hu_c1.continuousOn.mul hφ'_c).intervalIntegrable_of_Icc hR.le
  have hi2 : IntervalIntegrable (fun ρ ↦ (μ * w ρ * F ρ) * φ ρ) volume r R :=
    (((continuousOn_const.mul hw_c).mul hF.continuousOn).mul hφ.continuousOn
      ).intervalIntegrable_of_Icc hR.le
  have hi3 : IntervalIntegrable (fun ρ ↦ u' ρ * φ ρ) volume r R :=
    (hu'_c.mul hφ.continuousOn).intervalIntegrable_of_Icc hR.le
  have hB_eq : B = -(w r * F' r * φ r) -
      ∫ ρ in r..R, (deriv (fun t ↦ w t * deriv F t) ρ + μ * w ρ * F ρ) * φ ρ := by
    have hsplit : B = (∫ ρ in r..R, u ρ * φ' ρ) - ∫ ρ in r..R, (μ * w ρ * F ρ) * φ ρ := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun ρ _ ↦ by dsimp only [u]; ring
    rw [hsplit, hibp, hφR, mul_zero, zero_sub, sub_sub, ← intervalIntegral.integral_add hi3 hi2]
    congr 1; refine intervalIntegral.integral_congr_Ioo_of_le hR.le fun ρ hρ ↦ ?_
    rw [hu_ioo ρ hρ]; ring
  rwa [hB_eq] at hd_poly

/-- **Euler–Lagrange characterization (`main.tex:268–309`)**: any nontrivial `C²` function on
`[r, R]` vanishing at `R` whose Sturm–Liouville first variation vanishes for all `C¹` test
functions `φ` with `φ(R) = 0` is a classical Sturm–Liouville eigenfunction (`IsSLEigenfunction`)
with natural Neumann condition `F'(r) = 0`. -/
theorem isSLEigenfunction_of_first_variation_zero {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} {μ : ℝ} {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc r R)) (hFne : ∃ ρ ∈ Ioo r R, F ρ ≠ 0) (hFR : F R = 0)
    (hstat : ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc r R) → φ R = 0 →
      -(r ^ (2 * m - 1) * derivWithin F (Icc r R) r * φ r) -
        ∫ ρ in r..R,
          (deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ + μ * ρ ^ (2 * m - 1) * F ρ) * φ ρ = 0) :
    IsSLEigenfunction r R m μ F := by
  have hud := uniqueDiffOn_Icc hR
  set w : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * m - 1)
  set F' : ℝ → ℝ := derivWithin F (Icc r R)
  set u : ℝ → ℝ := fun ρ ↦ w ρ * F' ρ
  set u' : ℝ → ℝ := derivWithin u (Icc r R)
  set L : ℝ → ℝ := fun ρ ↦ u' ρ + μ * w ρ * F ρ
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hu_c1 : ContDiffOn ℝ 1 u (Icc r R) :=
    (contDiffOn_id.pow _).mul (hF.derivWithin hud (by norm_num))
  have hL_c : ContinuousOn L (Icc r R) :=
    (hu_c1.derivWithin (m := 0) hud (by norm_num)).continuousOn.add
      ((continuousOn_const.mul hw_c).mul hF.continuousOn)
  have hL_ioo : ∀ ρ ∈ Ioo r R,
      deriv (fun t ↦ w t * deriv F t) ρ + μ * w ρ * F ρ = L ρ := fun ρ hρ ↦ by
    have hev : (fun t ↦ w t * deriv F t) =ᶠ[𝓝 ρ] u :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hρ) fun t ht ↦ by
        dsimp only [u, F']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    dsimp only [L, u']; rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  have hL_zero : ∀ ρ ∈ Ioo r R, L ρ = 0 := by
    intro ρ₀ hρ₀; by_contra hne
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.1 <|
      ((continuousAt_const.mul (hL_c.continuousAt (Icc_mem_nhds hρ₀.1 hρ₀.2))).eventually
        (isOpen_Ioi.mem_nhds (mul_self_pos.2 hne)))
    set ε : ℝ := min (min (ρ₀ - r) (R - ρ₀)) δ / 2
    have hε_pos : 0 < ε := half_pos (lt_min (lt_min (sub_pos.2 hρ₀.1) (sub_pos.2 hρ₀.2)) hδ_pos)
    let b : ContDiffBump ρ₀ := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
    have hb_r : b r = 0 := b.zero_of_le_dist <| by
      rw [Real.dist_eq, abs_of_neg (by linarith [hρ₀.1])]
      have : ε ≤ (ρ₀ - r) / 2 := by
        dsimp only [ε]
        linarith [min_le_left (min (ρ₀ - r) (R - ρ₀)) δ, min_le_left (ρ₀ - r) (R - ρ₀)]
      dsimp only [b]; linarith [sub_pos.2 hρ₀.1]
    have hb_R : b R = 0 := b.zero_of_le_dist <| by
      rw [Real.dist_eq, abs_of_pos (by linarith [hρ₀.2])]
      have : ε ≤ (R - ρ₀) / 2 := by
        dsimp only [ε]
        linarith [min_le_left (min (ρ₀ - r) (R - ρ₀)) δ, min_le_right (ρ₀ - r) (R - ρ₀)]
      dsimp only [b]; linarith [sub_pos.2 hρ₀.2]
    have hb_lt_δ : ε < δ := by
      dsimp only [ε]; linarith [min_le_right (min (ρ₀ - r) (R - ρ₀)) δ]
    have hst := hstat b b.contDiff.contDiffOn hb_R
    rw [hb_r, mul_zero, neg_zero, zero_sub, neg_eq_zero] at hst
    have hmul0 : ∫ ρ in r..R, (L ρ₀ * L ρ) * b ρ = 0 := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul,
        show ∫ ρ in r..R, L ρ * b ρ = 0 by
          rw [← hst]; exact intervalIntegral.integral_congr_Ioo_of_le hR.le fun ρ hρ ↦ by
            rw [hL_ioo ρ hρ],
        mul_zero]
    have hpos_int : 0 < ∫ ρ in r..R, (L ρ₀ * L ρ) * b ρ :=
      intervalIntegral.integral_pos hR ((continuousOn_const.mul hL_c).mul b.continuous.continuousOn)
        (fun ρ _ ↦ by
          by_cases hdist : dist ρ ρ₀ < ε
          · exact mul_nonneg (hδ_ball (hdist.trans hb_lt_δ)).le b.nonneg
          · rw [b.zero_of_le_dist (not_lt.1 hdist), mul_zero])
        ⟨ρ₀, Ioo_subset_Icc_self hρ₀, mul_pos (mul_self_pos.2 hne) (by
          rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε_pos).le)]
          exact zero_lt_one)⟩
    linarith
  have hF'r : F' r = 0 := by
    let φ : ℝ → ℝ := fun ρ ↦ R - ρ
    have hst := hstat φ (contDiff_const.sub contDiff_id).contDiffOn (sub_self R)
    have hint0 : ∫ ρ in r..R,
        (deriv (fun t ↦ t ^ (2 * m - 1) * deriv F t) ρ + μ * ρ ^ (2 * m - 1) * F ρ) * φ ρ = 0 :=
      (intervalIntegral.integral_congr_Ioo_of_le hR.le fun ρ hρ ↦ by
        rw [hL_ioo ρ hρ, hL_zero ρ hρ, zero_mul]).trans intervalIntegral.integral_zero
    rw [hint0, sub_zero, neg_eq_zero] at hst
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hst).resolve_right (sub_pos.2 hR).ne')).resolve_left
      (pow_pos hr _).ne'
  exact isSLEigenfunction_iff.2 ⟨hF, hFne,
    hF'r ▸ (hF.differentiableOn (by norm_num) r (left_mem_Icc.2 hR.le)).hasDerivWithinAt, hFR,
    fun ρ hρ ↦ by linarith [hL_ioo ρ hρ, hL_zero ρ hρ]⟩

/-! ### Part 2: 1D Ground-State Picone Inequality & Exact Hardy Norm (`lem:hardy-m`) -/

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint

private lemma mixedBesselProfile_kappaFirst_props {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < kappaFirst m r R ∧
      ContDiffOn ℝ 2 (mixedBesselProfile m r (kappaFirst m r R)) (Icc r R) ∧
      mixedBesselProfile m r (kappaFirst m r R) R = 0 ∧
      deriv (mixedBesselProfile m r (kappaFirst m r R)) r = 0 ∧
      ContinuousOn (deriv (mixedBesselProfile m r (kappaFirst m r R))) (Icc r R) ∧
      (∀ t ∈ Icc r R, HasDerivWithinAt (mixedBesselProfile m r (kappaFirst m r R))
        (deriv (mixedBesselProfile m r (kappaFirst m r R)) t) (Icc r R) t) ∧
      (∀ t ∈ Icc r R, HasDerivWithinAt
        (fun s ↦ s ^ (2 * m - 1) * deriv (mixedBesselProfile m r (kappaFirst m r R)) s)
        (-(kappaFirst m r R ^ 2 * t ^ (2 * m - 1) *
          mixedBesselProfile m r (kappaFirst m r R) t)) (Icc r R) t) ∧
      ∫ t in r..R, deriv (mixedBesselProfile m r (kappaFirst m r R)) t ^ 2 * t ^ (2 * m - 1) =
        kappaFirst m r R ^ 2 *
          ∫ t in r..R, mixedBesselProfile m r (kappaFirst m r R) t ^ 2 * t ^ (2 * m - 1) := by
  set κ := kappaFirst m r R
  set F₀ := mixedBesselProfile m r κ
  set w : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1)
  have hκ : 0 < κ := kappaFirst_pos hm hr hR
  have hud := uniqueDiffOn_Icc hR
  have hsl := isSturmLiouvilleSolOn_mixedBesselProfile hm hr hκ (R := R)
  have hF₀_ef := isSLEigenfunction_mixedBesselProfile_kappaFirst hm hr hR
  have hF₀_c2 : ContDiffOn ℝ 2 F₀ (Icc r R) := (isSLEigenfunction_iff.1 hF₀_ef).1
  have hF₀_r : HasDerivWithinAt F₀ 0 (Icc r R) r := (isSLEigenfunction_iff.1 hF₀_ef).2.2.1
  have hF₀_R : F₀ R = 0 := (isSLEigenfunction_iff.1 hF₀_ef).2.2.2.1
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hw_pos : ∀ t ∈ Icc r R, 0 < w t := fun t ht ↦ pow_pos (hr.trans_le ht.1) _
  have hF₀_d : ∀ t ∈ Icc r R, HasDerivWithinAt F₀ (deriv F₀ t) (Icc r R) t := fun t ht ↦ by
    have h1 := hsl.hasDerivWithinAt_left ht
    rwa [mul_div_cancel_left₀ _ (hw_pos t ht).ne'] at h1
  have hF₀'_r : deriv F₀ r = 0 :=
    ((hF₀_d r (left_mem_Icc.2 hR.le)).derivWithin (hud r (left_mem_Icc.2 hR.le))).symm.trans
      (hF₀_r.derivWithin (hud r (left_mem_Icc.2 hR.le)))
  have hF₀'_c : ContinuousOn (deriv F₀) (Icc r R) :=
    (hsl.continuousOn_right.div hw_c fun t ht ↦ (hw_pos t ht).ne').congr fun t ht ↦
      (mul_div_cancel_left₀ _ (hw_pos t ht).ne').symm
  have hibp : ∫ t in r..R, deriv F₀ t ^ 2 * w t = κ ^ 2 * ∫ t in r..R, F₀ t ^ 2 * w t := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := fun t ↦ w t * deriv F₀ t) (u' := fun t ↦ -(κ ^ 2 * w t * F₀ t))
      (v := F₀) (v' := deriv F₀)
      (fun t ht ↦ by rw [uIcc_of_le hR.le] at ht ⊢; exact hsl.hasDerivWithinAt_right ht)
      (fun t ht ↦ by rw [uIcc_of_le hR.le] at ht ⊢; exact hF₀_d t ht)
      (((continuousOn_const.mul hw_c).mul hF₀_c2.continuousOn).neg.intervalIntegrable_of_Icc hR.le)
      (hF₀'_c.intervalIntegrable_of_Icc hR.le)
    rw [hF₀_R, mul_zero, hF₀'_r, mul_zero, zero_mul, sub_self, zero_sub] at h1
    rw [intervalIntegral.integral_congr (g := fun t ↦ w t * deriv F₀ t * deriv F₀ t)
        (fun t _ ↦ by ring), h1, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  exact ⟨hκ, hF₀_c2, hF₀_R, hF₀'_r, hF₀'_c, hF₀_d, fun t ht ↦ hsl.hasDerivWithinAt_right ht, hibp⟩

/-- **1D ground-state Picone inequality** on `[r, R]`: for `u ∈ C¹([r, R])` with `u(R) = 0`,
$\kappa_{m,1}^2 \int_r^R u(\rho)^2 \rho^{2m-1}\,d\rho \le \int_r^R u'(\rho)^2 \rho^{2m-1}\,d\rho$.
-/
theorem picone_ineq_real {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc r R)) (huR : u R = 0) :
    kappaFirst m r R ^ 2 * ∫ ρ in Ioo r R, u ρ ^ 2 * ρ ^ (2 * m - 1) ≤
      ∫ ρ in Ioo r R, deriv u ρ ^ 2 * ρ ^ (2 * m - 1) := by
  let κ := kappaFirst m r R
  let F₀ := mixedBesselProfile m r κ
  let w : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1)
  obtain ⟨hκ, hF₀_c2, hF₀_R, hF₀'_r, hF₀'_c, hF₀_d, hF₀_qd, _⟩ :=
    mixedBesselProfile_kappaFirst_props hr hR hm
  have hud := uniqueDiffOn_Icc hR
  have hF₀_pos : ∀ t ∈ Ico r R, 0 < F₀ t := fun t ht ↦ mixedBesselProfile_kappaFirst_pos hm hr hR ht
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hw_pos : ∀ t ∈ Icc r R, 0 < w t := fun t ht ↦ pow_pos (hr.trans_le ht.1) _
  have hF₀'_R_neg : deriv F₀ R < 0 := by
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hR.le hF₀_qd
      (((continuousOn_const.mul hw_c).mul hF₀_c2.continuousOn).neg.intervalIntegrable_of_Icc hR.le)
    rw [hF₀'_r, mul_zero, sub_zero, intervalIntegral.integral_neg] at hftc
    have hpos : 0 < ∫ t in r..R, κ ^ 2 * w t * F₀ t :=
      intervalIntegral.integral_pos hR ((continuousOn_const.mul hw_c).mul hF₀_c2.continuousOn)
        (fun t ht ↦ ht.2.eq_or_lt.elim (fun hEq ↦ by rw [hEq, show F₀ R = 0 from hF₀_R, mul_zero])
          fun hlt ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hw_pos t (Ioc_subset_Icc_self ht)).le)
            (hF₀_pos t ⟨ht.1.le, hlt⟩).le)
        ⟨(r + R) / 2, ⟨by linarith, by linarith⟩,
          mul_pos (mul_pos (sq_pos_of_pos hκ) (hw_pos _ ⟨by linarith, by linarith⟩))
            (hF₀_pos _ ⟨by linarith, by linarith⟩)⟩
    exact neg_of_mul_neg_right (by linarith) (hw_pos R (right_mem_Icc.2 hR.le)).le
  set u' : ℝ → ℝ := derivWithin u (Icc r R)
  have hu'_c : ContinuousOn u' (Icc r R) := (hu.derivWithin (m := 0) hud (by norm_num)).continuousOn
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn ⟨r, left_mem_Icc.2 hR.le⟩
    (continuous_abs.comp_continuousOn hu'_c)
  set M : ℝ := |u' t_M|
  have hu_lip : ∀ b ∈ Icc r R, |u b| ≤ M * (R - b) := fun b hb ↦ by
    have hle := (convex_Icc r R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hu.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
      (fun t ht ↦ ht_M ht) (right_mem_Icc.2 hR.le) hb
    rwa [huR, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hb.2),
      neg_sub] at hle
  have hpicone_b : ∀ b ∈ Ioo r R,
      w b * (deriv F₀ b / F₀ b) * u b ^ 2 ≤
        ∫ t in r..b, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t := by
    intro b hb
    have hsub : Icc r b ⊆ Icc r R := Icc_subset_Icc_right hb.2.le
    have hF_pos_b : ∀ t ∈ Icc r b, 0 < F₀ t := fun t ht ↦ hF₀_pos t ⟨ht.1, ht.2.trans_lt hb.2⟩
    let G : ℝ → ℝ := fun t ↦ w t * (deriv F₀ t / F₀ t) * u t ^ 2
    let G' : ℝ → ℝ := fun t ↦
      (u' t ^ 2 - κ ^ 2 * u t ^ 2 - (u' t - (deriv F₀ t / F₀ t) * u t) ^ 2) * w t
    have hG_d : ∀ t ∈ Icc r b, HasDerivWithinAt G (G' t) (Icc r b) t := fun t ht ↦ by
      have htR := hsub ht; have hF_ne := (hF_pos_b t ht).ne'
      rw [show G = fun s ↦ ((w s * deriv F₀ s) / F₀ s) * u s ^ 2 from funext fun s ↦ by ring]
      refine ((((hF₀_qd t htR).mono hsub).div ((hF₀_d t htR).mono hsub) hF_ne).mul
        (((hu.differentiableOn (by norm_num) t htR).hasDerivWithinAt.mono hsub).pow 2)
        ).congr_deriv ?_
      change (-(κ ^ 2 * w t * F₀ t) * F₀ t - w t * deriv F₀ t * deriv F₀ t) / F₀ t ^ 2 * u t ^ 2 +
          w t * deriv F₀ t / F₀ t * (2 * u t ^ (2 - 1) * u' t) = G' t
      dsimp only [G']; field_simp [hF_ne]; ring
    have hG'_c : ContinuousOn G' (Icc r b) := by
      have hratio : ContinuousOn (fun t ↦ deriv F₀ t / F₀ t) (Icc r b) :=
        (hF₀'_c.mono hsub).div (hF₀_c2.continuousOn.mono hsub) fun t ht ↦ (hF_pos_b t ht).ne'
      exact ((((hu'_c.mono hsub).pow 2).sub
          (continuousOn_const.mul ((hu.continuousOn.mono hsub).pow 2))).sub
        (((hu'_c.mono hsub).sub (hratio.mul (hu.continuousOn.mono hsub))).pow 2)).mul
          (hw_c.mono hsub)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hb.1.le hG_d
      (hG'_c.intervalIntegrable_of_Icc hb.1.le)
    rw [show G r = 0 by simp [G, F₀, κ, hF₀'_r], sub_zero] at hftc
    change G b ≤ _; rw [← hftc]
    refine intervalIntegral.integral_mono_on hb.1.le (hG'_c.intervalIntegrable_of_Icc hb.1.le)
      ((((hu'_c.pow 2).sub (continuousOn_const.mul (hu.continuousOn.pow 2))).mul hw_c).mono
        hsub |>.intervalIntegrable_of_Icc hb.1.le) fun t ht ↦ ?_
    dsimp only [G']
    nlinarith [sq_nonneg (u' t - deriv F₀ t / F₀ t * u t), (hw_pos t (hsub ht)).le]
  have hRHS_lim : Tendsto (fun b : ℝ ↦ ∫ t in r..b, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t)
      (𝓝[Ioo r R] R) (𝓝 (∫ t in r..R, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t)) := by
    have hint : IntervalIntegrable (fun t ↦ (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t) volume r R :=
      (((hu'_c.pow 2).sub (continuousOn_const.mul (hu.continuousOn.pow 2))).mul hw_c
        ).intervalIntegrable_of_Icc hR.le
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le hR.le] at h1
    exact (h1 R (right_mem_Icc.2 hR.le)).mono_left (nhdsWithin_mono R Ioo_subset_Icc_self)
  have hLHS_lim : Tendsto (fun b : ℝ ↦ w b * (deriv F₀ b / F₀ b) * u b ^ 2)
      (𝓝[Ioo r R] R) (𝓝 0) := by
    have hF_ratio : Tendsto (fun b : ℝ ↦ F₀ b / (b - R)) (𝓝[Ioo r R] R) (𝓝 (deriv F₀ R)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.1 (hF₀_d R (right_mem_Icc.2 hR.le))).mono_left
        (nhdsWithin_mono R fun b hb ↦ ⟨Ioo_subset_Icc_self hb, hb.2.ne⟩)).congr fun b ↦ by
        simp [slope_def_field, div_eq_inv_mul, F₀, κ, hF₀_R]
    have h_u_div : Tendsto (fun b : ℝ ↦ u b ^ 2 / (b - R)) (𝓝[Ioo r R] R) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun b ↦ M ^ 2 * (R - b)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_neg (sub_neg.2 hb.2), neg_sub,
          div_le_iff₀ (sub_pos.2 hb.2)]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hu_lip b (Ioo_subset_Icc_self hb)) 2
        nlinarith [mul_pow M (R - b) 2]
      · have h0 : Tendsto (fun b : ℝ ↦ M ^ 2 * (R - b)) (𝓝 R) (𝓝 (M ^ 2 * (R - R))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
        rw [sub_self, mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto
        (fun b : ℝ ↦ (w b * deriv F₀ b) * (u b ^ 2 / (b - R)) / (F₀ b / (b - R)))
        (𝓝[Ioo r R] R) (𝓝 ((w R * deriv F₀ R) * 0 / deriv F₀ R)) :=
      (((hw_c R (right_mem_Icc.2 hR.le)).mono_left (nhdsWithin_mono R Ioo_subset_Icc_self) |>.mul
        ((hF₀'_c R (right_mem_Icc.2 hR.le)).mono_left (nhdsWithin_mono R Ioo_subset_Icc_self))
        ).mul h_u_div).div hF_ratio hF₀'_R_neg.ne
    rw [mul_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    field_simp [sub_ne_zero.2 hb.2.ne, (hF₀_pos b ⟨hb.1.le, hb.2⟩).ne']
  have : (𝓝[Ioo r R] R).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo hR.ne]; exact right_mem_Icc.2 hR.le
  have hnonneg : 0 ≤ ∫ t in r..R, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t :=
    le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
      (eventually_mem_nhdsWithin.mono fun b hb ↦ hpicone_b b hb)
  have h1 : ∫ t in r..R, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t =
      (∫ ρ in Ioo r R, deriv u ρ ^ 2 * w ρ) - κ ^ 2 * ∫ ρ in Ioo r R, u ρ ^ 2 * w ρ := by
    have hi1 : IntervalIntegrable (fun t ↦ u' t ^ 2 * w t) volume r R :=
      ((hu'_c.pow 2).mul hw_c).intervalIntegrable_of_Icc hR.le
    have hi2 : IntervalIntegrable (fun t ↦ κ ^ 2 * (u t ^ 2 * w t)) volume r R :=
      (continuousOn_const.mul ((hu.continuousOn.pow 2).mul hw_c)).intervalIntegrable_of_Icc hR.le
    have hsub_eq : ∫ t in r..R, (u' t ^ 2 - κ ^ 2 * u t ^ 2) * w t =
        (∫ t in r..R, u' t ^ 2 * w t) - κ ^ 2 * ∫ t in r..R, u t ^ 2 * w t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub_eq, intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only [u']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  linarith

/-- Complex-valued 1D ground-state Picone inequality on `[r, R]`. -/
theorem picone_ineq_complex {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℕ} (hm : 1 ≤ m)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (Icc r R)) (huR : u R = 0) :
    kappaFirst m r R ^ 2 * ∫ ρ in Ioo r R, ‖u ρ‖ ^ 2 * ρ ^ (2 * m - 1) ≤
      ∫ ρ in Ioo r R, ‖deriv u ρ‖ ^ 2 * ρ ^ (2 * m - 1) := by
  set uRe : ℝ → ℝ := fun ρ ↦ (u ρ).re
  set uIm : ℝ → ℝ := fun ρ ↦ (u ρ).im
  have huRe : ContDiffOn ℝ 1 uRe (Icc r R) := Complex.reCLM.contDiff.comp_contDiffOn hu
  have huIm : ContDiffOn ℝ 1 uIm (Icc r R) := Complex.imCLM.contDiff.comp_contDiffOn hu
  set w : ℝ → ℝ := fun ρ ↦ ρ ^ (2 * m - 1)
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hud := uniqueDiffOn_Icc hR
  have hInt_d : ∀ {v : ℝ → ℝ}, ContDiffOn ℝ 1 v (Icc r R) →
      IntegrableOn (fun ρ ↦ deriv v ρ ^ 2 * w ρ) (Ioo r R) := fun {v} hv ↦ by
    have hc : ContinuousOn (fun ρ ↦ derivWithin v (Icc r R) ρ ^ 2 * w ρ) (Icc r R) :=
      ((hv.derivWithin (m := 0) hud (by norm_num)).continuousOn.pow 2).mul hw_c
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun ρ hρ ↦ ?_)
      measurableSet_Ioo
    dsimp only; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  have hInt_re : IntegrableOn (fun ρ ↦ uRe ρ ^ 2 * w ρ) (Ioo r R) :=
    ((huRe.continuousOn.pow 2).mul hw_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hInt_im : IntegrableOn (fun ρ ↦ uIm ρ ^ 2 * w ρ) (Ioo r R) :=
    ((huIm.continuousOn.pow 2).mul hw_c).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnorm_eq : ∫ ρ in Ioo r R, ‖u ρ‖ ^ 2 * w ρ =
      (∫ ρ in Ioo r R, uRe ρ ^ 2 * w ρ) + ∫ ρ in Ioo r R, uIm ρ ^ 2 * w ρ := by
    rw [← integral_add hInt_re hInt_im]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [uRe, uIm]; ring
  have hdnorm_eq : ∫ ρ in Ioo r R, ‖deriv u ρ‖ ^ 2 * w ρ =
      (∫ ρ in Ioo r R, deriv uRe ρ ^ 2 * w ρ) + ∫ ρ in Ioo r R, deriv uIm ρ ^ 2 * w ρ := by
    rw [← integral_add (hInt_d huRe) (hInt_d huIm)]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hdu : HasDerivAt u (deriv u ρ) ρ :=
      ((hu.differentiableOn (by norm_num) ρ (Ioo_subset_Icc_self hρ)).differentiableAt
        (Icc_mem_nhds hρ.1 hρ.2)).hasDerivAt
    have hdre : deriv uRe ρ = (deriv u ρ).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hdu).deriv
    have hdim : deriv uIm ρ = (deriv u ρ).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt ρ hdu).deriv
    rw [Complex.sq_norm, Complex.normSq_apply, ← hdre, ← hdim]; ring
  rw [hnorm_eq, hdnorm_eq, mul_add]
  exact add_le_add (picone_ineq_real hr hR hm huRe (by simp [uRe, huR]))
    (picone_ineq_real hr hR hm huIm (by simp [uIm, huR]))

private lemma dense_continuousOn_radialL2 {r R : ℝ} (hr : 0 < r)
    (g : RadialL2 r R) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℂ, ContinuousOn h (Icc r R) ∧
      ∃ hh : MemLp h 2 (radialMeasure r R), ‖g - hh.toLp h‖ ≤ ε := by
  have hg_vol : MemLp (g : ℝ → ℂ) 2 (volume.restrict (Ioo r R)) :=
    (memLp_two_radialMeasure_iff hr).1 (Lp.memLp g)
  set C : ℝ := Real.sqrt (max R 1)
  have hC : 0 < C := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  obtain ⟨h, _, heLp, hh_cont, hh_vol⟩ := hg_vol.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ENNReal.ofReal_pos.2 (div_pos hε hC)).ne'
  have hh_rad : MemLp h 2 (radialMeasure r R) := (memLp_two_radialMeasure_iff hr).2 hh_vol
  refine ⟨h, hh_cont.continuousOn, hh_rad, ?_⟩
  have hsub_vol : MemLp ((g : ℝ → ℂ) - h) 2 (volume.restrict (Ioo r R)) := hg_vol.sub hh_vol
  have hnorm_sq : ‖g - hh_rad.toLp h‖ ^ 2 ≤ C ^ 2 * ∫ ρ in Ioo r R, ‖(g : ℝ → ℂ) ρ - h ρ‖ ^ 2 := by
    rw [norm_sq_radialL2_eq hr.le, ← integral_const_mul]
    have h1 : ∫ ρ in Ioo r R, ‖(g - hh_rad.toLp h : RadialL2 r R) ρ‖ ^ 2 * ρ =
        ∫ ρ in Ioo r R, ‖(g : ℝ → ℂ) ρ - h ρ‖ ^ 2 * ρ := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_radialMeasure_iff hr.le).1 (Lp.coeFn_sub g (hh_rad.toLp h)),
        (ae_radialMeasure_iff hr.le).1 hh_rad.coeFn_toLp] with ρ h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [h1]
    have hsub_sq := hsub_vol.norm.integrable_sq
    refine setIntegral_mono_on ?_ (hsub_sq.const_mul (C ^ 2)) measurableSet_Ioo fun ρ hρ ↦ ?_
    · exact (hsub_sq.bdd_mul (c := max R 1) continuous_id.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦ by
          rw [id, Real.norm_of_nonneg (hr.trans ht.1).le]
          exact ht.2.le.trans (le_max_left R 1)))).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    · rw [Real.sq_sqrt (le_trans zero_le_one (le_max_right R 1)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hρ.2.le.trans (le_max_left R 1)) (sq_nonneg _)
  have hint_eq : ∫ ρ in Ioo r R, ‖(g : ℝ → ℂ) ρ - h ρ‖ ^ 2 =
      (eLpNorm ((g : ℝ → ℂ) - h) 2 (volume.restrict (Ioo r R))).toReal ^ 2 := by
    set uLp := hsub_vol.toLp ((g : ℝ → ℂ) - h)
    have h2 : ‖uLp‖ ^ 2 = ∫ ρ in Ioo r R, ‖(g : ℝ → ℂ) ρ - h ρ‖ ^ 2 := by
      have hi := L2.inner_def (𝕜 := ℂ) uLp uLp
      rw [inner_self_eq_norm_sq_to_K] at hi
      have hre : ‖uLp‖ ^ 2 = (∫ ρ in Ioo r R, ⟪(uLp : ℝ → ℂ) ρ, (uLp : ℝ → ℂ) ρ⟫_ℂ).re := by
        simpa [← Complex.ofReal_pow] using congrArg Complex.re hi
      rw [hre, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        (L2.integrable_inner uLp uLp)]
      refine integral_congr_ae ?_
      filter_upwards [hsub_vol.coeFn_toLp] with ρ hρ
      simp [uLp, hρ, ← Complex.ofReal_pow]
    rw [← h2, Lp.norm_toLp]
  have heLp_real : (eLpNorm ((g : ℝ → ℂ) - h) 2 (volume.restrict (Ioo r R))).toReal ≤ ε / C :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
      (ENNReal.toReal_ofReal (div_pos hε hC).le)
  have hsq_le : ‖g - hh_rad.toLp h‖ ^ 2 ≤ ε ^ 2 := by
    rw [hint_eq] at hnorm_sq
    calc ‖g - hh_rad.toLp h‖ ^ 2
        ≤ C ^ 2 * (eLpNorm ((g : ℝ → ℂ) - h) 2 (volume.restrict (Ioo r R))).toReal ^ 2 := hnorm_sq
      _ ≤ C ^ 2 * (ε / C) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg heLp_real 2)
            (sq_nonneg _)
      _ = ε ^ 2 := by field_simp [hC.ne']
  nlinarith [norm_nonneg (g - hh_rad.toLp h), hε]

/-- **Exact operator norm of the positive-mode weighted Hardy operator (`lem:hardy-m`,
`lem:bessel-m`)**: $\|T_m\| = 2 / \kappa_{m,1}(r, R)$ for all $m \ge 1$ and $0 < r < R$. -/
theorem norm_hardyOpPos_eq_two_div_kappaFirst {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖hardyOpPos r R hr hR m‖ = 2 / kappaFirst m r R := by
  let κ := kappaFirst m r R
  have hκ : 0 < κ := kappaFirst_pos hm hr hR
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    have hcont_bound : ∀ (h : ℝ → ℂ) (_ : ContinuousOn h (Icc r R))
        (hh_m : MemLp h 2 (radialMeasure r R)),
        ‖hardyOpPos r R hr hR m (hh_m.toLp h)‖ ≤ 2 / κ * ‖hh_m.toLp h‖ := fun h hh_c hh_m ↦ by
      obtain ⟨hnum, hden⟩ := norm_sq_hardyOpPos_toLp_continuousOn hr hR hm hh_c hh_m
      have hpic := picone_ineq_complex hr hR hm (contDiffOn_hardyPrimitive hr hR m hh_c)
        (hardyPrimitive_right R m h)
      have hsq : ‖hardyOpPos r R hr hR m (hh_m.toLp h)‖ ^ 2 ≤ (2 / κ * ‖hh_m.toLp h‖) ^ 2 := by
        rw [hnum, mul_pow, hden, div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hκ)]
        nlinarith
      nlinarith [norm_nonneg (hardyOpPos r R hr hR m (hh_m.toLp h)),
        mul_nonneg (show 0 ≤ 2 / κ by positivity) (norm_nonneg (hh_m.toLp h))]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set L : ℝ := ‖hardyOpPos r R hr hR m‖ + 2 / κ + 1
    have hL : 0 < L := by positivity
    obtain ⟨h, hh_c, hh_m, hdist⟩ := dense_continuousOn_radialL2 hr g (div_pos hδ hL)
    set hLp : RadialL2 r R := hh_m.toLp h
    have htri : ‖hLp‖ ≤ ‖g‖ + ‖g - hLp‖ := by
      have h1 := norm_sub_le g (g - hLp); rwa [sub_sub_cancel] at h1
    calc ‖hardyOpPos r R hr hR m g‖
        = ‖hardyOpPos r R hr hR m (g - hLp) + hardyOpPos r R hr hR m hLp‖ := by
            rw [← map_add, sub_add_cancel]
      _ ≤ ‖hardyOpPos r R hr hR m (g - hLp)‖ + ‖hardyOpPos r R hr hR m hLp‖ := norm_add_le _ _
      _ ≤ ‖hardyOpPos r R hr hR m‖ * ‖g - hLp‖ + 2 / κ * ‖hLp‖ :=
            add_le_add ((hardyOpPos r R hr hR m).le_opNorm _) (hcont_bound h hh_c hh_m)
      _ ≤ ‖hardyOpPos r R hr hR m‖ * ‖g - hLp‖ + 2 / κ * (‖g‖ + ‖g - hLp‖) := by
            linarith [mul_le_mul_of_nonneg_left htri (show 0 ≤ 2 / κ by positivity)]
      _ = 2 / κ * ‖g‖ + (‖hardyOpPos r R hr hR m‖ + 2 / κ) * ‖g - hLp‖ := by ring
      _ ≤ 2 / κ * ‖g‖ + L * (δ / L) := by gcongr; linarith
      _ = 2 / κ * ‖g‖ + δ := by field_simp [hL.ne']
  · let F₀ : ℝ → ℝ := mixedBesselProfile m r κ
    let w : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1)
    obtain ⟨_, hF₀_c2, hF₀_R, _, hF₀'_c, hF₀_d, _, hibp⟩ :=
      mixedBesselProfile_kappaFirst_props hr hR hm
    have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
    have hw_pos : ∀ t ∈ Icc r R, 0 < w t := fun t ht ↦ pow_pos (hr.trans_le ht.1) _
    let g₀ : ℝ → ℂ := fun ρ ↦ -(((ρ ^ (m - 1) * deriv F₀ ρ : ℝ) : ℂ))
    have hg₀_c : ContinuousOn g₀ (Icc r R) :=
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow (m - 1)).mul hF₀'_c)).neg
    have hg₀_mem : MemLp g₀ 2 (radialMeasure r R) := by
      rw [memLp_two_radialMeasure_iff hr]
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨r, left_mem_Icc.2 hR.le⟩
        (continuous_norm.comp_continuousOn hg₀_c)
      have : IsFiniteMeasure (volume.restrict (Ioo r R)) :=
        isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      exact MemLp.of_bound ((hg₀_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
        ‖g₀ t₀‖ ((ae_restrict_iff' measurableSet_Ioo).2
          (ae_of_all _ fun t ht ↦ ht₀ (Ioo_subset_Icc_self ht)))
    have hprim_eq : ∀ ρ ∈ Icc r R, hardyPrimitive R m g₀ ρ = (F₀ ρ : ℂ) := fun ρ hρ ↦ by
      rw [hardyPrimitive_def]
      have hcongr : ∫ t in ρ..R, g₀ t * ((t : ℂ) ^ (1 - (m : ℤ))) =
          ∫ t in ρ..R, ((-deriv F₀ t : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hρ.2] at ht; dsimp only [g₀]
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr.trans_le (hρ.1.trans ht.1)).ne'
        have hpow : (t : ℂ) ^ (m - 1) * (t : ℂ) ^ (1 - (m : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ ht_ne,
            show ((m - 1 : ℕ) : ℤ) + (1 - (m : ℤ)) = 0 by omega, zpow_zero]
        push_cast
        calc -((t : ℂ) ^ (m - 1) * ((deriv F₀ t : ℝ) : ℂ)) * (t : ℂ) ^ (1 - (m : ℤ))
            = -(((t : ℂ) ^ (m - 1) * (t : ℂ) ^ (1 - (m : ℤ))) * ((deriv F₀ t : ℝ) : ℂ)) := by ring
          _ = -((deriv F₀ t : ℝ) : ℂ) := by rw [hpow, one_mul]
      rw [hcongr, intervalIntegral.integral_ofReal]
      congr 1
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hρ.2
        (fun t ht ↦ ((hF₀_d t ⟨hρ.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left hρ.1)).neg)
        ((hF₀'_c.neg.mono (Icc_subset_Icc_left hρ.1)).intervalIntegrable_of_Icc hρ.2)
      rw [hftc]; simp only [Pi.neg_apply, hF₀_R, F₀, κ]; ring
    obtain ⟨hnum, hden⟩ := norm_sq_hardyOpPos_toLp_continuousOn hr hR hm hg₀_c hg₀_mem
    have hnum_eq : ‖hardyOpPos r R hr hR m (hg₀_mem.toLp g₀)‖ ^ 2 =
        4 * ∫ ρ in r..R, F₀ ρ ^ 2 * w ρ := by
      rw [hnum, intervalIntegral.integral_of_le hR.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      rw [hprim_eq ρ (Ioo_subset_Icc_self hρ), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hden_eq : ‖hg₀_mem.toLp g₀‖ ^ 2 = ∫ ρ in r..R, deriv F₀ ρ ^ 2 * w ρ := by
      rw [hden, intervalIntegral.integral_of_le hR.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      have hd : deriv (hardyPrimitive R m g₀) ρ = ((deriv F₀ ρ : ℝ) : ℂ) := by
        have hev : hardyPrimitive R m g₀ =ᶠ[𝓝 ρ] fun t ↦ (F₀ t : ℂ) :=
          Filter.eventually_of_mem (Icc_mem_nhds hρ.1 hρ.2) hprim_eq
        rw [hev.deriv_eq]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ
          ((hF₀_d ρ (Ioo_subset_Icc_self hρ)).hasDerivAt (Icc_mem_nhds hρ.1 hρ.2))).deriv
      rw [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hI_pos : 0 < ∫ ρ in r..R, F₀ ρ ^ 2 * w ρ :=
      intervalIntegral.integral_pos hR ((hF₀_c2.continuousOn.pow 2).mul hw_c)
        (fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_pos t (Ioc_subset_Icc_self ht)).le)
        ⟨(r + R) / 2, ⟨by linarith, by linarith⟩, mul_pos
          (sq_pos_of_pos (mixedBesselProfile_kappaFirst_pos hm hr hR ⟨by linarith, by linarith⟩))
          (hw_pos _ ⟨by linarith, by linarith⟩)⟩
    have hg₀_pos : 0 < ‖hg₀_mem.toLp g₀‖ := by
      have hpos : 0 < ‖hg₀_mem.toLp g₀‖ ^ 2 := by
        rw [hden_eq, hibp]; exact mul_pos (sq_pos_of_pos hκ) hI_pos
      nlinarith [norm_nonneg (hg₀_mem.toLp g₀)]
    have hnorm_eq : ‖hardyOpPos r R hr hR m (hg₀_mem.toLp g₀)‖ = 2 / κ * ‖hg₀_mem.toLp g₀‖ := by
      have hsq : ‖hardyOpPos r R hr hR m (hg₀_mem.toLp g₀)‖ ^ 2 =
          (2 / κ * ‖hg₀_mem.toLp g₀‖) ^ 2 := by
        rw [hnum_eq, mul_pow, hden_eq, hibp, div_pow]; field_simp [hκ.ne']; ring
      nlinarith [norm_nonneg (hardyOpPos r R hr hR m (hg₀_mem.toLp g₀)),
        mul_nonneg (show 0 ≤ 2 / κ by positivity) (norm_nonneg (hg₀_mem.toLp g₀))]
    exact le_of_mul_le_mul_right (hnorm_eq ▸ (hardyOpPos r R hr hR m).le_opNorm (hg₀_mem.toLp g₀))
      hg₀_pos

/-- Exact operator norm $\|T_m\| = 2 / \sqrt{\mu_m}$ in terms of the first Sturm–Liouville
eigenvalue (`lem:hardy-m`). -/
theorem norm_hardyOpPos_eq_two_div_sqrt_firstSLEigenvalue {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖hardyOpPos r R hr hR m‖ = 2 / Real.sqrt (firstSLEigenvalue r R m) := by
  rw [norm_hardyOpPos_eq_two_div_kappaFirst hr hR hm, firstSLEigenvalue_eq_kappaFirst_sq hm hr hR,
    Real.sqrt_sq (kappaFirst_pos hm hr hR).le]

/-- Exact operator norm $\|S_m\| = 2 / \kappa_{1-m,1}(r, R)$ for all nonpositive modes
$m \le 0$. -/
theorem norm_hardyOpNonpos_eq_two_div_kappaFirst {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℤ} (hm : m ≤ 0) :
    ‖hardyOpNonpos r R hr hR m‖ = 2 / kappaFirst (1 - m).toNat r R := by
  rw [norm_hardyOpNonpos_eq_norm_hardyOpPos hr hR hm,
    norm_hardyOpPos_eq_two_div_kappaFirst hr hR (by omega)]

/-! ### Part 3: Mode Monotonicity (`lem:monotone`) & Sharp Annular Norm (`thm:norm-annulus`) -/

/-- Exact radial weighted energy transformation (`lem:monotone`, `main.tex:376–380`):
setting $U(\rho) = \rho^{m-1} F(\rho)$ with $F(R) = 0$,
$\int_r^R F'(\rho)^2 \rho^{2m-1}\,d\rho =
\int_r^R \bigl(U'(\rho)^2 \rho + \frac{(m-1)^2}{\rho} U(\rho)^2\bigr)\,d\rho + (m-1) U(r)^2$. -/
theorem radial_weighted_energy_transform {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc r R)) (hFR : F R = 0) :
    ∫ ρ in Ioo r R, deriv F ρ ^ 2 * ρ ^ (2 * m - 1) =
      (∫ ρ in Ioo r R, (deriv (fun t ↦ t ^ (m - 1) * F t) ρ ^ 2 * ρ +
        ((m - 1 : ℝ) ^ 2 / ρ) * (ρ ^ (m - 1) * F ρ) ^ 2)) +
      (m - 1 : ℝ) * (r ^ (m - 1) * F r) ^ 2 := by
  have hud := uniqueDiffOn_Icc hR
  set F' : ℝ → ℝ := derivWithin F (Icc r R)
  set U : ℝ → ℝ := fun t ↦ t ^ (m - 1) * F t
  set U' : ℝ → ℝ := derivWithin U (Icc r R)
  have hF'_c : ContinuousOn F' (Icc r R) := (hF.derivWithin (m := 0) hud (by norm_num)).continuousOn
  have hU_c1 : ContDiffOn ℝ 1 U (Icc r R) := (contDiffOn_id.pow (m - 1)).mul hF
  have hU'_c : ContinuousOn U' (Icc r R) :=
    (hU_c1.derivWithin (m := 0) hud (by norm_num)).continuousOn
  have hU'_eq : ∀ t ∈ Icc r R,
      U' t = ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * F t + t ^ (m - 1) * F' t := fun t ht ↦ by
    have hp : HasDerivWithinAt (fun s : ℝ ↦ s ^ (m - 1)) (((m - 1 : ℕ) : ℝ) * t ^ (m - 2))
        (Icc r R) t := by
      simpa [Nat.sub_sub] using (hasDerivAt_pow (m - 1) t).hasDerivWithinAt (s := Icc r R)
    exact (hp.mul (hF.differentiableOn (by norm_num) t ht).hasDerivWithinAt).derivWithin (hud t ht)
  set H : ℝ → ℝ := fun t ↦ (m - 1 : ℝ) * U t ^ 2
  set H' : ℝ → ℝ := fun t ↦ 2 * (m - 1 : ℝ) * U t * U' t
  have hH_d : ∀ t ∈ Icc r R, HasDerivWithinAt H (H' t) (Icc r R) t := fun t ht ↦
    (((hU_c1.differentiableOn (by norm_num) t ht).hasDerivWithinAt.pow 2).const_mul _).congr_deriv
      (by dsimp only [H']; ring)
  have hH'_c : ContinuousOn H' (Icc r R) := (continuousOn_const.mul hU_c1.continuousOn).mul hU'_c
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hR.le hH_d
    (hH'_c.intervalIntegrable_of_Icc hR.le)
  rw [show H R = 0 by simp [H, U, hFR], zero_sub] at hftc
  have hpt : ∀ t ∈ Icc r R,
      U' t ^ 2 * t + ((m - 1 : ℝ) ^ 2 / t) * U t ^ 2 =
        F' t ^ 2 * t ^ (2 * m - 1) + H' t := fun t ht ↦ by
    rw [hU'_eq t ht]; dsimp only [H', U]; rw [hU'_eq t ht]
    rcases hm.eq_or_lt with rfl | hm2
    · simp
    · have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
      have hpow1 : t ^ (m - 1) = t ^ (m - 2) * t := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      have hpow2 : t ^ (2 * m - 1) = (t ^ (m - 1)) ^ 2 * t := by
        rw [← pow_mul, ← pow_succ, show (m - 1) * 2 + 1 = 2 * m - 1 by omega]
      rw [hm_cast, hpow2, hpow1]; field_simp [(hr.trans_le ht.1).ne']; ring
  have hsum : ∫ t in r..R, (U' t ^ 2 * t + ((m - 1 : ℝ) ^ 2 / t) * U t ^ 2) =
      (∫ t in r..R, F' t ^ 2 * t ^ (2 * m - 1)) - H r := by
    calc ∫ t in r..R, (U' t ^ 2 * t + ((m - 1 : ℝ) ^ 2 / t) * U t ^ 2)
        = ∫ t in r..R, (F' t ^ 2 * t ^ (2 * m - 1) + H' t) :=
          intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hR.le] at ht; exact hpt t ht
      _ = (∫ t in r..R, F' t ^ 2 * t ^ (2 * m - 1)) + ∫ t in r..R, H' t :=
          intervalIntegral.integral_add
            (((hF'_c.pow 2).mul (continuousOn_id.pow _)).intervalIntegrable_of_Icc hR.le)
            (hH'_c.intervalIntegrable_of_Icc hR.le)
      _ = (∫ t in r..R, F' t ^ 2 * t ^ (2 * m - 1)) - H r := by rw [hftc]; ring
  have hL : ∫ ρ in Ioo r R, deriv F ρ ^ 2 * ρ ^ (2 * m - 1) =
      ∫ t in r..R, F' t ^ 2 * t ^ (2 * m - 1) := by
    rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only [F']; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  have hR_eq : ∫ ρ in Ioo r R, (deriv (fun t ↦ t ^ (m - 1) * F t) ρ ^ 2 * ρ +
        ((m - 1 : ℝ) ^ 2 / ρ) * (ρ ^ (m - 1) * F ρ) ^ 2) =
      ∫ t in r..R, (U' t ^ 2 * t + ((m - 1 : ℝ) ^ 2 / t) * U t ^ 2) := by
    rw [intervalIntegral.integral_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only [U', U]; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  rw [hL, hR_eq, hsum]; dsimp only [H, U]; ring

/-- **Mode monotonicity of first Sturm–Liouville eigenvalues (`lem:monotone`)**:
$\mu_1 \le \mu_m$ for all $m \ge 1$ and $0 < r < R$. -/
theorem firstSLEigenvalue_one_le {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {m : ℕ} (hm : 1 ≤ m) :
    firstSLEigenvalue r R 1 ≤ firstSLEigenvalue r R m := by
  rw [firstSLEigenvalue_eq_kappaFirst_sq le_rfl hr hR, firstSLEigenvalue_eq_kappaFirst_sq hm hr hR]
  let κ := kappaFirst m r R
  let F₀ : ℝ → ℝ := mixedBesselProfile m r κ
  let U : ℝ → ℝ := fun t ↦ t ^ (m - 1) * F₀ t
  let w : ℝ → ℝ := fun t ↦ t ^ (2 * m - 1)
  obtain ⟨_, hF₀_c2, hF₀_R, _, _, _, _, hibp_int⟩ := mixedBesselProfile_kappaFirst_props hr hR hm
  have hw_c : ContinuousOn w (Icc r R) := continuousOn_id.pow _
  have hw_pos : ∀ t ∈ Icc r R, 0 < w t := fun t ht ↦ pow_pos (hr.trans_le ht.1) _
  have hibp : ∫ ρ in Ioo r R, deriv F₀ ρ ^ 2 * w ρ = κ ^ 2 * ∫ ρ in Ioo r R, F₀ ρ ^ 2 * w ρ := by
    rwa [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hibp_int
  have hU_c1 : ContDiffOn ℝ 1 U (Icc r R) :=
    (contDiffOn_id.pow (m - 1)).mul (hF₀_c2.of_le (by norm_num))
  have hpic := picone_ineq_real hr hR (m := 1) le_rfl hU_c1
    (by dsimp only [U, F₀, κ]; rw [hF₀_R, mul_zero])
  simp only [Nat.mul_one, Nat.reduceSub, pow_one] at hpic
  have hden_eq : ∫ ρ in Ioo r R, F₀ ρ ^ 2 * w ρ = ∫ ρ in Ioo r R, U ρ ^ 2 * ρ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
    dsimp only [U, w]
    rw [mul_pow, ← pow_mul, show ρ ^ (2 * m - 1) = ρ ^ ((m - 1) * 2) * ρ by
      rw [← pow_succ, show (m - 1) * 2 + 1 = 2 * m - 1 by omega]]
    ring
  have hU'_int : IntegrableOn (fun ρ ↦ deriv U ρ ^ 2 * ρ) (Ioo r R) := by
    have hc : ContinuousOn (fun ρ ↦ derivWithin U (Icc r R) ρ ^ 2 * ρ) (Icc r R) :=
      (((hU_c1.derivWithin (m := 0) (uniqueDiffOn_Icc hR) (by norm_num)).continuousOn).pow 2).mul
        continuousOn_id
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun ρ hρ ↦ ?_)
      measurableSet_Ioo
    dsimp only; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
  have hpot_int : IntegrableOn (fun ρ ↦ ((m - 1 : ℝ) ^ 2 / ρ) * U ρ ^ 2) (Ioo r R) :=
    ((continuousOn_const.div continuousOn_id fun ρ (hρ : ρ ∈ Icc r R) ↦ (hr.trans_le hρ.1).ne'
      ).mul (hU_c1.continuousOn.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have htr_ge : ∫ ρ in Ioo r R, deriv U ρ ^ 2 * ρ ≤ ∫ ρ in Ioo r R, deriv F₀ ρ ^ 2 * w ρ := by
    rw [radial_weighted_energy_transform hr hR hm (hF₀_c2.of_le (by norm_num)) hF₀_R,
      integral_add hU'_int hpot_int]
    have hpot_nn : 0 ≤ ∫ ρ in Ioo r R, ((m - 1 : ℝ) ^ 2 / ρ) * U ρ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ by
        have hρ_pos : 0 < ρ := hr.trans hρ.1; positivity
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hm)
    have hbdy_nn : 0 ≤ (m - 1 : ℝ) * (r ^ (m - 1) * F₀ r) ^ 2 := by positivity
    linarith
  have hI_pos : 0 < ∫ ρ in Ioo r R, F₀ ρ ^ 2 * w ρ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
    exact intervalIntegral.integral_pos hR ((hF₀_c2.continuousOn.pow 2).mul hw_c)
      (fun t ht ↦ mul_nonneg (sq_nonneg _) (hw_pos t (Ioc_subset_Icc_self ht)).le)
      ⟨(r + R) / 2, ⟨by linarith, by linarith⟩, mul_pos
        (sq_pos_of_pos (mixedBesselProfile_kappaFirst_pos hm hr hR ⟨by linarith, by linarith⟩))
        (hw_pos _ ⟨by linarith, by linarith⟩)⟩
  exact le_of_mul_le_mul_right (by rw [← hibp, hden_eq]; exact hpic.trans htr_ge) hI_pos

/-- Mode monotonicity of the smallest positive Bessel roots:
$\kappa_{1,1}(r, R) \le \kappa_{m,1}(r, R)$ for all $m \ge 1$ and $0 < r < R$. -/
theorem kappaFirst_one_le {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℕ} (hm : 1 ≤ m) :
    kappaFirst 1 r R ≤ kappaFirst m r R := by
  have hsq := firstSLEigenvalue_one_le hr hR hm
  rw [firstSLEigenvalue_eq_kappaFirst_sq le_rfl hr hR,
    firstSLEigenvalue_eq_kappaFirst_sq hm hr hR] at hsq
  nlinarith [kappaFirst_pos le_rfl hr hR, kappaFirst_pos hm hr hR]

/-- Mode-1 dominance of weighted Hardy operator norms (`lem:monotone`):
$\|T_m\| \le \|T_1\|$ for all $m \ge 1$. -/
theorem norm_hardyOpPos_le_one {r R : ℝ} (hr : 0 < r) (hR : r < R) {m : ℕ} (hm : 1 ≤ m) :
    ‖hardyOpPos r R hr hR m‖ ≤ ‖hardyOpPos r R hr hR 1‖ := by
  rw [norm_hardyOpPos_eq_two_div_kappaFirst hr hR hm,
    norm_hardyOpPos_eq_two_div_kappaFirst hr hR le_rfl]
  exact div_le_div_of_nonneg_left zero_le_two (kappaFirst_pos le_rfl hr hR)
    (kappaFirst_one_le hr hR hm)

/-- The supremum of positive-mode Hardy norms is attained at $m = 1$ (`lem:monotone`). -/
theorem iSup_norm_hardyOpPos_eq_one {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    (⨆ m : {m : ℕ // 1 ≤ m}, ‖hardyOpPos r R hr hR m.1‖) = ‖hardyOpPos r R hr hR 1‖ := by
  have : Nonempty {m : ℕ // 1 ≤ m} := ⟨⟨1, le_rfl⟩⟩
  have hbdd : BddAbove (Set.range fun m : {m : ℕ // 1 ≤ m} ↦ ‖hardyOpPos r R hr hR m.1‖) :=
    ⟨‖hardyOpPos r R hr hR 1‖, by rintro _ ⟨m, rfl⟩; exact norm_hardyOpPos_le_one hr hR m.2⟩
  exact le_antisymm (ciSup_le fun m ↦ norm_hardyOpPos_le_one hr hR m.2)
    (le_ciSup hbdd ⟨1, le_rfl⟩)

/-- **Sharp $L^2$-norm of the Cauchy transform on a circular annulus (`thm:norm-annulus`)**:
$\|C_{A(r, R)}\|_{L^2(A) \to L^2(A)} = 2 / \kappa_{1,1}(r, R)$ for all $0 < r < R$. -/
theorem norm_annulusCauchyOp_eq_two_div_kappaFirst_one {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ‖annulusCauchyOp r R‖ = 2 / kappaFirst 1 r R := by
  rw [norm_annulusCauchyOp_eq_iSup_hardyOpPos hr hR, iSup_norm_hardyOpPos_eq_one hr hR,
    norm_hardyOpPos_eq_two_div_kappaFirst hr hR le_rfl]

end Papers.arxiv_2602_13734

end
