module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minyoung Kim, "Linear stability of
   electroconvection in a viscoelastic electrolyte: polymeric-work pathways and eigenmode
   selection", arXiv:2610.02474 (v1), https://arxiv.org/abs/2610.02474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02474.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Steady Base State, Charge Density, Continuous Spectrum, and Non-Vacuity

This module verifies the analytical Poiseuille/Oldroyd-B base state against the full 2D
governing PDE system, defines the perturbation charge density and extended space-charge (ESC)
thickness from Section 3.2, characterizes the continuous-spectrum dispersion branches and their
temporal-convention wave-speed transform, and constructs joint non-vacuity witnesses for both the
full 2D PDE system and the coupled linearized generalized eigenvalue problem.

## Main declarations

* `Papers.«arxiv-2610.02474».poiseuille_baseConformation_solves_steady_oldroydB`,
  `Papers.«arxiv-2610.02474».poiseuille_baseState_solves_full_pde`,
  `Papers.«arxiv-2610.02474».isSteadyBaseElectrolyteOn_ne_zero`: Base-state PDE verification.
* `Papers.«arxiv-2610.02474».perturbationChargeDensity`,
  `Papers.«arxiv-2610.02474».escThickness`,
  `Papers.«arxiv-2610.02474».perturbationChargeDensity_eq_poisson`: Charge density and ESC scale.
* `Papers.«arxiv-2610.02474».responseFactor_eq_zero_iff`,
  `Papers.«arxiv-2610.02474».effectiveViscosity_eq_zero_iff`,
  `Papers.«arxiv-2610.02474».continuousSpectrum_re_neg`,
  `Papers.«arxiv-2610.02474».continuousSpectrum_growthRate_div_k`,
  `Papers.«arxiv-2610.02474».eigenvalue_waveSpeed_iff`,
  `Papers.«arxiv-2610.02474».continuousSpectrum_waveSpeed_im`: Continuous-spectrum roots.
* `Papers.«arxiv-2610.02474».poiseuille_steady_oldroydB_full_pde_witness`,
  `Papers.«arxiv-2610.02474».satisfiesLinearizedEigenproblemOn_nontrivial_witness`: Witnesses.

## Source correspondence

Formalizes Section 2.2 (`eq:basec+`--`eq:baseAyy`), Section 3.2 (`FLMguide.tex:522`),
Section 3.5.4 (`FLMguide.tex:1257-1267`), and Appendix A.3 (`FLMguide.tex:1951-1965`) of
`FLMguide.tex` (`arXiv:2610.02474v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2610_02474

open MeasureTheory Set

/-! ### 1. Steady Poiseuille and Oldroyd-B Base State -/

/-- Derivative of the base Poiseuille velocity profile $\bar{U}(y) = y(2 - y)$. -/
theorem deriv_poiseuilleBaseVel (y : ℝ) :
    deriv poiseuilleBaseVel y = poiseuilleBaseShear y := by
  have hp : HasDerivAt (fun s : ℝ ↦ s * (2 - s)) (1 * (2 - y) + y * (0 - 1)) y :=
    (hasDerivAt_id y).mul ((hasDerivAt_const y 2).sub (hasDerivAt_id y))
  have h : HasDerivAt poiseuilleBaseVel (2 - 2 * y) y := by
    convert hp using 1
    · ext s; simp
    · ring
  rw [h.deriv, poiseuilleBaseShear_apply]

/-- Derivative of the base Poiseuille shear rate $g(y) = 2 - 2y$. -/
theorem deriv_poiseuilleBaseShear (y : ℝ) : deriv poiseuilleBaseShear y = -2 := by
  have hp : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (0 - 2 * 1) y :=
    (hasDerivAt_const y 2).sub ((hasDerivAt_id y).const_mul 2)
  have h : HasDerivAt poiseuilleBaseShear (-2) y := by
    convert hp using 1
    · ext s; simp
    · ring
  exact h.deriv

/-- Second derivative of the base Poiseuille velocity profile $\bar{U}(y) = y(2 - y)$. -/
theorem deriv_deriv_poiseuilleBaseVel (y : ℝ) : deriv (deriv poiseuilleBaseVel) y = -2 := by
  have hfn : deriv poiseuilleBaseVel = poiseuilleBaseShear := funext deriv_poiseuilleBaseVel
  rw [hfn, deriv_poiseuilleBaseShear]

/-- Derivative of the base streamwise conformation component $\bar{A}_{xx}(y)$. -/
theorem deriv_baseAxx (Wi y : ℝ) : deriv (baseAxx Wi) y = -8 * Wi ^ 2 * (2 - 2 * y) := by
  have hg : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * Wi) (-2 * Wi) y := by
    have h1 := ((hasDerivAt_const y 2).sub ((hasDerivAt_id y).const_mul 2)).mul_const Wi
    convert h1 using 1
    · ext s; simp
    · ring
  have hp : HasDerivAt (baseAxx Wi) (-8 * Wi ^ 2 * (2 - 2 * y)) y := by
    have h2 := ((hg.pow 2).const_mul 2).add (hasDerivAt_const y 1)
    convert h2 using 1
    · ext s; simp
    · ring
  exact hp.deriv

/-- Derivative of the base shear conformation component $\bar{A}_{xy}(y)$. -/
theorem deriv_baseAxy (Wi y : ℝ) : deriv (baseAxy Wi) y = -2 * Wi := by
  have h : HasDerivAt (baseAxy Wi) (-2 * Wi) y := by
    have h1 := ((hasDerivAt_const y 2).sub ((hasDerivAt_id y).const_mul 2)).mul_const Wi
    convert h1 using 1
    · ext s; simp
    · ring
  exact h.deriv

/-- Derivative of the base wall-normal conformation component $\bar{A}_{yy}(y) = 1$. -/
theorem deriv_baseAyy (Wi y : ℝ) : deriv (baseAyy Wi) y = 0 := by
  have hfun : baseAyy Wi = fun _ ↦ (1 : ℝ) := by ext s; simp
  rw [hfun, deriv_const]

/-- Streamwise derivative of the steady base pressure $\partial_x \bar{p} = -2$. -/
theorem pdx_basePressure (RaE Pe : ℝ) (phiBar : ℝ → ℝ) (x y t : ℝ) :
    pdx (fun x' y' _ ↦ basePressure RaE Pe phiBar x' y') x y t = -2 := by
  rw [pdx_apply]
  have h : HasDerivAt (fun s ↦ basePressure RaE Pe phiBar s y) (-2) x := by
    have h1 := ((hasDerivAt_id x).const_mul (-2)).add
      (hasDerivAt_const x ((RaE / (2 * Pe)) * (deriv phiBar y) ^ 2))
    convert h1 using 1
    · ext s; simp
    · ring
  exact h.deriv

/-- Wall-normal derivative of the steady base pressure
$\partial_y \bar{p} = \frac{Ra_E}{Pe} \bar{\phi}' \bar{\phi}''$. -/
theorem pdy_basePressure (RaE Pe : ℝ) (phiBar : ℝ → ℝ) {y : ℝ}
    (hphi : DifferentiableAt ℝ (deriv phiBar) y) (x t : ℝ) :
    pdy (fun x' y' _ ↦ basePressure RaE Pe phiBar x' y') x y t =
      (RaE / Pe) * deriv phiBar y * deriv (deriv phiBar) y := by
  rw [pdy_apply]
  have hsq : HasDerivAt (fun s ↦ (deriv phiBar s) ^ 2)
      (2 * deriv phiBar y * deriv (deriv phiBar) y) y := by
    convert (hphi.hasDerivAt.pow 2) using 1; ring
  have h : HasDerivAt (fun s ↦ basePressure RaE Pe phiBar x s)
      ((RaE / Pe) * deriv phiBar y * deriv (deriv phiBar) y) y := by
    have h1 := (hasDerivAt_const y (-2 * x)).add (hsq.const_mul (RaE / (2 * Pe)))
    convert h1 using 1
    · ext s; simp
    · ring
  exact h.deriv

/-- The Poiseuille velocity profile $\bar{U}(y) = y(2 - y)$ with $v = 0$ and the analytical
base conformation tensor $\bar{\mathsf{A}}(y)$ satisfy incompressibility and the steady
Oldroyd-B constitutive equation for any $Wi \neq 0$. -/
theorem poiseuille_baseConformation_solves_steady_oldroydB {Wi : ℝ} (hWi : Wi ≠ 0)
    (x y t : ℝ) :
    let u := fun _ y' _ ↦ poiseuilleBaseVel y'
    let v := fun _ _ _ : ℝ ↦ (0 : ℝ)
    let A := fun _ y' _ ↦ baseConformation Wi y'
    divVec2D u v x y t = 0 ∧
    upperConvectedLHS u v A x y t =
      -(1 / Wi) • (A x y t - (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  dsimp only
  constructor
  · simp [divVec2D_apply, pdx_apply, pdy_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [upperConvectedLHS_apply, matDeriv2D_apply, adv2D_apply, pdt_apply, pdx_apply,
        pdy_apply, velGradMat_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, smul_eq_mul, deriv_const,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, Fin.ext_iff, zero_ne_one, one_ne_zero,
        ↓reduceIte, baseConformation_apply, baseAxx_apply, baseAxy_apply, baseAyy_apply]
    · rw [deriv_poiseuilleBaseVel, poiseuilleBaseShear_apply]
      field_simp [hWi]; ring
    · rw [deriv_poiseuilleBaseVel, poiseuilleBaseShear_apply]
      field_simp [hWi]; ring
    · rw [deriv_poiseuilleBaseVel, poiseuilleBaseShear_apply]
      field_simp [hWi]; ring
    · simp

/-- Combined with a steady 1D Poisson--Nernst--Planck base state on `[0, 2]`, the Poiseuille
velocity, base pressure, and analytical Oldroyd-B conformation tensor form an exact steady
solution of the full 2D governing PDE system on `[0, 2]` for $Wi \neq 0$. -/
theorem poiseuille_baseState_solves_full_pde {β Wi RaE Pe V ε : ℝ}
    (hWi : Wi ≠ 0) {cPosBar cNegBar phiBar : ℝ → ℝ}
    (hbase : IsSteadyBaseElectrolyteOn V ε cPosBar cNegBar phiBar) :
    IsElectroconvectionSolution {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc (0 : ℝ) 2} β Wi RaE Pe V ε
      (fun _ y _ ↦ poiseuilleBaseVel y)
      (fun _ _ _ ↦ 0)
      (fun x y _ ↦ basePressure RaE Pe phiBar x y)
      (fun _ y _ ↦ cPosBar y)
      (fun _ y _ ↦ cNegBar y)
      (fun _ y _ ↦ phiBar y)
      (fun _ y _ ↦ baseConformation Wi y) := by
  rw [isSteadyBaseElectrolyteOn_iff] at hbase
  rcases hbase with ⟨_, _, _, _, _, hphi', _, _, _, _, _, hode⟩
  rw [isElectroconvectionSolution_iff]
  intro q hq
  rcases hode q.2.1 hq with ⟨hcPos, hcNeg, hphiEq⟩
  have hcon := poiseuille_baseConformation_solves_steady_oldroydB hWi q.1 q.2.1 q.2.2
  refine ⟨isSymm_baseConformation Wi q.2.1, hcon.1, ?_, ?_, ?_, ?_, ?_, hcon.2⟩
  · have hpx : pdx (fun x' y' _ ↦ basePressure RaE Pe phiBar x' y') q.1 q.2.1 q.2.2 = -2 :=
      pdx_basePressure RaE Pe phiBar q.1 q.2.1 q.2.2
    have hlu : lap2D (fun _ y' _ ↦ poiseuilleBaseVel y') q.1 q.2.1 q.2.2 = -2 := by
      simp only [lap2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add]
      exact deriv_deriv_poiseuilleBaseVel q.2.1
    have hdivA0 :
        matDivVec2D (fun _ y' _ ↦ baseConformation Wi y') q.1 q.2.1 q.2.2 0 = -2 * Wi := by
      simp only [matDivVec2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add,
        baseConformation_apply]
      exact deriv_baseAxy Wi q.2.1
    have hpxPhi : pdx (fun _ y' _ ↦ phiBar y') q.1 q.2.1 q.2.2 = 0 := by
      simp only [pdx_apply, deriv_const]
    rw [hpx, hlu, hdivA0, hpxPhi]
    field_simp [hWi]; ring
  · have hpy : pdy (fun x' y' _ ↦ basePressure RaE Pe phiBar x' y') q.1 q.2.1 q.2.2 =
        (RaE / Pe) * deriv phiBar q.2.1 * deriv (deriv phiBar) q.2.1 :=
      pdy_basePressure RaE Pe phiBar (hphi' q.2.1) q.1 q.2.2
    have hlv : lap2D (fun _ _ _ : ℝ ↦ (0 : ℝ)) q.1 q.2.1 q.2.2 = 0 := by
      simp only [lap2D_apply, pdx_apply, pdy_apply, deriv_const, add_zero]
    have hdivA1 :
        matDivVec2D (fun _ y' _ ↦ baseConformation Wi y') q.1 q.2.1 q.2.2 1 = 0 := by
      simp only [matDivVec2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add,
        baseConformation_apply]
      exact deriv_baseAyy Wi q.2.1
    have hlPhi :
        lap2D (fun _ y' _ ↦ phiBar y') q.1 q.2.1 q.2.2 = deriv (deriv phiBar) q.2.1 := by
      simp only [lap2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add]
    have hpyPhi : pdy (fun _ y' _ ↦ phiBar y') q.1 q.2.1 q.2.2 = deriv phiBar q.2.1 := by
      simp only [pdy_apply]
    rw [hpy, hlv, hdivA1, hlPhi, hpyPhi]; ring
  · simp only [pdt_apply, adv2D_apply, pdx_apply, pdy_apply, gradDot2D_apply, lap2D_apply,
      deriv_const, mul_zero, zero_mul, add_zero, zero_add]
    have hcPos' : V * (deriv cPosBar q.2.1 * deriv phiBar q.2.1 +
        cPosBar q.2.1 * deriv (deriv phiBar) q.2.1) + deriv (deriv cPosBar) q.2.1 = 0 := by
      linarith
    rw [hcPos', mul_zero]
  · simp only [pdt_apply, adv2D_apply, pdx_apply, pdy_apply, gradDot2D_apply, lap2D_apply,
      deriv_const, mul_zero, zero_mul, add_zero, zero_add]
    have hcNeg' : V * (deriv cNegBar q.2.1 * deriv phiBar q.2.1 +
        cNegBar q.2.1 * deriv (deriv phiBar) q.2.1) - deriv (deriv cNegBar) q.2.1 = 0 := by
      linarith
    rw [hcNeg', mul_zero]
  · simp only [lap2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add]
    exact hphiEq

/-- Any steady base electrolyte state on `[0, 2]` requires both $V \neq 0$ and
$\varepsilon \neq 0$, as $V = 0$ or $\varepsilon = 0$ forces $\bar{c}_+ = \bar{c}_- = 2.5$
everywhere on `[0, 2]`, contradicting $\int_0^2 \bar{c}_-\,dy = 2$. -/
theorem isSteadyBaseElectrolyteOn_ne_zero {V ε : ℝ} {cPosBar cNegBar phiBar : ℝ → ℝ}
    (hbase : IsSteadyBaseElectrolyteOn V ε cPosBar cNegBar phiBar) :
    V ≠ 0 ∧ ε ≠ 0 := by
  rw [isSteadyBaseElectrolyteOn_iff] at hbase
  rcases hbase with ⟨hcPd, hcPd', _, _, _, _, hcP0, hcP2, hcNint, _, _, hode⟩
  have hcontra : V = 0 ∨ ε = 0 → False := by
    intro h0
    have heq : ∀ y ∈ Icc (0 : ℝ) 2, cPosBar y = cNegBar y := by
      intro y hy
      have hpe := (hode y hy).2.2
      rcases h0 with rfl | rfl <;> simp at hpe <;> linarith
    have hd2 : ∀ y ∈ Ioo (0 : ℝ) 2, deriv (deriv cPosBar) y = 0 := by
      intro y hy
      have hyc : y ∈ Icc (0 : ℝ) 2 := Ioo_subset_Icc_self hy
      rcases h0 with rfl | _
      · have h1 := (hode y hyc).1; simpa using h1
      · have hloc : cNegBar =ᶠ[nhds y] cPosBar := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          exact (heq z (Ioo_subset_Icc_self hz)).symm
        have hd1_loc : deriv cNegBar =ᶠ[nhds y] deriv cPosBar := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          have hz' : cNegBar =ᶠ[nhds z] cPosBar := by
            filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
            exact (heq w (Ioo_subset_Icc_self hw)).symm
          exact hz'.deriv_eq
        have h1 := (hode y hyc).1
        have h2 := (hode y hyc).2.1
        rw [hloc.deriv_eq, hd1_loc.deriv_eq, ← heq y hyc] at h2
        linarith
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope cPosBar (by norm_num : (0 : ℝ) < 2)
      hcPd.continuous.continuousOn hcPd.differentiableOn
    have hc0 : deriv cPosBar c = 0 := by rw [hcmvt, hcP0, hcP2]; norm_num
    have hd1_zero : ∀ y ∈ Ioo (0 : ℝ) 2, deriv cPosBar y = 0 := by
      intro y hy
      rcases lt_trichotomy y c with hyc | rfl | hcy
      · obtain ⟨d, hd, hdm⟩ := exists_deriv_eq_slope (deriv cPosBar) hyc
          hcPd'.continuous.continuousOn hcPd'.differentiableOn
        rw [hd2 d ⟨hy.1.trans hd.1, hd.2.trans hc.2⟩] at hdm
        have hsub : deriv cPosBar c - deriv cPosBar y = 0 :=
          (div_eq_zero_iff.mp hdm.symm).resolve_right (sub_ne_zero.mpr hyc.ne')
        linarith
      · exact hc0
      · obtain ⟨d, hd, hdm⟩ := exists_deriv_eq_slope (deriv cPosBar) hcy
          hcPd'.continuous.continuousOn hcPd'.differentiableOn
        rw [hd2 d ⟨hc.1.trans hd.1, hd.2.trans hy.2⟩] at hdm
        have hsub : deriv cPosBar y - deriv cPosBar c = 0 :=
          (div_eq_zero_iff.mp hdm.symm).resolve_right (sub_ne_zero.mpr hcy.ne')
        linarith
    have hcP_const : ∀ y ∈ Icc (0 : ℝ) 2, cPosBar y = 2.5 := by
      intro y hy
      rcases eq_or_lt_of_le hy.1 with rfl | hy0
      · exact hcP0
      · obtain ⟨d, hd, hdm⟩ := exists_deriv_eq_slope cPosBar hy0
          hcPd.continuous.continuousOn hcPd.differentiableOn
        rw [hd1_zero d ⟨hd.1, hd.2.trans_le hy.2⟩] at hdm
        have hsub : cPosBar y - cPosBar 0 = 0 :=
          (div_eq_zero_iff.mp hdm.symm).resolve_right (sub_ne_zero.mpr hy0.ne')
        linarith
    have hcongr : EqOn cNegBar (fun _ ↦ (2.5 : ℝ)) (Icc (0 : ℝ) 2) := fun y hy ↦ by
      rw [← heq y hy, hcP_const y hy]
    have hint : (∫ y in (0 : ℝ)..2, cNegBar y) = ∫ _ in (0 : ℝ)..2, (2.5 : ℝ) :=
      intervalIntegral.integral_congr (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)])
    rw [hint, intervalIntegral.integral_const, smul_eq_mul] at hcNint
    norm_num at hcNint
  exact ⟨fun hV ↦ hcontra (Or.inl hV), fun hE ↦ hcontra (Or.inr hE)⟩

/-! ### 2. Perturbation Charge Density and ESC Thickness -/

/-- Perturbation charge density $\hat{\rho}_E = \hat{c}_+ - \hat{c}_-$. -/
def perturbationChargeDensity (cPosHat cNegHat : ℝ → ℂ) (y : ℝ) : ℂ :=
  cPosHat y - cNegHat y

/-- Definitional unfolding of `perturbationChargeDensity`. -/
theorem perturbationChargeDensity_def :
    perturbationChargeDensity = fun cPosHat cNegHat y ↦ cPosHat y - cNegHat y := (rfl)

/-- Evaluation of `perturbationChargeDensity`. -/
@[simp] theorem perturbationChargeDensity_apply (cPosHat cNegHat : ℝ → ℂ) (y : ℝ) :
    perturbationChargeDensity cPosHat cNegHat y = cPosHat y - cNegHat y := (rfl)

/-- Extended space-charge (ESC) layer thickness
$L_{\mathrm{ESC}} = 1.1\,\varepsilon^{2/3}\left(V + \frac{2}{3}\ln \varepsilon\right)^{2/3}$. -/
def escThickness (V ε : ℝ) : ℝ :=
  1.1 * ε ^ (2 / 3 : ℝ) * (V + (2 / 3 : ℝ) * Real.log ε) ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `escThickness`. -/
theorem escThickness_def :
    escThickness = fun V ε ↦
      1.1 * ε ^ (2 / 3 : ℝ) * (V + (2 / 3 : ℝ) * Real.log ε) ^ (2 / 3 : ℝ) := (rfl)

/-- Evaluation of `escThickness`. -/
@[simp] theorem escThickness_apply (V ε : ℝ) :
    escThickness V ε =
      1.1 * ε ^ (2 / 3 : ℝ) * (V + (2 / 3 : ℝ) * Real.log ε) ^ (2 / 3 : ℝ) := (rfl)

/-- Positivity of `escThickness` whenever $\varepsilon > 0$ and
$V + \frac{2}{3}\ln \varepsilon > 0$. -/
theorem escThickness_pos {V ε : ℝ} (hε : 0 < ε) (hV : 0 < V + (2 / 3 : ℝ) * Real.log ε) :
    0 < escThickness V ε := by
  rw [escThickness_apply]
  positivity

/-- The perturbation charge density equals $-2\varepsilon^2 V (D^2 - k^2)\hat{\phi}$ via the
linearized Poisson equation. -/
theorem perturbationChargeDensity_eq_poisson {ε V k : ℝ}
    {phiHat cPosHat cNegHat : ℝ → ℂ} {y : ℝ}
    (hpoisson : -2 * (ε : ℂ) ^ 2 * (V : ℂ) *
      (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) = cPosHat y - cNegHat y) :
    perturbationChargeDensity cPosHat cNegHat y =
      -2 * (ε : ℂ) ^ 2 * (V : ℂ) *
        (deriv (deriv phiHat) y - (k : ℂ) ^ 2 * phiHat y) := by
  rw [perturbationChargeDensity_apply, hpoisson]

/-! ### 3. Continuous-Spectrum Dispersion Roots and Temporal Transform -/

/-- The polymer response factor $\Lambda = \sigma + ik\bar{U}(y) + Wi^{-1}$ vanishes iff
$\sigma = -Wi^{-1} - ik\bar{U}(y)$. -/
theorem responseFactor_eq_zero_iff (Wi k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ) :
    σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) = 0 ↔
      σ = -((Wi⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ) := by
  constructor <;> intro h <;> linear_combination h

/-- The effective viscoelastic viscosity $\beta + \frac{1 - \beta}{Wi\,\Lambda}$ vanishes
iff $\sigma = -(\beta Wi)^{-1} - ik\bar{U}(y)$ (for $\beta \neq 0$, $Wi \neq 0$,
$\Lambda \neq 0$). -/
theorem effectiveViscosity_eq_zero_iff {β Wi : ℝ} (hβ : β ≠ 0) (hWi : Wi ≠ 0)
    (k : ℝ) (σ : ℂ) (Ubar : ℝ → ℝ) (y : ℝ)
    (hLam : σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) ≠ 0) :
    (β : ℂ) + (((1 - β) / Wi : ℝ) : ℂ) /
        (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ)) = 0 ↔
      σ = -(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ) := by
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hWiC : (Wi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWi
  constructor
  · intro h
    have hmul : (β : ℂ) * (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + (Wi : ℂ)⁻¹) +
        (1 - (β : ℂ)) / (Wi : ℂ) = 0 := by
      have h1 := congrArg (fun z ↦ z * (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) +
        ((Wi⁻¹ : ℝ) : ℂ))) h
      push_cast at h1
      rw [add_mul, div_mul_cancel₀ _ (by simpa using hLam), zero_mul] at h1
      exact h1
    apply mul_left_cancel₀ hβC
    calc (β : ℂ) * σ
        = (β : ℂ) * (σ + Complex.I * (k : ℂ) * (Ubar y : ℂ) + (Wi : ℂ)⁻¹) +
            (1 - (β : ℂ)) / (Wi : ℂ) -
            ((β : ℂ) * (Complex.I * (k : ℂ) * (Ubar y : ℂ)) + (Wi : ℂ)⁻¹) := by
          field_simp [hWiC]; ring
      _ = 0 - ((β : ℂ) * (Complex.I * (k : ℂ) * (Ubar y : ℂ)) + (Wi : ℂ)⁻¹) := by rw [hmul]
      _ = (β : ℂ) * (-(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)) := by
          push_cast; field_simp [hβC, hWiC]; ring
  · intro h
    rw [h] at hLam ⊢
    have heq : -(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ) +
        Complex.I * (k : ℂ) * (Ubar y : ℂ) + ((Wi⁻¹ : ℝ) : ℂ) =
        ((β : ℂ) - 1) / ((β : ℂ) * (Wi : ℂ)) := by
      push_cast; field_simp [hβC, hWiC]; ring
    have hLam' : ((β : ℂ) - 1) / ((β : ℂ) * (Wi : ℂ)) ≠ 0 := by rwa [← heq]
    have hβ1 : (β : ℂ) - 1 ≠ 0 := fun h0 ↦ hLam' (by rw [h0, zero_div])
    rw [heq]
    push_cast
    field_simp [hβC, hWiC, hβ1]
    ring

/-- Both continuous-spectrum dispersion roots have strictly negative growth rate $\sigma_r < 0$
whenever $\beta > 0$ and $Wi > 0$. -/
theorem continuousSpectrum_re_neg {β Wi : ℝ} (hβ : 0 < β) (hWi : 0 < Wi)
    (k : ℝ) (Ubar : ℝ → ℝ) (y : ℝ) :
    (-((Wi⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re < 0 ∧
    (-(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re < 0 := by
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
  exact ⟨neg_lt_zero.mpr (inv_pos.mpr hWi), neg_lt_zero.mpr (inv_pos.mpr (mul_pos hβ hWi))⟩

/-- Dividing the two continuous-spectrum growth rates by $k \neq 0$ yields $-(k Wi)^{-1}$ and
$-(\beta k Wi)^{-1}$. -/
theorem continuousSpectrum_growthRate_div_k {β Wi k : ℝ} (hk : k ≠ 0) (Ubar : ℝ → ℝ) (y : ℝ) :
    (-((Wi⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re / k = -(k * Wi)⁻¹ ∧
    (-(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re / k = -(β * k * Wi)⁻¹ := by
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
  constructor <;> field_simp [hk]

/-- Equivalence between the temporal convention $\hat{q}(y)e^{ikx+\sigma t}$ and the
spatial-phase-speed convention $\hat{q}(y)e^{ik(x-ct)}$ ($\sigma = -ikc$) for $k \neq 0$. -/
theorem eigenvalue_waveSpeed_iff {k : ℝ} (hk : k ≠ 0) (σ c : ℂ) :
    σ = -Complex.I * (k : ℂ) * c ↔ σ.re = k * c.im ∧ -σ.im / k = c.re := by
  constructor
  · intro h
    rw [h]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
      Complex.mul_im, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_sub, neg_mul]
    exact ⟨by ring, by field_simp [hk]; ring⟩
  · rintro ⟨hre, him⟩
    apply Complex.ext
    · rw [hre]
      simp [Complex.mul_re, Complex.mul_im]
    · calc σ.im = -(k * (-σ.im / k)) := by field_simp [hk]
        _ = -(k * c.re) := by rw [him]
        _ = (-Complex.I * (k : ℂ) * c).im := by
          simp [Complex.mul_im, Complex.mul_re]

/-- In the $e^{ik(x-ct)}$ convention with $k \neq 0$, the two continuous-spectrum dispersion
branches have imaginary wave-speed parts $c_i = -(k Wi)^{-1}$ and $-(\beta k Wi)^{-1}$. -/
theorem continuousSpectrum_waveSpeed_im {β Wi k : ℝ} (hk : k ≠ 0) (Ubar : ℝ → ℝ) (y : ℝ)
    {c₁ c₂ : ℂ}
    (hc₁ : -((Wi⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ) =
      -Complex.I * (k : ℂ) * c₁)
    (hc₂ : -(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ) =
      -Complex.I * (k : ℂ) * c₂) :
    c₁.im = -(k * Wi)⁻¹ ∧ c₂.im = -(β * k * Wi)⁻¹ := by
  have h1 := (eigenvalue_waveSpeed_iff hk _ c₁).mp hc₁
  have h2 := (eigenvalue_waveSpeed_iff hk _ c₂).mp hc₂
  have hg := continuousSpectrum_growthRate_div_k (β := β) (Wi := Wi) hk Ubar y
  constructor
  · calc c₁.im = (-((Wi⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re / k := by
          rw [h1.1]; field_simp [hk]
      _ = -(k * Wi)⁻¹ := hg.1
  · calc c₂.im = (-(((β * Wi)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ) * (Ubar y : ℂ)).re / k := by
          rw [h2.1]; field_simp [hk]
      _ = -(β * k * Wi)⁻¹ := hg.2

/-! ### 4. Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity of `IsElectroconvectionSolution` on the channel `[0, 2]` with non-zero
Poiseuille velocity and non-identity symmetric Oldroyd-B conformation tensor. -/
theorem poiseuille_steady_oldroydB_full_pde_witness :
    ∃ (u v p cPos cNeg phi : ℝ → ℝ → ℝ → ℝ)
      (A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      u 0 1 0 ≠ 0 ∧ A 0 0 0 0 0 ≠ 1 ∧
      IsElectroconvectionSolution {q : ℝ × ℝ × ℝ | q.2.1 ∈ Icc (0 : ℝ) 2}
        (1 / 2) 1 1 1 1 1 u v p cPos cNeg phi A := by
  let u : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ poiseuilleBaseVel y
  let v : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let p : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ -2 * x
  let cPos : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  let cNeg : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  let phi : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let A : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ y _ ↦ baseConformation 1 y
  refine ⟨u, v, p, cPos, cNeg, phi, A, ?_, ?_, ?_⟩
  · simp [u, poiseuilleBaseVel_apply]; norm_num
  · norm_num [A, baseConformation_apply, baseAxx_apply]
  · rw [isElectroconvectionSolution_iff]
    intro q _
    have hcon := poiseuille_baseConformation_solves_steady_oldroydB (Wi := 1) one_ne_zero
      q.1 q.2.1 q.2.2
    refine ⟨isSymm_baseConformation 1 q.2.1, hcon.1, ?_, ?_, ?_, ?_, ?_, hcon.2⟩
    · have hpx : pdx p q.1 q.2.1 q.2.2 = -2 := by
        rw [pdx_apply]
        have hp : HasDerivAt (fun s ↦ p s q.2.1 q.2.2) (-2) q.1 := by
          simpa [p] using (hasDerivAt_id q.1).const_mul (-2)
        exact hp.deriv
      have hlu : lap2D u q.1 q.2.1 q.2.2 = -2 := by
        simp only [u, lap2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add]
        exact deriv_deriv_poiseuilleBaseVel q.2.1
      have hdivA0 : matDivVec2D A q.1 q.2.1 q.2.2 0 = -2 := by
        simp only [A, matDivVec2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add,
          baseConformation_apply]
        rw [deriv_baseAxy]; norm_num
      have hpxPhi : pdx phi q.1 q.2.1 q.2.2 = 0 := by simp only [phi, pdx_apply, deriv_const]
      rw [hpx, hlu, hdivA0, hpxPhi]; norm_num
    · have hpy : pdy p q.1 q.2.1 q.2.2 = 0 := by simp [p, pdy_apply]
      have hlv : lap2D v q.1 q.2.1 q.2.2 = 0 := by simp [v, lap2D_apply, pdx_apply, pdy_apply]
      have hdivA1 : matDivVec2D A q.1 q.2.1 q.2.2 1 = 0 := by
        simp only [A, matDivVec2D_apply, pdx_apply, pdy_apply, deriv_const, zero_add,
          baseConformation_apply]
        exact deriv_baseAyy 1 q.2.1
      have hpyPhi : pdy phi q.1 q.2.1 q.2.2 = 0 := by simp [phi, pdy_apply]
      rw [hpy, hlv, hdivA1, hpyPhi]; norm_num
    · simp [cPos, phi, pdt_apply, adv2D_apply, pdx_apply, pdy_apply, gradDot2D_apply,
        lap2D_apply]
    · simp [cNeg, phi, pdt_apply, adv2D_apply, pdx_apply, pdy_apply, gradDot2D_apply,
        lap2D_apply]
    · simp [phi, cPos, cNeg, lap2D_apply, pdx_apply, pdy_apply]

private def trig4 (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) (y : ℝ) : ℂ :=
  a₁ * (Real.sin (1 * Real.pi * y / 2) : ℂ) + b₁ * (Real.cos (1 * Real.pi * y / 2) : ℂ) +
  a₃ * (Real.sin (3 * Real.pi * y / 2) : ℂ) + b₃ * (Real.cos (3 * Real.pi * y / 2) : ℂ) +
  a₅ * (Real.sin (5 * Real.pi * y / 2) : ℂ) + b₅ * (Real.cos (5 * Real.pi * y / 2) : ℂ) +
  a₇ * (Real.sin (7 * Real.pi * y / 2) : ℂ) + b₇ * (Real.cos (7 * Real.pi * y / 2) : ℂ)

private lemma hasDerivAt_sin_mode (m y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (m * Real.pi * s / 2) : ℂ))
      (((m * Real.pi / 2 : ℝ) : ℂ) * (Real.cos (m * Real.pi * y / 2) : ℂ)) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ m * Real.pi * s / 2) (m * Real.pi / 2) y := by
    simpa [mul_one] using ((hasDerivAt_id y).const_mul (m * Real.pi)).div_const 2
  have hcomp := (Real.hasDerivAt_sin (m * Real.pi * y / 2)).comp y hlin
  exact (HasDerivAt.ofReal_comp hcomp).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_cos_mode (m y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (m * Real.pi * s / 2) : ℂ))
      (-((m * Real.pi / 2 : ℝ) : ℂ) * (Real.sin (m * Real.pi * y / 2) : ℂ)) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ m * Real.pi * s / 2) (m * Real.pi / 2) y := by
    simpa [mul_one] using ((hasDerivAt_id y).const_mul (m * Real.pi)).div_const 2
  have hcomp := (Real.hasDerivAt_cos (m * Real.pi * y / 2)).comp y hlin
  exact (HasDerivAt.ofReal_comp hcomp).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_trig4 (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) (y : ℝ) :
    HasDerivAt (trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇)
      (trig4 (-b₁ * ((Real.pi / 2 : ℝ) : ℂ)) (a₁ * ((Real.pi / 2 : ℝ) : ℂ))
        (-b₃ * ((3 * Real.pi / 2 : ℝ) : ℂ)) (a₃ * ((3 * Real.pi / 2 : ℝ) : ℂ))
        (-b₅ * ((5 * Real.pi / 2 : ℝ) : ℂ)) (a₅ * ((5 * Real.pi / 2 : ℝ) : ℂ))
        (-b₇ * ((7 * Real.pi / 2 : ℝ) : ℂ)) (a₇ * ((7 * Real.pi / 2 : ℝ) : ℂ)) y) y := by
  have h1 := ((hasDerivAt_sin_mode 1 y).const_mul a₁).add ((hasDerivAt_cos_mode 1 y).const_mul b₁)
  have h3 := ((hasDerivAt_sin_mode 3 y).const_mul a₃).add ((hasDerivAt_cos_mode 3 y).const_mul b₃)
  have h5 := ((hasDerivAt_sin_mode 5 y).const_mul a₅).add ((hasDerivAt_cos_mode 5 y).const_mul b₅)
  have h7 := ((hasDerivAt_sin_mode 7 y).const_mul a₇).add ((hasDerivAt_cos_mode 7 y).const_mul b₇)
  have hsum := ((h1.add h3).add h5).add h7
  have hfn : trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ =
      (((fun s ↦ a₁ * (Real.sin (1 * Real.pi * s / 2) : ℂ)) +
          fun s ↦ b₁ * (Real.cos (1 * Real.pi * s / 2) : ℂ)) +
        ((fun s ↦ a₃ * (Real.sin (3 * Real.pi * s / 2) : ℂ)) +
          fun s ↦ b₃ * (Real.cos (3 * Real.pi * s / 2) : ℂ))) +
        ((fun s ↦ a₅ * (Real.sin (5 * Real.pi * s / 2) : ℂ)) +
          fun s ↦ b₅ * (Real.cos (5 * Real.pi * s / 2) : ℂ)) +
        ((fun s ↦ a₇ * (Real.sin (7 * Real.pi * s / 2) : ℂ)) +
          fun s ↦ b₇ * (Real.cos (7 * Real.pi * s / 2) : ℂ)) := by
    ext s; simp only [trig4, Pi.add_apply]; ring
  rw [hfn]
  exact hsum.congr_deriv (by simp only [trig4]; ring)

private lemma deriv_trig4 (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) :
    deriv (trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇) =
      trig4 (-b₁ * ((Real.pi / 2 : ℝ) : ℂ)) (a₁ * ((Real.pi / 2 : ℝ) : ℂ))
        (-b₃ * ((3 * Real.pi / 2 : ℝ) : ℂ)) (a₃ * ((3 * Real.pi / 2 : ℝ) : ℂ))
        (-b₅ * ((5 * Real.pi / 2 : ℝ) : ℂ)) (a₅ * ((5 * Real.pi / 2 : ℝ) : ℂ))
        (-b₇ * ((7 * Real.pi / 2 : ℝ) : ℂ)) (a₇ * ((7 * Real.pi / 2 : ℝ) : ℂ)) :=
  funext fun y ↦ (hasDerivAt_trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y).deriv

private lemma deriv2_trig4 (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) :
    deriv (deriv (trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇)) =
      trig4 (-(a₁ * ((Real.pi ^ 2 / 4 : ℝ) : ℂ))) (-(b₁ * ((Real.pi ^ 2 / 4 : ℝ) : ℂ)))
        (-(a₃ * ((9 * Real.pi ^ 2 / 4 : ℝ) : ℂ))) (-(b₃ * ((9 * Real.pi ^ 2 / 4 : ℝ) : ℂ)))
        (-(a₅ * ((25 * Real.pi ^ 2 / 4 : ℝ) : ℂ))) (-(b₅ * ((25 * Real.pi ^ 2 / 4 : ℝ) : ℂ)))
        (-(a₇ * ((49 * Real.pi ^ 2 / 4 : ℝ) : ℂ))) (-(b₇ * ((49 * Real.pi ^ 2 / 4 : ℝ) : ℂ))) := by
  rw [deriv_trig4, deriv_trig4]
  ext y
  simp only [trig4]
  push_cast; ring

private lemma trig4_zero (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ 0 = b₁ + b₃ + b₅ + b₇ := by
  simp [trig4]

private lemma trig4_two (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ 2 = -(b₁ + b₃ + b₅ + b₇) := by
  have hs (n : ℕ) : Real.sin ((n : ℝ) * Real.pi * 2 / 2) = 0 := by
    rw [show (n : ℝ) * Real.pi * 2 / 2 = n * Real.pi by ring, Real.sin_nat_mul_pi]
  have hc (n : ℕ) : Real.cos ((n : ℝ) * Real.pi * 2 / 2) = (-1 : ℝ) ^ n := by
    rw [show (n : ℝ) * Real.pi * 2 / 2 = n * Real.pi by ring, Real.cos_nat_mul_pi]
  have hs1 : Real.sin (1 * Real.pi * 2 / 2) = 0 := by simp
  have hs3 : Real.sin (3 * Real.pi * 2 / 2) = 0 := by simpa using hs 3
  have hs5 : Real.sin (5 * Real.pi * 2 / 2) = 0 := by simpa using hs 5
  have hs7 : Real.sin (7 * Real.pi * 2 / 2) = 0 := by simpa using hs 7
  have hc1 : Real.cos (1 * Real.pi * 2 / 2) = -1 := by simp
  have hc3 : Real.cos (3 * Real.pi * 2 / 2) = -1 := by
    simpa [show (-1 : ℝ) ^ 3 = -1 by norm_num] using hc 3
  have hc5 : Real.cos (5 * Real.pi * 2 / 2) = -1 := by
    simpa [show (-1 : ℝ) ^ 5 = -1 by norm_num] using hc 5
  have hc7 : Real.cos (7 * Real.pi * 2 / 2) = -1 := by
    simpa [show (-1 : ℝ) ^ 7 = -1 by norm_num] using hc 7
  simp only [trig4, hs1, hs3, hs5, hs7, hc1, hc3, hc5, hc7]
  push_cast; ring

private lemma trig4_one (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ 1 = a₁ - a₃ + a₅ - a₇ := by
  have hs1 : Real.sin (1 * Real.pi * 1 / 2) = 1 := by
    rw [show (1 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs3 : Real.sin (3 * Real.pi * 1 / 2) = -1 := by
    rw [show (3 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hs5 : Real.sin (5 * Real.pi * 1 / 2) = 1 := by
    rw [show (5 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
  have hs7 : Real.sin (7 * Real.pi * 1 / 2) = -1 := by
    rw [show (7 * Real.pi * 1 / 2 : ℝ) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hc1 : Real.cos (1 * Real.pi * 1 / 2) = 0 := by
    rw [show (1 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hc3 : Real.cos (3 * Real.pi * 1 / 2) = 0 := by
    rw [show (3 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hc5 : Real.cos (5 * Real.pi * 1 / 2) = 0 := by
    rw [show (5 * Real.pi * 1 / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]
  have hc7 : Real.cos (7 * Real.pi * 1 / 2) = 0 := by
    rw [show (7 * Real.pi * 1 / 2 : ℝ) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  simp only [trig4, hs1, hs3, hs5, hs7, hc1, hc3, hc5, hc7]
  push_cast; ring

private lemma trig4_add (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' : ℂ) (y : ℝ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y + trig4 a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' y =
      trig4 (a₁ + a₁') (b₁ + b₁') (a₃ + a₃') (b₃ + b₃')
        (a₅ + a₅') (b₅ + b₅') (a₇ + a₇') (b₇ + b₇') y := by
  simp only [trig4]; ring

private lemma trig4_sub (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' : ℂ) (y : ℝ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y - trig4 a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' y =
      trig4 (a₁ - a₁') (b₁ - b₁') (a₃ - a₃') (b₃ - b₃')
        (a₅ - a₅') (b₅ - b₅') (a₇ - a₇') (b₇ - b₇') y := by
  simp only [trig4]; ring

private lemma trig4_neg (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) (y : ℝ) :
    -(trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y) =
      trig4 (-a₁) (-b₁) (-a₃) (-b₃) (-a₅) (-b₅) (-a₇) (-b₇) y := by
  simp only [trig4]; ring

private lemma trig4_const_mul (c a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ) (y : ℝ) :
    c * trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y =
      trig4 (c * a₁) (c * b₁) (c * a₃) (c * b₃) (c * a₅) (c * b₅) (c * a₇) (c * b₇) y := by
  simp only [trig4]; ring

private lemma trig4_mul_const (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ c : ℂ) (y : ℝ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y * c =
      trig4 (a₁ * c) (b₁ * c) (a₃ * c) (b₃ * c) (a₅ * c) (b₅ * c) (a₇ * c) (b₇ * c) y := by
  simp only [trig4]; ring

private lemma trig4_div (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ c : ℂ) (y : ℝ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y / c =
      trig4 (a₁ / c) (b₁ / c) (a₃ / c) (b₃ / c) (a₅ / c) (b₅ / c) (a₇ / c) (b₇ / c) y := by
  simp only [trig4]; ring

private lemma trig4_congr {a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' : ℂ}
    (h₁ : a₁ = a₁') (h₂ : b₁ = b₁') (h₃ : a₃ = a₃') (h₄ : b₃ = b₃')
    (h₅ : a₅ = a₅') (h₆ : b₅ = b₅') (h₇ : a₇ = a₇') (h₈ : b₇ = b₇') :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ = trig4 a₁' b₁' a₃' b₃' a₅' b₅' a₇' b₇' := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈; rfl

private lemma trig4_zero_coeffs (a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ : ℂ)
    (h₁ : a₁ = 0) (h₂ : b₁ = 0) (h₃ : a₃ = 0) (h₄ : b₃ = 0)
    (h₅ : a₅ = 0) (h₆ : b₅ = 0) (h₇ : a₇ = 0) (h₈ : b₇ = 0) (y : ℝ) :
    trig4 a₁ b₁ a₃ b₃ a₅ b₅ a₇ b₇ y = 0 := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp [trig4]

private def mkC (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

private lemma mkC_congr {a b c d : ℝ} (h1 : a = c) (h2 : b = d) : mkC a b = mkC c d := by
  subst h1 h2; rfl

private lemma mkC_eq_zero {a b : ℝ} (h1 : a = 0) (h2 : b = 0) : mkC a b = 0 := by
  subst h1 h2; simp [mkC]

private lemma mkC_ne_zero_of_re {a b : ℝ} (ha : a ≠ 0) : mkC a b ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [mkC, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, mul_one, sub_self, add_zero] at hr
  exact ha hr

private lemma mkC_ne_zero_of_im {a b : ℝ} (hb : b ≠ 0) : mkC a b ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [mkC, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, mul_one, add_zero, zero_add] at hi
  exact hb hi

private lemma mkC_add (a b c d : ℝ) : mkC a b + mkC c d = mkC (a + c) (b + d) := by
  simp only [mkC]; push_cast; ring

private lemma mkC_sub (a b c d : ℝ) : mkC a b - mkC c d = mkC (a - c) (b - d) := by
  simp only [mkC]; push_cast; ring

private lemma mkC_neg (a b : ℝ) : -mkC a b = mkC (-a) (-b) := by
  simp only [mkC]; push_cast; ring

private lemma mkC_ofReal_mul (r a b : ℝ) : (r : ℂ) * mkC a b = mkC (r * a) (r * b) := by
  simp only [mkC]; push_cast; ring

private lemma mkC_mul_ofReal (a b r : ℝ) : mkC a b * (r : ℂ) = mkC (a * r) (b * r) := by
  simp only [mkC]; push_cast; ring

private lemma mkC_I_mul_ofReal_mul (r a b : ℝ) :
    Complex.I * (r : ℂ) * mkC a b = mkC (-(r * b)) (r * a) := by
  simp only [mkC]; push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (r * b : ℂ) * hI2

private lemma deriv_trig4_mkC (a₁ b₁ c₁ d₁ a₃ b₃ c₃ d₃ a₅ b₅ c₅ d₅ a₇ b₇ c₇ d₇ : ℝ) :
    deriv (trig4 (mkC a₁ b₁) (mkC c₁ d₁) (mkC a₃ b₃) (mkC c₃ d₃)
        (mkC a₅ b₅) (mkC c₅ d₅) (mkC a₇ b₇) (mkC c₇ d₇)) =
      trig4 (mkC (-c₁ * (Real.pi / 2)) (-d₁ * (Real.pi / 2)))
        (mkC (a₁ * (Real.pi / 2)) (b₁ * (Real.pi / 2)))
        (mkC (-c₃ * (3 * Real.pi / 2)) (-d₃ * (3 * Real.pi / 2)))
        (mkC (a₃ * (3 * Real.pi / 2)) (b₃ * (3 * Real.pi / 2)))
        (mkC (-c₅ * (5 * Real.pi / 2)) (-d₅ * (5 * Real.pi / 2)))
        (mkC (a₅ * (5 * Real.pi / 2)) (b₅ * (5 * Real.pi / 2)))
        (mkC (-c₇ * (7 * Real.pi / 2)) (-d₇ * (7 * Real.pi / 2)))
        (mkC (a₇ * (7 * Real.pi / 2)) (b₇ * (7 * Real.pi / 2))) := by
  rw [deriv_trig4]
  simp only [mkC_neg, mkC_mul_ofReal]

private lemma deriv2_trig4_mkC (a₁ b₁ c₁ d₁ a₃ b₃ c₃ d₃ a₅ b₅ c₅ d₅ a₇ b₇ c₇ d₇ : ℝ) :
    deriv (deriv (trig4 (mkC a₁ b₁) (mkC c₁ d₁) (mkC a₃ b₃) (mkC c₃ d₃)
        (mkC a₅ b₅) (mkC c₅ d₅) (mkC a₇ b₇) (mkC c₇ d₇))) =
      trig4 (mkC (-(a₁ * (Real.pi ^ 2 / 4))) (-(b₁ * (Real.pi ^ 2 / 4))))
        (mkC (-(c₁ * (Real.pi ^ 2 / 4))) (-(d₁ * (Real.pi ^ 2 / 4))))
        (mkC (-(a₃ * (9 * Real.pi ^ 2 / 4))) (-(b₃ * (9 * Real.pi ^ 2 / 4))))
        (mkC (-(c₃ * (9 * Real.pi ^ 2 / 4))) (-(d₃ * (9 * Real.pi ^ 2 / 4))))
        (mkC (-(a₅ * (25 * Real.pi ^ 2 / 4))) (-(b₅ * (25 * Real.pi ^ 2 / 4))))
        (mkC (-(c₅ * (25 * Real.pi ^ 2 / 4))) (-(d₅ * (25 * Real.pi ^ 2 / 4))))
        (mkC (-(a₇ * (49 * Real.pi ^ 2 / 4))) (-(b₇ * (49 * Real.pi ^ 2 / 4))))
        (mkC (-(c₇ * (49 * Real.pi ^ 2 / 4))) (-(d₇ * (49 * Real.pi ^ 2 / 4)))) := by
  rw [deriv2_trig4]
  simp only [mkC_mul_ofReal, mkC_neg]

private lemma trig4_zero_coeffs_mkC {a₁ i₁ b₁ j₁ a₃ i₃ b₃ j₃ a₅ i₅ b₅ j₅ a₇ i₇ b₇ j₇ : ℝ}
    (h₁ : a₁ = 0) (h₂ : i₁ = 0) (h₃ : b₁ = 0) (h₄ : j₁ = 0)
    (h₅ : a₃ = 0) (h₆ : i₃ = 0) (h₇ : b₃ = 0) (h₈ : j₃ = 0)
    (h₉ : a₅ = 0) (h₁₀ : i₅ = 0) (h₁₁ : b₅ = 0) (h₁₂ : j₅ = 0)
    (h₁₃ : a₇ = 0) (h₁₄ : i₇ = 0) (h₁₅ : b₇ = 0) (h₁₆ : j₇ = 0) (y : ℝ) :
    trig4 (mkC a₁ i₁) (mkC b₁ j₁) (mkC a₃ i₃) (mkC b₃ j₃)
      (mkC a₅ i₅) (mkC b₅ j₅) (mkC a₇ i₇) (mkC b₇ j₇) y = 0 := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
  simp [trig4, mkC]

private def wR1 : ℝ := Real.pi⁻¹

private def wR2 : ℝ := (Real.pi ^ 2)⁻¹

private def wR3 : ℝ := (Real.pi ^ 3)⁻¹

private def wR19_4 : ℝ := (19 * Real.pi ^ 4)⁻¹

private def wSigma : ℂ := mkC (-23 / 2 * Real.pi ^ 2) (-Real.pi / 2)

private def wLam : ℂ := ((-2 * Real.pi ^ 2 : ℝ) : ℂ)

private def wCPosHat : ℝ → ℂ :=
  trig4 (mkC 0 0) (mkC 0 0) (mkC 22 0) (mkC (-299) 0)
    (mkC 1066 0) (mkC 299 0) (mkC 0 0) (mkC 0 0)

private def wCNegHat : ℝ → ℂ :=
  trig4 (mkC 0 0) (mkC 0 0) (mkC (-197) 0) (mkC 226 0)
    (mkC 299 0) (mkC (-1066) 0) (mkC 0 0) (mkC 0 0)

private def wPhiHat : ℝ → ℂ :=
  trig4 (mkC 0 0) (mkC 0 0) (mkC (219 / 20 * wR3) 0) (mkC (-525 / 20 * wR3) 0)
    (mkC (295 / 20 * wR3) 0) (mkC (525 / 20 * wR3) 0) (mkC 0 0) (mkC 0 0)

private def wVHat : ℝ → ℂ :=
  trig4 (mkC (8615 * wR3) (2625 * wR3)) (mkC (-2625 * wR3) (8615 * wR3))
    (mkC (-3942 * wR3) (-14175 * wR3)) (mkC (9450 * wR3) (-5913 * wR3))
    (mkC (-5900 * wR3) (13125 * wR3)) (mkC (-10500 * wR3) (-7375 * wR3))
    (mkC (4673 * wR3) (-3675 * wR3)) (mkC (3675 * wR3) (4673 * wR3))

private def wAyyHat (y : ℝ) : ℂ :=
  (2 * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((4 / 19 : ℝ) : ℂ) * wVHat y +
    ((5 / 19 : ℝ) : ℂ) * deriv wVHat y)) / wLam

private def wAxyHat (y : ℝ) : ℂ :=
  (((5 / 19 : ℝ) : ℂ) * (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) * deriv (deriv wVHat) y +
    Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((11 / 19 : ℝ) : ℂ) * wVHat y) / wLam

private def wAxxHat (y : ℝ) : ℂ :=
  (2 * ((4 / 19 : ℝ) : ℂ) * (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) * deriv (deriv wVHat) y -
    2 * ((11 / 19 : ℝ) : ℂ) * deriv wVHat y) / wLam

private lemma deriv_wVHat : deriv wVHat =
    trig4
      (mkC (2625 / 2 * wR2) (-8615 / 2 * wR2)) (mkC (8615 / 2 * wR2) (2625 / 2 * wR2))
      (mkC (-14175 * wR2) (17739 / 2 * wR2)) (mkC (-5913 * wR2) (-42525 / 2 * wR2))
      (mkC (26250 * wR2) (36875 / 2 * wR2)) (mkC (-14750 * wR2) (65625 / 2 * wR2))
      (mkC (-25725 / 2 * wR2) (-32711 / 2 * wR2)) (mkC (32711 / 2 * wR2) (-25725 / 2 * wR2)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR : wR3 * Real.pi = wR2 := by simp only [wR3, wR2]; field_simp [hpi]
  rw [wVHat, deriv_trig4_mkC]
  apply trig4_congr <;> exact mkC_congr (by rw [← hR]; ring) (by rw [← hR]; ring)

private lemma deriv2_wVHat : deriv (deriv wVHat) =
    trig4
      (mkC (-8615 / 4 * wR1) (-2625 / 4 * wR1)) (mkC (2625 / 4 * wR1) (-8615 / 4 * wR1))
      (mkC (17739 / 2 * wR1) (127575 / 4 * wR1)) (mkC (-42525 / 2 * wR1) (53217 / 4 * wR1))
      (mkC (36875 * wR1) (-328125 / 4 * wR1)) (mkC (65625 * wR1) (184375 / 4 * wR1))
      (mkC (-228977 / 4 * wR1) (180075 / 4 * wR1))
      (mkC (-180075 / 4 * wR1) (-228977 / 4 * wR1)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [deriv_wVHat, deriv_trig4_mkC]
  apply trig4_congr <;> exact mkC_congr
    (by simp only [wR2, wR1]; field_simp [hpi]; ring)
    (by simp only [wR2, wR1]; field_simp [hpi]; ring)

private lemma deriv3_wVHat : deriv (deriv (deriv wVHat)) =
    trig4
      (mkC (-2625 / 8) (8615 / 8)) (mkC (-8615 / 8) (-2625 / 8))
      (mkC (127575 / 4) (-159651 / 8)) (mkC (53217 / 4) (382725 / 8))
      (mkC (-328125 / 2) (-921875 / 8)) (mkC (184375 / 2) (-1640625 / 8))
      (mkC (1260525 / 8) (1602839 / 8)) (mkC (-1602839 / 8) (1260525 / 8)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [deriv2_wVHat, deriv_trig4_mkC]
  apply trig4_congr <;> exact mkC_congr
    (by simp only [wR1]; field_simp [hpi]; ring)
    (by simp only [wR1]; field_simp [hpi]; ring)

private lemma deriv4_wVHat : deriv (deriv (deriv (deriv wVHat))) =
    trig4
      (mkC (8615 / 16 * Real.pi) (2625 / 16 * Real.pi))
      (mkC (-2625 / 16 * Real.pi) (8615 / 16 * Real.pi))
      (mkC (-159651 / 8 * Real.pi) (-1148175 / 16 * Real.pi))
      (mkC (382725 / 8 * Real.pi) (-478953 / 16 * Real.pi))
      (mkC (-921875 / 4 * Real.pi) (8203125 / 16 * Real.pi))
      (mkC (-1640625 / 4 * Real.pi) (-4609375 / 16 * Real.pi))
      (mkC (11219873 / 16 * Real.pi) (-8823675 / 16 * Real.pi))
      (mkC (8823675 / 16 * Real.pi) (11219873 / 16 * Real.pi)) := by
  rw [deriv3_wVHat, deriv_trig4_mkC]
  apply trig4_congr <;> exact mkC_congr (by ring) (by ring)

private lemma deriv_wPhiHat : deriv wPhiHat =
    trig4 (mkC (-0 * (Real.pi / 2)) (-0 * (Real.pi / 2)))
      (mkC (0 * (Real.pi / 2)) (0 * (Real.pi / 2)))
      (mkC (-(-525 / 20 * wR3) * (3 * Real.pi / 2)) (-0 * (3 * Real.pi / 2)))
      (mkC ((219 / 20 * wR3) * (3 * Real.pi / 2)) (0 * (3 * Real.pi / 2)))
      (mkC (-(525 / 20 * wR3) * (5 * Real.pi / 2)) (-0 * (5 * Real.pi / 2)))
      (mkC ((295 / 20 * wR3) * (5 * Real.pi / 2)) (0 * (5 * Real.pi / 2)))
      (mkC (-0 * (7 * Real.pi / 2)) (-0 * (7 * Real.pi / 2)))
      (mkC (0 * (7 * Real.pi / 2)) (0 * (7 * Real.pi / 2))) :=
  deriv_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma deriv2_wPhiHat : deriv (deriv wPhiHat) =
    trig4 (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-(219 / 20 * wR3 * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-((-525 / 20 * wR3) * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-(295 / 20 * wR3 * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-(525 / 20 * wR3 * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4)))) :=
  deriv2_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma deriv_wCPosHat : deriv wCPosHat =
    trig4 (mkC (-0 * (Real.pi / 2)) (-0 * (Real.pi / 2)))
      (mkC (0 * (Real.pi / 2)) (0 * (Real.pi / 2)))
      (mkC (-(-299) * (3 * Real.pi / 2)) (-0 * (3 * Real.pi / 2)))
      (mkC (22 * (3 * Real.pi / 2)) (0 * (3 * Real.pi / 2)))
      (mkC (-299 * (5 * Real.pi / 2)) (-0 * (5 * Real.pi / 2)))
      (mkC (1066 * (5 * Real.pi / 2)) (0 * (5 * Real.pi / 2)))
      (mkC (-0 * (7 * Real.pi / 2)) (-0 * (7 * Real.pi / 2)))
      (mkC (0 * (7 * Real.pi / 2)) (0 * (7 * Real.pi / 2))) :=
  deriv_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma deriv2_wCPosHat : deriv (deriv wCPosHat) =
    trig4 (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-(22 * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-((-299) * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-(1066 * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-(299 * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4)))) :=
  deriv2_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma deriv_wCNegHat : deriv wCNegHat =
    trig4 (mkC (-0 * (Real.pi / 2)) (-0 * (Real.pi / 2)))
      (mkC (0 * (Real.pi / 2)) (0 * (Real.pi / 2)))
      (mkC (-226 * (3 * Real.pi / 2)) (-0 * (3 * Real.pi / 2)))
      (mkC (-197 * (3 * Real.pi / 2)) (0 * (3 * Real.pi / 2)))
      (mkC (-(-1066) * (5 * Real.pi / 2)) (-0 * (5 * Real.pi / 2)))
      (mkC (299 * (5 * Real.pi / 2)) (0 * (5 * Real.pi / 2)))
      (mkC (-0 * (7 * Real.pi / 2)) (-0 * (7 * Real.pi / 2)))
      (mkC (0 * (7 * Real.pi / 2)) (0 * (7 * Real.pi / 2))) :=
  deriv_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma deriv2_wCNegHat : deriv (deriv wCNegHat) =
    trig4 (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-(0 * (Real.pi ^ 2 / 4))) (-(0 * (Real.pi ^ 2 / 4))))
      (mkC (-((-197) * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-(226 * (9 * Real.pi ^ 2 / 4))) (-(0 * (9 * Real.pi ^ 2 / 4))))
      (mkC (-(299 * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-((-1066) * (25 * Real.pi ^ 2 / 4))) (-(0 * (25 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4))))
      (mkC (-(0 * (49 * Real.pi ^ 2 / 4))) (-(0 * (49 * Real.pi ^ 2 / 4)))) :=
  deriv2_trig4_mkC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private lemma wAyyHat_eq : wAyyHat =
    trig4
      (mkC (-2625 / 2 * wR19_4) (8615 / 2 * wR19_4))
      (mkC (-8615 / 2 * wR19_4) (-2625 / 2 * wR19_4))
      (mkC (42525 * wR19_4) (-72927 / 2 * wR19_4))
      (mkC (17739 * wR19_4) (174825 / 2 * wR19_4))
      (mkC (-105000 * wR19_4) (-160775 / 2 * wR19_4))
      (mkC (59000 * wR19_4) (-286125 / 2 * wR19_4))
      (mkC (113925 / 2 * wR19_4) (144863 / 2 * wR19_4))
      (mkC (-144863 / 2 * wR19_4) (113925 / 2 * wR19_4)) := by
  ext y
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hwR2 : wR2 = (Real.pi ^ 2)⁻¹ := rfl
  have hwR19_4 : wR19_4 = (19 * Real.pi ^ 4)⁻¹ := rfl
  have hform : wAyyHat y =
      Complex.I * ((-2 / 19 * Real.pi⁻¹ : ℝ) : ℂ) * wVHat y +
        ((-5 / 19 * (Real.pi ^ 2)⁻¹ : ℝ) : ℂ) * deriv wVHat y := by
    simp only [wAyyHat, wLam]
    push_cast; field_simp [hpC]; ring
  rw [hform, deriv_wVHat, wVHat]
  simp only [trig4_const_mul, trig4_add, mkC_I_mul_ofReal_mul, mkC_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by rw [hwR3, hwR2, hwR19_4]; field_simp [hpi]; ring)
    (by rw [hwR3, hwR2, hwR19_4]; field_simp [hpi]; ring)

private lemma wAxyHat_eq : wAxyHat =
    trig4
      (mkC (7875 / 2 * wR19_4) (-25845 / 2 * wR19_4))
      (mkC (25845 / 2 * wR19_4) (7875 / 2 * wR19_4))
      (mkC (240975 / 2 * wR19_4) (-33507 * wR19_4))
      (mkC (100521 / 2 * wR19_4) (80325 * wR19_4))
      (mkC (-748125 / 2 * wR19_4) (-168150 * wR19_4))
      (mkC (420375 / 2 * wR19_4) (-299250 * wR19_4))
      (mkC (429975 / 2 * wR19_4) (546741 / 2 * wR19_4))
      (mkC (-546741 / 2 * wR19_4) (429975 / 2 * wR19_4)) := by
  ext y
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hwR1 : wR1 = Real.pi⁻¹ := rfl
  have hwR19_4 : wR19_4 = (19 * Real.pi ^ 4)⁻¹ := rfl
  have hform : wAxyHat y =
      Complex.I * ((-5 / 19 * Real.pi⁻¹ ^ 3 : ℝ) : ℂ) * deriv (deriv wVHat) y +
        Complex.I * ((-11 / 76 * Real.pi⁻¹ : ℝ) : ℂ) * wVHat y := by
    simp only [wAxyHat, wLam]
    push_cast; field_simp [hpC]; ring
  rw [hform, deriv2_wVHat, wVHat]
  simp only [trig4_const_mul, trig4_add, mkC_I_mul_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by rw [hwR3, hwR1, hwR19_4]; field_simp [hpi]; ring)
    (by rw [hwR3, hwR1, hwR19_4]; field_simp [hpi]; ring)

private lemma wAxxHat_eq : wAxxHat =
    trig4
      (mkC (18375 / 2 * wR19_4) (-60305 / 2 * wR19_4))
      (mkC (60305 / 2 * wR19_4) (18375 / 2 * wR19_4))
      (mkC (99225 * wR19_4) (53217 / 2 * wR19_4))
      (mkC (41391 * wR19_4) (-127575 / 2 * wR19_4))
      (mkC (-367500 * wR19_4) (-184375 / 2 * wR19_4))
      (mkC (206500 * wR19_4) (-328125 / 2 * wR19_4))
      (mkC (437325 / 2 * wR19_4) (556087 / 2 * wR19_4))
      (mkC (-556087 / 2 * wR19_4) (437325 / 2 * wR19_4)) := by
  ext y
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hwR2 : wR2 = (Real.pi ^ 2)⁻¹ := rfl
  have hwR1 : wR1 = Real.pi⁻¹ := rfl
  have hwR19_4 : wR19_4 = (19 * Real.pi ^ 4)⁻¹ := rfl
  have hform : wAxxHat y =
      Complex.I * ((-8 / 19 * Real.pi⁻¹ ^ 3 : ℝ) : ℂ) * deriv (deriv wVHat) y +
        ((11 / 19 * (Real.pi ^ 2)⁻¹ : ℝ) : ℂ) * deriv wVHat y := by
    simp only [wAxxHat, wLam]
    push_cast; field_simp [hpC]; ring
  rw [hform, deriv2_wVHat, deriv_wVHat]
  simp only [trig4_const_mul, trig4_add, mkC_I_mul_ofReal_mul, mkC_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by rw [hwR2, hwR1, hwR19_4]; field_simp [hpi]; ring)
    (by rw [hwR2, hwR1, hwR19_4]; field_simp [hpi]; ring)

private lemma w_poisson (y : ℝ) :
    -2 * ((1 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
        (deriv (deriv wPhiHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wPhiHat y) =
      wCPosHat y - wCNegHat y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hform : -2 * ((1 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
        (deriv (deriv wPhiHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wPhiHat y) =
      ((-8 * Real.pi : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((2 * Real.pi ^ 3 : ℝ) : ℂ) * wPhiHat y := by
    push_cast; ring
  apply eq_of_sub_eq_zero
  rw [hform, deriv2_wPhiHat]
  simp only [wPhiHat, wCPosHat, wCNegHat, trig4_const_mul, trig4_add, trig4_sub, mkC_ofReal_mul,
    mkC_add, mkC_sub]
  apply trig4_zero_coeffs_mkC <;> ((try rw [hwR3]); field_simp [hpi]; ring)

private lemma w_cPos (y : ℝ) :
    wSigma * wCPosHat y + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * wCPosHat y +
        wVHat y * ((deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y : ℝ) : ℂ) =
      (((1 : ℝ)⁻¹ : ℝ) : ℂ) * (deriv (deriv wCPosHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wCPosHat y -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
          ((10 * Real.pi ^ 2 : ℝ) : ℂ) * wPhiHat y +
        ((4 * Real.pi : ℝ) : ℂ) * deriv (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
          wCPosHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) y) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hpb1 (s : ℝ) : deriv (fun z : ℝ ↦ z / 2) s = 1 / 2 := by simp
  have hflux : deriv (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
      wCPosHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) y =
      ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((1 / 2 : ℝ) : ℂ) * deriv wCPosHat y := by
    have hp_diff : DifferentiableAt ℝ (deriv wPhiHat) y := by
      rw [deriv_wPhiHat]; exact (hasDerivAt_trig4 _ _ _ _ _ _ _ _ y).differentiableAt
    have hc_diff : DifferentiableAt ℝ wCPosHat y :=
      (hasDerivAt_trig4 _ _ _ _ _ _ _ _ y).differentiableAt
    have hfn : (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
        wCPosHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) =
        fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
          ((1 / 2 : ℝ) : ℂ) * wCPosHat s := by
      ext s; simp only [hpb1]; push_cast; ring
    rw [hfn]
    exact ((hp_diff.hasDerivAt.const_mul ((10 * Real.pi ^ 2 : ℝ) : ℂ)).add
      (hc_diff.hasDerivAt.const_mul ((1 / 2 : ℝ) : ℂ))).deriv
  have hcd : deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y = 0 := deriv_const y _
  have hsig : wSigma + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
      ((-23 / 2 * Real.pi ^ 2 : ℝ) : ℂ) := by
    simp only [wSigma, mkC]; push_cast; ring
  have hlhs : wSigma * wCPosHat y + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) *
        wCPosHat y + wVHat y * ((deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y : ℝ) : ℂ) =
      ((-23 / 2 * Real.pi ^ 2 : ℝ) : ℂ) * wCPosHat y := by
    rw [hcd]; push_cast at hsig ⊢; linear_combination wCPosHat y * hsig
  have hrhs : (((1 : ℝ)⁻¹ : ℝ) : ℂ) * (deriv (deriv wCPosHat) y -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wCPosHat y -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
          ((10 * Real.pi ^ 2 : ℝ) : ℂ) * wPhiHat y +
        ((4 * Real.pi : ℝ) : ℂ) * (((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
          ((1 / 2 : ℝ) : ℂ) * deriv wCPosHat y)) =
      ((1 : ℝ) : ℂ) * deriv (deriv wCPosHat) y +
        ((-(Real.pi ^ 2 / 4) : ℝ) : ℂ) * wCPosHat y +
        ((-10 * Real.pi ^ 5 : ℝ) : ℂ) * wPhiHat y +
        ((40 * Real.pi ^ 3 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((2 * Real.pi : ℝ) : ℂ) * deriv wCPosHat y := by
    norm_num; ring
  apply eq_of_sub_eq_zero
  rw [hlhs, hflux, hrhs, deriv2_wCPosHat, deriv_wCPosHat, deriv2_wPhiHat]
  simp only [wCPosHat, wPhiHat, trig4_const_mul, trig4_add, trig4_sub, mkC_ofReal_mul, mkC_add,
    mkC_sub]
  apply trig4_zero_coeffs_mkC <;> ((try rw [hwR3]); field_simp [hpi]; ring)

private lemma w_cNeg (y : ℝ) :
    wSigma * wCNegHat y + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * wCNegHat y +
        wVHat y * ((deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y : ℝ) : ℂ) =
      (((1 : ℝ)⁻¹ : ℝ) : ℂ) * (deriv (deriv wCNegHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wCNegHat y +
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
          ((10 * Real.pi ^ 2 : ℝ) : ℂ) * wPhiHat y -
        ((4 * Real.pi : ℝ) : ℂ) * deriv (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
          wCNegHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) y) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hpb1 (s : ℝ) : deriv (fun z : ℝ ↦ z / 2) s = 1 / 2 := by simp
  have hflux : deriv (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
      wCNegHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) y =
      ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((1 / 2 : ℝ) : ℂ) * deriv wCNegHat y := by
    have hp_diff : DifferentiableAt ℝ (deriv wPhiHat) y := by
      rw [deriv_wPhiHat]; exact (hasDerivAt_trig4 _ _ _ _ _ _ _ _ y).differentiableAt
    have hc_diff : DifferentiableAt ℝ wCNegHat y :=
      (hasDerivAt_trig4 _ _ _ _ _ _ _ _ y).differentiableAt
    have hfn : (fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
        wCNegHat s * ((deriv (fun z : ℝ ↦ z / 2) s : ℝ) : ℂ)) =
        fun s ↦ ((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv wPhiHat s +
          ((1 / 2 : ℝ) : ℂ) * wCNegHat s := by
      ext s; simp only [hpb1]; push_cast; ring
    rw [hfn]
    exact ((hp_diff.hasDerivAt.const_mul ((10 * Real.pi ^ 2 : ℝ) : ℂ)).add
      (hc_diff.hasDerivAt.const_mul ((1 / 2 : ℝ) : ℂ))).deriv
  have hcd : deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y = 0 := deriv_const y _
  have hsig : wSigma + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
      ((-23 / 2 * Real.pi ^ 2 : ℝ) : ℂ) := by
    simp only [wSigma, mkC]; push_cast; ring
  have hlhs : wSigma * wCNegHat y + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) *
        wCNegHat y + wVHat y * ((deriv (fun _ : ℝ ↦ 10 * Real.pi ^ 2) y : ℝ) : ℂ) =
      ((-23 / 2 * Real.pi ^ 2 : ℝ) : ℂ) * wCNegHat y := by
    rw [hcd]; push_cast at hsig ⊢; linear_combination wCNegHat y * hsig
  have hrhs : (((1 : ℝ)⁻¹ : ℝ) : ℂ) * (deriv (deriv wCNegHat) y -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wCNegHat y +
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((4 * Real.pi : ℝ) : ℂ) *
          ((10 * Real.pi ^ 2 : ℝ) : ℂ) * wPhiHat y -
        ((4 * Real.pi : ℝ) : ℂ) * (((10 * Real.pi ^ 2 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
          ((1 / 2 : ℝ) : ℂ) * deriv wCNegHat y)) =
      ((1 : ℝ) : ℂ) * deriv (deriv wCNegHat) y +
        ((-(Real.pi ^ 2 / 4) : ℝ) : ℂ) * wCNegHat y +
        ((10 * Real.pi ^ 5 : ℝ) : ℂ) * wPhiHat y +
        ((-40 * Real.pi ^ 3 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((-2 * Real.pi : ℝ) : ℂ) * deriv wCNegHat y := by
    norm_num; ring
  apply eq_of_sub_eq_zero
  rw [hlhs, hflux, hrhs, deriv2_wCNegHat, deriv_wCNegHat, deriv2_wPhiHat]
  simp only [wCNegHat, wPhiHat, trig4_const_mul, trig4_add, trig4_sub, mkC_ofReal_mul, mkC_add,
    mkC_sub]
  apply trig4_zero_coeffs_mkC <;> ((try rw [hwR3]); field_simp [hpi]; ring)

private lemma w_viscous_eq (y : ℝ) :
    ((1 / 2 : ℝ) : ℂ) * (deriv (deriv (deriv (deriv wVHat))) y -
        2 * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv (deriv wVHat) y +
        ((Real.pi / 2 : ℝ) : ℂ) ^ 4 * wVHat y) =
      trig4
        (mkC (8615 / 8 * Real.pi) (2625 / 8 * Real.pi))
        (mkC (-2625 / 8 * Real.pi) (8615 / 8 * Real.pi))
        (mkC (-49275 / 4 * Real.pi) (-354375 / 8 * Real.pi))
        (mkC (118125 / 4 * Real.pi) (-147825 / 8 * Real.pi))
        (mkC (-249275 / 2 * Real.pi) (2218125 / 8 * Real.pi))
        (mkC (-443625 / 2 * Real.pi) (-1246375 / 8 * Real.pi))
        (mkC (2920625 / 8 * Real.pi) (-2296875 / 8 * Real.pi))
        (mkC (2296875 / 8 * Real.pi) (2920625 / 8 * Real.pi)) y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hwR1 : wR1 = Real.pi⁻¹ := rfl
  have hform : ((1 / 2 : ℝ) : ℂ) * (deriv (deriv (deriv (deriv wVHat))) y -
        2 * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv (deriv wVHat) y +
        ((Real.pi / 2 : ℝ) : ℂ) ^ 4 * wVHat y) =
      ((1 / 2 : ℝ) : ℂ) * deriv (deriv (deriv (deriv wVHat))) y +
        ((-(Real.pi ^ 2 / 4) : ℝ) : ℂ) * deriv (deriv wVHat) y +
        ((Real.pi ^ 4 / 32 : ℝ) : ℂ) * wVHat y := by
    push_cast; ring
  rw [hform, deriv4_wVHat, deriv2_wVHat, wVHat]
  simp only [trig4_const_mul, trig4_add, mkC_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by rw [hwR3, hwR1]; field_simp [hpi]; ring)
    (by rw [hwR3, hwR1]; field_simp [hpi]; ring)

private lemma w_polymer_eq (y : ℝ) :
    (((1 - (1 / 2 : ℝ)) / (2 / (19 * Real.pi ^ 2)) : ℝ) : ℂ) *
        (((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAxxHat y -
          Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            (deriv (deriv wAxyHat) y + ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wAxyHat y) -
          ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAyyHat y) =
      trig4
        (mkC (-8615 / 8 * Real.pi) (-2625 / 8 * Real.pi))
        (mkC (2625 / 8 * Real.pi) (-8615 / 8 * Real.pi))
        (mkC (49275 / 8 * Real.pi) (354375 / 8 * Real.pi))
        (mkC (-118125 / 8 * Real.pi) (147825 / 8 * Real.pi))
        (mkC (824525 / 8 * Real.pi) (-2218125 / 8 * Real.pi))
        (mkC (1467375 / 8 * Real.pi) (1246375 / 8 * Real.pi))
        (mkC (-2920625 / 8 * Real.pi) (2296875 / 8 * Real.pi))
        (mkC (-2296875 / 8 * Real.pi) (-2920625 / 8 * Real.pi)) y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hwR19_4 : wR19_4 = (19 * Real.pi ^ 4)⁻¹ := rfl
  have hform : (((1 - (1 / 2 : ℝ)) / (2 / (19 * Real.pi ^ 2)) : ℝ) : ℂ) *
        (((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAxxHat y -
          Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            (deriv (deriv wAxyHat) y + ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wAxyHat y) -
          ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAyyHat y) =
      ((19 / 16 * Real.pi ^ 4 : ℝ) : ℂ) * deriv wAxxHat y +
        Complex.I * ((-19 / 8 * Real.pi ^ 3 : ℝ) : ℂ) * deriv (deriv wAxyHat) y +
        Complex.I * ((-19 / 32 * Real.pi ^ 5 : ℝ) : ℂ) * wAxyHat y +
        ((-19 / 16 * Real.pi ^ 4 : ℝ) : ℂ) * deriv wAyyHat y := by
    push_cast; field_simp [hpC]; ring
  rw [hform, wAxxHat_eq, deriv_trig4_mkC, wAxyHat_eq, deriv2_trig4_mkC, wAyyHat_eq,
    deriv_trig4_mkC]
  simp only [trig4_const_mul, trig4_add, mkC_ofReal_mul, mkC_I_mul_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by rw [hwR19_4]; field_simp [hpi]; ring)
    (by rw [hwR19_4]; field_simp [hpi]; ring)

private lemma w_electric_eq (y : ℝ) :
    ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) *
          (deriv (deriv wPhiHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wPhiHat y) *
          ((deriv (fun z : ℝ ↦ z / 2) y : ℝ) : ℂ) -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) * wPhiHat y *
          ((deriv (deriv (deriv (fun z : ℝ ↦ z / 2))) y : ℝ) : ℂ) =
      trig4
        (mkC 0 0) (mkC 0 0)
        (mkC (-49275 / 8 * Real.pi) 0) (mkC (118125 / 8 * Real.pi) 0)
        (mkC (-172575 / 8 * Real.pi) 0) (mkC (-307125 / 8 * Real.pi) 0)
        (mkC 0 0) (mkC 0 0) y := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hwR3 : wR3 = (Real.pi ^ 3)⁻¹ := rfl
  have hpb1 (s : ℝ) : deriv (fun z : ℝ ↦ z / 2) s = 1 / 2 := by simp
  have hpb3 : deriv (deriv (deriv (fun z : ℝ ↦ z / 2))) y = 0 := by
    rw [show deriv (fun z : ℝ ↦ z / 2) = fun _ ↦ (1 / 2 : ℝ) from funext hpb1,
      show deriv (fun _ : ℝ ↦ (1 / 2 : ℝ)) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ deriv_const _ _,
      deriv_const]
  have hform : ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) *
          (deriv (deriv wPhiHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wPhiHat y) *
          ((deriv (fun z : ℝ ↦ z / 2) y : ℝ) : ℂ) -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) * wPhiHat y *
          ((deriv (deriv (deriv (fun z : ℝ ↦ z / 2))) y : ℝ) : ℂ) =
      ((225 * Real.pi ^ 2 : ℝ) : ℂ) * deriv (deriv wPhiHat) y +
        ((-225 / 4 * Real.pi ^ 4 : ℝ) : ℂ) * wPhiHat y := by
    rw [hpb1, hpb3]; push_cast; ring
  rw [hform, deriv2_wPhiHat, wPhiHat]
  simp only [trig4_const_mul, trig4_add, mkC_ofReal_mul, mkC_add]
  apply congrFun
  apply trig4_congr <;> exact mkC_congr
    (by first | (rw [hwR3]; field_simp [hpi]; ring) | ring)
    (by ring)

private lemma w_momentum (y : ℝ) :
    ((1 / 2 : ℝ) : ℂ) * (deriv (deriv (deriv (deriv wVHat))) y -
        2 * ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv (deriv wVHat) y +
        ((Real.pi / 2 : ℝ) : ℂ) ^ 4 * wVHat y) +
      (((1 - (1 / 2 : ℝ)) / (2 / (19 * Real.pi ^ 2)) : ℝ) : ℂ) *
        (((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAxxHat y -
          Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            (deriv (deriv wAxyHat) y + ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wAxyHat y) -
          ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * deriv wAyyHat y) =
      ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) *
          (deriv (deriv wPhiHat) y - ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * wPhiHat y) *
          ((deriv (fun z : ℝ ↦ z / 2) y : ℝ) : ℂ) -
        ((Real.pi / 2 : ℝ) : ℂ) ^ 2 * ((1800 / 1 : ℝ) : ℂ) * wPhiHat y *
          ((deriv (deriv (deriv (fun z : ℝ ↦ z / 2))) y : ℝ) : ℂ) := by
  apply eq_of_sub_eq_zero
  rw [w_viscous_eq y, w_polymer_eq y, w_electric_eq y]
  simp only [trig4_add, trig4_sub, mkC_add, mkC_sub]
  apply trig4_zero_coeffs_mkC <;> ring

/-- Joint non-vacuity of `SatisfiesLinearizedEigenproblemOn` via an exact coupled uniform-flow
trigonometric eigenmode on `[0, 2]` with all seven physical parameters positive (`β = 1/2`,
`Wi = 2/(19π²)`, `k = π/2`, `Pe = 1`, `RaE = 1800`, `V = 4π`, `ε = 1`), `σ ≠ 0`, all seven
base-state fields nonzero (`Ubar = 1`, `AxxBar = 11/19`, `AxyBar = 4/19`, `AyyBar = 5/19`,
`cPosBar = cNegBar = 10π²`, `phiBar(y) = y/2`), and all seven perturbation fields nonzero at
`y = 1`. -/
theorem satisfiesLinearizedEigenproblemOn_nontrivial_witness :
    ∃ (β Wi k Pe RaE V ε : ℝ) (σ : ℂ)
      (Ubar AxxBar AxyBar AyyBar cPosBar cNegBar phiBar : ℝ → ℝ)
      (vHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat : ℝ → ℂ),
      0 < β ∧ β < 1 ∧ 0 < Wi ∧ k ≠ 0 ∧ 0 < Pe ∧ 0 < RaE ∧ 0 < V ∧ 0 < ε ∧
      σ ≠ 0 ∧
      (∀ y ∈ Icc (0 : ℝ) 2,
        Ubar y ≠ 0 ∧ AxxBar y ≠ 0 ∧ AxyBar y ≠ 0 ∧ AyyBar y ≠ 0 ∧
        0 < cPosBar y ∧ 0 < cNegBar y) ∧
      phiBar 0 = 0 ∧ phiBar 2 = 1 ∧ deriv phiBar 1 ≠ 0 ∧
      vHat 1 ≠ 0 ∧ phiHat 1 ≠ 0 ∧ cPosHat 1 ≠ 0 ∧ cNegHat 1 ≠ 0 ∧
      AxxHat 1 ≠ 0 ∧ AxyHat 1 ≠ 0 ∧ AyyHat 1 ≠ 0 ∧
      SatisfiesLinearizedEigenproblemOn β Wi k Pe RaE V ε σ
        Ubar AxxBar AxyBar AyyBar cPosBar cNegBar phiBar
        vHat phiHat cPosHat cNegHat AxxHat AxyHat AyyHat := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hwR3pos : 0 < wR3 := by simp only [wR3]; positivity
  have hwR19pos : 0 < wR19_4 := by simp only [wR19_4]; positivity
  have hlam_ne : wLam ≠ 0 := by
    simp only [wLam]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
  have hpb1 (y : ℝ) : deriv (fun z : ℝ ↦ z / 2) y = 1 / 2 := by simp
  refine ⟨1 / 2, 2 / (19 * Real.pi ^ 2), Real.pi / 2, 1, 1800, 4 * Real.pi, 1, wSigma,
    (fun _ ↦ 1), (fun _ ↦ 11 / 19), (fun _ ↦ 4 / 19), (fun _ ↦ 5 / 19),
    (fun _ ↦ 10 * Real.pi ^ 2), (fun _ ↦ 10 * Real.pi ^ 2), (fun y ↦ y / 2),
    wVHat, wPhiHat, wCPosHat, wCNegHat, wAxxHat, wAxyHat, wAyyHat,
    by norm_num, by norm_num, by positivity, by positivity, by norm_num, by norm_num,
    by positivity, by norm_num, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact mkC_ne_zero_of_im (div_ne_zero (neg_ne_zero.mpr hpi) (by norm_num))
  · intro y _
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by positivity, by positivity⟩
  · rw [hpb1 1]; norm_num
  · simp only [wVHat, trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by linarith)
  · simp only [wPhiHat, trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by linarith)
  · simp only [wCPosHat, trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by norm_num)
  · simp only [wCNegHat, trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by norm_num)
  · rw [wAxxHat_eq]; simp only [trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by linarith)
  · rw [wAxyHat_eq]; simp only [trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by linarith)
  · rw [wAyyHat_eq]; simp only [trig4_one, mkC_add, mkC_sub]
    exact mkC_ne_zero_of_re (by linarith)
  · rw [satisfiesLinearizedEigenproblemOn_iff]
    refine ⟨fun y _ ↦ ⟨w_poisson y, w_momentum y, w_cPos y, w_cNeg y⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [satisfiesEliminatedConformationOn_iff]
      intro y _
      have hlam_eq : wSigma + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) +
          (((2 / (19 * Real.pi ^ 2))⁻¹ : ℝ) : ℂ) = wLam := by
        simp only [wSigma, wLam, mkC]; push_cast; field_simp [hpC]; ring
      have hdU : deriv (fun _ : ℝ ↦ (1 : ℝ)) y = 0 := deriv_const y _
      have hdAxx : deriv (fun _ : ℝ ↦ (11 / 19 : ℝ)) y = 0 := deriv_const y _
      have hdAxy : deriv (fun _ : ℝ ↦ (4 / 19 : ℝ)) y = 0 := deriv_const y _
      have h1 : wSigma * wAxxHat y = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) +
          (((2 / (19 * Real.pi ^ 2))⁻¹ : ℝ) : ℂ)) * wAxxHat y +
          2 * ((deriv (fun _ : ℝ ↦ (1 : ℝ)) y : ℝ) : ℂ) * wAxyHat y +
          (2 * ((4 / 19 : ℝ) : ℂ) * (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) *
            deriv (deriv wVHat) y - 2 * ((11 / 19 : ℝ) : ℂ) * deriv wVHat y -
            ((deriv (fun _ : ℝ ↦ (11 / 19 : ℝ)) y : ℝ) : ℂ) * wVHat y) := by
        have hm : wLam * wAxxHat y = 2 * ((4 / 19 : ℝ) : ℂ) *
            (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) * deriv (deriv wVHat) y -
            2 * ((11 / 19 : ℝ) : ℂ) * deriv wVHat y := by
          dsimp only [wAxxHat]; exact mul_div_cancel₀ _ hlam_ne
        rw [← hlam_eq] at hm
        simp only [hdU, hdAxx] at hm ⊢; push_cast at hm ⊢; linear_combination hm
      have h2 : wSigma * wAxyHat y = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) +
          (((2 / (19 * Real.pi ^ 2))⁻¹ : ℝ) : ℂ)) * wAxyHat y +
          ((deriv (fun _ : ℝ ↦ (1 : ℝ)) y : ℝ) : ℂ) * wAyyHat y +
          (((5 / 19 : ℝ) : ℂ) * (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) * deriv (deriv wVHat) y -
            ((deriv (fun _ : ℝ ↦ (4 / 19 : ℝ)) y : ℝ) : ℂ) * wVHat y +
            Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((11 / 19 : ℝ) : ℂ) * wVHat y) := by
        have hm : wLam * wAxyHat y = ((5 / 19 : ℝ) : ℂ) *
            (Complex.I / ((Real.pi / 2 : ℝ) : ℂ)) * deriv (deriv wVHat) y +
            Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((11 / 19 : ℝ) : ℂ) * wVHat y := by
          dsimp only [wAxyHat]; exact mul_div_cancel₀ _ hlam_ne
        rw [← hlam_eq] at hm
        simp only [hdU, hdAxy] at hm ⊢; push_cast at hm ⊢; linear_combination hm
      have h3 : wSigma * wAyyHat y = -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) +
          (((2 / (19 * Real.pi ^ 2))⁻¹ : ℝ) : ℂ)) * wAyyHat y +
          2 * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((4 / 19 : ℝ) : ℂ) * wVHat y +
            ((5 / 19 : ℝ) : ℂ) * deriv wVHat y) := by
        have hm : wLam * wAyyHat y = 2 * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) *
            ((4 / 19 : ℝ) : ℂ) * wVHat y + ((5 / 19 : ℝ) : ℂ) * deriv wVHat y) := by
          dsimp only [wAyyHat]; exact mul_div_cancel₀ _ hlam_ne
        rw [← hlam_eq] at hm
        push_cast at hm ⊢; linear_combination hm
      exact ⟨h1, h2, h3, rfl⟩
    · simp only [wCPosHat, trig4_zero, mkC_add]
      exact mkC_eq_zero (by norm_num) (by norm_num)
    · simp only [wCPosHat, trig4_two, mkC_add, mkC_neg]
      exact mkC_eq_zero (by norm_num) (by norm_num)
    · rw [perturbationAnionFlux_apply, deriv_wCNegHat, deriv_wPhiHat, hpb1]
      simp only [wCNegHat, trig4_zero, mkC_add, mkC_sub, mkC_ofReal_mul, mkC_mul_ofReal]
      exact mkC_eq_zero (by rw [wR3]; field_simp [hpi]; ring) (by ring)
    · rw [perturbationAnionFlux_apply, deriv_wCNegHat, deriv_wPhiHat, hpb1]
      simp only [wCNegHat, trig4_two, mkC_add, mkC_sub, mkC_neg, mkC_ofReal_mul, mkC_mul_ofReal]
      exact mkC_eq_zero (by rw [wR3]; field_simp [hpi]; ring) (by ring)
    · simp only [wVHat, trig4_zero, mkC_add]
      exact mkC_eq_zero (by ring) (by ring)
    · simp only [wVHat, trig4_two, mkC_add, mkC_neg]
      exact mkC_eq_zero (by ring) (by ring)
    · simp only [deriv_wVHat, trig4_zero, mkC_add]
      exact mkC_eq_zero (by ring) (by ring)
    · simp only [deriv_wVHat, trig4_two, mkC_add, mkC_neg]
      exact mkC_eq_zero (by ring) (by ring)
    · simp only [wPhiHat, trig4_zero, mkC_add]
      exact mkC_eq_zero (by ring) (by ring)
    · simp only [wPhiHat, trig4_two, mkC_add, mkC_neg]
      exact mkC_eq_zero (by ring) (by ring)

end Papers.arxiv_2610_02474
