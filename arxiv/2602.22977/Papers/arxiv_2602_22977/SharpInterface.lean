module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.FreeEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp-Interface Energetics, $L^2$ Curvature Bounds, and Absence of Kinks

This module formalizes the sharp-interface bending minimization theory on an inextensible loop in
$L^2([0, L])$, the curvature-matching coverage $C^* = m / \kappa_0$, uniform $L^2$ curvature bounds
for diffuse-interface Cahn-Hilliard energies, $C^{0,1/2}$ Hölder regularity of the tangent angle,
exclusion of tangent-angle jump kinks, and $C^1$ regularity of the reconstructed planar curve from
H. Wang, R. Adhikari, and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed
Elastic Curve: Free Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».sharpBendingEnergy`,
  `Papers.«arxiv-2602.22977».sharpLagrangeMultiplier`,
  `Papers.«arxiv-2602.22977».optimalCurvature`,
  `Papers.«arxiv-2602.22977».sharpBendingMinEnergy`,
  `Papers.«arxiv-2602.22977».sharpInterfaceEnergy`,
  `Papers.«arxiv-2602.22977».kappaPlus`, `Papers.«arxiv-2602.22977».kappaMinus`,
  `Papers.«arxiv-2602.22977».matchingConcentration`: sharp-interface Helfrich bending energy,
  turning-constraint Lagrange multiplier $\lambda = (K_0 - \kappa_0 C_0) / L$, optimal curvature
  profile $\kappa^*(s) = \kappa_0 c(s) + \lambda$, minimal bending energy
  $(K_0 - \kappa_0 C_0)^2 / (2L)$, sharp-interface free energy, dense/dilute phase curvatures
  $(\kappa_+, \kappa_-)$ with semantic two-phase algebraic identities, and curvature-matching
  coverage $C^* = m / \kappa_0$.
* `Papers.«arxiv-2602.22977».sharpLagrangian`,
  `Papers.«arxiv-2602.22977».hasDerivAt_sharpLagrangian`,
  `Papers.«arxiv-2602.22977».sharpBendingEnergy_eq_min_add_sq_dist`,
  `Papers.«arxiv-2602.22977».sharpBendingMinEnergy_le`,
  `Papers.«arxiv-2602.22977».sharpBendingEnergy_eq_min_iff_ae_eq`,
  `Papers.«arxiv-2602.22977».twoPhaseStepConcentration_sharp_minimizer`: Gateaux first variation,
  exact $L^2$ orthogonal square-distance decomposition, global optimality and almost-everywhere
  uniqueness of $\kappa^*$ in `MemLp · 2`, and verification on a discontinuous $\{0, 1\}$ two-phase
  step concentration profile.
* `Papers.«arxiv-2602.22977».diffuseArcEnergy`,
  `Papers.«arxiv-2602.22977».integral_curvature_sq_le_of_diffuseArcEnergy`,
  `Papers.«arxiv-2602.22977».reconstructedAngle`,
  `Papers.«arxiv-2602.22977».reconstructedTangent`,
  `Papers.«arxiv-2602.22977».reconstructedCurve`,
  `Papers.«arxiv-2602.22977».abs_reconstructedAngle_sub_le`,
  `Papers.«arxiv-2602.22977».continuousOn_reconstructedAngle_of_memLp_two`,
  `Papers.«arxiv-2602.22977».continuousOn_limit_tangent_of_diffuseArcEnergy_le`,
  `Papers.«arxiv-2602.22977».contDiff_reconstructedCurve`: uniform $L^2$ curvature bounds from
  diffuse Cahn-Hilliard energies, $C^{0,1/2}$ Hölder continuity of the tangent angle, absence of
  kinks both for every $\kappa \in L^2([0, L])$ and along $\varepsilon \downarrow 0$ limit
  families, $C^1$ smoothness of the reconstructed planar curve, and additive/periodicity semantic
  API.

## Source correspondence

* Section III.A (`sec: analysis`, lines 468–520; `eq: optimal_kappa`, `eq: kappa_plus`,
  `eq: energy_sharp`, `eq: Cstar`) and Section V.B (lines 663–706): open-filament zero bending
  energy, constrained turning-number Lagrangian, optimal curvature $\kappa^*$, alternating phase
  curvatures $\kappa_\pm$, sharp-interface energy $\mathcal{E}_{\mathrm{sharp}}$, matching coverage
  $C^* = m / \kappa_0$, and asymmetry for $\kappa_0 < 0$.
* Appendix C (`secapp: sharp`, lines 1189–1270; `prop: optimal_kappa`, `prop:no_kink`): $L^2$
  minimization of bending energy under fixed mass and total curvature, uniform $L^2$ curvature
  control from diffuse energies, and absence of kinks ($C^1$ tangent continuity).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Complex

/-! ### Section 1: Optimal Curvature Profile and Sharp-Interface Energetics in $L^2([0, L])$ -/

/-- Sharp-interface Helfrich bending energy
$E[\kappa; c] = \frac{1}{2}\int_0^L (\kappa(s) - \kappa_0 c(s))^2\,ds$ on an inextensible curve of
length $L$. -/
noncomputable def sharpBendingEnergy (L κ₀ : ℝ) (κ c : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, (κ s - κ₀ * c s) ^ 2

/-- On an unconstrained open filament of length $L \ge 0$, the bending energy is nonnegative and
reaches zero when $\kappa(s) = \kappa_0 c(s)$ everywhere. -/
theorem sharpBendingEnergy_open_filament {L : ℝ} (hL : 0 ≤ L) (κ₀ : ℝ) (κ c : ℝ → ℝ) :
    0 ≤ sharpBendingEnergy L κ₀ κ c ∧ sharpBendingEnergy L κ₀ (fun s ↦ κ₀ * c s) c = 0 :=
  ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL (fun _ _ ↦ sq_nonneg _)),
    by unfold sharpBendingEnergy; simp⟩

/-- Lagrange multiplier $\lambda = (K_0 - \kappa_0 C_0) / L$ enforcing the total curvature
constraint $\int_0^L \kappa(s)\,ds = K_0$ at total mass $C_0 = \int_0^L c(s)\,ds$. -/
noncomputable def sharpLagrangeMultiplier (L K₀ κ₀ C₀ : ℝ) : ℝ :=
  (K₀ - κ₀ * C₀) / L

/-- Optimal curvature profile $\kappa^*(s) = \kappa_0 c(s) + \lambda$ minimizing bending energy
under prescribed total curvature $K_0$ and mass $C_0$. -/
noncomputable def optimalCurvature (L K₀ κ₀ C₀ : ℝ) (c : ℝ → ℝ) (s : ℝ) : ℝ :=
  κ₀ * c s + sharpLagrangeMultiplier L K₀ κ₀ C₀

/-- Pointwise evaluation of `optimalCurvature`. -/
theorem optimalCurvature_apply (L K₀ κ₀ C₀ : ℝ) (c : ℝ → ℝ) (s : ℝ) :
    optimalCurvature L K₀ κ₀ C₀ c s = κ₀ * c s + sharpLagrangeMultiplier L K₀ κ₀ C₀ := by rfl

/-- Minimal sharp-interface bending energy $E[\kappa^*; c] = (K_0 - \kappa_0 C_0)^2 / (2L)$. -/
noncomputable def sharpBendingMinEnergy (L K₀ κ₀ C₀ : ℝ) : ℝ :=
  (K₀ - κ₀ * C₀) ^ 2 / (2 * L)

/-- Total sharp-interface free energy
$\mathcal{E}_{\mathrm{sharp}} = (K_0 - \kappa_0 C_0)^2 / (2L) + \gamma N$ for $N$ interfaces of
line tension $\gamma$. -/
noncomputable def sharpInterfaceEnergy (L K₀ κ₀ C₀ γ : ℝ) (N : ℕ) : ℝ :=
  sharpBendingMinEnergy L K₀ κ₀ C₀ + γ * (N : ℝ)

/-- Optimal curvature $\kappa_+ = \kappa_0 + \lambda$ on dense-phase ($c = 1$) segments. -/
noncomputable def kappaPlus (L K₀ κ₀ C₀ : ℝ) : ℝ :=
  κ₀ + sharpLagrangeMultiplier L K₀ κ₀ C₀

/-- Optimal curvature $\kappa_- = \lambda$ on dilute-phase ($c = 0$) segments. -/
noncomputable def kappaMinus (L K₀ κ₀ C₀ : ℝ) : ℝ :=
  sharpLagrangeMultiplier L K₀ κ₀ C₀

/-- The curvature jump $\kappa_+ - \kappa_-$ across a sharp phase boundary equals $\kappa_0$. -/
@[simp, grind =]
theorem kappaPlus_sub_kappaMinus (L K₀ κ₀ C₀ : ℝ) :
    kappaPlus L K₀ κ₀ C₀ - kappaMinus L K₀ κ₀ C₀ = κ₀ := by
  unfold kappaPlus kappaMinus
  ring

/-- For nonzero spontaneous curvature $\kappa_0 \neq 0$, the dense-phase and dilute-phase optimal
curvatures $\kappa_+$ and $\kappa_-$ are distinct. -/
theorem kappaPlus_ne_kappaMinus_of_ne {L K₀ C₀ : ℝ} {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    kappaPlus L K₀ κ₀ C₀ ≠ kappaMinus L K₀ κ₀ C₀ := by
  intro h
  have hsub := kappaPlus_sub_kappaMinus L K₀ κ₀ C₀
  rw [h, sub_self] at hsub
  exact hκ₀ hsub.symm

/-- Two-arc dense-phase turning angle $\kappa_+ C L = 2\pi m C + \kappa_0 L C(1 - C)$ for
$L \neq 0$. -/
theorem kappaPlus_mul_cov {L : ℝ} (hL : L ≠ 0) (m : ℤ) (κ₀ C : ℝ) :
    kappaPlus L (2 * Real.pi * (m : ℝ)) κ₀ (C * L) * (C * L) =
      2 * Real.pi * (m : ℝ) * C + κ₀ * L * (C * (1 - C)) := by
  unfold kappaPlus sharpLagrangeMultiplier
  field_simp [hL]
  ring

/-- For $L = K_0 = 2\pi$ and dense-phase mass $C_0 = 2\pi C$, the dense-phase optimal curvature
equals $\kappa_+ = 1 + \kappa_0(1 - C)$. -/
theorem kappaPlus_two_pi_self (κ₀ C : ℝ) :
    kappaPlus (2 * Real.pi) (2 * Real.pi) κ₀ (C * (2 * Real.pi)) = 1 + κ₀ * (1 - C) := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold kappaPlus sharpLagrangeMultiplier
  field_simp [hpi]
  ring

/-- For $L = K_0 = 2\pi$ and dense-phase mass $C_0 = 2\pi C$, the dilute-phase optimal curvature
equals $\kappa_- = 1 - \kappa_0 C$. -/
theorem kappaMinus_two_pi_self (κ₀ C : ℝ) :
    kappaMinus (2 * Real.pi) (2 * Real.pi) κ₀ (C * (2 * Real.pi)) = 1 - κ₀ * C := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold kappaMinus sharpLagrangeMultiplier
  field_simp [hpi]

/-- Curvature-matching global coverage $C^* = m / \kappa_0$ at which the turning budget $2\pi m$
matches the spontaneous curvature without bending frustration ($\lambda = 0$). -/
noncomputable def matchingConcentration (m : ℤ) (κ₀ : ℝ) : ℝ :=
  (m : ℝ) / κ₀

/-- For unit winding number $m = 1$, the curvature-matching coverage equals $1 / \kappa_0$. -/
@[simp, grind =]
theorem matchingConcentration_one (κ₀ : ℝ) :
    matchingConcentration 1 κ₀ = 1 / κ₀ := by
  unfold matchingConcentration
  simp

/-- Mean-deviation form $\kappa^*(s) = \bar{\kappa} + \kappa_0(c(s) - \bar{c})$ for $L \neq 0$,
with $\bar{\kappa} = K_0 / L$ and $\bar{c} = C_0 / L$. -/
theorem optimalCurvature_eq_avg_add {L K₀ κ₀ C₀ : ℝ} (hL : L ≠ 0) (c : ℝ → ℝ) (s : ℝ) :
    optimalCurvature L K₀ κ₀ C₀ c s = K₀ / L + κ₀ * (c s - C₀ / L) := by
  rw [optimalCurvature_apply]
  unfold sharpLagrangeMultiplier
  field_simp [hL]
  ring

/-- Mean-curvature form $\mathcal{E}_{\mathrm{sharp}} = \frac{L}{2}(\bar{\kappa} - \kappa_0
\bar{c})^2 + \gamma N$ of the sharp-interface free energy for $L \neq 0$. -/
theorem sharpInterfaceEnergy_eq_avg {L K₀ κ₀ C₀ γ : ℝ} (N : ℕ) (hL : L ≠ 0) :
    sharpInterfaceEnergy L K₀ κ₀ C₀ γ N = (L / 2) * (K₀ / L - κ₀ * (C₀ / L)) ^ 2 + γ * (N : ℝ) := by
  unfold sharpInterfaceEnergy sharpBendingMinEnergy
  field_simp [hL]

/-- Where $c(s) = 1$, the optimal curvature profile evaluates to $\kappa_+$. -/
theorem optimalCurvature_of_eq_one (L K₀ κ₀ C₀ : ℝ) {c : ℝ → ℝ} {s : ℝ} (hc : c s = 1) :
    optimalCurvature L K₀ κ₀ C₀ c s = kappaPlus L K₀ κ₀ C₀ := by
  unfold kappaPlus
  rw [optimalCurvature_apply, hc, mul_one]

/-- Where $c(s) = 0$, the optimal curvature profile evaluates to $\kappa_-$. -/
theorem optimalCurvature_of_eq_zero (L K₀ κ₀ C₀ : ℝ) {c : ℝ → ℝ} {s : ℝ} (hc : c s = 0) :
    optimalCurvature L K₀ κ₀ C₀ c s = kappaMinus L K₀ κ₀ C₀ := by
  unfold kappaMinus
  rw [optimalCurvature_apply, hc, mul_zero, zero_add]

/-- Evaluating `sharpBendingEnergy` at `optimalCurvature` yields $\frac{1}{2} L \lambda^2$,
independently of the spatial profile of $c$. -/
theorem sharpBendingEnergy_optimalCurvature_eq_half_mul_sq (L K₀ κ₀ C₀ : ℝ) (c : ℝ → ℝ) :
    sharpBendingEnergy L κ₀ (optimalCurvature L K₀ κ₀ C₀ c) c =
      (1 / 2 : ℝ) * L * (sharpLagrangeMultiplier L K₀ κ₀ C₀) ^ 2 := by
  unfold sharpBendingEnergy
  simp only [optimalCurvature_apply, add_sub_cancel_left, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  ring

/-- For $L \neq 0$, the bending energy of `optimalCurvature` equals `sharpBendingMinEnergy`. -/
theorem sharpBendingEnergy_optimalCurvature {L K₀ κ₀ C₀ : ℝ} (hL : L ≠ 0) (c : ℝ → ℝ) :
    sharpBendingEnergy L κ₀ (optimalCurvature L K₀ κ₀ C₀ c) c =
      sharpBendingMinEnergy L K₀ κ₀ C₀ := by
  rw [sharpBendingEnergy_optimalCurvature_eq_half_mul_sq]
  unfold sharpBendingMinEnergy sharpLagrangeMultiplier
  field_simp [hL]

/-- At the curvature-matching mass $C_0 = 2\pi C^*$ ($\kappa_0 \neq 0$, $L \neq 0$) for turning
angle $K_0 = 2\pi m$, the Lagrange multiplier $\lambda$ vanishes. -/
theorem sharpLagrangeMultiplier_matching {L κ₀ : ℝ} (m : ℤ) (hL : L ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    sharpLagrangeMultiplier L (2 * Real.pi * (m : ℝ)) κ₀
      (2 * Real.pi * matchingConcentration m κ₀) = 0 := by
  unfold sharpLagrangeMultiplier matchingConcentration
  rw [div_eq_iff hL, zero_mul, mul_left_comm κ₀, mul_div_cancel₀ _ hκ₀, sub_self]

/-- At the curvature-matching mass $C_0 = 2\pi C^*$ ($\kappa_0 \neq 0$, $L \neq 0$), the minimal
bending energy vanishes identically. -/
theorem sharpBendingMinEnergy_matching {L κ₀ : ℝ} (m : ℤ) (hL : L ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    sharpBendingMinEnergy L (2 * Real.pi * (m : ℝ)) κ₀
      (2 * Real.pi * matchingConcentration m κ₀) = 0 := by
  unfold sharpBendingMinEnergy matchingConcentration
  rw [div_eq_iff (mul_ne_zero two_ne_zero hL), zero_mul, mul_left_comm κ₀,
    mul_div_cancel₀ _ hκ₀, sub_self, sq, mul_zero]

/-- At the curvature-matching coverage ($\kappa_0 \neq 0$, $L \neq 0$), the dense-phase curvature
is $\kappa_+ = \kappa_0$. -/
theorem kappaPlus_matching {L κ₀ : ℝ} (m : ℤ) (hL : L ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    kappaPlus L (2 * Real.pi * (m : ℝ)) κ₀ (2 * Real.pi * matchingConcentration m κ₀) = κ₀ := by
  unfold kappaPlus
  rw [sharpLagrangeMultiplier_matching m hL hκ₀, add_zero]

/-- At the curvature-matching coverage ($\kappa_0 \neq 0$, $L \neq 0$), the dilute-phase curvature
is $\kappa_- = 0$ (straight segments). -/
theorem kappaMinus_matching {L κ₀ : ℝ} (m : ℤ) (hL : L ≠ 0) (hκ₀ : κ₀ ≠ 0) :
    kappaMinus L (2 * Real.pi * (m : ℝ)) κ₀ (2 * Real.pi * matchingConcentration m κ₀) = 0 := by
  unfold kappaMinus
  exact sharpLagrangeMultiplier_matching m hL hκ₀

/-- For $L = 2\pi$ and $\kappa_0 > 0$, at $C = C^*$ the sharp-interface energy reduces to
$\gamma N$, while $\lambda > 0$ for $C < C^*$ (under-covered dilute curvature) and $\lambda < 0$
for $C > C^*$ (over-covered negative dilute curvature). -/
theorem sharpInterfaceEnergy_two_pi_matching_and_sign (γ : ℝ) {κ₀ C : ℝ} (m : ℤ) (N : ℕ)
    (hκ₀ : 0 < κ₀) :
    sharpInterfaceEnergy (2 * Real.pi) (2 * Real.pi * (m : ℝ)) κ₀
        (2 * Real.pi * matchingConcentration m κ₀) γ N = γ * (N : ℝ) ∧
      (C < matchingConcentration m κ₀ →
        0 < sharpLagrangeMultiplier (2 * Real.pi) (2 * Real.pi * (m : ℝ)) κ₀ (2 * Real.pi * C)) ∧
      (matchingConcentration m κ₀ < C →
        sharpLagrangeMultiplier (2 * Real.pi) (2 * Real.pi * (m : ℝ))
          κ₀ (2 * Real.pi * C) < 0) := by
  refine ⟨?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · unfold sharpInterfaceEnergy
    rw [sharpBendingMinEnergy_matching m (by positivity : (2 * Real.pi) ≠ 0) hκ₀.ne', zero_add]
  · unfold sharpLagrangeMultiplier
    unfold matchingConcentration at hlt
    have h1 : C * κ₀ < (m : ℝ) := (lt_div_iff₀ hκ₀).mp hlt
    exact div_pos (by nlinarith [Real.pi_pos]) (by positivity)
  · unfold sharpLagrangeMultiplier
    unfold matchingConcentration at hgt
    have h1 : (m : ℝ) < C * κ₀ := (div_lt_iff₀ hκ₀).mp hgt
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (by positivity)

/-- Sign-asymmetry for negative spontaneous curvature: when $m > 0$ and $\kappa_0 < 0$, the
curvature-matching coverage $C^* = m / \kappa_0$ lies strictly outside the physical interval
$[0, 1]$. -/
theorem matchingConcentration_not_mem_Icc {m : ℤ} {κ₀ : ℝ} (hm : 0 < m) (hκ₀ : κ₀ < 0) :
    matchingConcentration m κ₀ ∉ Set.Icc (0 : ℝ) 1 :=
  fun hmem ↦ not_lt_of_ge hmem.1 (div_neg_of_pos_of_neg (Int.cast_pos.mpr hm) hκ₀)

private theorem intervalIntegrable_of_memLp_two {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (memLp_one_iff_integrable.mp (hf.mono_exponent one_le_two))

private theorem intervalIntegrable_sq_of_memLp_two {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf.integrable_sq

private theorem intervalIntegrable_mul_of_memLp_two {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    IntervalIntegrable (fun s ↦ f s * g s) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.integrable_mul hg)

private theorem memLp_two_of_continuousOn {L : ℝ} {f : ℝ → ℝ} (hL : 0 ≤ L)
    (hf : ContinuousOn f (Set.Icc 0 L)) : MemLp f 2 (volume.restrict (Set.Ioc 0 L)) :=
  (memLp_two_iff_integrable_sq
    ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
      ((hf.pow 2).intervalIntegrable_of_Icc hL))

/-- For any concentration profile $c \in L^2((0, L])$, the optimal curvature profile $\kappa^*$
also belongs to $L^2((0, L])$. -/
theorem memLp_optimalCurvature {L : ℝ} (K₀ κ₀ C₀ : ℝ) {c : ℝ → ℝ}
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L))) :
    MemLp (optimalCurvature L K₀ κ₀ C₀ c) 2 (volume.restrict (Set.Ioc 0 L)) := by
  change MemLp (fun s ↦ κ₀ * c s + sharpLagrangeMultiplier L K₀ κ₀ C₀) 2
    (volume.restrict (Set.Ioc 0 L))
  exact (hc.const_mul κ₀).add (memLp_const (sharpLagrangeMultiplier L K₀ κ₀ C₀))

/-- For $L > 0$ and $c \in L^2((0, L])$ with $\int_0^L c = C_0$, the optimal curvature profile
satisfies the total curvature constraint $\int_0^L \kappa^*(s)\,ds = K_0$. -/
theorem integral_optimalCurvature_eq {L K₀ κ₀ C₀ : ℝ} {c : ℝ → ℝ} (hL : 0 < L)
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L))) (hc_mass : ∫ s in (0 : ℝ)..L, c s = C₀) :
    ∫ s in (0 : ℝ)..L, optimalCurvature L K₀ κ₀ C₀ c s = K₀ := by
  simp only [optimalCurvature_apply]
  rw [intervalIntegral.integral_add ((intervalIntegrable_of_memLp_two hL.le hc).const_mul κ₀)
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hc_mass]
  simp only [sub_zero, smul_eq_mul]
  unfold sharpLagrangeMultiplier
  field_simp [hL.ne']
  ring

/-- Constrained bending Lagrangian
$\mathcal{L}[\kappa] = \frac{1}{2}\int_0^L (\kappa - \kappa_0 c)^2\,ds - \lambda(\int_0^L \kappa -
K_0)$. -/
noncomputable def sharpLagrangian (L K₀ κ₀ lam : ℝ) (κ c : ℝ → ℝ) : ℝ :=
  sharpBendingEnergy L κ₀ κ c - lam * ((∫ s in (0 : ℝ)..L, κ s) - K₀)

/-- Gateaux first variation $\delta\mathcal{L} = \int_0^L [(\kappa - \kappa_0 c) - \lambda]
\delta\kappa\,ds$ of `sharpLagrangian`. -/
noncomputable def sharpLagrangianVariation (L κ₀ lam : ℝ) (κ c δκ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, ((κ s - κ₀ * c s) - lam) * δκ s

/-- Exact Gateaux derivative of `sharpLagrangian` at $\kappa \in L^2((0, L])$ along any perturbation
$\delta\kappa \in L^2((0, L])$ for $c \in L^2((0, L])$. -/
theorem hasDerivAt_sharpLagrangian {L : ℝ} (K₀ κ₀ lam : ℝ) {κ c δκ : ℝ → ℝ} (hL : 0 ≤ L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hδκ : MemLp δκ 2 (volume.restrict (Set.Ioc 0 L))) :
    HasDerivAt (fun t : ℝ ↦ sharpLagrangian L K₀ κ₀ lam (fun s ↦ κ s + t * δκ s) c)
      (sharpLagrangianVariation L κ₀ lam κ c δκ) 0 := by
  let g : ℝ → ℝ := fun s ↦ κ s - κ₀ * c s
  have hg_mem : MemLp g 2 (volume.restrict (Set.Ioc 0 L)) := hκ.sub (hc.const_mul κ₀)
  have hg_sq : IntervalIntegrable (fun s ↦ (g s) ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp_two hL hg_mem
  have hg_δ : IntervalIntegrable (fun s ↦ g s * δκ s) volume 0 L :=
    intervalIntegrable_mul_of_memLp_two hL hg_mem hδκ
  have hδ_int : IntervalIntegrable δκ volume 0 L := intervalIntegrable_of_memLp_two hL hδκ
  have hvar : sharpLagrangianVariation L κ₀ lam κ c δκ =
      (∫ s in (0 : ℝ)..L, g s * δκ s) - lam * ∫ s in (0 : ℝ)..L, δκ s := by
    unfold sharpLagrangianVariation
    rw [show (fun s ↦ (κ s - κ₀ * c s - lam) * δκ s) =
        fun s ↦ g s * δκ s - lam * δκ s by ext s; dsimp [g]; ring,
      intervalIntegral.integral_sub hg_δ (hδ_int.const_mul lam),
      intervalIntegral.integral_const_mul]
  let A := sharpLagrangian L K₀ κ₀ lam κ c
  let B := sharpLagrangianVariation L κ₀ lam κ c δκ
  let D := (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, (δκ s) ^ 2
  have hfun : (fun t : ℝ ↦ sharpLagrangian L K₀ κ₀ lam (fun s ↦ κ s + t * δκ s) c) =
      fun t : ℝ ↦ A + B * t + D * t ^ 2 := by
    ext t
    dsimp [A, B, D]
    unfold sharpLagrangian sharpBendingEnergy
    have hsq : (fun s ↦ (κ s + t * δκ s - κ₀ * c s) ^ 2) =
        fun s ↦ ((g s) ^ 2 + (2 * t) * (g s * δκ s)) + t ^ 2 * (δκ s) ^ 2 := by
      ext s; dsimp [g]; ring
    rw [hsq,
      intervalIntegral.integral_add (hg_sq.add (hg_δ.const_mul (2 * t)))
        ((intervalIntegrable_sq_of_memLp_two hL hδκ).const_mul (t ^ 2)),
      intervalIntegral.integral_add hg_sq (hg_δ.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_of_memLp_two hL hκ) (hδ_int.const_mul t),
      intervalIntegral.integral_const_mul, hvar]
    dsimp [g]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ A + B * t + D * t ^ 2)
      (0 + B * 1 + D * (2 * (0 : ℝ) ^ (2 - 1) * 1)) 0 :=
    ((hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id' (0 : ℝ)).const_mul B)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul D)
  simpa [B] using hd

/-- Stationarity of `sharpLagrangian` at $\kappa = \kappa^*$ and $\lambda = (K_0 - \kappa_0 C_0)/L$
along every perturbation $\delta\kappa$. -/
@[simp, grind =]
theorem sharpLagrangian_first_variation (L K₀ κ₀ C₀ : ℝ) (c δκ : ℝ → ℝ) :
    sharpLagrangianVariation L κ₀ (sharpLagrangeMultiplier L K₀ κ₀ C₀)
      (optimalCurvature L K₀ κ₀ C₀ c) c δκ = 0 := by
  unfold sharpLagrangianVariation optimalCurvature
  simp

/-- Exact $L^2$ orthogonal decomposition of the bending energy for any admissible $\kappa \in
L^2((0, L])$ with $\int_0^L \kappa = K_0$ and $c \in L^2((0, L])$ with $\int_0^L c = C_0$:
$E[\kappa; c] = E[\kappa^*; c] + \frac{1}{2}\int_0^L (\kappa - \kappa^*)^2\,ds$. -/
theorem sharpBendingEnergy_eq_min_add_sq_dist {L K₀ κ₀ C₀ : ℝ} {κ c : ℝ → ℝ} (hL : 0 < L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hc_mass : ∫ s in (0 : ℝ)..L, c s = C₀) (hκ_turn : ∫ s in (0 : ℝ)..L, κ s = K₀) :
    sharpBendingEnergy L κ₀ κ c = sharpBendingMinEnergy L K₀ κ₀ C₀ +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, (κ s - optimalCurvature L K₀ κ₀ C₀ c s) ^ 2 := by
  let lam := sharpLagrangeMultiplier L K₀ κ₀ C₀
  let hopt := memLp_optimalCurvature K₀ κ₀ C₀ hc
  let δ : ℝ → ℝ := fun s ↦ κ s - optimalCurvature L K₀ κ₀ C₀ c s
  have hδ_int : IntervalIntegrable δ volume 0 L :=
    intervalIntegrable_of_memLp_two hL.le (hκ.sub hopt)
  have hδ_sq : IntervalIntegrable (fun s ↦ (δ s) ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp_two hL.le (hκ.sub hopt)
  have hδ_zero : ∫ s in (0 : ℝ)..L, δ s = 0 := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_of_memLp_two hL.le hκ)
        (intervalIntegrable_of_memLp_two hL.le hopt),
      hκ_turn, integral_optimalCurvature_eq hL hc hc_mass, sub_self]
  unfold sharpBendingEnergy
  have hsq : (fun s ↦ (κ s - κ₀ * c s) ^ 2) =
      fun s ↦ (lam ^ 2 + 2 * lam * δ s) + (δ s) ^ 2 := by
    ext s
    dsimp [δ, lam]
    rw [optimalCurvature_apply]
    ring
  rw [hsq,
    intervalIntegral.integral_add
      (intervalIntegrable_const.add (hδ_int.const_mul (2 * lam))) hδ_sq,
    intervalIntegral.integral_add intervalIntegrable_const (hδ_int.const_mul (2 * lam)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hδ_zero]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  have hmin : (1 / 2 : ℝ) * (L * lam ^ 2) = sharpBendingMinEnergy L K₀ κ₀ C₀ := by
    dsimp [lam]
    unfold sharpLagrangeMultiplier sharpBendingMinEnergy
    field_simp [hL.ne']
  linarith

/-- Global optimality in $L^2((0, L])$: every $\kappa \in L^2((0, L])$ satisfying
$\int_0^L \kappa = K_0$ has bending energy at least $(K_0 - \kappa_0 C_0)^2 / (2L)$. -/
theorem sharpBendingMinEnergy_le {L K₀ κ₀ C₀ : ℝ} {κ c : ℝ → ℝ} (hL : 0 < L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hc_mass : ∫ s in (0 : ℝ)..L, c s = C₀) (hκ_turn : ∫ s in (0 : ℝ)..L, κ s = K₀) :
    sharpBendingMinEnergy L K₀ κ₀ C₀ ≤ sharpBendingEnergy L κ₀ κ c := by
  rw [sharpBendingEnergy_eq_min_add_sq_dist hL hκ hc hc_mass hκ_turn]
  have hint : 0 ≤ ∫ s in (0 : ℝ)..L, (κ s - optimalCurvature L K₀ κ₀ C₀ c s) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ ↦ sq_nonneg _)
  linarith

/-- Almost-everywhere uniqueness in $L^2((0, L])$: an admissible curvature $\kappa \in L^2((0, L])$
attains `sharpBendingMinEnergy` if and only if $\kappa = \kappa^*$ almost everywhere on $[0, L]$. -/
theorem sharpBendingEnergy_eq_min_iff_ae_eq {L K₀ κ₀ C₀ : ℝ} {κ c : ℝ → ℝ} (hL : 0 < L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hc_mass : ∫ s in (0 : ℝ)..L, c s = C₀) (hκ_turn : ∫ s in (0 : ℝ)..L, κ s = K₀) :
    sharpBendingEnergy L κ₀ κ c = sharpBendingMinEnergy L K₀ κ₀ C₀ ↔
      κ =ᵐ[volume.restrict (Set.Icc 0 L)] optimalCurvature L K₀ κ₀ C₀ c := by
  have hsq_int : IntervalIntegrable
      (fun s ↦ (κ s - optimalCurvature L K₀ κ₀ C₀ c s) ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp_two hL.le (hκ.sub (memLp_optimalCurvature K₀ κ₀ C₀ hc))
  rw [sharpBendingEnergy_eq_min_add_sq_dist hL hκ hc hc_mass hκ_turn,
    ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc]
  refine (Iff.intro (fun h ↦ by linarith) (fun h ↦ by linarith)).trans
    ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hL.le
      (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _)) hsq_int).trans ?_)
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun s ↦ by simp [sub_eq_zero])

/-- Pointwise uniqueness for continuous profiles: when $\kappa$ and $c$ are continuous on $[0, L]$,
attaining `sharpBendingMinEnergy` is equivalent to $\kappa(s) = \kappa^*(s)$ for all $s \in [0, L]$.
-/
theorem eq_optimalCurvature_of_sharpBendingEnergy_eq {L K₀ κ₀ C₀ : ℝ} {κ c : ℝ → ℝ} (hL : 0 < L)
    (hκ_cont : ContinuousOn κ (Set.Icc 0 L)) (hc_cont : ContinuousOn c (Set.Icc 0 L))
    (hc_mass : ∫ s in (0 : ℝ)..L, c s = C₀) (hκ_turn : ∫ s in (0 : ℝ)..L, κ s = K₀) :
    sharpBendingEnergy L κ₀ κ c = sharpBendingMinEnergy L K₀ κ₀ C₀ ↔
      ∀ s ∈ Set.Icc 0 L, κ s = optimalCurvature L K₀ κ₀ C₀ c s := by
  rw [sharpBendingEnergy_eq_min_iff_ae_eq hL (memLp_two_of_continuousOn hL.le hκ_cont)
    (memLp_two_of_continuousOn hL.le hc_cont) hc_mass hκ_turn]
  exact ⟨fun hae ↦ MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume hL.ne hae hκ_cont
      ((continuousOn_const.mul hc_cont).add continuousOn_const),
    fun h ↦ (ae_restrict_mem measurableSet_Icc).mono h⟩

/-- Discontinuous two-phase $\{0, 1\}$ step concentration profile $c = \mathbf{1}_{[0, L_+]}$. -/
noncomputable def twoPhaseStepConcentration (LPlus : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc 0 LPlus) (fun _ ↦ (1 : ℝ))

/-- Intended-domain $L^2$ non-vacuity check: for $0 \le L_+ < L$, `twoPhaseStepConcentration LPlus`
is genuinely discontinuous on $[0, L]$ yet lies in $L^2((0, L])$ with mass $L_+$, and its optimal
curvature $\kappa^* \in L^2((0, L])$ satisfies $\int_0^L \kappa^* = K_0$ and attains
`sharpBendingMinEnergy`. -/
theorem twoPhaseStepConcentration_sharp_minimizer {L LPlus K₀ κ₀ : ℝ}
    (hLPlus : 0 ≤ LPlus) (hlt : LPlus < L) :
    ¬ ContinuousOn (twoPhaseStepConcentration LPlus) (Set.Icc 0 L) ∧
      MemLp (twoPhaseStepConcentration LPlus) 2 (volume.restrict (Set.Ioc 0 L)) ∧
      (∫ s in (0 : ℝ)..L, twoPhaseStepConcentration LPlus s = LPlus) ∧
      MemLp (optimalCurvature L K₀ κ₀ LPlus (twoPhaseStepConcentration LPlus)) 2
        (volume.restrict (Set.Ioc 0 L)) ∧
      (∫ s in (0 : ℝ)..L,
        optimalCurvature L K₀ κ₀ LPlus (twoPhaseStepConcentration LPlus) s = K₀) ∧
      sharpBendingEnergy L κ₀
        (optimalCurvature L K₀ κ₀ LPlus (twoPhaseStepConcentration LPlus))
        (twoPhaseStepConcentration LPlus) = sharpBendingMinEnergy L K₀ κ₀ LPlus := by
  have hL : 0 < L := lt_of_le_of_lt hLPlus hlt
  have hdiscont : ¬ ContinuousOn (twoPhaseStepConcentration LPlus) (Set.Icc 0 L) := fun hcont ↦ by
    rcases Metric.continuousWithinAt_iff.mp (hcont LPlus ⟨hLPlus, hlt.le⟩) (1 / 2) (by norm_num)
      with ⟨δ, hδ, hball⟩
    let s := LPlus + min (δ / 2) ((L - LPlus) / 2)
    have hs_gt : LPlus < s := lt_add_of_pos_right _ (lt_min (half_pos hδ) (by linarith))
    have hlt_half := hball (x := s)
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((L - LPlus) / 2)]⟩
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
          linarith [min_le_left (δ / 2) ((L - LPlus) / 2)])
    unfold twoPhaseStepConcentration at hlt_half
    rw [Set.indicator_of_notMem (fun hs : s ∈ Set.Icc 0 LPlus ↦ not_lt_of_ge hs.2 hs_gt),
      Set.indicator_of_mem (⟨hLPlus, le_rfl⟩ : LPlus ∈ Set.Icc 0 LPlus), Real.dist_eq] at hlt_half
    norm_num at hlt_half
  have hmemLp : MemLp (twoPhaseStepConcentration LPlus) 2 (volume.restrict (Set.Ioc 0 L)) := by
    unfold twoPhaseStepConcentration
    exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet 1 (Or.inr (by finiteness))
  have hmass : ∫ s in (0 : ℝ)..L, twoPhaseStepConcentration LPlus s = LPlus := by
    unfold twoPhaseStepConcentration
    rw [intervalIntegral.integral_of_le hL.le,
      MeasureTheory.setIntegral_indicator measurableSet_Icc,
      show Set.Ioc 0 L ∩ Set.Icc 0 LPlus = Set.Ioc 0 LPlus by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hlt.le⟩, ⟨h.1.le, h.2⟩⟩⟩,
      ← intervalIntegral.integral_of_le hLPlus, intervalIntegral.integral_const]
    simp
  exact ⟨hdiscont, hmemLp, hmass, memLp_optimalCurvature K₀ κ₀ LPlus hmemLp,
    integral_optimalCurvature_eq hL hmemLp hmass, sharpBendingEnergy_optimalCurvature hL.ne' _⟩

/-! ### Section 2: Uniform $L^2$ Curvature Bounds, $C^{0,1/2}$ Regularity, and Absence of Kinks -/

private theorem sq_le_two_mul_sq_sub_add (κ κ₀ c : ℝ) :
    κ ^ 2 ≤ 2 * (κ - κ₀ * c) ^ 2 + 2 * κ₀ ^ 2 * c ^ 2 := by
  nlinarith [sq_nonneg (κ - 2 * κ₀ * c)]

/-- Uniform $L^2$ curvature bound from bending energy and bounded concentration $c \in [0, 1]$:
$\int_0^L \kappa(s)^2\,ds \le 4 E[\kappa; c] + 2 \kappa_0^2 L$. -/
theorem integral_curvature_sq_le_of_sharpBendingEnergy_le {L κ₀ : ℝ} {κ c : ℝ → ℝ} (hL : 0 ≤ L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hc_bdd : ∀ s ∈ Set.Ioc 0 L, c s ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..L, (κ s) ^ 2 ≤ 4 * sharpBendingEnergy L κ₀ κ c + 2 * κ₀ ^ 2 * L := by
  have hdiff_sq : IntervalIntegrable (fun s ↦ (κ s - κ₀ * c s) ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp_two hL (hκ.sub (hc.const_mul κ₀))
  have hmono : ∫ s in (0 : ℝ)..L, (κ s) ^ 2 ≤
      ∫ s in (0 : ℝ)..L, (2 * (κ s - κ₀ * c s) ^ 2 + 2 * κ₀ ^ 2) := by
    rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
    exact MeasureTheory.setIntegral_mono_on hκ.integrable_sq
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
        ((hdiff_sq.const_mul 2).add intervalIntegrable_const))
      measurableSet_Ioc fun s hs ↦ by
        have hc_sq : (c s) ^ 2 ≤ 1 := by nlinarith [(hc_bdd s hs).1, (hc_bdd s hs).2]
        nlinarith [sq_nonneg κ₀, sq_le_two_mul_sq_sub_add (κ s) κ₀ (c s)]
  rw [intervalIntegral.integral_add (hdiff_sq.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  unfold sharpBendingEnergy
  linarith

/-- Diffuse-interface Cahn-Hilliard plus Helfrich bending energy $E_\varepsilon[\kappa, c]$ on an
inextensible loop of length $L$. -/
noncomputable def diffuseArcEnergy (L α ε κ₀ : ℝ) (κ c : ℝ → ℝ) : ℝ :=
  sharpBendingEnergy L κ₀ κ c +
    α * ∫ s in (0 : ℝ)..L, (doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2)

/-- Uniform $\varepsilon$-independent $L^2$ curvature bound controlled directly by
`diffuseArcEnergy` for $\alpha > 0$ via the quartic double-well coercivity $c^2 \le 4 + 4W(c)$. -/
theorem integral_curvature_sq_le_of_diffuseArcEnergy {L α ε : ℝ} (κ₀ : ℝ) {κ c : ℝ → ℝ}
    (hL : 0 ≤ L) (hα : 0 < α)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : MemLp c 2 (volume.restrict (Set.Ioc 0 L)))
    (hfield : IntervalIntegrable
      (fun s ↦ doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) volume 0 L) :
    ∫ s in (0 : ℝ)..L, (κ s) ^ 2 ≤ 4 * diffuseArcEnergy L α ε κ₀ κ c + 8 * κ₀ ^ 2 * L +
      (8 * κ₀ ^ 2 / α) * diffuseArcEnergy L α ε κ₀ κ c := by
  have hdiff_sq : IntervalIntegrable (fun s ↦ (κ s - κ₀ * c s) ^ 2) volume 0 L :=
    intervalIntegrable_sq_of_memLp_two hL (hκ.sub (hc.const_mul κ₀))
  have hmono := intervalIntegral.integral_mono_on hL
    (intervalIntegrable_sq_of_memLp_two hL hκ)
    (((hdiff_sq.const_mul 2).add (intervalIntegrable_const (c := 8 * κ₀ ^ 2))).add
      (hfield.const_mul (8 * κ₀ ^ 2)))
    fun s _ ↦ by
      have hgrad : 0 ≤ (ε ^ 2 / 2) * (deriv c s) ^ 2 := by positivity
      nlinarith [sq_nonneg κ₀, sq_le_four_add_four_mul_doubleWell (c s),
        sq_le_two_mul_sq_sub_add (κ s) κ₀ (c s)]
  rw [intervalIntegral.integral_add ((hdiff_sq.const_mul 2).add intervalIntegrable_const)
      (hfield.const_mul (8 * κ₀ ^ 2)),
    intervalIntegral.integral_add (hdiff_sq.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hmono
  simp only [sub_zero, smul_eq_mul] at hmono
  have hB := (sharpBendingEnergy_open_filament hL κ₀ κ c).1
  have hF : 0 ≤ ∫ s in (0 : ℝ)..L, (doubleWell (c s) + (ε ^ 2 / 2) * (deriv c s) ^ 2) :=
    intervalIntegral.integral_nonneg hL
      (fun s _ ↦ add_nonneg (doubleWell_nonneg (c s)) (by positivity))
  unfold diffuseArcEnergy sharpBendingEnergy
  unfold sharpBendingEnergy at hB
  nlinarith [div_nonneg (show 0 ≤ 8 * κ₀ ^ 2 by positivity) hα.le,
    div_mul_cancel₀ (8 * κ₀ ^ 2) hα.ne']

/-- Arclength-parameterized reconstructed tangent angle $\theta(s) = \theta_0 + \int_0^s \kappa(t)\,
dt$. -/
noncomputable def reconstructedAngle (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) : ℝ :=
  θ₀ + ∫ t in (0 : ℝ)..s, κ t

/-- Pointwise evaluation of `reconstructedAngle`. -/
theorem reconstructedAngle_apply (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) :
    reconstructedAngle θ₀ κ s = θ₀ + ∫ t in (0 : ℝ)..s, κ t := by rfl

/-- At the origin $s = 0$, `reconstructedAngle` evaluates to the initial angle $\theta_0$. -/
@[simp]
theorem reconstructedAngle_zero (θ₀ : ℝ) (κ : ℝ → ℝ) :
    reconstructedAngle θ₀ κ 0 = θ₀ := by
  unfold reconstructedAngle
  simp

/-- Angle increment $\theta(b) - \theta(a) = \int_a^b \kappa(t)\,dt$ for any locally
interval-integrable curvature profile $\kappa$. -/
theorem reconstructedAngle_sub_eq_integral (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (a b : ℝ) :
    reconstructedAngle θ₀ κ b - reconstructedAngle θ₀ κ a = ∫ t in a..b, κ t := by
  unfold reconstructedAngle
  linarith [intervalIntegral.integral_add_adjacent_intervals (hκ 0 a) (hκ a b)]

/-- Additive transport of `reconstructedAngle` over $[a, b]$:
$\theta(b) = \theta(a) + \int_a^b \kappa(t)\,dt$. -/
theorem reconstructedAngle_eq_add_integral (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (a b : ℝ) :
    reconstructedAngle θ₀ κ b = reconstructedAngle θ₀ κ a + ∫ t in a..b, κ t := by
  linarith [reconstructedAngle_sub_eq_integral θ₀ hκ a b]

/-- Complex unit tangent vector $e^{i\theta(s)} \in \mathbb{C}$ of the arclength-reconstructed
curve. -/
noncomputable def reconstructedTangent (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * (reconstructedAngle θ₀ κ s : ℂ))

/-- Pointwise evaluation of `reconstructedTangent`. -/
theorem reconstructedTangent_apply (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) :
    reconstructedTangent θ₀ κ s = Complex.exp (Complex.I * (reconstructedAngle θ₀ κ s : ℂ)) := by
  rfl

/-- Evaluating `reconstructedTangent` at $s$ from an explicit angle identity $\theta(s) = \alpha$.
-/
theorem reconstructedTangent_eq_cexp_of_angle {θ₀ : ℝ} {κ : ℝ → ℝ} {s α : ℝ}
    (h : reconstructedAngle θ₀ κ s = α) :
    reconstructedTangent θ₀ κ s = Complex.exp (Complex.I * (α : ℂ)) := by
  unfold reconstructedTangent
  rw [h]

/-- At the origin $s = 0$, `reconstructedTangent` evaluates to $e^{i\theta_0}$. -/
@[simp]
theorem reconstructedTangent_zero (θ₀ : ℝ) (κ : ℝ → ℝ) :
    reconstructedTangent θ₀ κ 0 = Complex.exp (Complex.I * (θ₀ : ℂ)) :=
  reconstructedTangent_eq_cexp_of_angle (reconstructedAngle_zero θ₀ κ)

/-- Equal reconstructed tangent angles induce equal complex unit tangents. -/
theorem reconstructedTangent_eq_of_angle_eq {θ₁ θ₂ : ℝ} {κ₁ κ₂ : ℝ → ℝ} {s₁ s₂ : ℝ}
    (h : reconstructedAngle θ₁ κ₁ s₁ = reconstructedAngle θ₂ κ₂ s₂) :
    reconstructedTangent θ₁ κ₁ s₁ = reconstructedTangent θ₂ κ₂ s₂ := by
  unfold reconstructedTangent
  rw [h]

/-- Tangent angles differing by an integer multiple of $2\pi$ induce equal complex unit tangents. -/
theorem reconstructedTangent_two_pi_eq_of_angle_eq {θ₁ θ₂ : ℝ} {κ₁ κ₂ : ℝ → ℝ} {s₁ s₂ : ℝ}
    {m : ℤ}
    (h : reconstructedAngle θ₁ κ₁ s₁ = reconstructedAngle θ₂ κ₂ s₂ + 2 * Real.pi * (m : ℝ)) :
    reconstructedTangent θ₁ κ₁ s₁ = reconstructedTangent θ₂ κ₂ s₂ := by
  unfold reconstructedTangent
  rw [h]
  have hexp : Complex.I * ((reconstructedAngle θ₂ κ₂ s₂ + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
      Complex.I * (reconstructedAngle θ₂ κ₂ s₂ : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Whenever the reconstructed tangent angle is an integer multiple $2\pi m$, the unit tangent
vector equals $1$. -/
theorem reconstructedTangent_two_pi_int_eq_one {θ₀ : ℝ} {κ : ℝ → ℝ} {s : ℝ} {m : ℤ}
    (h : reconstructedAngle θ₀ κ s = 2 * Real.pi * (m : ℝ)) :
    reconstructedTangent θ₀ κ s = 1 := by
  rw [reconstructedTangent_eq_cexp_of_angle h,
    show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast
      ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Shifted unit tangent representation
$e^{i\theta(a + u)} = \exp(i(\theta(a) + \int_a^{a + u} \kappa(t)\,dt))$. -/
theorem reconstructedTangent_comp_reconstructedAngle_add (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (a u : ℝ) :
    reconstructedTangent θ₀ κ (a + u) =
      Complex.exp (Complex.I *
        ((reconstructedAngle θ₀ κ a + ∫ t in a..(a + u), κ t : ℝ) : ℂ)) :=
  reconstructedTangent_eq_cexp_of_angle (reconstructedAngle_eq_add_integral θ₀ hκ a (a + u))

/-- Complex planar curve $x(s) = x_0 + \int_0^s e^{i\theta(t)}\,dt \in \mathbb{C}$ reconstructed
from arclength curvature $\kappa$. -/
noncomputable def reconstructedCurve (x₀ : ℂ) (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) : ℂ :=
  x₀ + ∫ t in (0 : ℝ)..s, reconstructedTangent θ₀ κ t

/-- Pointwise evaluation of `reconstructedCurve`. -/
theorem reconstructedCurve_apply (x₀ : ℂ) (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) :
    reconstructedCurve x₀ θ₀ κ s = x₀ + ∫ t in (0 : ℝ)..s, reconstructedTangent θ₀ κ t := by rfl

/-- At the origin $s = 0$, `reconstructedCurve` evaluates to the initial position $x_0$. -/
@[simp]
theorem reconstructedCurve_zero (x₀ : ℂ) (θ₀ : ℝ) (κ : ℝ → ℝ) :
    reconstructedCurve x₀ θ₀ κ 0 = x₀ := by
  unfold reconstructedCurve
  simp

/-- Identification of `reconstructedAngle` and the real/imaginary components of
`reconstructedTangent` with the unit-stretch planar Frenet reconstruction `reconstructAngle` and
`unitTangentVec`. -/
theorem reconstructedAngle_and_tangent_eq_frenet (θ₀ : ℝ) (κ : ℝ → ℝ) (s : ℝ) :
    reconstructedAngle θ₀ κ s = reconstructAngle θ₀ (fun _ ↦ 1) κ s ∧
      (reconstructedTangent θ₀ κ s).re = unitTangentVec (reconstructedAngle θ₀ κ s) 0 ∧
      (reconstructedTangent θ₀ κ s).im = unitTangentVec (reconstructedAngle θ₀ κ s) 1 := by
  refine ⟨by rw [reconstructedAngle_apply, reconstructAngle_const_one], ?_⟩
  rw [reconstructedTangent_apply, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, unitTangentVec_apply_zero,
    unitTangentVec_apply_one]
  constructor <;> ring

private theorem sq_integral_le_sub_mul_integral_sq {a b L : ℝ} {κ : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L))) :
    (∫ s in a..b, κ s) ^ 2 ≤ (b - a) * ∫ s in (0 : ℝ)..L, (κ s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hκ_ab := hκ.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc ha hb) le_rfl)
    have hκ_int := intervalIntegrable_of_memLp_two hab hκ_ab
    have hκ_sq := intervalIntegrable_sq_of_memLp_two hab hκ_ab
    let t := (∫ s in a..b, κ s) / (b - a)
    have hnonneg : 0 ≤ ∫ s in a..b, (κ s - t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ ↦ sq_nonneg _)
    rw [show (fun s ↦ (κ s - t) ^ 2) = fun s ↦ ((κ s) ^ 2 - (2 * t) * κ s) + t ^ 2 by ext s; ring,
      intervalIntegral.integral_add (hκ_sq.sub (hκ_int.const_mul (2 * t)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hκ_sq (hκ_int.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
    simp only [smul_eq_mul] at hnonneg
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_le_mul_of_nonneg_left hnonneg hba.le
    dsimp [t] at hmul; field_simp [hba.ne'] at hmul
    refine (by linarith : (∫ s in a..b, κ s) ^ 2 ≤ (b - a) * ∫ s in a..b, (κ s) ^ 2).trans
      (mul_le_mul_of_nonneg_left ?_ hba.le)
    rw [intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (ha.trans (hab.trans hb))]
    exact MeasureTheory.setIntegral_mono_set hκ.integrable_sq
      (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc ha hb))

/-- Cauchy-Schwarz $C^{0,1/2}$ Hölder bound on the reconstructed tangent angle for any curvature
$\kappa \in L^2((0, L])$: $|\theta(s_2) - \theta(s_1)| \le \|\kappa\|_{L^2} \sqrt{|s_2 - s_1|}$. -/
theorem abs_reconstructedAngle_sub_le {L : ℝ} (θ₀ : ℝ) {κ : ℝ → ℝ} (hL : 0 ≤ L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L)))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc 0 L) (hs₂ : s₂ ∈ Set.Icc 0 L) :
    |reconstructedAngle θ₀ κ s₂ - reconstructedAngle θ₀ κ s₁| ≤
      Real.sqrt (∫ s in (0 : ℝ)..L, (κ s) ^ 2) * Real.sqrt |s₂ - s₁| := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm, abs_sub_comm s₂ s₁]; exact this hs₂ hs₁ (le_of_not_ge hle)
  have hint : ∀ {u v : ℝ}, 0 ≤ u → v ≤ L → u ≤ v → IntervalIntegrable κ volume u v :=
    fun hu hv huv ↦ intervalIntegrable_of_memLp_two huv
      (hκ.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hu hv) le_rfl))
  have hdiff : reconstructedAngle θ₀ κ s₂ - reconstructedAngle θ₀ κ s₁ = ∫ t in s₁..s₂, κ t := by
    simp only [reconstructedAngle_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hs₁.2 hs₁.1) (hint hs₁.1 hs₂.2 hle)]
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..L, (κ s) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun _ _ ↦ sq_nonneg _)
  rw [hdiff, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn, abs_of_nonneg (sub_nonneg.mpr hle),
    mul_comm]
  exact Real.sqrt_le_sqrt (sq_integral_le_sub_mul_integral_sq hs₁.1 hle hs₂.2 hκ)

/-- Absence of kinks for any $L^2$ curvature profile: whenever $\kappa \in L^2((0, L])$, both the
reconstructed tangent angle $\theta$ and the unit tangent $e^{i\theta}$ are continuous on $[0, L]$,
excluding any tangent-angle jump discontinuity. -/
theorem continuousOn_reconstructedAngle_of_memLp_two {L : ℝ} (θ₀ : ℝ) {κ : ℝ → ℝ} (hL : 0 ≤ L)
    (hκ : MemLp κ 2 (volume.restrict (Set.Ioc 0 L))) :
    ContinuousOn (reconstructedAngle θ₀ κ) (Set.Icc 0 L) ∧
      ContinuousOn (reconstructedTangent θ₀ κ) (Set.Icc 0 L) := by
  let M := Real.sqrt (∫ s in (0 : ℝ)..L, (κ s) ^ 2)
  have hcont_θ : ContinuousOn (reconstructedAngle θ₀ κ) (Set.Icc 0 L) := fun s₁ hs₁ ↦ by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hcont : Continuous (fun s₂ : ℝ ↦ M * Real.sqrt |s₂ - s₁|) := by fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hcont.tendsto s₁).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_
    filter_upwards [self_mem_nhdsWithin] with s₂ hs₂
    simpa [Real.dist_eq, M] using abs_reconstructedAngle_sub_le θ₀ hL hκ hs₁ hs₂
  exact ⟨hcont_θ, Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_θ))⟩

/-- Sharp-interface pass-to-the-limit absence of kinks: if a family $(\kappa_i, c_i)$ along a
nontrivial filter $l$ (representing $\varepsilon_i \downarrow 0$) has uniformly bounded diffuse
energy $E_{\varepsilon_i}[\kappa_i, c_i] \le B$ and reconstructed tangent angles converging
pointwise on $[0, L]$ to $\theta_{\lim}$, then $\theta_{\lim}$ satisfies a uniform $C^{0,1/2}$
Hölder bound and both $\theta_{\lim}$ and the limit unit tangent $e^{i\theta_{\lim}}$ are continuous
on $[0, L]$ (no kinks). -/
theorem continuousOn_limit_tangent_of_diffuseArcEnergy_le
    {ι : Type*} {l : Filter ι} [l.NeBot] {L α κ₀ B : ℝ}
    {ε θ₀ : ι → ℝ} {κ c : ι → ℝ → ℝ} {θ_lim : ℝ → ℝ} (hL : 0 ≤ L) (hα : 0 < α)
    (hκ : ∀ i, MemLp (κ i) 2 (volume.restrict (Set.Ioc 0 L)))
    (hc : ∀ i, MemLp (c i) 2 (volume.restrict (Set.Ioc 0 L)))
    (hfield : ∀ i, IntervalIntegrable
      (fun s ↦ doubleWell (c i s) + (ε i ^ 2 / 2) * (deriv (c i) s) ^ 2) volume 0 L)
    (hE : ∀ i, diffuseArcEnergy L α (ε i) κ₀ (κ i) (c i) ≤ B)
    (hlim : ∀ s ∈ Set.Icc 0 L,
      Filter.Tendsto (fun i ↦ reconstructedAngle (θ₀ i) (κ i) s) l (nhds (θ_lim s))) :
    (∀ s₁ ∈ Set.Icc 0 L, ∀ s₂ ∈ Set.Icc 0 L, |θ_lim s₂ - θ_lim s₁| ≤
        Real.sqrt (4 * B + 8 * κ₀ ^ 2 * L + (8 * κ₀ ^ 2 / α) * B) * Real.sqrt |s₂ - s₁|) ∧
      ContinuousOn θ_lim (Set.Icc 0 L) ∧
      ContinuousOn (fun s ↦ Complex.exp (Complex.I * (θ_lim s : ℂ))) (Set.Icc 0 L) := by
  let M := Real.sqrt (4 * B + 8 * κ₀ ^ 2 * L + (8 * κ₀ ^ 2 / α) * B)
  have hholder : ∀ s₁ ∈ Set.Icc 0 L, ∀ s₂ ∈ Set.Icc 0 L,
      |θ_lim s₂ - θ_lim s₁| ≤ M * Real.sqrt |s₂ - s₁| := fun s₁ hs₁ s₂ hs₂ ↦ by
    refine le_of_tendsto (((hlim s₂ hs₂).sub (hlim s₁ hs₁)).abs)
      (Filter.Eventually.of_forall fun i ↦ ?_)
    have hc1 : 0 ≤ 8 * κ₀ ^ 2 / α := div_nonneg (by positivity) hα.le
    have hbound : ∫ s in (0 : ℝ)..L, (κ i s) ^ 2 ≤
        4 * B + 8 * κ₀ ^ 2 * L + (8 * κ₀ ^ 2 / α) * B := by
      linarith [integral_curvature_sq_le_of_diffuseArcEnergy κ₀ hL hα (hκ i) (hc i) (hfield i),
        hE i, mul_le_mul_of_nonneg_left (hE i) hc1]
    exact (abs_reconstructedAngle_sub_le (θ₀ i) hL (hκ i) hs₁ hs₂).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _))
  have hcont_θ : ContinuousOn θ_lim (Set.Icc 0 L) := fun s₁ hs₁ ↦ by
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    have hcont : Continuous (fun s₂ : ℝ ↦ M * Real.sqrt |s₂ - s₁|) := by fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hcont.tendsto s₁).mono_left nhdsWithin_le_nhds)
      (Filter.Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_
    filter_upwards [self_mem_nhdsWithin] with s₂ hs₂
    simpa [Real.dist_eq] using hholder s₁ hs₁ s₂ hs₂
  exact ⟨hholder, hcont_θ, by fun_prop⟩

/-- Continuity of `reconstructedAngle` on $\mathbb{R}$ for any locally integrable curvature
profile. -/
@[fun_prop]
theorem continuous_reconstructedAngle (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) : Continuous (reconstructedAngle θ₀ κ) :=
  continuous_const.add (intervalIntegral.continuous_primitive hκ 0)

/-- Continuity of the unit tangent `reconstructedTangent` on $\mathbb{R}$ for any locally
integrable curvature profile (including piecewise-constant circular-arc curvatures). -/
@[fun_prop]
theorem continuous_reconstructedTangent (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) : Continuous (reconstructedTangent θ₀ κ) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_reconstructedAngle θ₀ hκ)))

/-- Fundamental theorem of calculus $\partial_s x(s) = e^{i\theta(s)}$ for `reconstructedCurve`. -/
theorem hasDerivAt_reconstructedCurve (x₀ : ℂ) (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (s : ℝ) :
    HasDerivAt (reconstructedCurve x₀ θ₀ κ) (reconstructedTangent θ₀ κ s) s := by
  have hcont := continuous_reconstructedTangent θ₀ hκ
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter volume (nhds s)) hcont.continuousAt).const_add x₀

/-- Every locally integrable curvature profile (in particular, any piecewise-constant circular-arc
curvature) generates a globally $C^1$ (`ContDiff ℝ 1`) reconstructed planar curve without kinks. -/
@[fun_prop]
theorem contDiff_reconstructedCurve (x₀ : ℂ) (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) :
    ContDiff ℝ 1 (reconstructedCurve x₀ θ₀ κ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_reconstructedCurve x₀ θ₀ hκ s).differentiableAt, ?_⟩
  rw [show deriv (reconstructedCurve x₀ θ₀ κ) = reconstructedTangent θ₀ κ from
    funext fun s ↦ (hasDerivAt_reconstructedCurve x₀ θ₀ hκ s).deriv]
  exact continuous_reconstructedTangent θ₀ hκ

/-- Displacement increment $x(b) - x(a) = \int_a^b e^{i\theta(t)}\,dt$ for `reconstructedCurve`.
-/
theorem reconstructedCurve_sub_eq_integral (x₀ : ℂ) (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (a b : ℝ) :
    reconstructedCurve x₀ θ₀ κ b - reconstructedCurve x₀ θ₀ κ a =
      ∫ t in a..b, reconstructedTangent θ₀ κ t := by
  have hcont := continuous_reconstructedTangent θ₀ hκ
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a)
    (hcont.intervalIntegrable (μ := volume) a b)
  unfold reconstructedCurve
  rw [← hadj]
  ring

/-- Additive transport of `reconstructedCurve` over $[a, b]$:
$x(b) = x(a) + \int_a^b e^{i\theta(t)}\,dt$. -/
theorem reconstructedCurve_eq_add_integral (x₀ : ℂ) (θ₀ : ℝ) {κ : ℝ → ℝ}
    (hκ : ∀ a b : ℝ, IntervalIntegrable κ volume a b) (a b : ℝ) :
    reconstructedCurve x₀ θ₀ κ b =
      reconstructedCurve x₀ θ₀ κ a + ∫ t in a..b, reconstructedTangent θ₀ κ t := by
  rw [← reconstructedCurve_sub_eq_integral x₀ θ₀ hκ a b]
  ring

end Papers.arxiv_2602_22977
