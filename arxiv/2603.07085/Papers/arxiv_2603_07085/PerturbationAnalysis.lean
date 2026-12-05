module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Pozzi, Mauro Pontani, Alessandro
   Beolchi, Hadi Susanto, Elena Fantino, "Low-Energy and Low-Thrust Exploration Tour of
   Saturnian Moons with Full Lunar Surface Coverage", arXiv:2603.07085,
   https://arxiv.org/abs/2603.07085, DOI: https://doi.org/10.1016/j.actaastro.2026.03.002.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2603_07085.ReferenceFrames

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbed Two-Body Inter-Moon Dynamics, Perturbation Modeling, and Relevance Classification

This module formalizes Sections 2.3 and 3 of Pozzi, Pontani, Beolchi, Susanto, and Fantino,
*Low-Energy and Low-Thrust Exploration Tour of Saturnian Moons with Full Lunar Surface Coverage*
(`arXiv:2603.07085`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Perturbed Saturn-centered two-body equations of motion (`Section 2.3`, Eq. (12))**:
   two-body Keplerian acceleration, low-thrust propulsion and perturbative acceleration in the
   SCI frame, propellant mass depletion rate $\dot{m} = -T / (g_0 I_{\mathrm{sp}})$ with
   $g_0 = 9.81\,\mathrm{m/s^2}$, constant-thrust linear mass depletion, the Tsiolkovsky impulse
   formula $\Delta V = g_0 I_{\mathrm{sp}} \ln(m_0 / m_f)$, and conservation of specific orbital
   energy and specific angular momentum along unperturbed trajectories ($T = 0$,
   $\boldsymbol{a}_p = \mathbf{0}$).
2. **Third-body gravitational perturbation (`Section 3`, Eq. (13))**: differential acceleration
   $\boldsymbol{a}_{3B}$ in Euclidean and inner-product-power forms, vanishing at
   $\boldsymbol{r}_{12} = \mathbf{0}$ and $\mu_3 = 0$, and exact gradient relation
   $\boldsymbol{a}_{3B} = \nabla_{\boldsymbol{r}_{12}} R_{3B}$ for the third-body disturbing
   potential $R_{3B}$.
3. **$J_2$ oblateness perturbation (`Section 3`, Eq. (14))**: RSW and SCI formulations of
   $\boldsymbol{a}_{J_2}$, pure-radial reduction for equatorial orbits ($i = 0$), exact
   Euclidean norm identity, and the sharp norm bounds
   $\frac{1}{\sqrt{5}} \frac{3\mu_j R_j^2 J_{2,j}}{r^4} \le \|\boldsymbol{a}_{J_2}\| \le
   \frac{3\mu_j R_j^2 J_{2,j}}{r^4}$.
4. **Total perturbation, circular reference initial state, and synodic span
   (`Section 3`, Eqs. (15)–(16))**: additive composition of third-body and $J_2$ terms, circular
   equatorial reference state $(\boldsymbol{r}_0, \boldsymbol{v}_0)$ with exact
   centrifugal–gravitational balance $\dot{y}_0^2 / x_0 = \mu_1 / x_0^2$, and the synodic
   propagation span $\Delta T_{\mathrm{syn}} = \max(T_{\mathrm{syn}}^A, T_{\mathrm{syn}}^B)$.
5. **State-error metrics and Table 2 threshold classification (`Section 3`, Eq. (19) & Table 2)**:
   final position and velocity error norms $e_r^{(i)}, e_v^{(i)}$, the relevance threshold
   $e_r > 1\,\mathrm{km} \lor e_v > 1\,\mathrm{m/s}$, complete verification of the 15-perturbation
   by 4-leg classification in Table 2, and a concrete Saturn–Enceladus physical witness.

## Main declarations

- Equations of motion, propellant depletion & conservation laws:
  `standardGravityMps2`, `keplerAccel`, `perturbedTwoBodyAccel`, `massFlowRate`,
  `IsPerturbedTwoBodyTrajectory`, `linearMassDepletion`,
  `mass_eq_linearMassDepletion_of_hasDerivAt`, `tsiolkovskyDeltaV`,
  `hasDerivAt_neg_mul_log_mass`, `tsiolkovsky_impulse_increment`,
  `keplerSpecificEnergy`, `keplerSpecificEnergy_conserved`,
  `specificAngularMomentum`, `specificAngularMomentum_conserved`.
- Third-body and $J_2$ perturbing accelerations:
  `thirdBodyAccel`, `thirdBodyAccel_eq_inner_rpow`, `thirdBodyAccel_zero_mass`,
  `thirdBodyAccel_zero_pos`, `thirdBodyPotential`, `hasFDerivAt_thirdBodyPotential`,
  `j2DirRSW`, `j2AccelRSW`, `j2AccelSCI`, `j2AccelSCI_eq_linComb_triad`,
  `j2AccelRSW_equatorial`, `j2AccelSCI_equatorial`, `norm_sq_j2AccelSCI`,
  `norm_j2AccelSCI_le`, `norm_j2AccelSCI_ge`.
- Total perturbation, reference initial state, and synodic span:
  `totalPerturbAccel`, `norm_totalPerturbAccel_le`, `refInitRadius`, `refInitPos`,
  `refInitSpeed`, `refInitVel`, `centripetal_balance_refInit`,
  `circularEquatorialTrajectory_isUnperturbed`, `keplerCircularPeriod`, `synodicPeriod`,
  `synodicPropagationSpan`.
- Error metrics and Table 2 relevance classification:
  `posThresholdKm`, `velThresholdMps`, `posErrorKm`, `velErrorMps`,
  `IsRelevantPerturbation`, `InterMoonLeg`, `CandidatePerturbation`, `table2LogErrors`,
  `isTable2Relevant`, `isTable2Relevant_iff_retained`, `isTable2Relevant_iff_real_scale`,
  `saturnEnceladus_perturbation_witness`.

## Source correspondence

- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 2.3, Eq. (12) (`\label{2bp}`, lines 368–381):
  `standardGravityMps2`, `keplerAccel`, `perturbedTwoBodyAccel`, `massFlowRate`,
  `IsPerturbedTwoBodyTrajectory`, `linearMassDepletion`,
  `mass_eq_linearMassDepletion_of_hasDerivAt`, `tsiolkovskyDeltaV`,
  `tsiolkovsky_impulse_increment`, `keplerSpecificEnergy`, `keplerSpecificEnergy_conserved`,
  `specificAngularMomentum`, `specificAngularMomentum_conserved`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 3, Eq. (13) (`\label{a3B}`,
  lines 393–405): `thirdBodyAccel`, `thirdBodyAccel_eq_inner_rpow`,
  `thirdBodyAccel_zero_mass`, `thirdBodyAccel_zero_pos`, `thirdBodyPotential`,
  `hasFDerivAt_thirdBodyPotential`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 3, Eq. (14) (`\label{aJ2}`, lines 408–423):
  `j2DirRSW`, `j2AccelRSW`, `j2AccelSCI`, `j2AccelSCI_eq_linComb_triad`,
  `j2AccelRSW_equatorial`, `j2AccelSCI_equatorial`, `norm_sq_j2AccelSCI`,
  `norm_j2AccelSCI_le`, `norm_j2AccelSCI_ge`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 3, Eqs. (15)–(16) (`\label{initialcondi}`,
  lines 427–450): `totalPerturbAccel`, `norm_totalPerturbAccel_le`, `refInitRadius`,
  `refInitPos`, `refInitSpeed`, `refInitVel`, `centripetal_balance_refInit`,
  `circularEquatorialTrajectory_isUnperturbed`, `keplerCircularPeriod`, `synodicPeriod`,
  `synodicPropagationSpan`.
- `AA_SaturnTour_Pozzi_2025_ArXiv.tex` Section 3, Eq. (19) and Table 2 (`\label{perttab}`,
  lines 452–540): `posThresholdKm`, `velThresholdMps`, `posErrorKm`, `velErrorMps`,
  `IsRelevantPerturbation`, `InterMoonLeg`, `CandidatePerturbation`, `table2LogErrors`,
  `isTable2Relevant`, `isTable2Relevant_iff_retained`, `isTable2Relevant_iff_real_scale`,
  `saturnEnceladus_perturbation_witness`.
-/

public section

namespace Papers.arxiv_2603_07085

open PaperLib
open scoped BigOperators Matrix RealInnerProductSpace

private lemma isConst_real_on_convex_of_hasDerivAt_zero
    {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → ℝ}
    (hg : ∀ t ∈ s, HasDerivAt g 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g t = g t₀ := by
  have hcont : ContinuousOn g s :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior s) :=
    fun x hx ↦ (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ interior s, deriv g x = 0 :=
    fun x hx ↦ (hg x (interior_subset hx)).deriv
  have hord : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → g a = g b := by
    intro a ha b hb hab
    have hle1 := hs.mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun x hx ↦ by rw [hderiv x hx]) a ha b hb hab
    have hle2 := hs.image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun x hx ↦ by rw [hderiv x hx]) a ha b hb hab
    linarith
  rcases le_total t₀ t with hle | hle
  · exact (hord t₀ ht₀ t ht hle).symm
  · exact hord t ht t₀ ht₀ hle

private lemma isConst_vec3_on_convex_of_hasDerivAt_zero
    {s : Set ℝ} (hs : Convex ℝ s) {g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ t ∈ s, HasDerivAt g 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    g t = g t₀ := by
  ext k
  refine isConst_real_on_convex_of_hasDerivAt_zero hs (g := fun τ ↦ (g τ).ofLp k)
    (fun τ hτ ↦ ?_) ht₀ ht
  convert HasFDerivAt.comp_hasDerivAt τ (EuclideanSpace.proj k).hasFDerivAt (hg τ hτ) using 1
  · rfl
  · simp

/-! ### 1. Perturbed Saturn-centered two-body equations of motion (Section 2.3, Eq. (12)) -/

section PerturbedTwoBody

/-- Standard gravitational acceleration at sea level $g_0 = 9.81\,\mathrm{m/s^2}$. -/
@[expose] def standardGravityMps2 : ℝ := 9.81

/-- Definitional characterization of `Papers.arxiv_2603_07085.standardGravityMps2`. -/
theorem standardGravityMps2_def : standardGravityMps2 = 9.81 := rfl

/-- Standard sea-level gravity $g_0 = 9.81\,\mathrm{m/s^2}$ is strictly positive. -/
theorem standardGravityMps2_pos : 0 < standardGravityMps2 := by
  rw [standardGravityMps2_def]
  norm_num

/-- Two-body Keplerian central gravitational acceleration $-\frac{\mu_1}{\|\boldsymbol{r}\|^3}
\boldsymbol{r}$ in the SCI frame. -/
@[expose] noncomputable def keplerAccel (μ₁ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-(μ₁ / ‖r‖ ^ 3)) • r

/-- Definitional characterization of `Papers.arxiv_2603_07085.keplerAccel`. -/
theorem keplerAccel_def (μ₁ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    keplerAccel μ₁ r = (-(μ₁ / ‖r‖ ^ 3)) • r := rfl

@[simp, grind =]
theorem keplerAccel_zero_mass (r : EuclideanSpace ℝ (Fin 3)) : keplerAccel 0 r = 0 := by
  rw [keplerAccel_def, zero_div, neg_zero, zero_smul]

@[simp, grind =]
theorem keplerAccel_zero_pos (μ₁ : ℝ) : keplerAccel μ₁ 0 = 0 := by
  rw [keplerAccel_def, smul_zero]

/-- Euclidean magnitude of the two-body gravitational acceleration at nonzero radius
$\boldsymbol{r} \neq \mathbf{0}$:
$\|\boldsymbol{a}_{\mathrm{kep}}\| = |\mu_1| / \|\boldsymbol{r}\|^2$. -/
theorem norm_keplerAccel {μ₁ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    ‖keplerAccel μ₁ r‖ = |μ₁| / ‖r‖ ^ 2 := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [keplerAccel_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_div,
    abs_of_nonneg (pow_nonneg (norm_nonneg r) 3)]
  field_simp

/-- Inner product of the Keplerian acceleration with the radial position vector:
$\langle \boldsymbol{a}_{\mathrm{kep}}, \boldsymbol{r}\rangle = -\mu_1 / \|\boldsymbol{r}\|$. -/
theorem inner_keplerAccel_self {μ₁ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ 0) :
    inner ℝ (keplerAccel μ₁ r) r = -(μ₁ / ‖r‖) := by
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [keplerAccel_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

/-- Total spacecraft translational acceleration in the perturbed Saturn-centered two-body model
(Eq. (12)): $-\frac{\mu_1}{\|\boldsymbol{r}\|^3}\boldsymbol{r} + \frac{T}{m}\boldsymbol{u} +
\boldsymbol{a}_p$. -/
@[expose] noncomputable def perturbedTwoBodyAccel (μ₁ T m : ℝ)
    (r u a_p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  keplerAccel μ₁ r + (T / m) • u + a_p

/-- Definitional characterization of `Papers.arxiv_2603_07085.perturbedTwoBodyAccel`. -/
theorem perturbedTwoBodyAccel_def (μ₁ T m : ℝ) (r u a_p : EuclideanSpace ℝ (Fin 3)) :
    perturbedTwoBodyAccel μ₁ T m r u a_p = keplerAccel μ₁ r + (T / m) • u + a_p := rfl

/-- When thrust vanishes ($T = 0$) and non-Keplerian perturbations vanish
($\boldsymbol{a}_p = \mathbf{0}$), `perturbedTwoBodyAccel` reduces to `keplerAccel`. -/
@[simp, grind =]
theorem perturbedTwoBodyAccel_ballistic (μ₁ m : ℝ) (r u : EuclideanSpace ℝ (Fin 3)) :
    perturbedTwoBodyAccel μ₁ 0 m r u 0 = keplerAccel μ₁ r := by
  rw [perturbedTwoBodyAccel_def, zero_div, zero_smul, add_zero, add_zero]

/-- Propellant mass flow rate $\dot{m} = -\frac{T}{g_0 I_{\mathrm{sp}}}$ from Eq. (12). -/
@[expose] noncomputable def massFlowRate (T g₀ Isp : ℝ) : ℝ := -(T / (g₀ * Isp))

/-- Definitional characterization of `Papers.arxiv_2603_07085.massFlowRate`. -/
theorem massFlowRate_def (T g₀ Isp : ℝ) : massFlowRate T g₀ Isp = -(T / (g₀ * Isp)) := rfl

@[simp, grind =]
theorem massFlowRate_zero_thrust (g₀ Isp : ℝ) : massFlowRate 0 g₀ Isp = 0 := by
  rw [massFlowRate_def, zero_div, neg_zero]

/-- For positive thrust $T > 0$, standard gravity $g_0 > 0$, and specific impulse
$I_{\mathrm{sp}} > 0$, the mass flow rate $\dot{m}$ is strictly negative. -/
theorem massFlowRate_neg {T g₀ Isp : ℝ} (hT : 0 < T) (hg : 0 < g₀) (hIsp : 0 < Isp) :
    massFlowRate T g₀ Isp < 0 := by
  rw [massFlowRate_def, neg_lt_zero]
  exact div_pos hT (mul_pos hg hIsp)

/-- Predicate stating that position `r`, velocity `v`, thrust direction `u`, perturbative
acceleration `a_p`, and spacecraft mass `m` solve the perturbed two-body equations of motion
(Eq. (12)) on the time domain `s`. -/
@[expose] def IsPerturbedTwoBodyTrajectory (μ₁ T g₀ Isp : ℝ) (s : Set ℝ)
    (r v u a_p : ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt r (v t) t ∧
    HasDerivAt v (perturbedTwoBodyAccel μ₁ T (m t) (r t) (u t) (a_p t)) t ∧
    HasDerivAt m (massFlowRate T g₀ Isp) t

/-- Analytical constant-thrust linear mass depletion profile
$m(t) = m_0 - \frac{T}{g_0 I_{\mathrm{sp}}} (t - t_0)$. -/
@[expose] noncomputable def linearMassDepletion (m₀ T g₀ Isp t₀ t : ℝ) : ℝ :=
  m₀ - (T / (g₀ * Isp)) * (t - t₀)

/-- Definitional characterization of `Papers.arxiv_2603_07085.linearMassDepletion`. -/
theorem linearMassDepletion_def (m₀ T g₀ Isp t₀ t : ℝ) :
    linearMassDepletion m₀ T g₀ Isp t₀ t = m₀ - (T / (g₀ * Isp)) * (t - t₀) := rfl

@[simp, grind =]
theorem linearMassDepletion_at_epoch (m₀ T g₀ Isp t₀ : ℝ) :
    linearMassDepletion m₀ T g₀ Isp t₀ t₀ = m₀ := by
  rw [linearMassDepletion_def, sub_self, mul_zero, sub_zero]

/-- The linear mass depletion profile satisfies $\dot{m}(t) = -T / (g_0 I_{\mathrm{sp}})$ at
every instant $t$. -/
theorem hasDerivAt_linearMassDepletion (m₀ T g₀ Isp t₀ t : ℝ) :
    HasDerivAt (linearMassDepletion m₀ T g₀ Isp t₀) (massFlowRate T g₀ Isp) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h2 : HasDerivAt (fun s : ℝ ↦ m₀ - (T / (g₀ * Isp)) * (s - t₀))
      (0 - (T / (g₀ * Isp)) * 1) t :=
    (hasDerivAt_const t m₀).fun_sub (h1.const_mul (T / (g₀ * Isp)))
  convert h2 using 1
  · rfl
  · rw [massFlowRate_def]
    ring

/-- Constant-thrust linear mass depletion theorem: if $\dot{m}(t) = -T / (g_0 I_{\mathrm{sp}})$
on a convex time interval `s` with $t_0, t \in s$, then $m(t) = m(t_0) -
\frac{T}{g_0 I_{\mathrm{sp}}}(t - t_0)$. -/
theorem mass_eq_linearMassDepletion_of_hasDerivAt {T g₀ Isp : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) {m : ℝ → ℝ} (hm : ∀ t ∈ s, HasDerivAt m (massFlowRate T g₀ Isp) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    m t = linearMassDepletion (m t₀) T g₀ Isp t₀ t := by
  let g : ℝ → ℝ := fun τ ↦ m τ + (T / (g₀ * Isp)) * (τ - t₀)
  have hg : ∀ τ ∈ s, HasDerivAt g 0 τ := by
    intro τ hτ
    have hd := (hm τ hτ).fun_add (((hasDerivAt_id τ).sub_const t₀).const_mul (T / (g₀ * Isp)))
    have hval : massFlowRate T g₀ Isp + T / (g₀ * Isp) * 1 = 0 := by
      rw [massFlowRate_def]
      ring
    rwa [hval] at hd
  have hconst := isConst_real_on_convex_of_hasDerivAt_zero hs hg ht₀ ht
  have hg₀ : g t₀ = m t₀ := by simp [g]
  have hgt : g t = m t + (T / (g₀ * Isp)) * (t - t₀) := rfl
  linarith [linearMassDepletion_def (m t₀) T g₀ Isp t₀ t]

/-- Tsiolkovsky ideal velocity impulse $\Delta V = g_0 I_{\mathrm{sp}} \ln(m_0 / m_f)$. -/
@[expose] noncomputable def tsiolkovskyDeltaV (g₀ Isp m₀ mf : ℝ) : ℝ :=
  g₀ * Isp * Real.log (m₀ / mf)

/-- Definitional characterization of `Papers.arxiv_2603_07085.tsiolkovskyDeltaV`. -/
theorem tsiolkovskyDeltaV_def (g₀ Isp m₀ mf : ℝ) :
    tsiolkovskyDeltaV g₀ Isp m₀ mf = g₀ * Isp * Real.log (m₀ / mf) := rfl

@[simp, grind =]
theorem tsiolkovskyDeltaV_self (g₀ Isp m₀ : ℝ) : tsiolkovskyDeltaV g₀ Isp m₀ m₀ = 0 := by
  by_cases hm : m₀ = 0
  · subst hm
    simp [tsiolkovskyDeltaV_def]
  · rw [tsiolkovskyDeltaV_def, div_self hm, Real.log_one, mul_zero]

/-- For $g_0 > 0$, $I_{\mathrm{sp}} > 0$, and $0 < m_f < m_0$, the Tsiolkovsky impulse
$\Delta V$ is strictly positive. -/
theorem tsiolkovskyDeltaV_pos {g₀ Isp m₀ mf : ℝ} (hg : 0 < g₀) (hIsp : 0 < Isp)
    (hmf : 0 < mf) (hlt : mf < m₀) : 0 < tsiolkovskyDeltaV g₀ Isp m₀ mf := by
  rw [tsiolkovskyDeltaV_def]
  exact mul_pos (mul_pos hg hIsp) (Real.log_pos ((one_lt_div hmf).mpr hlt))

/-- Stage additivity of the Tsiolkovsky impulse for positive masses $m_0, m_1, m_2 > 0$:
$\Delta V(m_0, m_1) + \Delta V(m_1, m_2) = \Delta V(m_0, m_2)$. -/
theorem tsiolkovskyDeltaV_add (g₀ Isp : ℝ) {m₀ m₁ m₂ : ℝ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    tsiolkovskyDeltaV g₀ Isp m₀ m₁ + tsiolkovskyDeltaV g₀ Isp m₁ m₂ =
      tsiolkovskyDeltaV g₀ Isp m₀ m₂ := by
  rw [tsiolkovskyDeltaV_def, tsiolkovskyDeltaV_def, tsiolkovskyDeltaV_def, ← mul_add,
    ← Real.log_mul (div_pos hm₀ hm₁).ne' (div_pos hm₁ hm₂).ne', div_mul_div_cancel₀ hm₁.ne']

/-- Instantaneous thrust-acceleration rate identity: when $m(t) > 0$, $g_0 \neq 0$,
$I_{\mathrm{sp}} \neq 0$, and $\dot{m}(t) = -T / (g_0 I_{\mathrm{sp}})$, the function
$s \mapsto -g_0 I_{\mathrm{sp}} \ln m(s)$ has derivative $T / m(t)$ at $t$. -/
theorem hasDerivAt_neg_mul_log_mass {T g₀ Isp t : ℝ} (hg : g₀ ≠ 0) (hIsp : Isp ≠ 0)
    {m : ℝ → ℝ} (hm_pos : 0 < m t) (hm : HasDerivAt m (massFlowRate T g₀ Isp) t) :
    HasDerivAt (fun s ↦ -(g₀ * Isp) * Real.log (m s)) (T / m t) t := by
  have hlog : HasDerivAt (fun s ↦ Real.log (m s)) (massFlowRate T g₀ Isp / m t) t :=
    hm.log hm_pos.ne'
  have hmul := hlog.const_mul (-(g₀ * Isp))
  have hval : -(g₀ * Isp) * (massFlowRate T g₀ Isp / m t) = T / m t := by
    rw [massFlowRate_def]
    field_simp
  rwa [hval] at hmul

/-- Tsiolkovsky impulse theorem along a convex burn interval `s`: if $m(t) > 0$ and
$\dot{m}(t) = -T / (g_0 I_{\mathrm{sp}})$ for all $t \in s$, then any cumulative impulse
primitive $I(t)$ satisfying $\dot{I}(t) = T / m(t)$ on $s$ has increment
$I(t_f) - I(t_0) = g_0 I_{\mathrm{sp}} \ln(m(t_0) / m(t_f))$. -/
theorem tsiolkovsky_impulse_increment {T g₀ Isp : ℝ} (hg : g₀ ≠ 0) (hIsp : Isp ≠ 0)
    {s : Set ℝ} (hs : Convex ℝ s) {m I : ℝ → ℝ}
    (hm_pos : ∀ t ∈ s, 0 < m t) (hm : ∀ t ∈ s, HasDerivAt m (massFlowRate T g₀ Isp) t)
    (hI : ∀ t ∈ s, HasDerivAt I (T / m t) t) {t₀ tf : ℝ} (ht₀ : t₀ ∈ s) (htf : tf ∈ s) :
    I tf - I t₀ = tsiolkovskyDeltaV g₀ Isp (m t₀) (m tf) := by
  let g : ℝ → ℝ := fun τ ↦ I τ + (g₀ * Isp) * Real.log (m τ)
  have hg_deriv : ∀ τ ∈ s, HasDerivAt g 0 τ := by
    intro τ hτ
    have hlog := hasDerivAt_neg_mul_log_mass hg hIsp (hm_pos τ hτ) (hm τ hτ)
    have hsub := (hI τ hτ).fun_sub hlog
    have hfn : (fun x ↦ I x - -(g₀ * Isp) * Real.log (m x)) = g := by
      ext x
      simp [g]
    rw [hfn, sub_self] at hsub
    exact hsub
  have hconst := isConst_real_on_convex_of_hasDerivAt_zero hs hg_deriv ht₀ htf
  have hdiff : I tf - I t₀ = g₀ * Isp * (Real.log (m t₀) - Real.log (m tf)) := by
    dsimp [g] at hconst
    linarith
  rw [hdiff, tsiolkovskyDeltaV_def, Real.log_div (hm_pos t₀ ht₀).ne' (hm_pos tf htf).ne']

/-- Specific orbital mechanical energy $\mathcal{E} = \frac{1}{2}\|\boldsymbol{v}\|^2 -
\frac{\mu_1}{\|\boldsymbol{r}\|}$. -/
@[expose] noncomputable def keplerSpecificEnergy (μ₁ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - μ₁ / ‖r‖

/-- Definitional characterization of `Papers.arxiv_2603_07085.keplerSpecificEnergy`. -/
theorem keplerSpecificEnergy_def (μ₁ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    keplerSpecificEnergy μ₁ r v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - μ₁ / ‖r‖ := rfl

/-- Along any unperturbed two-body trajectory at $\boldsymbol{r}(t) \neq \mathbf{0}$, the time
derivative of the specific orbital energy vanishes identically. -/
theorem hasDerivAt_keplerSpecificEnergy_zero {μ₁ t : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (keplerAccel μ₁ (r t)) t)
    (hr_ne : r t ≠ 0) :
    HasDerivAt (fun τ ↦ keplerSpecificEnergy μ₁ (r τ) (v τ)) 0 t := by
  have hnorm_r_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr_ne
  have hnorm_r_ne : ‖r t‖ ≠ 0 := hnorm_r_pos.ne'
  have h_vsq : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖v τ‖ ^ 2)
      ((1 / 2 : ℝ) * (2 * inner ℝ (v t) (keplerAccel μ₁ (r t)))) t :=
    hv.norm_sq.const_mul (1 / 2 : ℝ)
  have h_rsq : HasDerivAt (fun τ ↦ ‖r τ‖ ^ 2) (2 * inner ℝ (r t) (v t)) t := hr.norm_sq
  have h_rnorm : HasDerivAt (fun τ ↦ Real.sqrt (‖r τ‖ ^ 2))
      ((2 * inner ℝ (r t) (v t)) / (2 * Real.sqrt (‖r t‖ ^ 2))) t :=
    h_rsq.sqrt (pow_ne_zero 2 hnorm_r_ne)
  have h_rnorm' : HasDerivAt (fun τ ↦ ‖r τ‖) (inner ℝ (r t) (v t) / ‖r t‖) t := by
    have hfn : (fun τ ↦ Real.sqrt (‖r τ‖ ^ 2)) = fun τ ↦ ‖r τ‖ := by
      ext τ
      exact Real.sqrt_sq (norm_nonneg (r τ))
    rw [hfn, Real.sqrt_sq hnorm_r_pos.le] at h_rnorm
    have hsimp : (2 * inner ℝ (r t) (v t)) / (2 * ‖r t‖) = inner ℝ (r t) (v t) / ‖r t‖ := by
      field_simp
    rwa [hsimp] at h_rnorm
  have h_inv : HasDerivAt (fun τ ↦ μ₁ / ‖r τ‖)
      ((0 * ‖r t‖ - μ₁ * (inner ℝ (r t) (v t) / ‖r t‖)) / ‖r t‖ ^ 2) t :=
    (hasDerivAt_const t μ₁).fun_div h_rnorm' hnorm_r_ne
  have hsub := h_vsq.fun_sub h_inv
  have hzero : (1 / 2 : ℝ) * (2 * inner ℝ (v t) (keplerAccel μ₁ (r t))) -
      (0 * ‖r t‖ - μ₁ * (inner ℝ (r t) (v t) / ‖r t‖)) / ‖r t‖ ^ 2 = 0 := by
    rw [keplerAccel_def, real_inner_smul_right, real_inner_comm (v t) (r t)]
    field_simp
    ring
  simpa only [keplerSpecificEnergy_def, hzero] using hsub

/-- Conservation of specific orbital energy along an unperturbed Keplerian trajectory ($T = 0$,
$\boldsymbol{a}_p = \mathbf{0}$) on any convex time interval avoiding the origin. -/
theorem keplerSpecificEnergy_conserved {μ₁ g₀ Isp : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    (htraj : IsPerturbedTwoBodyTrajectory μ₁ 0 g₀ Isp s r v u (fun _ ↦ 0) m)
    (hr_ne : ∀ t ∈ s, r t ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    keplerSpecificEnergy μ₁ (r t) (v t) = keplerSpecificEnergy μ₁ (r t₀) (v t₀) := by
  refine isConst_real_on_convex_of_hasDerivAt_zero hs
    (g := fun τ ↦ keplerSpecificEnergy μ₁ (r τ) (v τ)) (fun τ hτ ↦ ?_) ht₀ ht
  obtain ⟨hr, hv, _⟩ := htraj τ hτ
  rw [perturbedTwoBodyAccel_ballistic] at hv
  exact hasDerivAt_keplerSpecificEnergy_zero hr hv (hr_ne τ hτ)

/-- Specific orbital angular momentum vector $\boldsymbol{h} = \boldsymbol{r} \times
\boldsymbol{v}$ in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def specificAngularMomentum (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (r.ofLp ⨯₃ v.ofLp)

/-- Definitional characterization of `Papers.arxiv_2603_07085.specificAngularMomentum`. -/
theorem specificAngularMomentum_def (r v : EuclideanSpace ℝ (Fin 3)) :
    specificAngularMomentum r v = WithLp.toLp 2 (r.ofLp ⨯₃ v.ofLp) := rfl

private lemma hasDerivAt_cross_component {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {r' v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r r' t) (hv : HasDerivAt v v' t) (i : Fin 3) :
    HasDerivAt (fun τ ↦ ((r τ).ofLp ⨯₃ (v τ).ofLp) i)
      ((r'.ofLp ⨯₃ (v t).ofLp + (r t).ofLp ⨯₃ v'.ofLp) i) t := by
  have hc : ∀ k : Fin 3, HasDerivAt (fun τ ↦ (r τ).ofLp k) (r'.ofLp k) t := fun k ↦
    HasFDerivAt.comp_hasDerivAt t
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt hr
  have hd : ∀ k : Fin 3, HasDerivAt (fun τ ↦ (v τ).ofLp k) (v'.ofLp k) t := fun k ↦
    HasFDerivAt.comp_hasDerivAt t
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt hv
  fin_cases i
  · convert ((hc 1).fun_mul (hd 2)).fun_sub ((hc 2).fun_mul (hd 1)) using 1
    · ext τ
      simp [cross_apply]
    · simp [cross_apply]
      ring
  · convert ((hc 2).fun_mul (hd 0)).fun_sub ((hc 0).fun_mul (hd 2)) using 1
    · ext τ
      simp [cross_apply]
    · simp [cross_apply]
      ring
  · convert ((hc 0).fun_mul (hd 1)).fun_sub ((hc 1).fun_mul (hd 0)) using 1
    · ext τ
      simp [cross_apply]
    · simp [cross_apply]
      ring

/-- Along any unperturbed two-body trajectory, the time derivative of the specific orbital
angular momentum vector vanishes identically. -/
theorem hasDerivAt_specificAngularMomentum_zero {μ₁ t : ℝ}
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (keplerAccel μ₁ (r t)) t) :
    HasDerivAt (fun τ ↦ specificAngularMomentum (r τ) (v τ)) 0 t := by
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun τ ↦ ((r τ).ofLp ⨯₃ (v τ).ofLp) i) 0 t := by
    intro i
    have h1 := hasDerivAt_cross_component hr hv i
    have hcross_zero :
        (v t).ofLp ⨯₃ (v t).ofLp + (r t).ofLp ⨯₃ (keplerAccel μ₁ (r t)).ofLp = 0 := by
      rw [cross_self, zero_add]
      change (r t).ofLp ⨯₃ ((-(μ₁ / ‖r t‖ ^ 3)) • (r t).ofLp) = 0
      rw [LinearMap.map_smul, cross_self, smul_zero]
    rw [hcross_zero, Pi.zero_apply] at h1
    exact h1
  have hpi : HasDerivAt (fun τ ↦ (r τ).ofLp ⨯₃ (v τ).ofLp) 0 t := by
    convert (hasFDerivAt_pi.mpr fun i ↦ (hcomp i).hasFDerivAt).hasDerivAt using 1
    ext i
    simp
  convert HasFDerivAt.comp_hasDerivAt t
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt hpi using 1
  · rfl
  · simp

/-- Conservation of specific orbital angular momentum $\boldsymbol{h} = \boldsymbol{r} \times
\boldsymbol{v}$ along an unperturbed Keplerian trajectory ($T = 0$,
$\boldsymbol{a}_p = \mathbf{0}$) on any convex time interval. -/
theorem specificAngularMomentum_conserved {μ₁ g₀ Isp : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    {r v u : ℝ → EuclideanSpace ℝ (Fin 3)} {m : ℝ → ℝ}
    (htraj : IsPerturbedTwoBodyTrajectory μ₁ 0 g₀ Isp s r v u (fun _ ↦ 0) m)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    specificAngularMomentum (r t) (v t) = specificAngularMomentum (r t₀) (v t₀) := by
  refine isConst_vec3_on_convex_of_hasDerivAt_zero hs
    (g := fun τ ↦ specificAngularMomentum (r τ) (v τ)) (fun τ hτ ↦ ?_) ht₀ ht
  obtain ⟨hr, hv, _⟩ := htraj τ hτ
  rw [perturbedTwoBodyAccel_ballistic] at hv
  exact hasDerivAt_specificAngularMomentum_zero hr hv

end PerturbedTwoBody

/-! ### 2. Third-body gravitational perturbation (Section 3, Eq. (13)) -/

section ThirdBodyPerturbation

/-- Third-body differential gravitational acceleration (Eq. (13)) exerted by perturbing body 3
(gravitational parameter $\mu_3$, primary-relative position $\boldsymbol{r}_{13}$) on
spacecraft 2 (primary-relative position $\boldsymbol{r}_{12}$):
$\boldsymbol{a}_{3B} = \mu_3 \left(\frac{\boldsymbol{r}_{13} - \boldsymbol{r}_{12}}
{\|\boldsymbol{r}_{13} - \boldsymbol{r}_{12}\|^3} - \frac{\boldsymbol{r}_{13}}
{\|\boldsymbol{r}_{13}\|^3}\right)$. -/
@[expose] noncomputable def thirdBodyAccel (μ₃ : ℝ) (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  μ₃ • ((1 / ‖r₁₃ - r₁₂‖ ^ 3) • (r₁₃ - r₁₂) - (1 / ‖r₁₃‖ ^ 3) • r₁₃)

/-- Definitional characterization of `Papers.arxiv_2603_07085.thirdBodyAccel`. -/
theorem thirdBodyAccel_def (μ₃ : ℝ) (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel μ₃ r₁₂ r₁₃ =
      μ₃ • ((1 / ‖r₁₃ - r₁₂‖ ^ 3) • (r₁₃ - r₁₂) - (1 / ‖r₁₃‖ ^ 3) • r₁₃) := rfl

/-- Exact equivalence with the inner-product exponent form of Eq. (13):
$\left[(\boldsymbol{r}_{12} - \boldsymbol{r}_{13})\cdot(\boldsymbol{r}_{12} -
\boldsymbol{r}_{13})\right]^{3/2} = \|\boldsymbol{r}_{13} - \boldsymbol{r}_{12}\|^3$. -/
theorem thirdBodyAccel_eq_inner_rpow (μ₃ : ℝ) (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel μ₃ r₁₂ r₁₃ =
      μ₃ • ((1 / (inner ℝ (r₁₂ - r₁₃) (r₁₂ - r₁₃)) ^ ((3 : ℝ) / 2)) • (r₁₃ - r₁₂) -
        (1 / ‖r₁₃‖ ^ 3) • r₁₃) := by
  have hnorm_sq : inner ℝ (r₁₂ - r₁₃) (r₁₂ - r₁₃) = ‖r₁₃ - r₁₂‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev]
  have hrpow : (‖r₁₃ - r₁₂‖ ^ 2) ^ ((3 : ℝ) / 2) = ‖r₁₃ - r₁₂‖ ^ 3 := by
    calc
      (‖r₁₃ - r₁₂‖ ^ 2) ^ ((3 : ℝ) / 2)
        = (‖r₁₃ - r₁₂‖ ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) := by norm_cast
      _ = ‖r₁₃ - r₁₂‖ ^ ((2 : ℝ) * ((3 : ℝ) / 2)) :=
        (Real.rpow_mul (norm_nonneg _) _ _).symm
      _ = ‖r₁₃ - r₁₂‖ ^ (3 : ℝ) := by norm_num
      _ = ‖r₁₃ - r₁₂‖ ^ 3 := by norm_cast
  rw [thirdBodyAccel_def, hnorm_sq, hrpow]

@[simp, grind =]
theorem thirdBodyAccel_zero_mass (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel 0 r₁₂ r₁₃ = 0 := by
  rw [thirdBodyAccel_def, zero_smul]

/-- At the primary body's center ($\boldsymbol{r}_{12} = \mathbf{0}$), the differential
third-body acceleration vanishes identically. -/
@[simp, grind =]
theorem thirdBodyAccel_zero_pos (μ₃ : ℝ) (r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyAccel μ₃ 0 r₁₃ = 0 := by
  rw [thirdBodyAccel_def, sub_zero, sub_self, smul_zero]

/-- Third-body disturbing potential
$R_{3B}(\boldsymbol{r}_{12}, \boldsymbol{r}_{13}) = \mu_3 \left(\frac{1}{\|\boldsymbol{r}_{13} -
\boldsymbol{r}_{12}\|} - \frac{\langle \boldsymbol{r}_{12}, \boldsymbol{r}_{13}\rangle}
{\|\boldsymbol{r}_{13}\|^3}\right)$. -/
@[expose] noncomputable def thirdBodyPotential (μ₃ : ℝ) (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ₃ * (1 / ‖r₁₃ - r₁₂‖ - inner ℝ r₁₂ r₁₃ / ‖r₁₃‖ ^ 3)

/-- Definitional characterization of `Papers.arxiv_2603_07085.thirdBodyPotential`. -/
theorem thirdBodyPotential_def (μ₃ : ℝ) (r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)) :
    thirdBodyPotential μ₃ r₁₂ r₁₃ =
      μ₃ * (1 / ‖r₁₃ - r₁₂‖ - inner ℝ r₁₂ r₁₃ / ‖r₁₃‖ ^ 3) := rfl

/-- Exact gradient identity $\nabla_{\boldsymbol{r}_{12}} R_{3B} = \boldsymbol{a}_{3B}$: at
every non-collision point $\boldsymbol{r}_{12} \neq \boldsymbol{r}_{13}$, the Fréchet derivative
of $\boldsymbol{r}_{12} \mapsto R_{3B}(\boldsymbol{r}_{12}, \boldsymbol{r}_{13})$ equals
`innerSL ℝ (thirdBodyAccel μ₃ r₁₂ r₁₃)`. -/
theorem hasFDerivAt_thirdBodyPotential (μ₃ : ℝ) {r₁₂ r₁₃ : EuclideanSpace ℝ (Fin 3)}
    (hne : r₁₂ ≠ r₁₃) :
    HasFDerivAt (fun r ↦ thirdBodyPotential μ₃ r r₁₃)
      (innerSL ℝ (thirdBodyAccel μ₃ r₁₂ r₁₃)) r₁₂ := by
  have hd_ne : r₁₃ - r₁₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm_pos : 0 < ‖r₁₃ - r₁₂‖ := norm_pos_iff.mpr hd_ne
  have hnorm_ne : ‖r₁₃ - r₁₂‖ ≠ 0 := hnorm_pos.ne'
  have hdiff : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ r₁₃ - r)
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) r₁₂ := by
    simpa using (hasFDerivAt_const r₁₃ r₁₂).fun_sub (hasFDerivAt_id r₁₂)
  have hnsq : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r₁₃ - r‖ ^ 2)
      (2 • (innerSL ℝ (r₁₃ - r₁₂)).comp
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))) r₁₂ :=
    hdiff.norm_sq
  have hsqrt : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖r₁₃ - r‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖r₁₃ - r₁₂‖ ^ 2))) •
        (2 • (innerSL ℝ (r₁₃ - r₁₂)).comp
          (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))))) r₁₂ :=
    hnsq.sqrt (pow_ne_zero 2 hnorm_ne)
  have hnorm_fn : (fun r : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (‖r₁₃ - r‖ ^ 2)) =
      fun r ↦ ‖r₁₃ - r‖ := by
    ext r
    exact Real.sqrt_sq (norm_nonneg (r₁₃ - r))
  rw [hnorm_fn, Real.sqrt_sq hnorm_pos.le] at hsqrt
  have hinv : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ (‖r₁₃ - r‖)⁻¹)
      (-((‖r₁₃ - r₁₂‖ ^ 2)⁻¹) •
        ((1 / (2 * ‖r₁₃ - r₁₂‖)) •
          (2 • (innerSL ℝ (r₁₃ - r₁₂)).comp
            (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))))) r₁₂ :=
    (hasDerivAt_inv hnorm_ne).comp_hasFDerivAt r₁₂ hsqrt
  let L_lin : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (1 / ‖r₁₃‖ ^ 3) • innerSL ℝ r₁₃
  have hlin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ r r₁₃ / ‖r₁₃‖ ^ 3)
      L_lin r₁₂ := by
    convert L_lin.hasFDerivAt using 1
    ext r
    simp [L_lin, innerSL_apply_apply, real_inner_comm, div_eq_inv_mul]
  have hcomb := (hinv.fun_sub hlin).const_mul μ₃
  convert hcomb using 1
  · ext r
    simp [thirdBodyPotential_def, one_div]
  · ext h
    simp only [L_lin, thirdBodyAccel_def, smul_apply, sub_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul, inner_sub_left, inner_smul_left, inner_neg_right, starRingEnd_apply,
      star_trivial]
    field_simp
    ring

end ThirdBodyPerturbation

/-! ### 3. Oblateness ($J_2$) perturbing acceleration in RSW and SCI frames (Section 3, Eq. (14)) -/

section J2Perturbation

/-- Dimensionless RSW directional factor of the $J_2$ perturbing acceleration (Eq. (14)),
parameterized by orbital inclination $i$ and argument of latitude $\theta_t = \omega + \theta$. -/
@[expose] noncomputable def j2DirRSW (inc θt : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    (3 * Real.sin θt ^ 2 * Real.sin inc ^ 2 - 1) / 2,
    -Real.sin inc ^ 2 * Real.sin θt * Real.cos θt,
    -Real.sin inc * Real.cos inc * Real.sin θt
  ]

/-- Definitional characterization of `Papers.arxiv_2603_07085.j2DirRSW`. -/
theorem j2DirRSW_def (inc θt : ℝ) :
    j2DirRSW inc θt = WithLp.toLp 2 ![
      (3 * Real.sin θt ^ 2 * Real.sin inc ^ 2 - 1) / 2,
      -Real.sin inc ^ 2 * Real.sin θt * Real.cos θt,
      -Real.sin inc * Real.cos inc * Real.sin θt
    ] := rfl

/-- $J_2$ oblateness perturbing acceleration in the spacecraft RSW frame (Eq. (14)):
$\boldsymbol{a}_{J_2}^{\mathrm{RSW}} = \frac{3 \mu_j}{r^4} R_j^2 J_{2,j} \,
\mathbf{d}_{\mathrm{RSW}}(i, \omega + \theta)$. -/
@[expose] noncomputable def j2AccelRSW (μ_j R_j J₂_j r inc ω θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) • j2DirRSW inc (ω + θ)

/-- Definitional characterization of `Papers.arxiv_2603_07085.j2AccelRSW`. -/
theorem j2AccelRSW_def (μ_j R_j J₂_j r inc ω θ : ℝ) :
    j2AccelRSW μ_j R_j J₂_j r inc ω θ =
      ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) • j2DirRSW inc (ω + θ) := rfl

/-- $J_2$ oblateness perturbing acceleration transformed into the SCI frame (Eq. (14)) via
`rswToSCI Ω i (ω + θ)`. -/
@[expose] noncomputable def j2AccelSCI (μ_j R_j J₂_j r Ω inc ω θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  rswToSCI Ω inc (ω + θ) (j2AccelRSW μ_j R_j J₂_j r inc ω θ)

/-- Definitional characterization of `Papers.arxiv_2603_07085.j2AccelSCI`. -/
theorem j2AccelSCI_def (μ_j R_j J₂_j r Ω inc ω θ : ℝ) :
    j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ =
      rswToSCI Ω inc (ω + θ) (j2AccelRSW μ_j R_j J₂_j r inc ω θ) := rfl

/-- Exact expansion of $\boldsymbol{a}_{J_2}$ in SCI coordinates along the RSW triad
$\{\boldsymbol{u}_r, \boldsymbol{u}_\theta, \boldsymbol{u}_h\}$ from Eq. (14). -/
theorem j2AccelSCI_eq_linComb_triad (μ_j R_j J₂_j r Ω inc ω θ : ℝ) :
    let a := j2AccelRSW μ_j R_j J₂_j r inc ω θ
    let T := rswTriad Ω inc (ω + θ)
    j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ =
      (a 0) • WithLp.toLp 2 T.c₁ + (a 1) • WithLp.toLp 2 T.c₂ + (a 2) • WithLp.toLp 2 T.c₃ := by
  intro a T
  have hdecomp : a =
      (a 0) • EuclideanSpace.single 0 1 +
      (a 1) • EuclideanSpace.single 1 1 +
      (a 2) • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp [EuclideanSpace.single]
  change rswToSCI Ω inc (ω + θ) a = _
  conv_lhs => rw [hdecomp]
  rw [← rswLinearIsometryEquiv_symm_apply, map_add, map_add, map_smul, map_smul,
    map_smul, rswLinearIsometryEquiv_symm_apply, rswLinearIsometryEquiv_symm_apply,
    rswLinearIsometryEquiv_symm_apply, rswToSCI_single_zero, rswToSCI_single_one,
    rswToSCI_single_two]
  rfl

/-- Pure-radial reduction of $\boldsymbol{a}_{J_2}^{\mathrm{RSW}}$ for equatorial orbits ($i = 0$):
$\boldsymbol{a}_{J_2}^{\mathrm{RSW}} = -\frac{3 \mu_j R_j^2 J_{2,j}}{2 r^4} \boldsymbol{e}_r$. -/
theorem j2AccelRSW_equatorial (μ_j R_j J₂_j r ω θ : ℝ) :
    j2AccelRSW μ_j R_j J₂_j r 0 ω θ =
      (-((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j / 2)) • EuclideanSpace.single 0 1 := by
  ext k
  fin_cases k <;>
    simp [j2AccelRSW_def, j2DirRSW_def, EuclideanSpace.single, div_eq_mul_inv]

/-- Pure-radial reduction of $\boldsymbol{a}_{J_2}$ in the SCI frame for equatorial orbits
($i = 0$): $\boldsymbol{a}_{J_2} = -\frac{3 \mu_j R_j^2 J_{2,j}}{2 r^4} \boldsymbol{u}_r$. -/
theorem j2AccelSCI_equatorial (μ_j R_j J₂_j r Ω ω θ : ℝ) :
    j2AccelSCI μ_j R_j J₂_j r Ω 0 ω θ =
      (-((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j / 2)) •
        WithLp.toLp 2 (Dynamics.rswRadial Ω 0 (ω + θ)) := by
  rw [j2AccelSCI_def, j2AccelRSW_equatorial, ← rswLinearIsometryEquiv_symm_apply, map_smul,
    rswLinearIsometryEquiv_symm_apply, rswToSCI_single_zero]

/-- Exact Euclidean squared norm of the dimensionless $J_2$ direction vector:
$\|\mathbf{d}_{\mathrm{RSW}}(i, \theta_t)\|^2 = \frac{5 u^2 - 2 u + 1}{4}$ where
$u = \sin^2 \theta_t \sin^2 i$. -/
theorem norm_sq_j2DirRSW (inc θt : ℝ) :
    let u := Real.sin θt ^ 2 * Real.sin inc ^ 2
    ‖j2DirRSW inc θt‖ ^ 2 = (5 * u ^ 2 - 2 * u + 1) / 4 := by
  intro u
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [j2DirRSW_def, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hcos_θ : Real.cos θt ^ 2 = 1 - Real.sin θt ^ 2 := Real.cos_sq' θt
  have hcos_i : Real.cos inc ^ 2 = 1 - Real.sin inc ^ 2 := Real.cos_sq' inc
  calc
    ((3 * Real.sin θt ^ 2 * Real.sin inc ^ 2 - 1) / 2) ^ 2 +
        (-Real.sin inc ^ 2 * Real.sin θt * Real.cos θt) ^ 2 +
        (-Real.sin inc * Real.cos inc * Real.sin θt) ^ 2
      = ((3 * Real.sin θt ^ 2 * Real.sin inc ^ 2 - 1) / 2) ^ 2 +
          Real.sin inc ^ 4 * Real.sin θt ^ 2 * (1 - Real.sin θt ^ 2) +
          Real.sin inc ^ 2 * (1 - Real.sin inc ^ 2) * Real.sin θt ^ 2 := by
        rw [← hcos_θ, ← hcos_i]
        ring
    _ = (5 * u ^ 2 - 2 * u + 1) / 4 := by
        dsimp [u]
        ring

/-- `j2AccelSCI` and `j2AccelRSW` have identical Euclidean norm because `rswToSCI` is a linear
isometry. -/
theorem norm_j2AccelSCI_eq_norm_j2AccelRSW (μ_j R_j J₂_j r Ω inc ω θ : ℝ) :
    ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ = ‖j2AccelRSW μ_j R_j J₂_j r inc ω θ‖ := by
  rw [j2AccelSCI_def, norm_rswToSCI]

/-- Exact Euclidean squared norm of $\boldsymbol{a}_{J_2}$ in the SCI frame. -/
theorem norm_sq_j2AccelSCI (μ_j R_j J₂_j r Ω inc ω θ : ℝ) :
    let u := Real.sin (ω + θ) ^ 2 * Real.sin inc ^ 2
    ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ ^ 2 =
      ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) ^ 2 * ((5 * u ^ 2 - 2 * u + 1) / 4) := by
  intro u
  rw [norm_j2AccelSCI_eq_norm_j2AccelRSW, j2AccelRSW_def, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, norm_sq_j2DirRSW]

/-- Upper bound on the $J_2$ oblateness perturbing acceleration magnitude for nonnegative
parameters ($\mu_j, R_j, J_{2,j} \ge 0$):
$\|\boldsymbol{a}_{J_2}\| \le \frac{3 \mu_j R_j^2 J_{2,j}}{r^4}$. -/
theorem norm_j2AccelSCI_le {μ_j R_j J₂_j : ℝ} (hμ : 0 ≤ μ_j) (hJ₂ : 0 ≤ J₂_j)
    (r Ω inc ω θ : ℝ) :
    ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ ≤ (3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j := by
  set u := Real.sin (ω + θ) ^ 2 * Real.sin inc ^ 2
  have hu0 : 0 ≤ u := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hu1 : u ≤ 1 := by
    have h1 : Real.sin (ω + θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h2 : Real.sin inc ^ 2 ≤ 1 := Real.sin_sq_le_one _
    nlinarith
  have hpoly_le : (5 * u ^ 2 - 2 * u + 1) / 4 ≤ 1 := by
    nlinarith
  have hcoeff : 0 ≤ (3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ) ?_) (sq_nonneg _)) hJ₂
    exact Even.pow_nonneg (by decide) r
  have hsq : ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ ^ 2 ≤
      ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) ^ 2 := by
    rw [norm_sq_j2AccelSCI]
    nlinarith [sq_nonneg ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j)]
  nlinarith [norm_nonneg (j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ)]

/-- Sharp uniform lower bound on the $J_2$ oblateness perturbing acceleration magnitude:
$\frac{1}{\sqrt{5}} \frac{3 \mu_j R_j^2 J_{2,j}}{r^4} \le \|\boldsymbol{a}_{J_2}\|$, showing
that $\boldsymbol{a}_{J_2}$ never vanishes at any orbital phase or inclination for strictly
positive parameters. -/
theorem norm_j2AccelSCI_ge {μ_j R_j J₂_j : ℝ} (hμ : 0 ≤ μ_j) (hJ₂ : 0 ≤ J₂_j)
    (r Ω inc ω θ : ℝ) :
    (1 / Real.sqrt 5) * ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) ≤
      ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ := by
  set u := Real.sin (ω + θ) ^ 2 * Real.sin inc ^ 2
  have hpoly_ge : (1 : ℝ) / 5 ≤ (5 * u ^ 2 - 2 * u + 1) / 4 := by
    nlinarith [sq_nonneg (5 * u - 1)]
  have hcoeff : 0 ≤ (3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ) ?_) (sq_nonneg _)) hJ₂
    exact Even.pow_nonneg (by decide) r
  have hsq : ((1 / Real.sqrt 5) * ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j)) ^ 2 ≤
      ‖j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ‖ ^ 2 := by
    rw [norm_sq_j2AccelSCI, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j)]
  have hnonneg_lhs : 0 ≤ (1 / Real.sqrt 5) * ((3 * μ_j / r ^ 4) * R_j ^ 2 * J₂_j) :=
    mul_nonneg (by positivity) hcoeff
  nlinarith [norm_nonneg (j2AccelSCI μ_j R_j J₂_j r Ω inc ω θ)]

end J2Perturbation

/-! ### 4. Total perturbation, circular reference initial state, and synodic span
(Section 3, Eqs. (15)–(16)) -/

section TotalPerturbationAndReferenceState

/-- Total non-Keplerian perturbative acceleration (Eq. (15)):
$\boldsymbol{a}_P = \sum_{i=1}^N \boldsymbol{a}_{3B}^{(i)} +
\sum_{j=1}^M \boldsymbol{a}_{J_2}^{(j)}$. -/
@[expose] def totalPerturbAccel {N M : ℕ}
    (a3B : Fin N → EuclideanSpace ℝ (Fin 3))
    (aJ2 : Fin M → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (∑ i : Fin N, a3B i) + (∑ j : Fin M, aJ2 j)

/-- Definitional characterization of `Papers.arxiv_2603_07085.totalPerturbAccel`. -/
theorem totalPerturbAccel_def {N M : ℕ}
    (a3B : Fin N → EuclideanSpace ℝ (Fin 3))
    (aJ2 : Fin M → EuclideanSpace ℝ (Fin 3)) :
    totalPerturbAccel a3B aJ2 = (∑ i : Fin N, a3B i) + (∑ j : Fin M, aJ2 j) := rfl

/-- Triangle-inequality bound on the total perturbative acceleration magnitude. -/
theorem norm_totalPerturbAccel_le {N M : ℕ}
    (a3B : Fin N → EuclideanSpace ℝ (Fin 3))
    (aJ2 : Fin M → EuclideanSpace ℝ (Fin 3)) :
    ‖totalPerturbAccel a3B aJ2‖ ≤ (∑ i : Fin N, ‖a3B i‖) + (∑ j : Fin M, ‖aJ2 j‖) := by
  rw [totalPerturbAccel_def]
  exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- Midpoint orbital radius $x_0 = \frac{r_{mA} + r_{mB}}{2}$ between departing moon A and
arrival moon B (Eq. (16)). -/
@[expose] noncomputable def refInitRadius (r_mA r_mB : ℝ) : ℝ := (r_mA + r_mB) / 2

/-- Definitional characterization of `Papers.arxiv_2603_07085.refInitRadius`. -/
theorem refInitRadius_def (r_mA r_mB : ℝ) : refInitRadius r_mA r_mB = (r_mA + r_mB) / 2 := rfl

/-- Circular equatorial reference initial position $\boldsymbol{r}_0 = [x_0, 0, 0]^T$
in the SCI frame (Eq. (16)). -/
@[expose] noncomputable def refInitPos (r_mA r_mB : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![refInitRadius r_mA r_mB, 0, 0]

/-- Definitional characterization of `Papers.arxiv_2603_07085.refInitPos`. -/
theorem refInitPos_def (r_mA r_mB : ℝ) :
    refInitPos r_mA r_mB = WithLp.toLp 2 ![refInitRadius r_mA r_mB, 0, 0] := rfl

/-- Euclidean norm of the reference initial position $\boldsymbol{r}_0$ when $x_0 \ge 0$. -/
theorem norm_refInitPos {r_mA r_mB : ℝ} (hx : 0 ≤ refInitRadius r_mA r_mB) :
    ‖refInitPos r_mA r_mB‖ = refInitRadius r_mA r_mB := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [refInitPos_def, sq]

/-- Circular equatorial reference initial speed $\dot{y}_0 = \sqrt{\mu_1 / \|\boldsymbol{r}_0\|}$
(Eq. (16)). -/
@[expose] noncomputable def refInitSpeed (μ₁ r_mA r_mB : ℝ) : ℝ :=
  Real.sqrt (μ₁ / ‖refInitPos r_mA r_mB‖)

/-- Definitional characterization of `Papers.arxiv_2603_07085.refInitSpeed`. -/
theorem refInitSpeed_def (μ₁ r_mA r_mB : ℝ) :
    refInitSpeed μ₁ r_mA r_mB = Real.sqrt (μ₁ / ‖refInitPos r_mA r_mB‖) := rfl

/-- Circular equatorial reference initial velocity $\boldsymbol{v}_0 = [0, \dot{y}_0, 0]^T$
in the SCI frame (Eq. (16)). -/
@[expose] noncomputable def refInitVel (μ₁ r_mA r_mB : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, refInitSpeed μ₁ r_mA r_mB, 0]

/-- Definitional characterization of `Papers.arxiv_2603_07085.refInitVel`. -/
theorem refInitVel_def (μ₁ r_mA r_mB : ℝ) :
    refInitVel μ₁ r_mA r_mB = WithLp.toLp 2 ![0, refInitSpeed μ₁ r_mA r_mB, 0] := rfl

/-- Initial position $\boldsymbol{r}_0$ and velocity $\boldsymbol{v}_0$ in Eq. (16) are
strictly orthogonal ($\langle \boldsymbol{r}_0, \boldsymbol{v}_0 \rangle = 0$). -/
@[simp, grind =]
theorem inner_refInitPos_refInitVel (μ₁ r_mA r_mB : ℝ) :
    inner ℝ (refInitPos r_mA r_mB) (refInitVel μ₁ r_mA r_mB) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [refInitPos_def, refInitVel_def]

/-- Exact centrifugal–gravitational balance of the circular equatorial reference state in
Eq. (16): $\dot{y}_0^2 / x_0 = \mu_1 / x_0^2$ for $\mu_1 \ge 0$ and $x_0 > 0$. -/
theorem centripetal_balance_refInit {μ₁ r_mA r_mB : ℝ} (hμ : 0 ≤ μ₁)
    (hx : 0 < refInitRadius r_mA r_mB) :
    let x₀ := refInitRadius r_mA r_mB
    refInitSpeed μ₁ r_mA r_mB ^ 2 / x₀ = μ₁ / x₀ ^ 2 := by
  intro x₀
  have hnorm : ‖refInitPos r_mA r_mB‖ = x₀ := norm_refInitPos hx.le
  rw [refInitSpeed_def, hnorm, Real.sq_sqrt (div_nonneg hμ hx.le)]
  ring

/-- Analytical circular equatorial trajectory in the SCI frame with radius $x_0$, mean motion
$n_0 = \sqrt{\mu_1 / x_0^3}$, and initial epoch $t_0$: solves the unperturbed Eq. (12)
($T = 0$, $\boldsymbol{a}_p = \mathbf{0}$) and coincides with $(\boldsymbol{r}_0,
\boldsymbol{v}_0)$ at $t = t_0$. -/
theorem circularEquatorialTrajectory_isUnperturbed {μ₁ r_mA r_mB : ℝ} (hμ : 0 < μ₁)
    (hx : 0 < refInitRadius r_mA r_mB) (g₀ Isp t₀ : ℝ) :
    let x₀ := refInitRadius r_mA r_mB
    let n₀ := Real.sqrt (μ₁ / x₀ ^ 3)
    let r_circ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      WithLp.toLp 2 ![x₀ * Real.cos (n₀ * (t - t₀)), x₀ * Real.sin (n₀ * (t - t₀)), 0]
    let v_circ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      WithLp.toLp 2 ![-(x₀ * n₀) * Real.sin (n₀ * (t - t₀)),
        (x₀ * n₀) * Real.cos (n₀ * (t - t₀)), 0]
    r_circ t₀ = refInitPos r_mA r_mB ∧
    v_circ t₀ = refInitVel μ₁ r_mA r_mB ∧
    IsPerturbedTwoBodyTrajectory μ₁ 0 g₀ Isp Set.univ r_circ v_circ (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ (1 : ℝ)) := by
  intro x₀ n₀ r_circ v_circ
  have hn₀_sq : n₀ ^ 2 = μ₁ / x₀ ^ 3 := Real.sq_sqrt (div_nonneg hμ.le (pow_nonneg hx.le 3))
  have hr_norm : ∀ t : ℝ, ‖r_circ t‖ = x₀ := by
    intro t
    rw [← sq_eq_sq₀ (norm_nonneg _) hx.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [r_circ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have htrig := Real.cos_sq_add_sin_sq (n₀ * (t - t₀))
    calc
      (x₀ * Real.cos (n₀ * (t - t₀))) ^ 2 + (x₀ * Real.sin (n₀ * (t - t₀))) ^ 2 + 0 ^ 2
        = x₀ ^ 2 * (Real.cos (n₀ * (t - t₀)) ^ 2 + Real.sin (n₀ * (t - t₀)) ^ 2) := by ring
      _ = x₀ ^ 2 := by rw [htrig, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · ext k
    fin_cases k <;> simp [r_circ, refInitPos_def, x₀]
  · ext k
    fin_cases k
    · simp [v_circ, refInitVel_def]
    · simp only [Fin.mk_one, Fin.isValue, v_circ, refInitVel_def, refInitSpeed_def,
        norm_refInitPos hx.le, sub_self, mul_zero, Real.cos_zero, mul_one,
        Matrix.cons_val_one]
      dsimp [x₀, n₀]
      rw [← Real.sqrt_sq hx.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp
      rw [Real.sq_sqrt (sq_nonneg _)]
    · simp [v_circ, refInitVel_def]
  · intro t _
    have hθ : HasDerivAt (fun τ : ℝ ↦ n₀ * (τ - t₀)) n₀ t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul n₀
    refine ⟨?_, ?_, ?_⟩
    · have h0 : HasDerivAt (fun τ ↦ x₀ * Real.cos (n₀ * (τ - t₀)))
          (-(x₀ * n₀) * Real.sin (n₀ * (t - t₀))) t := by
        convert (hθ.cos).const_mul x₀ using 1
        ring
      have h1 : HasDerivAt (fun τ ↦ x₀ * Real.sin (n₀ * (τ - t₀)))
          ((x₀ * n₀) * Real.cos (n₀ * (t - t₀))) t := by
        convert (hθ.sin).const_mul x₀ using 1
        ring
      have hcomp_r : ∀ k : Fin 3, HasDerivAt
          (fun τ ↦ ![x₀ * Real.cos (n₀ * (τ - t₀)), x₀ * Real.sin (n₀ * (τ - t₀)), (0 : ℝ)] k)
          (![-(x₀ * n₀) * Real.sin (n₀ * (t - t₀)),
            (x₀ * n₀) * Real.cos (n₀ * (t - t₀)), 0] k) t := by
        intro k
        fin_cases k
        · exact h0
        · exact h1
        · exact hasDerivAt_const t (0 : ℝ)
      have hpi : HasDerivAt
          (fun τ ↦ ![x₀ * Real.cos (n₀ * (τ - t₀)), x₀ * Real.sin (n₀ * (τ - t₀)), (0 : ℝ)])
          ![-(x₀ * n₀) * Real.sin (n₀ * (t - t₀)),
            (x₀ * n₀) * Real.cos (n₀ * (t - t₀)), 0] t := by
        convert (hasFDerivAt_pi.mpr fun k ↦ (hcomp_r k).hasFDerivAt).hasDerivAt using 1
        ext k
        simp
      convert HasFDerivAt.comp_hasDerivAt t
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt hpi using 1
      · rfl
      · ext k
        fin_cases k <;> simp [v_circ]
    · rw [perturbedTwoBodyAccel_ballistic]
      have h0 : HasDerivAt (fun τ ↦ -(x₀ * n₀) * Real.sin (n₀ * (τ - t₀)))
          ((-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.cos (n₀ * (t - t₀)))) t := by
        convert (hθ.sin).const_mul (-(x₀ * n₀)) using 1
        rw [hr_norm t]
        have h1 : -(x₀ * n₀) * (Real.cos (n₀ * (t - t₀)) * n₀) =
            -(x₀ * n₀ ^ 2) * Real.cos (n₀ * (t - t₀)) := by ring
        rw [h1, hn₀_sq]
        field_simp
      have h1 : HasDerivAt (fun τ ↦ (x₀ * n₀) * Real.cos (n₀ * (τ - t₀)))
          ((-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.sin (n₀ * (t - t₀)))) t := by
        convert (hθ.cos).const_mul (x₀ * n₀) using 1
        rw [hr_norm t]
        have h2 : x₀ * n₀ * (-Real.sin (n₀ * (t - t₀)) * n₀) =
            -(x₀ * n₀ ^ 2) * Real.sin (n₀ * (t - t₀)) := by ring
        rw [h2, hn₀_sq]
        field_simp
      have hcomp_v : ∀ k : Fin 3, HasDerivAt
          (fun τ ↦ ![-(x₀ * n₀) * Real.sin (n₀ * (τ - t₀)),
            (x₀ * n₀) * Real.cos (n₀ * (τ - t₀)), (0 : ℝ)] k)
          (![(-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.cos (n₀ * (t - t₀))),
            (-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.sin (n₀ * (t - t₀))), 0] k) t := by
        intro k
        fin_cases k
        · exact h0
        · exact h1
        · exact hasDerivAt_const t (0 : ℝ)
      have hpi : HasDerivAt
          (fun τ ↦ ![-(x₀ * n₀) * Real.sin (n₀ * (τ - t₀)),
            (x₀ * n₀) * Real.cos (n₀ * (τ - t₀)), (0 : ℝ)])
          ![(-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.cos (n₀ * (t - t₀))),
            (-(μ₁ / ‖r_circ t‖ ^ 3)) * (x₀ * Real.sin (n₀ * (t - t₀))), 0] t := by
        convert (hasFDerivAt_pi.mpr fun k ↦ (hcomp_v k).hasFDerivAt).hasDerivAt using 1
        ext k
        simp
      have hacc := HasFDerivAt.comp_hasDerivAt t
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt hpi
      convert hacc using 1
      · rfl
      · ext k
        fin_cases k <;> simp [keplerAccel_def, r_circ]
    · rw [massFlowRate_zero_thrust]
      exact hasDerivAt_const t (1 : ℝ)

/-- Unperturbed Keplerian circular orbital period
$T_{\mathrm{SC}} = 2 \pi \sqrt{r^3 / \mu_1}$. -/
@[expose] noncomputable def keplerCircularPeriod (μ₁ r : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (r ^ 3 / μ₁)

/-- Definitional characterization of `Papers.arxiv_2603_07085.keplerCircularPeriod`. -/
theorem keplerCircularPeriod_def (μ₁ r : ℝ) :
    keplerCircularPeriod μ₁ r = 2 * Real.pi * Real.sqrt (r ^ 3 / μ₁) := rfl

/-- Synodic period $T_{\mathrm{syn}}^{\mathrm{Moon}} = \left|\frac{T_{\mathrm{Moon}} \,
T_{\mathrm{SC}}}{T_{\mathrm{Moon}} - T_{\mathrm{SC}}}\right|$ between a moon's osculating
period and the spacecraft's unperturbed period (Section 3, line 442). -/
@[expose] noncomputable def synodicPeriod (T_moon T_sc : ℝ) : ℝ :=
  |(T_moon * T_sc) / (T_moon - T_sc)|

/-- Definitional characterization of `Papers.arxiv_2603_07085.synodicPeriod`. -/
theorem synodicPeriod_def (T_moon T_sc : ℝ) :
    synodicPeriod T_moon T_sc = |(T_moon * T_sc) / (T_moon - T_sc)| := rfl

theorem synodicPeriod_nonneg (T_moon T_sc : ℝ) : 0 ≤ synodicPeriod T_moon T_sc :=
  abs_nonneg _

theorem synodicPeriod_comm (T₁ T₂ : ℝ) : synodicPeriod T₁ T₂ = synodicPeriod T₂ T₁ := by
  rw [synodicPeriod_def, synodicPeriod_def, mul_comm T₁ T₂, ← neg_sub T₂ T₁, div_neg, abs_neg]

theorem synodicPeriod_pos {T_moon T_sc : ℝ} (h1 : 0 < T_moon) (h2 : 0 < T_sc)
    (hne : T_moon ≠ T_sc) : 0 < synodicPeriod T_moon T_sc := by
  rw [synodicPeriod_def, abs_pos]
  exact div_ne_zero (mul_ne_zero h1.ne' h2.ne') (sub_ne_zero.mpr hne)

/-- Synodic propagation time span $\Delta T_{\mathrm{syn}} = \max(T_{\mathrm{syn}}^A,
T_{\mathrm{syn}}^B)$ for an inter-moon leg between moons A and B (Section 3, line 442). -/
@[expose] noncomputable def synodicPropagationSpan (T_A T_B T_sc : ℝ) : ℝ :=
  max (synodicPeriod T_A T_sc) (synodicPeriod T_B T_sc)

/-- Definitional characterization of `Papers.arxiv_2603_07085.synodicPropagationSpan`. -/
theorem synodicPropagationSpan_def (T_A T_B T_sc : ℝ) :
    synodicPropagationSpan T_A T_B T_sc = max (synodicPeriod T_A T_sc) (synodicPeriod T_B T_sc) :=
  rfl

theorem synodicPropagationSpan_nonneg (T_A T_B T_sc : ℝ) :
    0 ≤ synodicPropagationSpan T_A T_B T_sc :=
  le_max_of_le_left (synodicPeriod_nonneg T_A T_sc)

theorem synodicPropagationSpan_comm (T_A T_B T_sc : ℝ) :
    synodicPropagationSpan T_A T_B T_sc = synodicPropagationSpan T_B T_A T_sc :=
  max_comm _ _

theorem le_synodicPropagationSpan_left (T_A T_B T_sc : ℝ) :
    synodicPeriod T_A T_sc ≤ synodicPropagationSpan T_A T_B T_sc :=
  le_max_left _ _

theorem le_synodicPropagationSpan_right (T_A T_B T_sc : ℝ) :
    synodicPeriod T_B T_sc ≤ synodicPropagationSpan T_A T_B T_sc :=
  le_max_right _ _

end TotalPerturbationAndReferenceState

/-! ### 5. State-error metrics, relevance threshold, and Table 2 classification
(Section 3, Eq. (19) & Table 2) -/

section PerturbationClassification

/-- Final position error threshold $1\,\mathrm{km}$ (Section 3, line 482). -/
@[expose] def posThresholdKm : ℝ := 1

/-- Definitional characterization of `Papers.arxiv_2603_07085.posThresholdKm`. -/
theorem posThresholdKm_def : posThresholdKm = 1 := rfl

/-- Final velocity error threshold $1\,\mathrm{m/s}$ (Section 3, line 482). -/
@[expose] def velThresholdMps : ℝ := 1

/-- Definitional characterization of `Papers.arxiv_2603_07085.velThresholdMps`. -/
theorem velThresholdMps_def : velThresholdMps = 1 := rfl

/-- Final position error $e_r^{(i)} = \|\boldsymbol{r}_f^{(i)} -
\boldsymbol{r}_f^{\mathrm{(ref)}}\| \,\, [\mathrm{km}]$ (Eq. (19)). -/
@[expose] noncomputable def posErrorKm (r_omit r_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖r_omit - r_ref‖

/-- Definitional characterization of `Papers.arxiv_2603_07085.posErrorKm`. -/
theorem posErrorKm_def (r_omit r_ref : EuclideanSpace ℝ (Fin 3)) :
    posErrorKm r_omit r_ref = ‖r_omit - r_ref‖ := rfl

theorem posErrorKm_nonneg (r_omit r_ref : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ posErrorKm r_omit r_ref :=
  norm_nonneg _

theorem posErrorKm_comm (r₁ r₂ : EuclideanSpace ℝ (Fin 3)) :
    posErrorKm r₁ r₂ = posErrorKm r₂ r₁ :=
  norm_sub_rev r₁ r₂

/-- Final velocity error $e_v^{(i)} = \|\boldsymbol{v}_f^{(i)} -
\boldsymbol{v}_f^{\mathrm{(ref)}}\| \,\, [\mathrm{m/s}]$ (Eq. (19)). -/
@[expose] noncomputable def velErrorMps (v_omit v_ref : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖v_omit - v_ref‖

/-- Definitional characterization of `Papers.arxiv_2603_07085.velErrorMps`. -/
theorem velErrorMps_def (v_omit v_ref : EuclideanSpace ℝ (Fin 3)) :
    velErrorMps v_omit v_ref = ‖v_omit - v_ref‖ := rfl

theorem velErrorMps_nonneg (v_omit v_ref : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ velErrorMps v_omit v_ref :=
  norm_nonneg _

theorem velErrorMps_comm (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    velErrorMps v₁ v₂ = velErrorMps v₂ v₁ :=
  norm_sub_rev v₁ v₂

/-- Perturbation relevance criterion (Section 3, line 482): a candidate perturbation is
classified as relevant iff either its final position error exceeds $1\,\mathrm{km}$ or its
final velocity error exceeds $1\,\mathrm{m/s}$. -/
@[expose] def IsRelevantPerturbation (e_r e_v : ℝ) : Prop :=
  posThresholdKm < e_r ∨ velThresholdMps < e_v

/-- Explicit numerical threshold characterization: $e_r > 1 \lor e_v > 1$. -/
theorem isRelevantPerturbation_iff (e_r e_v : ℝ) :
    IsRelevantPerturbation e_r e_v ↔ 1 < e_r ∨ 1 < e_v := by
  rw [IsRelevantPerturbation, posThresholdKm_def, velThresholdMps_def]

private lemma one_le_ten_zpow_iff (k : ℤ) : (1 : ℝ) ≤ (10 : ℝ) ^ k ↔ 0 ≤ k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Nat.cast_nonneg, iff_true]
    exact one_le_pow₀ (by norm_num)
  | negSucc n =>
    simp only [zpow_negSucc, Int.negSucc_not_nonneg, iff_false, not_le]
    have hpow : (1 : ℝ) < (10 : ℝ) ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    exact inv_lt_one_of_one_lt₀ hpow

private lemma one_le_ten_zpow_or_iff (k_r k_v : ℤ) :
    (1 : ℝ) ≤ (10 : ℝ) ^ k_r ∨ (1 : ℝ) ≤ (10 : ℝ) ^ k_v ↔ 0 ≤ k_r ∨ 0 ≤ k_v := by
  rw [one_le_ten_zpow_iff, one_le_ten_zpow_iff]

/-- The four adjacent inter-moon transfer legs evaluated in Section 3 and Table 2. -/
inductive InterMoonLeg : Type
  | rheaDione
  | dioneTethys
  | tethysEnceladus
  | enceladusMimas
  deriving DecidableEq, Repr

/-- The 15 candidate gravitational and oblateness perturbations evaluated in Table 2. -/
inductive CandidatePerturbation : Type
  | mimas3B
  | enceladus3B
  | tethys3B
  | dione3B
  | rhea3B
  | titan3B
  | jupiter3B
  | sun3B
  | saturnJ2
  | mimasJ2
  | enceladusJ2
  | tethysJ2
  | dioneJ2
  | rheaJ2
  | titanJ2
  deriving DecidableEq, Repr

/-- Table 2 (`\label{perttab}`, lines 520–534) base-10 logarithmic position and velocity error
pairs $(\lfloor\log_{10} e_r\rfloor, \lfloor\log_{10} e_v\rfloor)$ across the four inter-moon
transfer legs. -/
@[expose] def table2LogErrors : CandidatePerturbation → InterMoonLeg → ℤ × ℤ
  | .mimas3B,     .rheaDione       => (1, -1)
  | .mimas3B,     .dioneTethys     => (1, -1)
  | .mimas3B,     .tethysEnceladus => (0, -1)
  | .mimas3B,     .enceladusMimas  => (1, 0)
  | .enceladus3B, .rheaDione       => (1, -1)
  | .enceladus3B, .dioneTethys     => (1, -1)
  | .enceladus3B, .tethysEnceladus => (2, 1)
  | .enceladus3B, .enceladusMimas  => (1, 0)
  | .tethys3B,    .rheaDione       => (2, 0)
  | .tethys3B,    .dioneTethys     => (1, 0)
  | .tethys3B,    .tethysEnceladus => (2, 1)
  | .tethys3B,    .enceladusMimas  => (2, 0)
  | .dione3B,     .rheaDione       => (3, 0)
  | .dione3B,     .dioneTethys     => (1, 0)
  | .dione3B,     .tethysEnceladus => (1, -1)
  | .dione3B,     .enceladusMimas  => (2, 0)
  | .rhea3B,      .rheaDione       => (3, 1)
  | .rhea3B,      .dioneTethys     => (2, 1)
  | .rhea3B,      .tethysEnceladus => (1, -1)
  | .rhea3B,      .enceladusMimas  => (1, 0)
  | .titan3B,     .rheaDione       => (4, 1)
  | .titan3B,     .dioneTethys     => (2, 1)
  | .titan3B,     .tethysEnceladus => (2, 1)
  | .titan3B,     .enceladusMimas  => (1, 0)
  | .jupiter3B,   .rheaDione       => (-1, -3)
  | .jupiter3B,   .dioneTethys     => (-1, -3)
  | .jupiter3B,   .tethysEnceladus => (-3, -4)
  | .jupiter3B,   .enceladusMimas  => (-2, -3)
  | .sun3B,       .rheaDione       => (1, 0)
  | .sun3B,       .dioneTethys     => (0, 0)
  | .sun3B,       .tethysEnceladus => (-1, -2)
  | .sun3B,       .enceladusMimas  => (-1, -2)
  | .saturnJ2,    .rheaDione       => (4, 2)
  | .saturnJ2,    .dioneTethys     => (4, 2)
  | .saturnJ2,    .tethysEnceladus => (4, 3)
  | .saturnJ2,    .enceladusMimas  => (4, 3)
  | .mimasJ2,     .rheaDione       => (-3, -5)
  | .mimasJ2,     .dioneTethys     => (-3, -5)
  | .mimasJ2,     .tethysEnceladus => (-3, -5)
  | .mimasJ2,     .enceladusMimas  => (-4, -5)
  | .enceladusJ2, .rheaDione       => (-3, -5)
  | .enceladusJ2, .dioneTethys     => (-4, -5)
  | .enceladusJ2, .tethysEnceladus => (-3, -5)
  | .enceladusJ2, .enceladusMimas  => (-5, -6)
  | .tethysJ2,    .rheaDione       => (-3, -5)
  | .tethysJ2,    .dioneTethys     => (-3, -4)
  | .tethysJ2,    .tethysEnceladus => (-3, -5)
  | .tethysJ2,    .enceladusMimas  => (-4, -5)
  | .dioneJ2,     .rheaDione       => (-3, -5)
  | .dioneJ2,     .dioneTethys     => (-3, -4)
  | .dioneJ2,     .tethysEnceladus => (-4, -5)
  | .dioneJ2,     .enceladusMimas  => (-4, -5)
  | .rheaJ2,      .rheaDione       => (-3, -5)
  | .rheaJ2,      .dioneTethys     => (-4, -5)
  | .rheaJ2,      .tethysEnceladus => (-4, -5)
  | .rheaJ2,      .enceladusMimas  => (-4, -5)
  | .titanJ2,     .rheaDione       => (-4, -6)
  | .titanJ2,     .dioneTethys     => (-3, -5)
  | .titanJ2,     .tethysEnceladus => (-3, -5)
  | .titanJ2,     .enceladusMimas  => (-4, -5)

/-- Boolean relevance indicator for Table 2: `true` iff at least one logarithmic scale entry
satisfies $0 \le k_r$ ($10^{k_r} \ge 1\,\mathrm{km}$) or $0 \le k_v$ ($10^{k_v} \ge
1\,\mathrm{m/s}$). -/
@[expose] def isTable2Relevant (p : CandidatePerturbation) (leg : InterMoonLeg) : Bool :=
  let e := table2LogErrors p leg
  decide (0 ≤ e.1 ∨ 0 ≤ e.2)

/-- Complete verification of Table 2 (Section 3, lines 498–540): across all 60 perturbation–leg
cells, the retained perturbations are precisely Saturn's $J_2$ oblateness, the third-body
gravitation of the six major moons (Mimas, Enceladus, Tethys, Dione, Rhea, Titan) on every leg,
and the Sun's third-body gravitation exclusively on the two outer legs (Rhea–Dione and
Dione–Tethys), while Jupiter's third-body effect and all six moon $J_2$ terms remain below
threshold on every leg. -/
theorem isTable2Relevant_iff_retained (p : CandidatePerturbation) (leg : InterMoonLeg) :
    isTable2Relevant p leg = true ↔
      (p = .saturnJ2 ∨
       p = .mimas3B ∨ p = .enceladus3B ∨ p = .tethys3B ∨
       p = .dione3B ∨ p = .rhea3B ∨ p = .titan3B ∨
       (p = .sun3B ∧ (leg = .rheaDione ∨ leg = .dioneTethys))) := by
  cases p <;> cases leg <;> decide

/-- Equivalence between `isTable2Relevant p leg = true` and the real-valued scale threshold
$1 \le 10^{k_r} \lor 1 \le 10^{k_v}$ for every cell of Table 2. -/
theorem isTable2Relevant_iff_real_scale (p : CandidatePerturbation) (leg : InterMoonLeg) :
    isTable2Relevant p leg = true ↔
      (1 : ℝ) ≤ (10 : ℝ) ^ (table2LogErrors p leg).1 ∨
        (1 : ℝ) ≤ (10 : ℝ) ^ (table2LogErrors p leg).2 := by
  rw [isTable2Relevant, decide_eq_true_iff, one_le_ten_zpow_or_iff]

/-- Non-vacuous Saturn–Enceladus perturbation witness instantiating Table 1 and Table 2
constants ($g_0 = 9.81\,\mathrm{m/s^2}$, Saturn $R_S = 60268\,\mathrm{km}$ and
$J_{2,S} = 1.6291 \times 10^{-2}$, Enceladus $d = 238.02 \times 10^3\,\mathrm{km}$): verifies
(1) $g_0 > 0$, (2) vanishing differential third-body acceleration at Saturn's center,
(3) strictly positive Saturn $J_2$ acceleration norm bounded above by
$\frac{3 \mu_S R_S^2 J_{2,S}}{d^4}$, (4) positive synodic propagation span between Enceladus
($T = 1.3702\,\mathrm{d}$) and Tethys ($T = 1.8878\,\mathrm{d}$), and (5) Table 2 relevance of
Saturn $J_2$ and Enceladus 3B vs. irrelevance of Jupiter 3B and Enceladus $J_2$. -/
theorem saturnEnceladus_perturbation_witness
    (r₁₃ : EuclideanSpace ℝ (Fin 3)) (Ω inc ω θ : ℝ) :
    let μ_S : ℝ := 37931207.7
    let J₂_S : ℝ := 1.6291e-2
    let T_En : ℝ := 1.3702
    let T_Te : ℝ := 1.8878
    let T_sc : ℝ := 1.6185
    0 < standardGravityMps2 ∧
    thirdBodyAccel enceladusMassKg 0 r₁₃ = 0 ∧
    0 < ‖j2AccelSCI μ_S saturnRadiusKm J₂_S enceladusOrbitalRadiusKm Ω inc ω θ‖ ∧
    ‖j2AccelSCI μ_S saturnRadiusKm J₂_S enceladusOrbitalRadiusKm Ω inc ω θ‖ ≤
      (3 * μ_S / enceladusOrbitalRadiusKm ^ 4) * saturnRadiusKm ^ 2 * J₂_S ∧
    0 < synodicPropagationSpan T_En T_Te T_sc ∧
    isTable2Relevant .saturnJ2 .tethysEnceladus = true ∧
    isTable2Relevant .enceladus3B .tethysEnceladus = true ∧
    isTable2Relevant .jupiter3B .tethysEnceladus = false ∧
    isTable2Relevant .enceladusJ2 .tethysEnceladus = false := by
  intro μ_S J₂_S T_En T_Te T_sc
  have hμ : 0 < μ_S := by dsimp [μ_S]; norm_num
  have hJ₂ : 0 < J₂_S := by dsimp [J₂_S]; norm_num
  have hd : 0 < enceladusOrbitalRadiusKm := by rw [enceladusOrbitalRadiusKm_def]; norm_num
  have hR : 0 < saturnRadiusKm := by rw [saturnRadiusKm_def]; norm_num
  have hge := norm_j2AccelSCI_ge (R_j := saturnRadiusKm) hμ.le hJ₂.le
    enceladusOrbitalRadiusKm Ω inc ω θ
  have hcoeff_pos : 0 < (3 * μ_S / enceladusOrbitalRadiusKm ^ 4) * saturnRadiusKm ^ 2 * J₂_S := by
    positivity
  have hlow_pos :
      0 < (1 / Real.sqrt 5) *
        ((3 * μ_S / enceladusOrbitalRadiusKm ^ 4) * saturnRadiusKm ^ 2 * J₂_S) := by
    positivity
  refine ⟨standardGravityMps2_pos,
    thirdBodyAccel_zero_pos enceladusMassKg r₁₃,
    lt_of_lt_of_le hlow_pos hge,
    norm_j2AccelSCI_le (R_j := saturnRadiusKm) hμ.le hJ₂.le
      enceladusOrbitalRadiusKm Ω inc ω θ,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < synodicPeriod T_En T_sc := by
      refine synodicPeriod_pos ?_ ?_ ?_ <;> norm_num [T_En, T_sc]
    exact lt_of_lt_of_le hpos (le_synodicPropagationSpan_left T_En T_Te T_sc)
  · decide
  · decide
  · decide
  · decide

end PerturbationClassification

end Papers.arxiv_2603_07085
