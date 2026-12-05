module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev and Anton V.
   Proskurnikov, "Output Corridor Impulsive Control of First-order Continuous System with
   Non-local Attractivity Analysis", arXiv:2604.01959v1 (2026-04-02),
   https://arxiv.org/abs/2604.01959v1. Copyright (c) 2026 Alexander Medvedev and Anton V.
   Proskurnikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01959.NegativeFeedback
public import Papers.arxiv_2604_01959.Stability

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Rademacher

/-!
# PKPD Wiener Model, Deadbeat Slope Synthesis, and Paracetamol Dosing Benchmark

Cross-section negative-feedback attraction corollaries, pharmacological $E_{\max}$ Wiener output
map, return-map Jacobian and flatness (deadbeat-slope) synthesis, saturated-affine modulation
controllers, and the intravenous paracetamol dosing benchmark for the scalar impulsive feedback
plant $\dot{x}(t) = a x(t)$ ($a < 0$).

## Main declarations

* `ImpulsiveCorridor.isAttractedToOneCycle_of_minPsiTwo_eq_maxPsiTwo`,
  `ImpulsiveCorridor.existsUnique_fixedPt_and_attracted_of_negativeFeedback_deriv_ge`:
  continuous-time attraction to the unique $1$-cycle when $m_* = M_*$ under negative feedback, and
  one-sided global exponential contraction when $Q'(x) \ge -q$ ($q < 1$) almost everywhere on
  $[0, \infty)$.
* `ImpulsiveCorridor.pdEffect`: inhibitory $E_{\max}$ pharmacodynamic output map
  $\varphi(x) = E_0 - \frac{E_{\max} x}{E_{C50} + x}$, together with its derivative
  (`ImpulsiveCorridor.hasDerivAt_pdEffect`, `ImpulsiveCorridor.deriv_pdEffect`,
  `ImpulsiveCorridor.deriv_pdEffect_neg`), smoothness (`ImpulsiveCorridor.contDiffAt_pdEffect`),
  strict antitonicity (`ImpulsiveCorridor.strictAntiOn_pdEffect`), global Lipschitz bound on
  $[0, \infty)$ (`ImpulsiveCorridor.lipschitzOnWith_pdEffect`), and compact corridor image
  (`ImpulsiveCorridor.image_pdEffect_Icc`).
* `ImpulsiveCorridor.deriv_returnMap_eq_jacobian`,
  `ImpulsiveCorridor.deriv_returnMap_eq_zero_iff_deadbeat`,
  `ImpulsiveCorridor.criticalFreqSlope`,
  `ImpulsiveCorridor.deriv_amp_eq_zero_iff_eq_criticalFreqSlope`,
  `ImpulsiveCorridor.deriv_amp_pos_iff_gt_criticalFreqSlope`,
  `ImpulsiveCorridor.deriv_amp_nonpos_iff_le_criticalFreqSlope`: linear-feedback Jacobian form of
  $Q'(x)$, flatness condition $F'(x_*) + a (x_* + F(x_*)) \Phi'(x_*) = -1$, critical frequency
  slope $\Phi'_* = \frac{-1}{a (x_* + \lambda)}$, and sign dichotomy for $F'(x_*)$.
* `ImpulsiveCorridor.satAffine`, `ImpulsiveCorridor.wienerFreqMod`,
  `ImpulsiveCorridor.wienerAmpMod`, `ImpulsiveCorridor.designGainK2`,
  `ImpulsiveCorridor.designGainK4`, `ImpulsiveCorridor.designGainK1`,
  `ImpulsiveCorridor.designGainK3`, `ImpulsiveCorridor.wiener_corridor_controller_synthesis`:
  saturated-affine Wiener output-feedback modulation laws, symbolic gain synthesis from a target
  frequency slope $\Phi'(x_*)$, and verification of bounds, local Lipschitz regularity,
  corridor-spanning $1$-cycle interpolation, flatness $Q'(x_{\min}^*) = 0$, local quadratic Taylor
  bound, and negative-feedback monotonicity for $\Phi'(x_{\min}^*) \in [0, \Phi'_*]$.
* `ImpulsiveCorridor.paracetamolRate`, `ImpulsiveCorridor.paracetamolFreqMod`,
  `ImpulsiveCorridor.paracetamolAmpMod`, `ImpulsiveCorridor.paracetamol_dualMod_joint_nonvacuity`,
  `ImpulsiveCorridor.paracetamol_case1_eventTrigger_deadbeat`: intravenous paracetamol PKPD
  parameters, non-degenerate dual-modulation controller satisfying global contraction
  $|Q'(x)| \le \frac{9}{10}$ a.e. on $[0, \infty)$ simultaneously with super-exponential local
  flatness and negative feedback, and event-triggered one-step deadbeat entry for Case 1.

## Source correspondence

* `root.tex`, Section V (`\label{sec.negative}`, lines 468–506):
  - Corollary 1 continuous-time $1$-cycle convergence (lines 468–471):
    `isAttractedToOneCycle_of_minPsiTwo_eq_maxPsiTwo`.
  - One-sided global contraction remark after Proposition 6 (lines 504–505):
    `existsUnique_fixedPt_and_attracted_of_negativeFeedback_deriv_ge`.
* `root.tex`, Section VI (`\label{sec.simul}`, lines 525–690):
  - PKPD Wiener model `\eqref{eq:pk}`, `\eqref{eq:pd}`, and output corridor (lines 529–542, 609):
    `pdEffect`, `hasDerivAt_pdEffect`, `deriv_pdEffect`, `deriv_pdEffect_neg`,
    `strictAntiOn_pdEffect`, `contDiffAt_pdEffect`, `lipschitzOnWith_pdEffect`,
    `image_pdEffect_Icc`.
  - Fixed-point interpolation `\eqref{eq:lambda_T}`, return-map Jacobian `\eqref{eq:Jacobian_fb}`,
    flatness slope equation `\eqref{eq:deadbeat}`, and critical slope $\Phi'_*$ (lines 558–594):
    `deriv_returnMap_eq_jacobian`, `deriv_returnMap_eq_zero_iff_deadbeat`, `criticalFreqSlope`,
    `criticalFreqSlope_pos`, `deriv_amp_eq_zero_iff_eq_criticalFreqSlope`,
    `deriv_amp_pos_iff_gt_criticalFreqSlope`, `deriv_amp_nonpos_iff_le_criticalFreqSlope`.
  - Saturated-affine Wiener modulation laws `\eqref{eq:F_prime_Phi_prime}`,
    `\eqref{eq:affine_Phi}`, `\eqref{eq:affine_F}`, `\eqref{eq:k2k4}`, `\eqref{eq:k1k3}`
    (lines 600–642): `satAffine`, `wienerFreqMod`, `wienerAmpMod`, `designGainK2`, `designGainK4`,
    `designGainK1`, `designGainK3`, `wiener_corridor_controller_synthesis`.
  - Paracetamol dosing benchmark, global contraction, and event-triggered deadbeat initiation
    (lines 529–572, 623, 636–690): `paracetamolRate`, `paracetamolE0`, `paracetamolEmax`,
    `paracetamolEC50`, `paracetamolXMin`, `paracetamolXMax`, `paracetamolPhi1`, `paracetamolPhi2`,
    `paracetamolF1`, `paracetamolF2`, `corridorPeriod_paracetamol_mem_Ioo`,
    `corridorWeight_paracetamol_eq`, `criticalFreqSlope_paracetamol_eq`,
    `paracetamol_dualMod_joint_nonvacuity`, `paracetamol_case1_eventTrigger_deadbeat`.
-/

public section

open Filter Set
open scoped ContDiff Topology NNReal

namespace Papers.arxiv_2604_01959.ImpulsiveCorridor

/-! ### 1. Cross-section negative-feedback attraction corollaries -/

/-- Under continuous negative feedback on $[0, \infty)$ with $a < 0$, $\Phi(x) \ge \Phi_1 > 0$,
$F(x) > 0$, and $m_* = M_*$, every admissible closed-loop trajectory ($x_{\mathrm{init}} > 0$) is
attracted to the unique $1$-cycle at $x_* = m_*$. -/
theorem isAttractedToOneCycle_of_minPsiTwo_eq_maxPsiTwo {a Φ₁ : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousOn Φ (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (heq : minPsiTwoFixedPt a Φ F = maxPsiTwoFixedPt a Φ F)
    {x_init : ℝ} (hx : 0 < x_init) (t₀ : ℝ) :
    IsAttractedToOneCycle a Φ F x_init t₀ (minPsiTwoFixedPt a Φ F) := by
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hm_pos : 0 < minPsiTwoFixedPt a Φ F :=
    minPsiTwoFixedPt_pos ha hΦ_pos hF hΦ_mono hF_anti
  have hnhds : Set.Ici 0 ∈ 𝓝 (minPsiTwoFixedPt a Φ F) := Ici_mem_nhds hm_pos
  have htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀))
      atTop (𝓝 (minPsiTwoFixedPt a Φ F)) :=
    (tendsto_preStateSeq_of_minPsiTwo_eq_maxPsiTwo ha hΦ₁ hΦ hF
      hΦ_cont hF_cont hΦ_mono hF_anti heq).2 _ (initialPreState_pos hx t₀).le
  exact isAttractedToOneCycle_of_tendsto_preStateSeq hx hΦ_pos hF
    (hΦ_cont.continuousAt hnhds) (hF_cont.continuousAt hnhds) htend

/-- One-sided global contraction theorem in the negative-feedback regime: if $a < 0$,
$\Phi(x) \ge \Phi_1 > 0$, $F(x) > 0$, $\Phi$ and $F$ are locally Lipschitz on $[0, \infty)$ with
$\Phi$ monotone and $F$ antitone on $[0, \infty)$, and $Q'(x) \ge -q$ almost everywhere on
$[0, \infty)$ for some $q < 1$, then $\max(q, \mathrm{e}^{a \Phi_1}) \in [0, 1)$, `returnMap` has a
unique nonnegative fixed point $x_*$ (which is strictly positive), and every admissible closed-loop
trajectory ($x_{\mathrm{init}} > 0$) is attracted to the $1$-cycle at $x_*$ with geometric rate
$|x_n - x_*| \le \max(q, \mathrm{e}^{a \Phi_1})^n |x_0 - x_*|$. -/
theorem existsUnique_fixedPt_and_attracted_of_negativeFeedback_deriv_ge {a Φ₁ q : ℝ}
    {Φ F : ℝ → ℝ}
    (ha : a < 0) (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hF_anti : AntitoneOn F (Set.Ici 0))
    (hq : q < 1)
    (hlow : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → -q ≤ deriv (returnMap a Φ F) x) :
    max q (Real.exp (a * Φ₁)) ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃! xStar : ℝ, 0 ≤ xStar ∧ returnMap a Φ F xStar = xStar ∧
        0 < xStar ∧
        ∀ x_init > 0, ∀ t₀ : ℝ,
          IsAttractedToOneCycle a Φ F x_init t₀ xStar ∧
            ∀ n : ℕ,
              |preStateSeq a Φ F (initialPreState a x_init t₀) n - xStar| ≤
                (max q (Real.exp (a * Φ₁))) ^ n * |initialPreState a x_init t₀ - xStar| := by
  obtain ⟨hderiv, hmax_lt⟩ :=
    ae_abs_deriv_returnMap_le_max_of_neg_le ha hΦ₁ hΦ hF hΦ_lip hF_lip hΦ_mono hF_anti hq hlow
  have hmax_nonneg : 0 ≤ max q (Real.exp (a * Φ₁)) :=
    (Real.exp_pos (a * Φ₁)).le.trans (le_max_right q _)
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  obtain ⟨xStar, ⟨hx0, hfp⟩, huniq⟩ :=
    existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le hF hΦ_lip hF_lip hmax_lt hderiv
  have hxpos : 0 < xStar := by
    rw [← hfp]
    exact returnMap_pos hx0 (hF xStar hx0)
  refine ⟨⟨hmax_nonneg, hmax_lt⟩, xStar, ⟨hx0, hfp, hxpos, fun x_init hx t₀ ↦
    ⟨isAttractedToOneCycle_of_ae_abs_deriv_le hΦ_pos hF hΦ_lip hF_lip hmax_lt hderiv hx0 hfp hx t₀,
      abs_preStateSeq_sub_le_pow_mul hF hΦ_lip hF_lip hderiv hx0 hfp
        (initialPreState_pos hx t₀).le⟩⟩,
    fun y ⟨hy0, hyfp, _, _⟩ ↦ huniq y ⟨hy0, hyfp⟩⟩

/-! ### 2. PKPD Wiener output model -/

/-- Pharmacodynamic inhibitory $E_{\max}$ output map
$\varphi(x) = E_0 - \frac{E_{\max} x}{E_{C50} + x}$ mapping drug concentration $x$ to measured
clinical effect $y = \varphi(x)$. -/
noncomputable def pdEffect (E0 Emax EC50 x : ℝ) : ℝ :=
  E0 - Emax * x / (EC50 + x)

/-- Definitional unfolding of `pdEffect`. -/
theorem pdEffect_def (E0 Emax EC50 x : ℝ) :
    pdEffect E0 Emax EC50 x = E0 - Emax * x / (EC50 + x) :=
  (rfl)

@[simp, grind =]
theorem pdEffect_zero (E0 Emax EC50 : ℝ) :
    pdEffect E0 Emax EC50 0 = E0 := by
  simp [pdEffect]

/-- Exact difference identity
$\varphi(x_2) - \varphi(x_1) = -\frac{E_{\max} E_{C50} (x_2 - x_1)}{(E_{C50} + x_1)(E_{C50} + x_2)}$
for `pdEffect` away from $-E_{C50}$. -/
private lemma pdEffect_sub_pdEffect {E0 Emax EC50 x₁ x₂ : ℝ}
    (h₁ : EC50 + x₁ ≠ 0) (h₂ : EC50 + x₂ ≠ 0) :
    pdEffect E0 Emax EC50 x₂ - pdEffect E0 Emax EC50 x₁ =
      -(Emax * EC50 * (x₂ - x₁)) / ((EC50 + x₁) * (EC50 + x₂)) := by
  rw [pdEffect_def, pdEffect_def]
  field_simp [h₁, h₂]
  ring

/-- `pdEffect E0 Emax EC50` has derivative $-\frac{E_{\max} E_{C50}}{(E_{C50} + x)^2}$ at every
point $x$ with $E_{C50} + x \neq 0$. -/
theorem hasDerivAt_pdEffect {E0 Emax EC50 x : ℝ} (hden : EC50 + x ≠ 0) :
    HasDerivAt (pdEffect E0 Emax EC50) (-(Emax * EC50) / (EC50 + x) ^ 2) x := by
  have hnum : HasDerivAt (fun z : ℝ ↦ Emax * z) Emax x := by
    simpa [mul_one] using (hasDerivAt_id x).const_mul Emax
  have hbot : HasDerivAt (fun z : ℝ ↦ EC50 + z) 1 x :=
    (hasDerivAt_id x).const_add EC50
  have hquot := ((hasDerivAt_const x E0).sub (hnum.div hbot hden)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (pdEffect_def E0 Emax EC50))
  convert hquot using 1
  ring

/-- Derivative formula $\varphi'(x) = -\frac{E_{\max} E_{C50}}{(E_{C50} + x)^2}$ when
$E_{C50} + x \neq 0$. -/
theorem deriv_pdEffect {E0 Emax EC50 x : ℝ} (hden : EC50 + x ≠ 0) :
    deriv (pdEffect E0 Emax EC50) x = -(Emax * EC50) / (EC50 + x) ^ 2 :=
  (hasDerivAt_pdEffect hden).deriv

/-- For $E_{\max} > 0$, $E_{C50} > 0$, and $x \ge 0$, the pharmacodynamic slope $\varphi'(x)$ is
strictly negative. -/
theorem deriv_pdEffect_neg {E0 Emax EC50 x : ℝ}
    (hEmax : 0 < Emax) (hEC50 : 0 < EC50) (hx : 0 ≤ x) :
    deriv (pdEffect E0 Emax EC50) x < 0 := by
  have hden_pos : 0 < EC50 + x := add_pos_of_pos_of_nonneg hEC50 hx
  rw [deriv_pdEffect hden_pos.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hEmax hEC50)) (sq_pos_of_pos hden_pos)

/-- For $E_{\max} \ge 0$ and $E_{C50} > 0$, `pdEffect E0 Emax EC50` is antitone on $[0, \infty)$. -/
theorem antitoneOn_pdEffect (E0 : ℝ) {Emax EC50 : ℝ}
    (hEmax : 0 ≤ Emax) (hEC50 : 0 < EC50) :
    AntitoneOn (pdEffect E0 Emax EC50) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have h₁ : 0 < EC50 + x₁ := add_pos_of_pos_of_nonneg hEC50 hx₁
  have h₂ : 0 < EC50 + x₂ := add_pos_of_pos_of_nonneg hEC50 hx₂
  have hle_zero : pdEffect E0 Emax EC50 x₂ - pdEffect E0 Emax EC50 x₁ ≤ 0 := by
    rw [pdEffect_sub_pdEffect h₁.ne' h₂.ne']
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hEmax hEC50.le) (sub_nonneg.mpr hle)))
      (mul_pos h₁ h₂).le
  linarith

/-- For $E_{\max} > 0$ and $E_{C50} > 0$, `pdEffect E0 Emax EC50` is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_pdEffect {E0 Emax EC50 : ℝ}
    (hEmax : 0 < Emax) (hEC50 : 0 < EC50) :
    StrictAntiOn (pdEffect E0 Emax EC50) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have h₁ : 0 < EC50 + x₁ := add_pos_of_pos_of_nonneg hEC50 hx₁
  have h₂ : 0 < EC50 + x₂ := add_pos_of_pos_of_nonneg hEC50 hx₂
  have hlt_zero : pdEffect E0 Emax EC50 x₂ - pdEffect E0 Emax EC50 x₁ < 0 := by
    rw [pdEffect_sub_pdEffect h₁.ne' h₂.ne']
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (mul_pos hEmax hEC50) (sub_pos.mpr hlt))) (mul_pos h₁ h₂)
  linarith

/-- Smoothness (`ContDiffAt ℝ n`) of `pdEffect E0 Emax EC50` at any $x$ with
$E_{C50} + x \neq 0$. -/
theorem contDiffAt_pdEffect {E0 Emax EC50 x : ℝ} {n : ℕ∞ω} (hden : EC50 + x ≠ 0) :
    ContDiffAt ℝ n (pdEffect E0 Emax EC50) x := by
  have hfn : pdEffect E0 Emax EC50 = fun z : ℝ ↦ E0 - Emax * z / (EC50 + z) :=
    funext (pdEffect_def E0 Emax EC50)
  rw [hfn]
  exact contDiffAt_const.sub
    ((contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) hden)

/-- Global Lipschitz bound on $[0, \infty)$ for `pdEffect` with constant
`Real.toNNReal (|Emax| / EC50)` whenever $E_{C50} > 0$. -/
private lemma lipschitzOnWith_abs_pdEffect (E0 Emax : ℝ) {EC50 : ℝ} (hEC50 : 0 < EC50) :
    LipschitzOnWith (Real.toNNReal (|Emax| / EC50)) (pdEffect E0 Emax EC50) (Set.Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  simp only [Real.dist_eq]
  have h₁ : 0 < EC50 + x₁ := add_pos_of_pos_of_nonneg hEC50 hx₁
  have h₂ : 0 < EC50 + x₂ := add_pos_of_pos_of_nonneg hEC50 hx₂
  have hden_ge : EC50 * EC50 ≤ (EC50 + x₁) * (EC50 + x₂) :=
    mul_le_mul (le_add_of_nonneg_right hx₁) (le_add_of_nonneg_right hx₂) hEC50.le h₁.le
  rw [pdEffect_sub_pdEffect h₂.ne' h₁.ne', abs_div, abs_neg, abs_mul, abs_mul,
    abs_of_pos hEC50, abs_of_pos (mul_pos h₂ h₁)]
  calc
    |Emax| * EC50 * |x₁ - x₂| / ((EC50 + x₂) * (EC50 + x₁))
        ≤ |Emax| * EC50 * |x₁ - x₂| / (EC50 * EC50) := by
      refine div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (abs_nonneg _) hEC50.le) (abs_nonneg _))
        (mul_pos hEC50 hEC50) ?_
      simpa only [mul_comm (EC50 + x₂)] using hden_ge
    _ = |Emax| / EC50 * |x₁ - x₂| := by field_simp [hEC50.ne']
    _ = (Real.toNNReal (|Emax| / EC50) : ℝ) * |x₁ - x₂| := by
      rw [Real.coe_toNNReal _ (div_nonneg (abs_nonneg _) hEC50.le)]

/-- For $E_{\max} \ge 0$ and $E_{C50} > 0$, `pdEffect E0 Emax EC50` is globally Lipschitz on
$[0, \infty)$ with constant `Real.toNNReal (Emax / EC50)`. -/
theorem lipschitzOnWith_pdEffect (E0 : ℝ) {Emax EC50 : ℝ}
    (hEmax : 0 ≤ Emax) (hEC50 : 0 < EC50) :
    LipschitzOnWith (Real.toNNReal (Emax / EC50)) (pdEffect E0 Emax EC50) (Set.Ici 0) := by
  simpa only [abs_of_nonneg hEmax] using lipschitzOnWith_abs_pdEffect E0 Emax hEC50

/-- Image of a concentration corridor $[x_{\min}^*, x_{\max}^*] \subseteq [0, \infty)$ under
`pdEffect`: for $E_{\max} > 0$ and $E_{C50} > 0$, $\varphi([x_{\min}^*, x_{\max}^*]) =
[\varphi(x_{\max}^*), \varphi(x_{\min}^*)]$. -/
theorem image_pdEffect_Icc {E0 Emax EC50 xMin xMax : ℝ}
    (hEmax : 0 < Emax) (hEC50 : 0 < EC50) (hxMin : 0 ≤ xMin) (hle : xMin ≤ xMax) :
    pdEffect E0 Emax EC50 '' Set.Icc xMin xMax =
      Set.Icc (pdEffect E0 Emax EC50 xMax) (pdEffect E0 Emax EC50 xMin) := by
  have hsub : Set.Icc xMin xMax ⊆ Set.Ici 0 := fun _ hx ↦ hxMin.trans hx.1
  have hcont := (lipschitzOnWith_pdEffect E0 hEmax.le hEC50).continuousOn.mono hsub
  exact hcont.image_Icc_of_antitoneOn hle ((strictAntiOn_pdEffect hEmax hEC50).antitoneOn.mono hsub)

/-! ### 3. Return-map Jacobian, deadbeat flatness condition, and critical slope -/

/-- Return-map Jacobian formula
$Q'(x) = \mathrm{e}^{a \Phi(x)} + \mathrm{e}^{a \Phi(x)} (F'(x) + a (x + F(x)) \Phi'(x))$ when
$\Phi$ and $F$ are differentiable at $x$. -/
theorem deriv_returnMap_eq_jacobian {a x : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hF : DifferentiableAt ℝ F x) :
    deriv (returnMap a Φ F) x =
      Real.exp (a * Φ x) + Real.exp (a * Φ x) * (deriv F x + a * (x + F x) * deriv Φ x) := by
  rw [(hasDerivAt_returnMap hΦ.hasDerivAt hF.hasDerivAt).deriv, returnMap_def]
  ring

/-- Local flatness (deadbeat-slope) characterization: at any point $x_*$ where $\Phi$ and $F$ are
differentiable, $Q'(x_*) = 0$ if and only if
$F'(x_*) + a (x_* + F(x_*)) \Phi'(x_*) = -1$. -/
theorem deriv_returnMap_eq_zero_iff_deadbeat {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : DifferentiableAt ℝ Φ xStar) (hF : DifferentiableAt ℝ F xStar) :
    deriv (returnMap a Φ F) xStar = 0 ↔
      deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar = -1 := by
  rw [deriv_returnMap_eq_jacobian hΦ hF]
  have hfac : Real.exp (a * Φ xStar) +
      Real.exp (a * Φ xStar) * (deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar) =
      Real.exp (a * Φ xStar) * (1 + (deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar)) := by
    ring
  rw [hfac, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor <;> intro h <;> linarith

/-- Critical frequency-modulation slope $\Phi'_* = \frac{-1}{a (x_* + \lambda)}$ separating the
negative-feedback deadbeat regime ($F'(x_*) \le 0$) from positive amplitude slope
($F'(x_*) > 0$). -/
noncomputable def criticalFreqSlope (a xStar lam : ℝ) : ℝ :=
  -1 / (a * (xStar + lam))

/-- Definitional unfolding of `criticalFreqSlope`. -/
theorem criticalFreqSlope_def (a xStar lam : ℝ) :
    criticalFreqSlope a xStar lam = -1 / (a * (xStar + lam)) :=
  (rfl)

/-- For $a < 0$ and $x_* + \lambda > 0$, `criticalFreqSlope a xStar lam` is strictly positive. -/
theorem criticalFreqSlope_pos {a xStar lam : ℝ} (ha : a < 0) (hpos : 0 < xStar + lam) :
    0 < criticalFreqSlope a xStar lam := by
  rw [criticalFreqSlope_def]
  exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos ha hpos)

/-- Under the flatness condition $F'(x_*) + a (x_* + F(x_*)) \Phi'(x_*) = -1$ ($a \neq 0$,
$x_* + F(x_*) \neq 0$), the amplitude slope vanishes ($F'(x_*) = 0$) if and only if
$\Phi'(x_*) = \Phi'_*$. -/
theorem deriv_amp_eq_zero_iff_eq_criticalFreqSlope {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (ha : a ≠ 0) (hsum : xStar + F xStar ≠ 0)
    (hdead : deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar = -1) :
    deriv F xStar = 0 ↔ deriv Φ xStar = criticalFreqSlope a xStar (F xStar) := by
  have hprod : a * (xStar + F xStar) ≠ 0 := mul_ne_zero ha hsum
  rw [criticalFreqSlope_def, eq_div_iff hprod, mul_comm (deriv Φ xStar)]
  constructor <;> intro h <;> linarith

/-- Under the flatness condition with $a < 0$ and $x_* + F(x_*) > 0$, one has $F'(x_*) > 0$
(departing from negative feedback) if and only if $\Phi'(x_*) > \Phi'_*$. -/
theorem deriv_amp_pos_iff_gt_criticalFreqSlope {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hpos : 0 < xStar + F xStar)
    (hdead : deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar = -1) :
    0 < deriv F xStar ↔ criticalFreqSlope a xStar (F xStar) < deriv Φ xStar := by
  have hneg : a * (xStar + F xStar) < 0 := mul_neg_of_neg_of_pos ha hpos
  rw [criticalFreqSlope_def, div_lt_iff_of_neg hneg, mul_comm (deriv Φ xStar)]
  constructor <;> intro h <;> linarith

/-- Under the flatness condition with $a < 0$ and $x_* + F(x_*) > 0$, one has $F'(x_*) \le 0$
(compatible with negative feedback) if and only if $\Phi'(x_*) \le \Phi'_*$. -/
theorem deriv_amp_nonpos_iff_le_criticalFreqSlope {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hpos : 0 < xStar + F xStar)
    (hdead : deriv F xStar + a * (xStar + F xStar) * deriv Φ xStar = -1) :
    deriv F xStar ≤ 0 ↔ deriv Φ xStar ≤ criticalFreqSlope a xStar (F xStar) := by
  rw [← not_lt, deriv_amp_pos_iff_gt_criticalFreqSlope ha hpos hdead, not_lt]

/-! ### 4. Saturated-affine modulation and symbolic Wiener controller synthesis -/

/-- Saturated-affine static nonlinearity
$\xi \mapsto \max(\mathrm{lo}, \min(\mathrm{hi}, \mathrm{slope} \cdot \xi + \mathrm{intercept}))$
clamping an affine law to $[\mathrm{lo}, \mathrm{hi}]$. -/
def satAffine (lo hi slope intercept ξ : ℝ) : ℝ :=
  max lo (min hi (slope * ξ + intercept))

/-- Definitional unfolding of `satAffine`. -/
theorem satAffine_def (lo hi slope intercept ξ : ℝ) :
    satAffine lo hi slope intercept ξ = max lo (min hi (slope * ξ + intercept)) :=
  (rfl)

/-- When $\mathrm{lo} \le \mathrm{hi}$, `satAffine lo hi slope intercept ξ` always lies in
$[\mathrm{lo}, \mathrm{hi}]$. -/
theorem satAffine_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (slope intercept ξ : ℝ) :
    satAffine lo hi slope intercept ξ ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Whenever the affine value `slope * ξ + intercept` lies in $[\mathrm{lo}, \mathrm{hi}]$,
`satAffine` coincides with `slope * ξ + intercept`. -/
theorem satAffine_eq_of_mem_Icc {lo hi slope intercept ξ : ℝ}
    (h : slope * ξ + intercept ∈ Set.Icc lo hi) :
    satAffine lo hi slope intercept ξ = slope * ξ + intercept := by
  rw [satAffine_def, min_eq_right h.2, max_eq_right h.1]

/-- Nonexpansiveness of clamping `max lo (min hi ·)` on $\mathbb{R}$. -/
private lemma abs_max_min_sub_le (lo hi u v : ℝ) :
    |max lo (min hi u) - max lo (min hi v)| ≤ |u - v| := by
  have hmin : |min hi u - min hi v| ≤ |u - v| := by
    have h1 := le_abs_self (u - v); have h2 := neg_le_abs (u - v); rw [abs_le]
    rcases le_total hi u with hiu | hui <;> rcases le_total hi v with hiv | hvi
    · rw [min_eq_left hiu, min_eq_left hiv]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left hiu, min_eq_right hvi]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hui, min_eq_left hiv]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right hui, min_eq_right hvi]; exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ hmin
  set a := min hi u; set b := min hi v
  have h1 := le_abs_self (a - b); have h2 := neg_le_abs (a - b); rw [abs_le]
  rcases le_total lo a with hloa | halo <;> rcases le_total lo b with hlob | hblo
  · rw [max_eq_right hloa, max_eq_right hlob]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_right hloa, max_eq_left hblo]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left halo, max_eq_right hlob]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left halo, max_eq_left hblo]; exact ⟨by linarith, by linarith⟩

/-- `satAffine lo hi slope intercept` is globally Lipschitz on $\mathbb{R}$ with constant
`Real.toNNReal |slope|`. -/
theorem lipschitzWith_satAffine (lo hi slope intercept : ℝ) :
    LipschitzWith (Real.toNNReal |slope|) (satAffine lo hi slope intercept) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  simp only [Real.dist_eq, satAffine_def]
  calc
    |max lo (min hi (slope * ξ₁ + intercept)) - max lo (min hi (slope * ξ₂ + intercept))|
        ≤ |(slope * ξ₁ + intercept) - (slope * ξ₂ + intercept)| :=
      abs_max_min_sub_le lo hi _ _
    _ = |slope| * |ξ₁ - ξ₂| := by
      rw [show (slope * ξ₁ + intercept) - (slope * ξ₂ + intercept) = slope * (ξ₁ - ξ₂) by ring,
        abs_mul]
    _ = (Real.toNNReal |slope| : ℝ) * |ξ₁ - ξ₂| := by
      rw [Real.coe_toNNReal _ (abs_nonneg _)]

/-- `satAffine lo hi slope intercept` is monotone when `0 ≤ slope`. -/
theorem monotone_satAffine {lo hi slope intercept : ℝ} (h : 0 ≤ slope) :
    Monotone (satAffine lo hi slope intercept) := by
  intro ξ₁ ξ₂ hle
  rw [satAffine_def, satAffine_def]
  exact max_le_max_left lo (min_le_min_left hi (by linarith [mul_le_mul_of_nonneg_left hle h]))

/-- `satAffine lo hi slope intercept` is antitone when `slope ≤ 0`. -/
theorem antitone_satAffine {lo hi slope intercept : ℝ} (h : slope ≤ 0) :
    Antitone (satAffine lo hi slope intercept) := by
  intro ξ₁ ξ₂ hle
  rw [satAffine_def, satAffine_def]
  exact max_le_max_left lo (min_le_min_left hi (by linarith [mul_le_mul_of_nonpos_left hle h]))

/-- Around any interior point $\xi_0$ where $\mathrm{slope} \cdot \xi_0 + \mathrm{intercept} \in
(\mathrm{lo}, \mathrm{hi})$, `satAffine` coincides locally with the unsaturated affine map. -/
theorem eventuallyEq_satAffine_of_mem_Ioo {lo hi slope intercept ξ₀ : ℝ}
    (h : slope * ξ₀ + intercept ∈ Set.Ioo lo hi) :
    satAffine lo hi slope intercept =ᶠ[𝓝 ξ₀] fun ξ ↦ slope * ξ + intercept := by
  have hcont : ContinuousAt (fun ξ : ℝ ↦ slope * ξ + intercept) ξ₀ :=
    (continuousAt_const.mul continuousAt_id).add continuousAt_const
  filter_upwards [hcont.eventually (Ioo_mem_nhds h.1 h.2)] with ξ hξ
  exact satAffine_eq_of_mem_Icc ⟨hξ.1.le, hξ.2.le⟩

/-- Derivative magnitude bound for a composition `x ↦ satAffine lo hi slope intercept (g x)` at any
point where both the composition and `g` are differentiable. -/
private lemma abs_deriv_comp_satAffine_le {lo hi slope intercept x dg : ℝ} {g : ℝ → ℝ}
    (hg : HasDerivAt g dg x)
    (hdiff : DifferentiableAt ℝ (fun y ↦ satAffine lo hi slope intercept (g y)) x) :
    |deriv (fun y ↦ satAffine lo hi slope intercept (g y)) x| ≤ |slope| * |dg| := by
  set h : ℝ → ℝ := fun y ↦ satAffine lo hi slope intercept (g y)
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  have hlim_h : Tendsto (fun t : ℝ ↦ |t⁻¹ • (h (x + t) - h x)|) (𝓝[>] 0) (𝓝 |deriv h x|) :=
    continuous_abs.continuousAt.tendsto.comp hdiff.hasDerivAt.tendsto_slope_zero_right
  have hlim_g : Tendsto (fun t : ℝ ↦ |slope| * |t⁻¹ • (g (x + t) - g x)|) (𝓝[>] 0)
      (𝓝 (|slope| * |dg|)) :=
    (continuous_abs.continuousAt.tendsto.comp hg.tendsto_slope_zero_right).const_mul |slope|
  refine le_of_tendsto_of_tendsto hlim_h hlim_g ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht]
  have hlip := (lipschitzWith_satAffine lo hi slope intercept).dist_le_mul (g (x + t)) (g x)
  simp only [Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg slope)] at hlip
  calc
    t⁻¹ * |h (x + t) - h x| ≤ t⁻¹ * (|slope| * |g (x + t) - g x|) :=
      mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
    _ = |slope| * (t⁻¹ * |g (x + t) - g x|) := by ring

/-- Wiener frequency-modulation feedback law
$\Phi(x) = \bar{\Phi}(\varphi(x)) = \mathrm{satAffine}(\Phi_1, \Phi_2, k_2, k_1, \varphi(x))$. -/
noncomputable def wienerFreqMod (E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ x : ℝ) : ℝ :=
  satAffine Φ₁ Φ₂ k₂ k₁ (pdEffect E0 Emax EC50 x)

/-- Definitional unfolding of `wienerFreqMod`. -/
theorem wienerFreqMod_def (E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ x : ℝ) :
    wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ x =
      satAffine Φ₁ Φ₂ k₂ k₁ (pdEffect E0 Emax EC50 x) :=
  (rfl)

/-- Wiener amplitude-modulation feedback law
$F(x) = \bar{F}(\varphi(x)) = \mathrm{satAffine}(F_1, F_2, k_4, k_3, \varphi(x))$. -/
noncomputable def wienerAmpMod (E0 Emax EC50 F₁ F₂ k₃ k₄ x : ℝ) : ℝ :=
  satAffine F₁ F₂ k₄ k₃ (pdEffect E0 Emax EC50 x)

/-- Definitional unfolding of `wienerAmpMod`. -/
theorem wienerAmpMod_def (E0 Emax EC50 F₁ F₂ k₃ k₄ x : ℝ) :
    wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄ x =
      satAffine F₁ F₂ k₄ k₃ (pdEffect E0 Emax EC50 x) :=
  (rfl)

/-- Global range enclosure $\Phi(x) \in [\Phi_1, \Phi_2]$ for `wienerFreqMod` when
$\Phi_1 \le \Phi_2$. -/
theorem wienerFreqMod_mem_Icc (E0 Emax EC50 : ℝ) {Φ₁ Φ₂ : ℝ} (hΦ : Φ₁ ≤ Φ₂) (k₁ k₂ x : ℝ) :
    wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ x ∈ Set.Icc Φ₁ Φ₂ :=
  satAffine_mem_Icc hΦ k₂ k₁ _

/-- Global range enclosure $F(x) \in [F_1, F_2]$ for `wienerAmpMod` when $F_1 \le F_2$. -/
theorem wienerAmpMod_mem_Icc (E0 Emax EC50 : ℝ) {F₁ F₂ : ℝ} (hF : F₁ ≤ F₂) (k₃ k₄ x : ℝ) :
    wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄ x ∈ Set.Icc F₁ F₂ :=
  satAffine_mem_Icc hF k₄ k₃ _

/-- When $E_{C50} > 0$, `wienerFreqMod` is locally Lipschitz on $[0, \infty)$. -/
theorem locallyLipschitzOn_wienerFreqMod (E0 Emax : ℝ) {EC50 : ℝ} (hEC50 : 0 < EC50)
    (Φ₁ Φ₂ k₁ k₂ : ℝ) :
    LocallyLipschitzOn (Set.Ici 0) (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂) := by
  have hlip : LipschitzOnWith
      (Real.toNNReal |k₂| * Real.toNNReal (|Emax| / EC50))
      (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂) (Set.Ici 0) :=
    (lipschitzWith_satAffine Φ₁ Φ₂ k₂ k₁).comp_lipschitzOnWith
      (lipschitzOnWith_abs_pdEffect E0 Emax hEC50)
  exact fun _ _ ↦ ⟨_, Set.Ici 0, self_mem_nhdsWithin, hlip⟩

/-- When $E_{C50} > 0$, `wienerAmpMod` is locally Lipschitz on $[0, \infty)$. -/
theorem locallyLipschitzOn_wienerAmpMod (E0 Emax : ℝ) {EC50 : ℝ} (hEC50 : 0 < EC50)
    (F₁ F₂ k₃ k₄ : ℝ) :
    LocallyLipschitzOn (Set.Ici 0) (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄) := by
  have hlip : LipschitzOnWith
      (Real.toNNReal |k₄| * Real.toNNReal (|Emax| / EC50))
      (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄) (Set.Ici 0) :=
    (lipschitzWith_satAffine F₁ F₂ k₄ k₃).comp_lipschitzOnWith
      (lipschitzOnWith_abs_pdEffect E0 Emax hEC50)
  exact fun _ _ ↦ ⟨_, Set.Ici 0, self_mem_nhdsWithin, hlip⟩

/-- Negative-feedback monotonicity of `wienerFreqMod`: when $E_{\max} \ge 0$, $E_{C50} > 0$, and
$k_2 \le 0$, $\Phi = \bar{\Phi} \circ \varphi$ is non-decreasing on $[0, \infty)$. -/
theorem monotoneOn_wienerFreqMod (E0 : ℝ) {Emax EC50 : ℝ} (hEmax : 0 ≤ Emax) (hEC50 : 0 < EC50)
    (Φ₁ Φ₂ k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≤ 0) :
    MonotoneOn (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  exact antitone_satAffine hk₂ (antitoneOn_pdEffect E0 hEmax hEC50 hx₁ hx₂ hle)

/-- Negative-feedback antitonicity of `wienerAmpMod`: when $E_{\max} \ge 0$, $E_{C50} > 0$, and
$k_4 \ge 0$, $F = \bar{F} \circ \varphi$ is non-increasing on $[0, \infty)$. -/
theorem antitoneOn_wienerAmpMod (E0 : ℝ) {Emax EC50 : ℝ} (hEmax : 0 ≤ Emax) (hEC50 : 0 < EC50)
    (F₁ F₂ k₃ : ℝ) {k₄ : ℝ} (hk₄ : 0 ≤ k₄) :
    AntitoneOn (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  exact monotone_satAffine hk₄ (antitoneOn_pdEffect E0 hEmax hEC50 hx₁ hx₂ hle)

/-- Local unsaturated agreement of `wienerFreqMod` around $x_*$ when
$k_2 \varphi(x_*) + k_1 \in (\Phi_1, \Phi_2)$ and $E_{C50} + x_* \neq 0$. -/
private lemma eventuallyEq_wienerFreqMod_of_mem_Ioo {E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₂ * pdEffect E0 Emax EC50 xStar + k₁ ∈ Set.Ioo Φ₁ Φ₂) :
    wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ =ᶠ[𝓝 xStar]
      fun x ↦ k₂ * pdEffect E0 Emax EC50 x + k₁ :=
  (hasDerivAt_pdEffect hden).continuousAt.tendsto.eventually
    (eventuallyEq_satAffine_of_mem_Ioo hunsat)

/-- Local unsaturated agreement of `wienerAmpMod` around $x_*$ when
$k_4 \varphi(x_*) + k_3 \in (F_1, F_2)$ and $E_{C50} + x_* \neq 0$. -/
private lemma eventuallyEq_wienerAmpMod_of_mem_Ioo {E0 Emax EC50 F₁ F₂ k₃ k₄ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₄ * pdEffect E0 Emax EC50 xStar + k₃ ∈ Set.Ioo F₁ F₂) :
    wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄ =ᶠ[𝓝 xStar]
      fun x ↦ k₄ * pdEffect E0 Emax EC50 x + k₃ :=
  (hasDerivAt_pdEffect hden).continuousAt.tendsto.eventually
    (eventuallyEq_satAffine_of_mem_Ioo hunsat)

/-- Unsaturated chain-rule `HasDerivAt` formula $\Phi'(x_*) = k_2 \varphi'(x_*)$ for
`wienerFreqMod`. -/
theorem hasDerivAt_wienerFreqMod_of_mem_Ioo {E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₂ * pdEffect E0 Emax EC50 xStar + k₁ ∈ Set.Ioo Φ₁ Φ₂) :
    HasDerivAt (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂)
      (k₂ * deriv (pdEffect E0 Emax EC50) xStar) xStar := by
  have hd : HasDerivAt (fun x ↦ k₂ * pdEffect E0 Emax EC50 x + k₁)
      (k₂ * deriv (pdEffect E0 Emax EC50) xStar) xStar := by
    rw [deriv_pdEffect hden]
    exact ((hasDerivAt_pdEffect hden).const_mul k₂).add_const k₁
  exact hd.congr_of_eventuallyEq (eventuallyEq_wienerFreqMod_of_mem_Ioo hden hunsat)

/-- Unsaturated chain-rule derivative formula $\Phi'(x_*) = k_2 \varphi'(x_*)$ for
`wienerFreqMod`. -/
theorem deriv_wienerFreqMod_of_mem_Ioo {E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₂ * pdEffect E0 Emax EC50 xStar + k₁ ∈ Set.Ioo Φ₁ Φ₂) :
    deriv (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂) xStar =
      k₂ * deriv (pdEffect E0 Emax EC50) xStar :=
  (hasDerivAt_wienerFreqMod_of_mem_Ioo hden hunsat).deriv

/-- Unsaturated chain-rule `HasDerivAt` formula $F'(x_*) = k_4 \varphi'(x_*)$ for
`wienerAmpMod`. -/
theorem hasDerivAt_wienerAmpMod_of_mem_Ioo {E0 Emax EC50 F₁ F₂ k₃ k₄ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₄ * pdEffect E0 Emax EC50 xStar + k₃ ∈ Set.Ioo F₁ F₂) :
    HasDerivAt (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄)
      (k₄ * deriv (pdEffect E0 Emax EC50) xStar) xStar := by
  have hd : HasDerivAt (fun x ↦ k₄ * pdEffect E0 Emax EC50 x + k₃)
      (k₄ * deriv (pdEffect E0 Emax EC50) xStar) xStar := by
    rw [deriv_pdEffect hden]
    exact ((hasDerivAt_pdEffect hden).const_mul k₄).add_const k₃
  exact hd.congr_of_eventuallyEq (eventuallyEq_wienerAmpMod_of_mem_Ioo hden hunsat)

/-- Unsaturated chain-rule derivative formula $F'(x_*) = k_4 \varphi'(x_*)$ for `wienerAmpMod`. -/
theorem deriv_wienerAmpMod_of_mem_Ioo {E0 Emax EC50 F₁ F₂ k₃ k₄ xStar : ℝ}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₄ * pdEffect E0 Emax EC50 xStar + k₃ ∈ Set.Ioo F₁ F₂) :
    deriv (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄) xStar =
      k₄ * deriv (pdEffect E0 Emax EC50) xStar :=
  (hasDerivAt_wienerAmpMod_of_mem_Ioo hden hunsat).deriv

/-- Unsaturated smoothness (`ContDiffAt ℝ n`, including $n = 2$) of `wienerFreqMod` at $x_*$. -/
theorem contDiffAt_wienerFreqMod_of_mem_Ioo {E0 Emax EC50 Φ₁ Φ₂ k₁ k₂ xStar : ℝ} {n : ℕ∞ω}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₂ * pdEffect E0 Emax EC50 xStar + k₁ ∈ Set.Ioo Φ₁ Φ₂) :
    ContDiffAt ℝ n (wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂) xStar :=
  ((contDiffAt_const.mul (contDiffAt_pdEffect hden)).add contDiffAt_const).congr_of_eventuallyEq
    (eventuallyEq_wienerFreqMod_of_mem_Ioo hden hunsat)

/-- Unsaturated smoothness (`ContDiffAt ℝ n`, including $n = 2$) of `wienerAmpMod` at $x_*$. -/
theorem contDiffAt_wienerAmpMod_of_mem_Ioo {E0 Emax EC50 F₁ F₂ k₃ k₄ xStar : ℝ} {n : ℕ∞ω}
    (hden : EC50 + xStar ≠ 0)
    (hunsat : k₄ * pdEffect E0 Emax EC50 xStar + k₃ ∈ Set.Ioo F₁ F₂) :
    ContDiffAt ℝ n (wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄) xStar :=
  ((contDiffAt_const.mul (contDiffAt_pdEffect hden)).add contDiffAt_const).congr_of_eventuallyEq
    (eventuallyEq_wienerAmpMod_of_mem_Ioo hden hunsat)

/-- Synthesized frequency-modulation slope gain
$k_2 = \frac{\Phi'(x_{\min}^*)}{\varphi'(x_{\min}^*)} =
-\frac{s_\Phi (E_{C50} + x_{\min}^*)^2}{E_{\max} E_{C50}}$. -/
noncomputable def designGainK2 (Emax EC50 xMin sPhi : ℝ) : ℝ :=
  -sPhi * (EC50 + xMin) ^ 2 / (Emax * EC50)

/-- Definitional unfolding of `designGainK2`. -/
theorem designGainK2_def (Emax EC50 xMin sPhi : ℝ) :
    designGainK2 Emax EC50 xMin sPhi = -sPhi * (EC50 + xMin) ^ 2 / (Emax * EC50) :=
  (rfl)

/-- Synthesized amplitude-modulation slope gain
$k_4 = \frac{-1 - a (x_{\min}^* + \lambda) s_\Phi}{\varphi'(x_{\min}^*)} =
\frac{(1 + a (x_{\min}^* + \lambda) s_\Phi) (E_{C50} + x_{\min}^*)^2}{E_{\max} E_{C50}}$ solving the
flatness equation $(k_4 + a (x_{\min}^* + \lambda) k_2) \varphi'(x_{\min}^*) = -1$. -/
noncomputable def designGainK4 (a Emax EC50 xMin xMax sPhi : ℝ) : ℝ :=
  (1 + a * (xMin + corridorWeight xMin xMax) * sPhi) * (EC50 + xMin) ^ 2 / (Emax * EC50)

/-- Definitional unfolding of `designGainK4`. -/
theorem designGainK4_def (a Emax EC50 xMin xMax sPhi : ℝ) :
    designGainK4 a Emax EC50 xMin xMax sPhi =
      (1 + a * (xMin + corridorWeight xMin xMax) * sPhi) * (EC50 + xMin) ^ 2 / (Emax * EC50) :=
  (rfl)

/-- Synthesized frequency-modulation intercept $k_1 = T - k_2 \varphi(x_{\min}^*)$ enforcing
$\Phi(x_{\min}^*) = T$. -/
noncomputable def designGainK1 (a E0 Emax EC50 xMin xMax sPhi : ℝ) : ℝ :=
  corridorPeriod a xMin xMax - designGainK2 Emax EC50 xMin sPhi * pdEffect E0 Emax EC50 xMin

/-- Definitional unfolding of `designGainK1`. -/
theorem designGainK1_def (a E0 Emax EC50 xMin xMax sPhi : ℝ) :
    designGainK1 a E0 Emax EC50 xMin xMax sPhi =
      corridorPeriod a xMin xMax - designGainK2 Emax EC50 xMin sPhi * pdEffect E0 Emax EC50 xMin :=
  (rfl)

/-- Synthesized amplitude-modulation intercept $k_3 = \lambda - k_4 \varphi(x_{\min}^*)$ enforcing
$F(x_{\min}^*) = \lambda$. -/
noncomputable def designGainK3 (a E0 Emax EC50 xMin xMax sPhi : ℝ) : ℝ :=
  corridorWeight xMin xMax - designGainK4 a Emax EC50 xMin xMax sPhi * pdEffect E0 Emax EC50 xMin

/-- Definitional unfolding of `designGainK3`. -/
theorem designGainK3_def (a E0 Emax EC50 xMin xMax sPhi : ℝ) :
    designGainK3 a E0 Emax EC50 xMin xMax sPhi =
      corridorWeight xMin xMax -
        designGainK4 a Emax EC50 xMin xMax sPhi * pdEffect E0 Emax EC50 xMin :=
  (rfl)

/-- Symbolic Wiener corridor-controller synthesis theorem: for any stable plant rate $a < 0$,
inhibitory PD parameters $E_{\max} > 0$, $E_{C50} > 0$, target corridor $0 < x_{\min}^* <
x_{\max}^*$, saturation brackets $\Phi_1 < T < \Phi_2$ ($\Phi_1 > 0$) and $F_1 < \lambda < F_2$
($F_1 > 0$), and target frequency slope $s_\Phi \in \mathbb{R}$, the synthesized Wiener modulation
functions $\Phi$ and $F$ satisfy:
1. the algebraic gain equations $(k_4 + a (x_{\min}^* + \lambda) k_2) \varphi'(x_{\min}^*) = -1$,
   $k_2 \varphi(x_{\min}^*) + k_1 = T$, and $k_4 \varphi(x_{\min}^*) + k_3 = \lambda$;
2. global range bounds $\Phi(x) \in [\Phi_1, \Phi_2]$, $F(x) \in [F_1, F_2]$, and local Lipschitz
   regularity on $[0, \infty)$;
3. fixed-point and corridor-spanning $1$-cycle interpolation $Q(x_{\min}^*) = x_{\min}^*$ and
   `IsCorridorSpanning a xMin xMax (Φ xMin) (F xMin)`;
4. exact flatness $Q'(x_{\min}^*) = 0$ and $\Phi'(x_{\min}^*) = s_\Phi$;
5. a local quadratic Taylor remainder bound $|Q(x) - Q(x_{\min}^*)| \le \alpha (x - x_{\min}^*)^2$
   on $[x_{\min}^* - \delta, x_{\min}^* + \delta]$ ($\delta, \alpha > 0$) guaranteeing local
   super-exponential convergence;
6. whenever $0 \le s_\Phi \le \Phi'_*$, negative-feedback monotonicity (`MonotoneOn Φ (Ici 0)` and
   `AntitoneOn F (Ici 0)`) and global uniqueness of $x_{\min}^*$ among nonnegative fixed points of
   `returnMap`. -/
theorem wiener_corridor_controller_synthesis {a E0 Emax EC50 xMin xMax Φ₁ Φ₂ F₁ F₂ : ℝ}
    (ha : a < 0) (hEmax : 0 < Emax) (hEC50 : 0 < EC50)
    (hxMin : 0 < xMin) (hcorr : xMin < xMax)
    (hΦ₁ : 0 < Φ₁) (hT_lo : Φ₁ < corridorPeriod a xMin xMax)
    (hT_hi : corridorPeriod a xMin xMax < Φ₂)
    (hF₁ : 0 < F₁) (hlam_lo : F₁ < corridorWeight xMin xMax)
    (hlam_hi : corridorWeight xMin xMax < F₂)
    (sPhi : ℝ) :
    let k₁ := designGainK1 a E0 Emax EC50 xMin xMax sPhi
    let k₂ := designGainK2 Emax EC50 xMin sPhi
    let k₃ := designGainK3 a E0 Emax EC50 xMin xMax sPhi
    let k₄ := designGainK4 a Emax EC50 xMin xMax sPhi
    let Φ := wienerFreqMod E0 Emax EC50 Φ₁ Φ₂ k₁ k₂
    let F := wienerAmpMod E0 Emax EC50 F₁ F₂ k₃ k₄
    ((k₄ + a * (xMin + corridorWeight xMin xMax) * k₂) *
        deriv (pdEffect E0 Emax EC50) xMin = -1 ∧
      k₂ * pdEffect E0 Emax EC50 xMin + k₁ = corridorPeriod a xMin xMax ∧
      k₄ * pdEffect E0 Emax EC50 xMin + k₃ = corridorWeight xMin xMax) ∧
    ((∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂) ∧
      (∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧
      LocallyLipschitzOn (Set.Ici 0) F) ∧
    (returnMap a Φ F xMin = xMin ∧
      IsCorridorSpanning a xMin xMax (Φ xMin) (F xMin)) ∧
    (deriv Φ xMin = sPhi ∧ deriv (returnMap a Φ F) xMin = 0) ∧
    (∃ δ > 0, ∃ α > 0, ∀ x ∈ Set.Icc (xMin - δ) (xMin + δ),
      |returnMap a Φ F x - returnMap a Φ F xMin| ≤ α * (x - xMin) ^ 2) ∧
    (0 ≤ sPhi → sPhi ≤ criticalFreqSlope a xMin (corridorWeight xMin xMax) →
      MonotoneOn Φ (Set.Ici 0) ∧ AntitoneOn F (Set.Ici 0) ∧
        ∀ y ≥ 0, returnMap a Φ F y = y → y = xMin) := by
  intro k₁ k₂ k₃ k₄ Φ F
  have hden_pos : 0 < EC50 + xMin := by linarith
  have hden : EC50 + xMin ≠ 0 := hden_pos.ne'
  have hprod : Emax * EC50 ≠ 0 := (mul_pos hEmax hEC50).ne'
  have hsq : (EC50 + xMin) ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
  have hk₂_mul : k₂ * deriv (pdEffect E0 Emax EC50) xMin = sPhi := by
    dsimp only [k₂]
    rw [designGainK2_def, deriv_pdEffect hden]
    field_simp [hprod, hsq]
  have hk₄_mul : k₄ * deriv (pdEffect E0 Emax EC50) xMin =
      -1 - a * (xMin + corridorWeight xMin xMax) * sPhi := by
    dsimp only [k₄]
    rw [designGainK4_def, deriv_pdEffect hden]
    field_simp [hprod, hsq]
    ring
  have hdead_gain :
      (k₄ + a * (xMin + corridorWeight xMin xMax) * k₂) *
        deriv (pdEffect E0 Emax EC50) xMin = -1 := by
    rw [add_mul, mul_assoc, hk₄_mul, hk₂_mul]
    ring
  have hshift_Φ : k₂ * pdEffect E0 Emax EC50 xMin + k₁ = corridorPeriod a xMin xMax := by
    dsimp only [k₁]; rw [designGainK1_def]; ring
  have hshift_F : k₄ * pdEffect E0 Emax EC50 xMin + k₃ = corridorWeight xMin xMax := by
    dsimp only [k₃]; rw [designGainK3_def]; ring
  have hunsat_Φ : k₂ * pdEffect E0 Emax EC50 xMin + k₁ ∈ Set.Ioo Φ₁ Φ₂ :=
    hshift_Φ ▸ ⟨hT_lo, hT_hi⟩
  have hunsat_F : k₄ * pdEffect E0 Emax EC50 xMin + k₃ ∈ Set.Ioo F₁ F₂ :=
    hshift_F ▸ ⟨hlam_lo, hlam_hi⟩
  have hΦ_xMin : Φ xMin = corridorPeriod a xMin xMax := by
    dsimp only [Φ]
    rw [wienerFreqMod_def, satAffine_eq_of_mem_Icc ⟨hunsat_Φ.1.le, hunsat_Φ.2.le⟩, hshift_Φ]
  have hF_xMin : F xMin = corridorWeight xMin xMax := by
    dsimp only [F]
    rw [wienerAmpMod_def, satAffine_eq_of_mem_Icc ⟨hunsat_F.1.le, hunsat_F.2.le⟩, hshift_F]
  have hfp : returnMap a Φ F xMin = xMin := by
    have hone := oneCycleFixedPt_corridorPeriod_corridorWeight ha hxMin hcorr
    have hret := returnMap_oneCycleFixedPt_eq ha (corridorPeriod_pos ha hxMin hcorr)
      (by rwa [hone] : Φ (oneCycleFixedPt a (corridorPeriod a xMin xMax)
        (corridorWeight xMin xMax)) = corridorPeriod a xMin xMax)
      (by rwa [hone] : F (oneCycleFixedPt a (corridorPeriod a xMin xMax)
        (corridorWeight xMin xMax)) = corridorWeight xMin xMax)
    rwa [hone] at hret
  have hspan : IsCorridorSpanning a xMin xMax (Φ xMin) (F xMin) :=
    (isCorridorSpanning_iff_eq ha hxMin hcorr).mpr ⟨hΦ_xMin, hF_xMin⟩
  have hdΦ : deriv Φ xMin = sPhi := by
    dsimp only [Φ]; rw [deriv_wienerFreqMod_of_mem_Ioo hden hunsat_Φ, hk₂_mul]
  have hdF : deriv F xMin = -1 - a * (xMin + corridorWeight xMin xMax) * sPhi := by
    dsimp only [F]; rw [deriv_wienerAmpMod_of_mem_Ioo hden hunsat_F, hk₄_mul]
  have hflat : deriv (returnMap a Φ F) xMin = 0 := by
    have hΦ_diff : DifferentiableAt ℝ Φ xMin :=
      (hasDerivAt_wienerFreqMod_of_mem_Ioo hden hunsat_Φ).differentiableAt
    have hF_diff : DifferentiableAt ℝ F xMin :=
      (hasDerivAt_wienerAmpMod_of_mem_Ioo hden hunsat_F).differentiableAt
    rw [deriv_returnMap_eq_zero_iff_deadbeat hΦ_diff hF_diff, hdF, hdΦ, hF_xMin]; ring
  have hsq_bound := exists_sq_bound_of_contDiffAt_two_deriv_zero hflat
    (contDiffAt_wienerFreqMod_of_mem_Ioo hden hunsat_Φ)
    (contDiffAt_wienerAmpMod_of_mem_Ioo hden hunsat_F)
  have hΦ_mem : ∀ x ≥ 0, Φ x ∈ Set.Icc Φ₁ Φ₂ :=
    fun x _ ↦ wienerFreqMod_mem_Icc E0 Emax EC50 (hT_lo.trans hT_hi).le k₁ k₂ x
  have hF_mem : ∀ x ≥ 0, F x ∈ Set.Icc F₁ F₂ :=
    fun x _ ↦ wienerAmpMod_mem_Icc E0 Emax EC50 (hlam_lo.trans hlam_hi).le k₃ k₄ x
  refine ⟨⟨hdead_gain, hshift_Φ, hshift_F⟩,
    ⟨hΦ_mem, hF_mem,
      locallyLipschitzOn_wienerFreqMod E0 Emax hEC50 Φ₁ Φ₂ k₁ k₂,
      locallyLipschitzOn_wienerAmpMod E0 Emax hEC50 F₁ F₂ k₃ k₄⟩,
    ⟨hfp, hspan⟩, ⟨hdΦ, hflat⟩, hsq_bound, fun hs0 hs_crit ↦ ?_⟩
  have hk₂_nonpos : k₂ ≤ 0 := by
    dsimp only [k₂]; rw [designGainK2_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (sq_nonneg _)) (mul_pos hEmax hEC50).le
  have hk₄_nonneg : 0 ≤ k₄ := by
    have ha_sum_neg : a * (xMin + corridorWeight xMin xMax) < 0 :=
      mul_neg_of_neg_of_pos ha (add_pos hxMin (corridorWeight_pos hcorr))
    have h1 := mul_le_mul_of_nonpos_left hs_crit ha_sum_neg.le
    rw [criticalFreqSlope_def, mul_div_cancel₀ _ ha_sum_neg.ne] at h1
    dsimp only [k₄]; rw [designGainK4_def]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_pos hEmax hEC50).le
  have hΦ_mono := monotoneOn_wienerFreqMod E0 hEmax.le hEC50 Φ₁ Φ₂ k₁ hk₂_nonpos
  have hF_anti := antitoneOn_wienerAmpMod E0 hEmax.le hEC50 F₁ F₂ k₃ hk₄_nonneg
  have hstrict := strictMonoOn_sub_returnMap ha
    (fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ_mem x hx).1)
    (fun x hx ↦ lt_of_lt_of_le hF₁ (hF_mem x hx).1) hΦ_mono hF_anti
  refine ⟨hΦ_mono, hF_anti, fun y hy0 hyfp ↦ hstrict.injOn hy0 hxMin.le ?_⟩
  simp only [hyfp, hfp, sub_self]

/-! ### 5. Paracetamol IV dosing benchmark, joint non-vacuity, and source discrepancy witnesses -/

/-- First-order paracetamol elimination rate $a = -k = -0.28\;\mathrm{h}^{-1}$. -/
noncomputable def paracetamolRate : ℝ := -(28 / 100)

/-- Definitional unfolding of `paracetamolRate`. -/
theorem paracetamolRate_def : paracetamolRate = -(28 / 100) := (rfl)

/-- Baseline VAS pain score $E_0 = 10$. -/
noncomputable def paracetamolE0 : ℝ := 10

/-- Definitional unfolding of `paracetamolE0`. -/
theorem paracetamolE0_def : paracetamolE0 = 10 := (rfl)

/-- Maximum analgesic VAS reduction $E_{\max} = 5.17$. -/
noncomputable def paracetamolEmax : ℝ := 517 / 100

/-- Definitional unfolding of `paracetamolEmax`. -/
theorem paracetamolEmax_def : paracetamolEmax = 517 / 100 := (rfl)

/-- Half-maximal effective paracetamol concentration $E_{C50} = 9.98\;\mathrm{mg/L}$. -/
noncomputable def paracetamolEC50 : ℝ := 998 / 100

/-- Definitional unfolding of `paracetamolEC50`. -/
theorem paracetamolEC50_def : paracetamolEC50 = 998 / 100 := (rfl)

/-- Lower therapeutic paracetamol concentration bound $x_{\min}^* = 10\;\mathrm{mg/L}$. -/
noncomputable def paracetamolXMin : ℝ := 10

/-- Definitional unfolding of `paracetamolXMin`. -/
theorem paracetamolXMin_def : paracetamolXMin = 10 := (rfl)

/-- Upper therapeutic paracetamol concentration bound $x_{\max}^* = 20\;\mathrm{mg/L}$. -/
noncomputable def paracetamolXMax : ℝ := 20

/-- Definitional unfolding of `paracetamolXMax`. -/
theorem paracetamolXMax_def : paracetamolXMax = 20 := (rfl)

/-- Minimum admissible inter-dose interval $\Phi_1 = 1\;\mathrm{h}$. -/
noncomputable def paracetamolPhi1 : ℝ := 1

/-- Definitional unfolding of `paracetamolPhi1`. -/
theorem paracetamolPhi1_def : paracetamolPhi1 = 1 := (rfl)

/-- Maximum admissible inter-dose interval $\Phi_2 = 8\;\mathrm{h}$. -/
noncomputable def paracetamolPhi2 : ℝ := 8

/-- Definitional unfolding of `paracetamolPhi2`. -/
theorem paracetamolPhi2_def : paracetamolPhi2 = 8 := (rfl)

/-- Minimum admissible bolus concentration increment $F_1 = \frac{200}{42}\;\mathrm{mg/L}$
($200\;\mathrm{mg}$ in distribution volume $V_d = 42\;\mathrm{L}$). -/
noncomputable def paracetamolF1 : ℝ := 200 / 42

/-- Definitional unfolding of `paracetamolF1`. -/
theorem paracetamolF1_def : paracetamolF1 = 200 / 42 := (rfl)

/-- Maximum admissible bolus concentration increment $F_2 = \frac{2000}{42}\;\mathrm{mg/L}$
($2000\;\mathrm{mg}$ in distribution volume $V_d = 42\;\mathrm{L}$). -/
noncomputable def paracetamolF2 : ℝ := 2000 / 42

/-- Definitional unfolding of `paracetamolF2`. -/
theorem paracetamolF2_def : paracetamolF2 = 2000 / 42 := (rfl)

/-- Tight enclosure $T \in (2.4755, 2.4756)$ for the paracetamol $1$-cycle period
`corridorPeriod paracetamolRate 10 20`. -/
theorem corridorPeriod_paracetamol_bounds :
    24755 / 10000 < corridorPeriod paracetamolRate 10 20 ∧
      corridorPeriod paracetamolRate 10 20 < 24756 / 10000 := by
  rw [corridorPeriod_def, paracetamolRate_def]
  have hlog : Real.log 10 - Real.log 20 = -Real.log 2 := by
    rw [show (20 : ℝ) = 2 * 10 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [hlog]
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Admissibility `corridorPeriod paracetamolRate 10 20 ∈ (1, 8)` of the paracetamol $1$-cycle
period. -/
theorem corridorPeriod_paracetamol_mem_Ioo :
    corridorPeriod paracetamolRate 10 20 ∈ Set.Ioo (1 : ℝ) 8 :=
  ⟨by linarith [corridorPeriod_paracetamol_bounds.1],
    by linarith [corridorPeriod_paracetamol_bounds.2]⟩

@[simp, grind =]
theorem corridorWeight_paracetamol_eq :
    corridorWeight (10 : ℝ) 20 = 10 := by
  rw [corridorWeight_def]; norm_num

@[simp, grind =]
theorem criticalFreqSlope_paracetamol_eq :
    criticalFreqSlope paracetamolRate 10 10 = 5 / 28 := by
  rw [criticalFreqSlope_def, paracetamolRate_def]; norm_num

/-- Synthesized Wiener frequency-modulation function for the paracetamol benchmark as a function of
the target frequency slope $s_\Phi = \Phi'(10)$. -/
noncomputable def paracetamolFreqMod (sPhi x : ℝ) : ℝ :=
  wienerFreqMod paracetamolE0 paracetamolEmax paracetamolEC50
    paracetamolPhi1 paracetamolPhi2
    (designGainK1 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolXMin paracetamolXMax sPhi)
    (designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin sPhi) x

/-- Definitional unfolding of `paracetamolFreqMod`. -/
theorem paracetamolFreqMod_def (sPhi x : ℝ) :
    paracetamolFreqMod sPhi x =
      wienerFreqMod paracetamolE0 paracetamolEmax paracetamolEC50
        paracetamolPhi1 paracetamolPhi2
        (designGainK1 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax sPhi)
        (designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin sPhi) x :=
  (rfl)

/-- Synthesized Wiener amplitude-modulation function for the paracetamol benchmark as a function of
the target frequency slope $s_\Phi = \Phi'(10)$. -/
noncomputable def paracetamolAmpMod (sPhi x : ℝ) : ℝ :=
  wienerAmpMod paracetamolE0 paracetamolEmax paracetamolEC50
    paracetamolF1 paracetamolF2
    (designGainK3 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolXMin paracetamolXMax sPhi)
    (designGainK4 paracetamolRate paracetamolEmax paracetamolEC50
      paracetamolXMin paracetamolXMax sPhi) x

/-- Definitional unfolding of `paracetamolAmpMod`. -/
theorem paracetamolAmpMod_def (sPhi x : ℝ) :
    paracetamolAmpMod sPhi x =
      wienerAmpMod paracetamolE0 paracetamolEmax paracetamolEC50
        paracetamolF1 paracetamolF2
        (designGainK3 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax sPhi)
        (designGainK4 paracetamolRate paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax sPhi) x :=
  (rfl)

/-- Shared instantiation of `wiener_corridor_controller_synthesis` on the paracetamol parameters. -/
private lemma paracetamol_synthesis_inst (sPhi : ℝ) :
    let Φ := paracetamolFreqMod sPhi
    let F := paracetamolAmpMod sPhi
    (∀ x ≥ 0, Φ x ∈ Set.Icc paracetamolPhi1 paracetamolPhi2) ∧
      (∀ x ≥ 0, F x ∈ Set.Icc paracetamolF1 paracetamolF2) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧
      LocallyLipschitzOn (Set.Ici 0) F ∧
      returnMap paracetamolRate Φ F 10 = 10 ∧
      IsCorridorSpanning paracetamolRate 10 20 (Φ 10) (F 10) ∧
      deriv Φ 10 = sPhi ∧
      deriv (returnMap paracetamolRate Φ F) 10 = 0 ∧
      (∃ δ > 0, ∃ α > 0, ∀ x ∈ Set.Icc (10 - δ) (10 + δ),
        |returnMap paracetamolRate Φ F x - returnMap paracetamolRate Φ F 10| ≤
          α * (x - 10) ^ 2) ∧
      (0 ≤ sPhi → sPhi ≤ 5 / 28 → MonotoneOn Φ (Set.Ici 0) ∧ AntitoneOn F (Set.Ici 0)) := by
  intro Φ F
  have ha : paracetamolRate < 0 := by rw [paracetamolRate_def]; norm_num
  have hEmax : 0 < paracetamolEmax := by rw [paracetamolEmax_def]; norm_num
  have hEC50 : 0 < paracetamolEC50 := by rw [paracetamolEC50_def]; norm_num
  have hxMin : 0 < paracetamolXMin := by rw [paracetamolXMin_def]; norm_num
  have hcorr : paracetamolXMin < paracetamolXMax := by
    rw [paracetamolXMin_def, paracetamolXMax_def]; norm_num
  have hΦ₁ : 0 < paracetamolPhi1 := by rw [paracetamolPhi1_def]; norm_num
  have hT_Ioo := corridorPeriod_paracetamol_mem_Ioo
  rw [← paracetamolXMin_def, ← paracetamolXMax_def, ← paracetamolPhi1_def,
    ← paracetamolPhi2_def] at hT_Ioo
  have hF₁ : 0 < paracetamolF1 := by rw [paracetamolF1_def]; norm_num
  have hlam_lo : paracetamolF1 < corridorWeight paracetamolXMin paracetamolXMax := by
    rw [paracetamolF1_def, paracetamolXMin_def, paracetamolXMax_def, corridorWeight_def]; norm_num
  have hlam_hi : corridorWeight paracetamolXMin paracetamolXMax < paracetamolF2 := by
    rw [paracetamolF2_def, paracetamolXMin_def, paracetamolXMax_def, corridorWeight_def]; norm_num
  obtain ⟨_, ⟨hΦ_mem, hF_mem, hΦ_lip, hF_lip⟩, ⟨hfp, hspan⟩, ⟨hdΦ, hflat⟩, hsq, hneg_fb⟩ :=
    wiener_corridor_controller_synthesis (E0 := paracetamolE0)
      ha hEmax hEC50 hxMin hcorr hΦ₁ hT_Ioo.1 hT_Ioo.2 hF₁ hlam_lo hlam_hi sPhi
  change returnMap paracetamolRate Φ F paracetamolXMin = paracetamolXMin at hfp
  change IsCorridorSpanning paracetamolRate paracetamolXMin paracetamolXMax
    (Φ paracetamolXMin) (F paracetamolXMin) at hspan
  change deriv Φ paracetamolXMin = sPhi at hdΦ
  change deriv (returnMap paracetamolRate Φ F) paracetamolXMin = 0 at hflat
  change ∃ δ > 0, ∃ α > 0, ∀ x ∈ Set.Icc (paracetamolXMin - δ) (paracetamolXMin + δ),
    |returnMap paracetamolRate Φ F x - returnMap paracetamolRate Φ F paracetamolXMin| ≤
      α * (x - paracetamolXMin) ^ 2 at hsq
  rw [paracetamolXMin_def] at hfp hspan hdΦ hflat hsq
  rw [paracetamolXMax_def] at hspan
  refine ⟨hΦ_mem, hF_mem, hΦ_lip, hF_lip, hfp, hspan, hdΦ, hflat, hsq, fun hs0 hs_crit ↦ ?_⟩
  have hs_crit' : sPhi ≤ criticalFreqSlope paracetamolRate paracetamolXMin
      (corridorWeight paracetamolXMin paracetamolXMax) := by
    rwa [paracetamolXMin_def, paracetamolXMax_def, corridorWeight_paracetamol_eq,
      criticalFreqSlope_paracetamol_eq]
  exact ⟨(hneg_fb hs0 hs_crit').1, (hneg_fb hs0 hs_crit').2.1⟩

/-- Upper bound $\mathrm{e}^{-0.28} \le \frac{4}{5}$ via $1 + 0.28 \le \mathrm{e}^{0.28}$. -/
private lemma exp_neg_twentyEight_div_hundred_le :
    Real.exp (-(28 / 100 : ℝ)) ≤ 4 / 5 := by
  have hpos : (5 / 4 : ℝ) ≤ Real.exp (28 / 100) := by
    linarith [Real.add_one_le_exp (28 / 100 : ℝ)]
  rw [Real.exp_neg]
  refine inv_le_of_inv_le₀ (by positivity) ?_
  rwa [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]

/-- Value $F(0) = \frac{32942}{2495}$ of the dual-modulation paracetamol bolus law at $x = 0$. -/
private lemma paracetamolAmpMod_dualMod_zero :
    paracetamolAmpMod (3 / 20) 0 = 32942 / 2495 := by
  have haff0 : designGainK4 paracetamolRate paracetamolEmax paracetamolEC50
        paracetamolXMin paracetamolXMax (3 / 20) *
      pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 0 +
      designGainK3 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
        paracetamolXMin paracetamolXMax (3 / 20) = 32942 / 2495 := by
    rw [designGainK3_def, designGainK4_def, pdEffect_zero, pdEffect_def, paracetamolRate_def,
      paracetamolE0_def, paracetamolEmax_def, paracetamolEC50_def, paracetamolXMin_def,
      paracetamolXMax_def, corridorWeight_def]; norm_num
  rw [paracetamolAmpMod_def, wienerAmpMod_def, satAffine_eq_of_mem_Icc, haff0]
  rw [haff0, paracetamolF1_def, paracetamolF2_def]; constructor <;> norm_num

/-- Lower bound for the inner Jacobian factor on $[3, \infty)$ ($s_\Phi = \frac{3}{20}$). -/
private lemma paracetamol_dualMod_poly_ge {x : ℝ} (hx : 3 ≤ x) :
    -1 ≤ 1 - 4 / 25 * ((999 / 50) / (998 / 100 + x)) ^ 2 -
      (28 / 100) * (x + 32942 / 2495) * (3 / 20 * ((999 / 50) / (998 / 100 + x)) ^ 2) := by
  have hpos_sq : 0 < (998 / 100 + x) ^ 2 := by positivity
  have hpoly : 0 ≤ 2 * (998 / 100 + x) ^ 2 -
      (999 / 50) ^ 2 * (4 / 25 + 21 / 500 * (x + 32942 / 2495)) := by
    set u := x - 3
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    rw [show x = u + 3 by dsimp only [u]; ring]
    nlinarith [sq_nonneg u]
  have hdiv := div_nonneg hpoly hpos_sq.le
  have hid : (2 * (998 / 100 + x) ^ 2 -
      (999 / 50) ^ 2 * (4 / 25 + 21 / 500 * (x + 32942 / 2495))) /
      (998 / 100 + x) ^ 2 =
      2 - 4 / 25 * ((999 / 50) / (998 / 100 + x)) ^ 2 -
      (28 / 100) * (x + 32942 / 2495) * (3 / 20 * ((999 / 50) / (998 / 100 + x)) ^ 2) := by
    field_simp [hpos_sq.ne']; ring
  linarith

/-- Almost-everywhere derivative lower bound $Q'(x) \ge -\frac{4}{5}$ on $[0, \infty)$ for the
dual-modulation paracetamol Wiener controller at $s_\Phi = \frac{3}{20}$. -/
private lemma ae_deriv_returnMap_paracetamol_dualMod_ge :
    ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x →
      -(4 / 5 : ℝ) ≤
        deriv (returnMap paracetamolRate
          (paracetamolFreqMod (3 / 20)) (paracetamolAmpMod (3 / 20))) x := by
  set Φ := paracetamolFreqMod (3 / 20); set F := paracetamolAmpMod (3 / 20)
  set k₁ := designGainK1 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
    paracetamolXMin paracetamolXMax (3 / 20)
  set k₂ := designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin (3 / 20)
  set k₃ := designGainK3 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
    paracetamolXMin paracetamolXMax (3 / 20)
  set k₄ := designGainK4 paracetamolRate paracetamolEmax paracetamolEC50
    paracetamolXMin paracetamolXMax (3 / 20)
  set φ := pdEffect paracetamolE0 paracetamolEmax paracetamolEC50
  have hEC50 : 0 < paracetamolEC50 := by rw [paracetamolEC50_def]; norm_num
  have hEmax : 0 < paracetamolEmax := by rw [paracetamolEmax_def]; norm_num
  have hΦ_lip := locallyLipschitzOn_wienerFreqMod paracetamolE0 paracetamolEmax hEC50
    paracetamolPhi1 paracetamolPhi2 k₁ k₂
  have hF_lip := locallyLipschitzOn_wienerAmpMod paracetamolE0 paracetamolEmax hEC50
    paracetamolF1 paracetamolF2 k₃ k₄
  have hk₂_val : k₂ = -(2994003 / 2579830) := by
    dsimp only [k₂]
    rw [designGainK2_def, paracetamolEmax_def, paracetamolEC50_def, paracetamolXMin_def]; norm_num
  have hk₄_val : k₄ = 7984008 / 6449575 := by
    dsimp only [k₄]
    rw [designGainK4_def, paracetamolRate_def, paracetamolEmax_def, paracetamolEC50_def,
      paracetamolXMin_def, paracetamolXMax_def, corridorWeight_def]; norm_num
  have hΦ_mono := monotoneOn_wienerFreqMod paracetamolE0 hEmax.le hEC50
    paracetamolPhi1 paracetamolPhi2 k₁ (k₂ := k₂) (by linarith [hk₂_val])
  have hF_anti := antitoneOn_wienerAmpMod paracetamolE0 hEmax.le hEC50
    paracetamolF1 paracetamolF2 k₃ (k₄ := k₄) (by linarith [hk₄_val])
  have haff_lt_one : ∀ y ∈ Set.Ioo (0 : ℝ) 3, k₂ * φ y + k₁ < paracetamolPhi1 := by
    intro y hy
    have hφ_ge : φ 3 ≤ φ y := antitoneOn_pdEffect _ hEmax.le hEC50 hy.1.le (by norm_num) hy.2.le
    have hmul_le : k₂ * φ y ≤ k₂ * φ 3 := mul_le_mul_of_nonpos_left hφ_ge (by linarith [hk₂_val])
    have hT_hi := corridorPeriod_paracetamol_bounds.2
    rw [← paracetamolXMin_def, ← paracetamolXMax_def] at hT_hi
    have h3_lt : 24756 / 10000 + k₂ * φ 3 -
        designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin (3 / 20) *
          φ paracetamolXMin < 1 := by
      rw [hk₂_val]; dsimp only [φ]
      rw [designGainK2_def, pdEffect_def, pdEffect_def, paracetamolE0_def, paracetamolEmax_def,
        paracetamolEC50_def, paracetamolXMin_def]; norm_num
    dsimp only [k₁]; rw [designGainK1_def, paracetamolPhi1_def]
    change k₂ * φ y + (corridorPeriod paracetamolRate paracetamolXMin paracetamolXMax -
      designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin (3 / 20) *
        φ paracetamolXMin) < 1
    linarith
  have hae_Φ := (hΦ_lip.mono Set.Ioi_subset_Ici_self).ae_differentiableAt_of_mem
    (μ := MeasureTheory.volume) isOpen_Ioi
  have hae_F := (hF_lip.mono Set.Ioi_subset_Ici_self).ae_differentiableAt_of_mem
    (μ := MeasureTheory.volume) isOpen_Ioi
  have hae_ne0 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (0 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hae_Φ, hae_F, hae_ne0] with x hdΦ_at hdF_at hne0 hx0
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 hne0.symm
  have hdΦ : DifferentiableAt ℝ Φ x := hdΦ_at hx_pos
  have hdF : DifferentiableAt ℝ F x := hdF_at hx_pos
  have hφ_da := hasDerivAt_pdEffect (E0 := paracetamolE0) (Emax := paracetamolEmax)
    (add_pos_of_pos_of_nonneg hEC50 hx0).ne'
  have hΦx_mem : Φ x ∈ Set.Icc paracetamolPhi1 paracetamolPhi2 :=
    wienerFreqMod_mem_Icc _ _ _ (by rw [paracetamolPhi1_def, paracetamolPhi2_def]; norm_num) _ _ x
  have hFx_mem : F x ∈ Set.Icc paracetamolF1 paracetamolF2 :=
    wienerAmpMod_mem_Icc _ _ _ (by rw [paracetamolF1_def, paracetamolF2_def]; norm_num) _ _ x
  have hFx_le : F x ≤ 32942 / 2495 := paracetamolAmpMod_dualMod_zero ▸ hF_anti le_rfl hx0 hx0
  have hFx_pos : 0 < F x := lt_of_lt_of_le (by rw [paracetamolF1_def]; norm_num) hFx_mem.1
  have hdF_abs : |deriv F x| ≤ 4 / 25 * ((999 / 50) / (998 / 100 + x)) ^ 2 := by
    have h1 := abs_deriv_comp_satAffine_le (lo := paracetamolF1) (hi := paracetamolF2)
      (slope := k₄) (intercept := k₃) hφ_da hdF
    change |deriv F x| ≤ |k₄| * |-(paracetamolEmax * paracetamolEC50) / (paracetamolEC50 + x) ^ 2|
      at h1
    refine h1.trans_eq ?_
    rw [hk₄_val, paracetamolEmax_def, paracetamolEC50_def,
      abs_of_pos (by norm_num : (0 : ℝ) < 7984008 / 6449575), abs_div, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 517 / 100 * (998 / 100)),
      abs_of_pos (by positivity : (0 : ℝ) < (998 / 100 + x) ^ 2)]
    field_simp; ring
  have hdF_ge : -(4 / 25 * ((999 / 50) / (998 / 100 + x)) ^ 2) ≤ deriv F x :=
    neg_le.mp ((neg_le_abs _).trans hdF_abs)
  have hdΦ_nonneg : 0 ≤ deriv Φ x := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    refine ge_of_tendsto hdΦ.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    exact smul_nonneg (inv_nonneg.mpr ht.le)
      (sub_nonneg.mpr (hΦ_mono hx0 (add_nonneg hx0 ht.le) (le_add_of_nonneg_right ht.le)))
  have hinner_ge : -1 ≤ 1 + (deriv F x + paracetamolRate * (x + F x) * deriv Φ x) := by
    rcases lt_or_ge x 3 with hx_lt3 | hx_ge3
    · have hΦ_const : Φ =ᶠ[𝓝 x] fun _ ↦ paracetamolPhi1 := by
        have hcont_aff : ContinuousAt (fun y ↦ k₂ * φ y + k₁) x :=
          (continuousAt_const.mul hφ_da.continuousAt).add continuousAt_const
        filter_upwards [Ioo_mem_nhds hx_pos hx_lt3,
          hcont_aff.eventually (gt_mem_nhds (haff_lt_one x ⟨hx_pos, hx_lt3⟩))] with y _ hy_lt
        dsimp only [Φ]; rw [paracetamolFreqMod_def, wienerFreqMod_def, satAffine_def]
        have h12 : paracetamolPhi1 ≤ paracetamolPhi2 := by
          rw [paracetamolPhi1_def, paracetamolPhi2_def]; norm_num
        rw [min_eq_right (hy_lt.le.trans h12), max_eq_left hy_lt.le]
      rw [hΦ_const.deriv_eq, deriv_const, mul_zero, add_zero]
      have hr_le : ((999 / 50) / (998 / 100 + x)) ^ 2 ≤ ((999 / 50) / (998 / 100)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)) 2
      linarith
    · have hdΦ_le : deriv Φ x ≤ 3 / 20 * ((999 / 50) / (998 / 100 + x)) ^ 2 := by
        have h1 := abs_deriv_comp_satAffine_le (lo := paracetamolPhi1) (hi := paracetamolPhi2)
          (slope := k₂) (intercept := k₁) hφ_da hdΦ
        change |deriv Φ x| ≤
          |k₂| * |-(paracetamolEmax * paracetamolEC50) / (paracetamolEC50 + x) ^ 2| at h1
        rw [abs_of_nonneg hdΦ_nonneg] at h1
        refine h1.trans_eq ?_
        rw [hk₂_val, paracetamolEmax_def, paracetamolEC50_def, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2994003 / 2579830), abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 517 / 100 * (998 / 100)),
          abs_of_pos (by positivity : (0 : ℝ) < (998 / 100 + x) ^ 2)]
        field_simp; ring
      have hterm_ge : paracetamolRate * (x + F x) * deriv Φ x ≥
          -(28 / 100) * (x + 32942 / 2495) * (3 / 20 * ((999 / 50) / (998 / 100 + x)) ^ 2) := by
        rw [paracetamolRate_def]
        linarith [mul_le_mul (by linarith : x + F x ≤ x + 32942 / 2495) hdΦ_le hdΦ_nonneg
          (by linarith)]
      linarith [paracetamol_dualMod_poly_ge hx_ge3]
  rw [deriv_returnMap_eq_jacobian hdΦ hdF]
  have hfac : Real.exp (paracetamolRate * Φ x) +
      Real.exp (paracetamolRate * Φ x) * (deriv F x + paracetamolRate * (x + F x) * deriv Φ x) =
      Real.exp (paracetamolRate * Φ x) *
        (1 + (deriv F x + paracetamolRate * (x + F x) * deriv Φ x)) := by ring
  rw [hfac]
  have hexp_le : Real.exp (paracetamolRate * Φ x) ≤ 4 / 5 := by
    refine le_trans ?_ exp_neg_twentyEight_div_hundred_le
    rw [Real.exp_le_exp, paracetamolRate_def]
    linarith [show 1 ≤ Φ x by simpa [paracetamolPhi1_def] using hΦx_mem.1]
  rcases le_or_gt 0 (1 + (deriv F x + paracetamolRate * (x + F x) * deriv Φ x)) with hpos | hneg
  · linarith [mul_nonneg (Real.exp_pos (paracetamolRate * Φ x)).le hpos]
  · calc
      -(4 / 5 : ℝ) = (4 / 5) * (-1) := by norm_num
      _ ≤ (4 / 5) * (1 + (deriv F x + paracetamolRate * (x + F x) * deriv Φ x)) :=
        mul_le_mul_of_nonneg_left hinner_ge (by norm_num)
      _ ≤ Real.exp (paracetamolRate * Φ x) *
          (1 + (deriv F x + paracetamolRate * (x + F x) * deriv Φ x)) :=
        mul_le_mul_of_nonpos_right hexp_le hneg.le

/-- Joint intended-domain non-vacuity theorem on the intravenous paracetamol Wiener controller at
$s_\Phi = \frac{3}{20} \in (0, \frac{5}{28})$: on a single concrete dual-modulation controller
($\Phi(0) \neq \Phi(10)$ and $F(0) \neq F(10)$), all standing range, local Lipschitz, and
negative-feedback monotonicity assumptions hold, $x_* = 10$ is the unique nonnegative fixed point
generating the $[10, 20]$ corridor-spanning $1$-cycle, $Q'(10) = 0$ yields a local quadratic Taylor
bound (super-exponential local convergence), and $|Q'(x)| \le \frac{9}{10}$ holds almost everywhere
on $[0, \infty)$ so every initial concentration $x_{\mathrm{init}} > 0$ and initial firing time
$t_0 \in \mathbb{R}$ is globally attracted to the $[10, 20]$ $1$-cycle and satisfies
`SatisfiesSteadyStateCorridor 10 20`. -/
theorem paracetamol_dualMod_joint_nonvacuity :
    let Φ := paracetamolFreqMod (3 / 20)
    let F := paracetamolAmpMod (3 / 20)
    Φ 0 ≠ Φ 10 ∧
      F 0 ≠ F 10 ∧
      (∀ x ≥ 0, Φ x ∈ Set.Icc paracetamolPhi1 paracetamolPhi2) ∧
      (∀ x ≥ 0, F x ∈ Set.Icc paracetamolF1 paracetamolF2) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧
      LocallyLipschitzOn (Set.Ici 0) F ∧
      MonotoneOn Φ (Set.Ici 0) ∧
      AntitoneOn F (Set.Ici 0) ∧
      returnMap paracetamolRate Φ F 10 = 10 ∧
      IsCorridorSpanning paracetamolRate 10 20 (Φ 10) (F 10) ∧
      deriv (returnMap paracetamolRate Φ F) 10 = 0 ∧
      (∃ δ > 0, ∃ α > 0, ∀ x ∈ Set.Icc (10 - δ) (10 + δ),
        |returnMap paracetamolRate Φ F x - returnMap paracetamolRate Φ F 10| ≤
          α * (x - 10) ^ 2) ∧
      (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x →
        |deriv (returnMap paracetamolRate Φ F) x| ≤ 9 / 10) ∧
      ∀ x_init > 0, ∀ t₀ : ℝ,
        IsAttractedToOneCycle paracetamolRate Φ F x_init t₀ 10 ∧
          SatisfiesSteadyStateCorridor 10 20
            (closedLoopSol paracetamolRate Φ F x_init t₀) := by
  intro Φ F
  have ha : paracetamolRate < 0 := by rw [paracetamolRate_def]; norm_num
  have hΦ₁ : 0 < paracetamolPhi1 := by rw [paracetamolPhi1_def]; norm_num
  have hF₁ : 0 < paracetamolF1 := by rw [paracetamolF1_def]; norm_num
  obtain ⟨hΦ_mem, hF_mem, hΦ_lip, hF_lip, hfp, hspan, _, hflat, hsq, hneg_fb⟩ :=
    paracetamol_synthesis_inst (3 / 20)
  obtain ⟨hΦ_mono, hF_anti⟩ := hneg_fb (by norm_num) (by norm_num)
  have hΦ10 : Φ 10 = corridorPeriod paracetamolRate 10 20 :=
    ((isCorridorSpanning_iff_eq ha (by norm_num) (by norm_num)).mp hspan).1
  have hF10 : F 10 = 10 := by
    have h1 := ((isCorridorSpanning_iff_eq ha (by norm_num) (by norm_num)).mp hspan).2
    rwa [corridorWeight_paracetamol_eq] at h1
  have hΦ0_ne : Φ 0 ≠ Φ 10 := by
    have hT_bounds := corridorPeriod_paracetamol_bounds
    have haff0_lt : designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin (3 / 20) *
        pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 0 +
        designGainK1 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax (3 / 20) < 1 := by
      rw [designGainK1_def, designGainK2_def, pdEffect_zero, pdEffect_def, paracetamolE0_def,
        paracetamolEmax_def, paracetamolEC50_def, paracetamolXMin_def, paracetamolXMax_def]
      linarith [hT_bounds.2]
    have hΦ0_eq : Φ 0 = 1 := by
      dsimp only [Φ]
      rw [paracetamolFreqMod_def, wienerFreqMod_def, satAffine_def, paracetamolPhi1_def,
        paracetamolPhi2_def, min_eq_right (by linarith), max_eq_left haff0_lt.le]
    rw [hΦ0_eq, hΦ10]
    linarith [hT_bounds.1]
  have hF0_ne : F 0 ≠ F 10 := by
    rw [show F 0 = 32942 / 2495 from paracetamolAmpMod_dualMod_zero, hF10]; norm_num
  obtain ⟨hae_max, _⟩ := ae_abs_deriv_returnMap_le_max_of_neg_le ha hΦ₁
    (fun x hx ↦ (hΦ_mem x hx).1)
    (fun x hx ↦ lt_of_lt_of_le hF₁ (hF_mem x hx).1)
    hΦ_lip hF_lip hΦ_mono hF_anti (by norm_num : (4 / 5 : ℝ) < 1)
    ae_deriv_returnMap_paracetamol_dualMod_ge
  have hmax_le : max (4 / 5 : ℝ) (Real.exp (paracetamolRate * paracetamolPhi1)) ≤ 9 / 10 := by
    refine max_le (by norm_num) ?_
    rw [paracetamolRate_def, paracetamolPhi1_def, mul_one]
    exact exp_neg_twentyEight_div_hundred_le.trans (by norm_num)
  have hae_9_10 : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x →
      |deriv (returnMap paracetamolRate Φ F) x| ≤ 9 / 10 := by
    filter_upwards [hae_max] with x hx hx0
    exact (hx hx0).trans hmax_le
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ_mem x hx).1
  have hF_pos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF_mem x hx).1
  refine ⟨hΦ0_ne, hF0_ne, hΦ_mem, hF_mem, hΦ_lip, hF_lip, hΦ_mono, hF_anti, hfp, hspan, hflat,
    hsq, hae_9_10, fun x_init hx t₀ ↦ ?_⟩
  have hattr := isAttractedToOneCycle_of_ae_abs_deriv_le hΦ_pos hF_pos hΦ_lip hF_lip
    (by norm_num : (9 / 10 : ℝ) < 1) hae_9_10 (by norm_num) hfp hx t₀
  have htend := tendsto_preStateSeq_of_ae_abs_deriv_le hF_pos hΦ_lip hF_lip
    (by norm_num : (9 / 10 : ℝ) < 1) hae_9_10 (by norm_num) hfp
    (initialPreState_pos (a := paracetamolRate) hx t₀).le
  have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 (10 : ℝ) := Ici_mem_nhds (by norm_num)
  exact ⟨hattr, satisfiesSteadyStateCorridor_of_tendsto_corridorSpanning ha hx hΦ_pos hF_pos
    (hΦ_lip.continuousOn.continuousAt hnhds) (hF_lip.continuousOn.continuousAt hnhds) htend hspan⟩

/-- Case 1 event-triggered deadbeat theorem ($s_\Phi = 4 > \Phi'_*$, initial bolus
$x_{\mathrm{init}} = \frac{2000}{42}\;\mathrm{mg/L}$): the event-triggered waiting time
$t_0 = \mathrm{eventTriggerInitTime}\; a\; \frac{2000}{42}\; 10$ satisfies $0 < t_0 \le 8$, the
amplitude slope $F'(10) > 0$ violates negative feedback while $Q'(10) = 0$ ensures local
super-exponential stability, and initiating impulses at $t_0$ achieves one-step deadbeat entry into
the $[10, 20]$ $1$-cycle with $x(t) \in (10, 20]$ for all $t \ge t_0$. -/
theorem paracetamol_case1_eventTrigger_deadbeat :
    let Φ := paracetamolFreqMod 4
    let F := paracetamolAmpMod 4
    let t₀ := eventTriggerInitTime paracetamolRate (2000 / 42) 10
    0 < t₀ ∧ t₀ ≤ paracetamolPhi2 ∧
      0 < deriv F 10 ∧
      deriv (returnMap paracetamolRate Φ F) 10 = 0 ∧
      (∀ n : ℕ, preStateSeq paracetamolRate Φ F
        (initialPreState paracetamolRate (2000 / 42) t₀) n = 10) ∧
      IsAttractedToOneCycle paracetamolRate Φ F (2000 / 42) t₀ 10 ∧
      ∀ t ≥ t₀, closedLoopSol paracetamolRate Φ F (2000 / 42) t₀ t ∈ Set.Ioc 10 20 := by
  intro Φ F t₀
  have ha : paracetamolRate < 0 := by rw [paracetamolRate_def]; norm_num
  have hΦ₁ : 0 < paracetamolPhi1 := by rw [paracetamolPhi1_def]; norm_num
  have hF₁ : 0 < paracetamolF1 := by rw [paracetamolF1_def]; norm_num
  obtain ⟨hΦ_mem, hF_mem, _, _, hfp, hspan, hdΦ, hflat, _, _⟩ := paracetamol_synthesis_inst 4
  have ht₀_pos : 0 < t₀ := eventTriggerInitTime_pos ha (by norm_num) (by norm_num)
  have ht₀_le : t₀ ≤ paracetamolPhi2 := by
    rw [paracetamolPhi2_def]
    refine (eventTriggerInitTime_le_iff ha (by norm_num) (by norm_num)).mpr ?_
    rw [paracetamolRate_def]
    have hexp_ge : (131 / 75 : ℝ) ^ 3 ≤ Real.exp (- -(28 / 100) * 8) := by
      rw [show - -(28 / 100 : ℝ) * 8 = (3 : ℕ) * (56 / 75) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (56 / 75 : ℝ)]) 3
    linarith [show (2000 / 42 : ℝ) ≤ (131 / 75) ^ 3 * 10 by norm_num]
  have hdF_pos : 0 < deriv F 10 := by
    have hden10 : paracetamolEC50 + 10 ≠ 0 := by rw [paracetamolEC50_def]; norm_num
    have hunsat_Φ : designGainK2 paracetamolEmax paracetamolEC50 paracetamolXMin 4 *
        pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 +
        designGainK1 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax 4 ∈ Set.Ioo paracetamolPhi1 paracetamolPhi2 := by
      rw [designGainK1_def, paracetamolXMin_def, paracetamolXMax_def, paracetamolPhi1_def,
        paracetamolPhi2_def]
      convert corridorPeriod_paracetamol_mem_Ioo using 1; ring
    have hunsat_F : designGainK4 paracetamolRate paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax 4 *
        pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 +
        designGainK3 paracetamolRate paracetamolE0 paracetamolEmax paracetamolEC50
          paracetamolXMin paracetamolXMax 4 ∈ Set.Ioo paracetamolF1 paracetamolF2 := by
      rw [designGainK3_def, paracetamolXMin_def, paracetamolXMax_def, corridorWeight_paracetamol_eq,
        paracetamolF1_def, paracetamolF2_def]
      constructor <;> norm_num
    have hΦ_diff : DifferentiableAt ℝ Φ 10 :=
      (hasDerivAt_wienerFreqMod_of_mem_Ioo hden10 hunsat_Φ).differentiableAt
    have hF_diff : DifferentiableAt ℝ F 10 :=
      (hasDerivAt_wienerAmpMod_of_mem_Ioo hden10 hunsat_F).differentiableAt
    have hdead := (deriv_returnMap_eq_zero_iff_deadbeat hΦ_diff hF_diff).mp hflat
    have hF10 : F 10 = 10 := by
      have h1 := ((isCorridorSpanning_iff_eq ha (by norm_num) (by norm_num)).mp hspan).2
      rwa [corridorWeight_paracetamol_eq] at h1
    refine (deriv_amp_pos_iff_gt_criticalFreqSlope ha (by linarith) hdead).mpr ?_
    rw [hF10, criticalFreqSlope_paracetamol_eq]
    change (5 / 28 : ℝ) < deriv (paracetamolFreqMod 4) 10
    rw [hdΦ]; norm_num
  have hΦ_pos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ_mem x hx).1
  have hF_pos : ∀ x ≥ 0, 0 < F x := fun x hx ↦ lt_of_lt_of_le hF₁ (hF_mem x hx).1
  exact ⟨ht₀_pos, ht₀_le, hdF_pos, hflat,
    preStateSeq_eventTriggerInitTime_eq ha (by norm_num) (by norm_num) hfp,
    isAttractedToOneCycle_eventTriggerInitTime ha (by norm_num) (by norm_num) hfp,
    fun t ht ↦ closedLoopSol_mem_Ioc_corridor_of_ge_eventTriggerInitTime ha (by norm_num)
      (by norm_num) hΦ_pos hF_pos hfp hspan ht⟩

/-- Refutation of the carry-over value $\Phi'(x_*) = 4$ printed under Case 3's heading
$\Phi'(x_*) < \Phi'_*$ on line 641 of `root.tex` (`arXiv:2604.01959v1`). -/
theorem not_four_lt_paracetamol_criticalFreqSlope :
    ¬ ((4 : ℝ) < criticalFreqSlope paracetamolRate 10 10) := by
  rw [criticalFreqSlope_paracetamol_eq]; norm_num

/-- For the $\frac{1}{10}$-scaled Case 2 slope gains $(k_2 = -0.1382, k_4 = 0)$ printed on line 639
of `root.tex` (`arXiv:2604.01959v1`), the flatness slope equation
$(k_4 + a (x_* + \lambda) k_2) \varphi'(x_*) = -1$ does not hold. -/
theorem printedCase2_not_deadbeat_slope :
    ((0 : ℝ) + paracetamolRate * (10 + 10) * (-(1382 / 10000))) *
      deriv (pdEffect paracetamolE0 paracetamolEmax paracetamolEC50) 10 ≠ -1 := by
  have hden : paracetamolEC50 + 10 ≠ 0 := by rw [paracetamolEC50_def]; norm_num
  rw [deriv_pdEffect hden, paracetamolRate_def, paracetamolEmax_def, paracetamolEC50_def]
  norm_num

/-- With the verbatim Case 2 gain tuple $(k_1 = 3.4996, k_2 = -0.1382, k_3 = 10, k_4 = 0)$ printed
on line 639 of `root.tex` (`arXiv:2604.01959v1`), both Wiener modulation functions are unsaturated
at $x_* = 10$, satisfy all standing range, local Lipschitz, and negative-feedback monotonicity
assumptions on $[0, \infty)$, and yield $Q'(10) \neq 0$. -/
theorem deriv_returnMap_printedCase2_ne_zero :
    let Φ := wienerFreqMod paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolPhi1 paracetamolPhi2 (34996 / 10000) (-(1382 / 10000))
    let F := wienerAmpMod paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolF1 paracetamolF2 10 0
    (∀ x ≥ 0, Φ x ∈ Set.Icc paracetamolPhi1 paracetamolPhi2) ∧
      (∀ x ≥ 0, F x ∈ Set.Icc paracetamolF1 paracetamolF2) ∧
      LocallyLipschitzOn (Set.Ici 0) Φ ∧
      LocallyLipschitzOn (Set.Ici 0) F ∧
      MonotoneOn Φ (Set.Ici 0) ∧
      AntitoneOn F (Set.Ici 0) ∧
      deriv (returnMap paracetamolRate Φ F) 10 ≠ 0 := by
  intro Φ F
  have hEmax : 0 < paracetamolEmax := by rw [paracetamolEmax_def]; norm_num
  have hEC50 : 0 < paracetamolEC50 := by rw [paracetamolEC50_def]; norm_num
  have hden : paracetamolEC50 + 10 ≠ 0 := by rw [paracetamolEC50_def]; norm_num
  have hunsat_Φ : -(1382 / 10000 : ℝ) *
      pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 + 34996 / 10000 ∈
      Set.Ioo paracetamolPhi1 paracetamolPhi2 := by
    rw [pdEffect_def, paracetamolE0_def, paracetamolEmax_def, paracetamolEC50_def,
      paracetamolPhi1_def, paracetamolPhi2_def]; constructor <;> norm_num
  have hunsat_F : (0 : ℝ) *
      pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 + 10 ∈
      Set.Ioo paracetamolF1 paracetamolF2 := by
    rw [paracetamolF1_def, paracetamolF2_def]; constructor <;> norm_num
  have hF10 : F 10 = 10 := by
    dsimp only [F]
    rw [wienerAmpMod_def, satAffine_eq_of_mem_Icc ⟨hunsat_F.1.le, hunsat_F.2.le⟩]; ring
  have hΦ_da := hasDerivAt_wienerFreqMod_of_mem_Ioo hden hunsat_Φ
  have hF_da := hasDerivAt_wienerAmpMod_of_mem_Ioo hden hunsat_F
  refine ⟨fun x _ ↦ wienerFreqMod_mem_Icc _ _ _
      (by rw [paracetamolPhi1_def, paracetamolPhi2_def]; norm_num) _ _ x,
    fun x _ ↦ wienerAmpMod_mem_Icc _ _ _
      (by rw [paracetamolF1_def, paracetamolF2_def]; norm_num) _ _ x,
    locallyLipschitzOn_wienerFreqMod _ _ hEC50 _ _ _ _,
    locallyLipschitzOn_wienerAmpMod _ _ hEC50 _ _ _ _,
    monotoneOn_wienerFreqMod _ hEmax.le hEC50 _ _ _ (by norm_num),
    antitoneOn_wienerAmpMod _ hEmax.le hEC50 _ _ _ le_rfl, fun hzero ↦ ?_⟩
  have hdead : deriv F 10 + paracetamolRate * (10 + F 10) * deriv Φ 10 = -1 :=
    (deriv_returnMap_eq_zero_iff_deadbeat hΦ_da.differentiableAt hF_da.differentiableAt).mp hzero
  have hdΦ_eq : deriv Φ 10 =
      -(1382 / 10000) * deriv (pdEffect paracetamolE0 paracetamolEmax paracetamolEC50) 10 :=
    hΦ_da.deriv
  have hdF_eq : deriv F 10 =
      0 * deriv (pdEffect paracetamolE0 paracetamolEmax paracetamolEC50) 10 :=
    hF_da.deriv
  rw [hF10, hdF_eq, hdΦ_eq] at hdead
  exact printedCase2_not_deadbeat_slope (by linarith)

/-- Even when $k_1 = T - k_2 \varphi(10)$ is shifted without decimal rounding so that $x_* = 10$ is
an exact fixed point of `returnMap` spanning $[10, 20]$, the $\frac{1}{10}$-scaled Case 2 slope
gains $(k_2 = -0.1382, k_4 = 0)$ still satisfy $Q'(10) \neq 0$. -/
theorem deriv_returnMap_printedCase2_shifted_ne_zero :
    let k₂ : ℝ := -(1382 / 10000)
    let k₁ : ℝ := corridorPeriod paracetamolRate 10 20 -
      k₂ * pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10
    let Φ := wienerFreqMod paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolPhi1 paracetamolPhi2 k₁ k₂
    let F := wienerAmpMod paracetamolE0 paracetamolEmax paracetamolEC50
      paracetamolF1 paracetamolF2 10 0
    returnMap paracetamolRate Φ F 10 = 10 ∧
      IsCorridorSpanning paracetamolRate 10 20 (Φ 10) (F 10) ∧
      deriv (returnMap paracetamolRate Φ F) 10 ≠ 0 := by
  intro k₂ k₁ Φ F
  have ha : paracetamolRate < 0 := by rw [paracetamolRate_def]; norm_num
  have hden : paracetamolEC50 + 10 ≠ 0 := by rw [paracetamolEC50_def]; norm_num
  have hunsat_Φ : k₂ * pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 + k₁ ∈
      Set.Ioo paracetamolPhi1 paracetamolPhi2 := by
    rw [show k₂ * pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 + k₁ =
      corridorPeriod paracetamolRate 10 20 by dsimp only [k₁]; ring,
      paracetamolPhi1_def, paracetamolPhi2_def]
    exact corridorPeriod_paracetamol_mem_Ioo
  have hunsat_F : (0 : ℝ) *
      pdEffect paracetamolE0 paracetamolEmax paracetamolEC50 10 + 10 ∈
      Set.Ioo paracetamolF1 paracetamolF2 := by
    rw [paracetamolF1_def, paracetamolF2_def]; constructor <;> norm_num
  have hΦ10 : Φ 10 = corridorPeriod paracetamolRate 10 20 := by
    dsimp only [Φ]
    rw [wienerFreqMod_def, satAffine_eq_of_mem_Icc ⟨hunsat_Φ.1.le, hunsat_Φ.2.le⟩]
    dsimp only [k₁]; ring
  have hF10 : F 10 = corridorWeight 10 20 := by
    dsimp only [F]
    rw [wienerAmpMod_def, satAffine_eq_of_mem_Icc ⟨hunsat_F.1.le, hunsat_F.2.le⟩,
      corridorWeight_paracetamol_eq]; ring
  have hfp : returnMap paracetamolRate Φ F 10 = 10 := by
    have hone := oneCycleFixedPt_corridorPeriod_corridorWeight ha
      (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 20)
    have hret := returnMap_oneCycleFixedPt_eq ha
      (corridorPeriod_pos (xMin := 10) (xMax := 20) ha (by norm_num) (by norm_num))
      (by rwa [hone]) (by rwa [hone])
    rwa [hone] at hret
  have hspan : IsCorridorSpanning paracetamolRate 10 20 (Φ 10) (F 10) :=
    (isCorridorSpanning_iff_eq ha (by norm_num) (by norm_num)).mpr ⟨hΦ10, hF10⟩
  refine ⟨hfp, hspan, fun hzero ↦ ?_⟩
  have hΦ_da := hasDerivAt_wienerFreqMod_of_mem_Ioo hden hunsat_Φ
  have hF_da := hasDerivAt_wienerAmpMod_of_mem_Ioo hden hunsat_F
  have hdead : deriv F 10 + paracetamolRate * (10 + F 10) * deriv Φ 10 = -1 :=
    (deriv_returnMap_eq_zero_iff_deadbeat hΦ_da.differentiableAt hF_da.differentiableAt).mp hzero
  have hdΦ_eq : deriv Φ 10 =
      k₂ * deriv (pdEffect paracetamolE0 paracetamolEmax paracetamolEC50) 10 :=
    hΦ_da.deriv
  have hdF_eq : deriv F 10 =
      0 * deriv (pdEffect paracetamolE0 paracetamolEmax paracetamolEC50) 10 :=
    hF_da.deriv
  rw [hF10, corridorWeight_paracetamol_eq, hdF_eq, hdΦ_eq] at hdead
  dsimp only [k₂] at hdead
  exact printedCase2_not_deadbeat_slope (by linarith)

end Papers.arxiv_2604_01959.ImpulsiveCorridor
