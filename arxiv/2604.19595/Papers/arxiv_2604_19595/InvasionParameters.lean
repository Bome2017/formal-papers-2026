module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19595.Defs
public import Papers.arxiv_2604_19595.SingularFluxODE

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Parameter Theory for the Isolated–Grouped Invasion Model

This module develops in Lean with standard axioms the algebraic and analytic parameter theory for
the biological invasion model with isolated and grouped agents:
$$D(u) = D_i(1 - 4u + 3u^2) + D_g(4u - 3u^2), \qquad
  g(u) = \lambda_g u(1 - u) + [\lambda_i - \lambda_g - (k_i - k_g)] u(1 - u)^2 - k_g u.$$

## Main declarations

- `invasionDiffusivity`, `invasionPotential`, `invasionReaction`, `invasionOmega`,
  `invasionAlpha`, `invasionBeta`, `invasionGamma`, `IsInvasionReactionAdmissible`.
- `invasion_isConditionP_iff`, `invasion_isConditionG_iff`, `invasion_isConditionR`: complete
  necessary and sufficient parameter characterizations of conditions `(P)`, `(g)`, and `(R)`.
- `invasionDiscriminant`, `invasionEta`, `invasionRightEndpoint`, `invasionInterval`,
  `admissibleInterval_invasionPotential`, `admissibleIntervals_invasion_of_omega_le_half`,
  `admissibleIntervals_invasion_of_half_lt_omega`, `eqOn_admissibleMap_invasionEta`.
- `invasionPotential_one_sub_alpha`, `invasionPotential_alpha_le_one_iff`,
  `invasionDiffusivity_eq_admissibleMap_iff`, `exists_admissibleShockPair_diffusivity_eq_iff`,
  `invasionJump`, `invasionJump_lt_of_ne`, `strictMonoOn_invasionJump`,
  `invasion_critical_omega_summary`.
- `fluxBoundSup_invasion_right_lt`, `fluxBoundSup_invasion_left_lt`,
  `criticalFluxSpeed_invasion_right_lt`, `criticalFluxSpeed_invasion_left_lt`: explicit
  flux-supremum and critical-speed estimates yielding the shock speed bounds.

## Source correspondence

- Model equations and Lemma 2.1: `invasionDiffusivity`, `invasionPotential`,
  `invasionReaction`, `invasion_isConditionP_iff`, `invasion_isConditionG_iff`,
  `invasion_isConditionR`.
- Proposition 2.1 and Remark 2.1:
  `invasionInterval`, `invasionEta`, `admissibleInterval_invasionPotential`,
  `admissibleIntervals_invasion_of_omega_le_half`, `admissibleIntervals_invasion_of_half_lt_omega`,
  `eqOn_admissibleMap_invasionEta`, `invasionPotential_one_sub_alpha`,
  `invasionPotential_alpha_le_one_iff`.
- Propositions 2.2–2.3 and Remark 2.2:
  `invasionDiffusivity_eq_admissibleMap_iff`, `admissibleMap_continuousDiffusivityRoot`,
  `exists_admissibleShockPair_diffusivity_eq_iff`, `invasionJump`, `invasionJump_lt_of_ne`,
  `strictMonoOn_invasionJump`, `invasion_critical_omega_summary`.
- Proposition 2.4: `fluxBoundSup_invasion_right_lt`,
  `fluxBoundSup_invasion_left_lt`, `criticalFluxSpeed_invasion_right_lt`,
  `criticalFluxSpeed_invasion_left_lt`.

## Formalization Notes

None in the definitions, lemmas, and propositions formalized in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2604_19595

noncomputable section

private theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hfac : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact sub_eq_zero.mp h1
  · linarith

/-! ### 1. Invasion Model Functions and Threshold Parameters -/

/-- Quadratic diffusivity $D(u) = D_i(1 - 4u + 3u^2) + D_g(4u - 3u^2)$ for isolated and grouped
agents. -/
def invasionDiffusivity (D_i D_g u : ℝ) : ℝ :=
  D_i * (1 - 4 * u + 3 * u ^ 2) + D_g * (4 * u - 3 * u ^ 2)
theorem invasionDiffusivity_def (D_i D_g : ℝ) :
    invasionDiffusivity D_i D_g =
      fun u ↦ D_i * (1 - 4 * u + 3 * u ^ 2) + D_g * (4 * u - 3 * u ^ 2) := rfl
@[simp, grind =] theorem invasionDiffusivity_apply (D_i D_g u : ℝ) :
    invasionDiffusivity D_i D_g u =
      D_i * (1 - 4 * u + 3 * u ^ 2) + D_g * (4 * u - 3 * u ^ 2) := rfl

/-- Cubic diffusion potential $P(u) = D_i(u - 2u^2 + u^3) + D_g(2u^2 - u^3)$ normalized by
$P(0) = 0$. -/
def invasionPotential (D_i D_g u : ℝ) : ℝ :=
  D_i * (u - 2 * u ^ 2 + u ^ 3) + D_g * (2 * u ^ 2 - u ^ 3)
theorem invasionPotential_def (D_i D_g : ℝ) :
    invasionPotential D_i D_g =
      fun u ↦ D_i * (u - 2 * u ^ 2 + u ^ 3) + D_g * (2 * u ^ 2 - u ^ 3) := rfl
@[simp, grind =] theorem invasionPotential_apply (D_i D_g u : ℝ) :
    invasionPotential D_i D_g u =
      D_i * (u - 2 * u ^ 2 + u ^ 3) + D_g * (2 * u ^ 2 - u ^ 3) := rfl

/-- Smoothness of the cubic potential `invasionPotential D_i D_g` on $\mathbb{R}$. -/
theorem contDiff_invasionPotential (D_i D_g : ℝ) :
    ContDiff ℝ ∞ (invasionPotential D_i D_g) := by
  rw [invasionPotential_def]; fun_prop

/-- $C^2$ regularity of `invasionPotential D_i D_g` on $[0, 1]$. -/
theorem contDiffOn_invasionPotential (D_i D_g : ℝ) :
    ContDiffOn ℝ 2 (invasionPotential D_i D_g) (Icc 0 1) :=
  ((contDiff_invasionPotential D_i D_g).of_le (by simp)).contDiffOn

/-- Pointwise derivative of `invasionPotential` equals `invasionDiffusivity`. -/
theorem hasDerivAt_invasionPotential (D_i D_g u : ℝ) :
    HasDerivAt (invasionPotential D_i D_g) (invasionDiffusivity D_i D_g u) u := by
  rw [invasionPotential_def, invasionDiffusivity_apply]
  have h1 : HasDerivAt (fun x : ℝ ↦ x - 2 * x ^ 2 + x ^ 3) (1 - 4 * u + 3 * u ^ 2) u := by
    convert ((hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).fun_add
      (hasDerivAt_pow 3 u) using 1
    · ext x; dsimp
    · norm_num; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 - x ^ 3) (4 * u - 3 * u ^ 2) u := by
    convert ((hasDerivAt_pow 2 u).const_mul 2).fun_sub (hasDerivAt_pow 3 u) using 1
    norm_num; ring
  exact (h1.const_mul D_i).fun_add (h2.const_mul D_g)

/-- Global derivative identity `deriv (invasionPotential D_i D_g) = invasionDiffusivity D_i D_g`. -/
theorem deriv_invasionPotential (D_i D_g : ℝ) :
    deriv (invasionPotential D_i D_g) = invasionDiffusivity D_i D_g :=
  funext (fun u ↦ (hasDerivAt_invasionPotential D_i D_g u).deriv)

/-- On $[0, 1]$, `diffusivity (invasionPotential D_i D_g)` agrees with
`invasionDiffusivity D_i D_g`. -/
theorem diffusivity_invasionPotential (D_i D_g : ℝ) :
    ∀ u ∈ Icc (0 : ℝ) 1,
      diffusivity (invasionPotential D_i D_g) u = invasionDiffusivity D_i D_g u := fun u hu ↦ by
  rw [diffusivity_eq_deriv_of_differentiableAt hu
    (hasDerivAt_invasionPotential D_i D_g u).differentiableAt, deriv_invasionPotential]

/-- Any $C^2$ potential on $[0, 1]$ whose diffusivity on $[0, 1]$ equals
`invasionDiffusivity D_i D_g` differs from `invasionPotential D_i D_g` by the constant $P(0)$. -/
theorem eq_add_invasionPotential_of_eqOn_diffusivity {P : ℝ → ℝ} {D_i D_g : ℝ}
    (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hD : EqOn (diffusivity P) (invasionDiffusivity D_i D_g) (Icc 0 1)) :
    ∀ u ∈ Icc (0 : ℝ) 1, P u = P 0 + invasionPotential D_i D_g u := fun u hu ↦ by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hintP := integral_diffusivity_eq_sub hP h0 hu
  have hintI := integral_diffusivity_eq_sub (contDiffOn_invasionPotential D_i D_g) h0 hu
  have hcongr : ∫ s in (0 : ℝ)..u, diffusivity P s =
      ∫ s in (0 : ℝ)..u, diffusivity (invasionPotential D_i D_g) s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs' := uIcc_subset_Icc h0 hu hs
      rw [hD hs', diffusivity_invasionPotential D_i D_g s hs']
  have hI0 : invasionPotential D_i D_g 0 = 0 := by simp
  linarith

/-- Cubic reaction term $g(u) = \lambda_g u(1 - u) + [\lambda_i - \lambda_g - (k_i - k_g)]
u(1 - u)^2 - k_g u$ for isolated and grouped proliferation and mortality. -/
def invasionReaction (lam_i lam_g k_i k_g u : ℝ) : ℝ :=
  lam_g * u * (1 - u) + (lam_i - lam_g - (k_i - k_g)) * u * (1 - u) ^ 2 - k_g * u
theorem invasionReaction_def (lam_i lam_g k_i k_g : ℝ) :
    invasionReaction lam_i lam_g k_i k_g = fun u ↦
      lam_g * u * (1 - u) + (lam_i - lam_g - (k_i - k_g)) * u * (1 - u) ^ 2 - k_g * u := rfl
@[simp, grind =] theorem invasionReaction_apply (lam_i lam_g k_i k_g u : ℝ) :
    invasionReaction lam_i lam_g k_i k_g u =
      lam_g * u * (1 - u) + (lam_i - lam_g - (k_i - k_g)) * u * (1 - u) ^ 2 - k_g * u := rfl

/-- Smoothness of `invasionReaction` on $\mathbb{R}$. -/
theorem contDiff_invasionReaction (lam_i lam_g k_i k_g : ℝ) :
    ContDiff ℝ ∞ (invasionReaction lam_i lam_g k_i k_g) := by
  rw [invasionReaction_def]; fun_prop

/-- Dimensionless diffusivity spread parameter $\omega = \sqrt{(D_i - 4D_g)/(D_i - D_g)}$. -/
noncomputable def invasionOmega (D_i D_g : ℝ) : ℝ :=
  Real.sqrt ((D_i - 4 * D_g) / (D_i - D_g))
theorem invasionOmega_def :
    invasionOmega = fun D_i D_g ↦ Real.sqrt ((D_i - 4 * D_g) / (D_i - D_g)) := rfl
@[simp, grind =] theorem invasionOmega_apply (D_i D_g : ℝ) :
    invasionOmega D_i D_g = Real.sqrt ((D_i - 4 * D_g) / (D_i - D_g)) := rfl

/-- Lower diffusivity root $\alpha = 2/3 - \omega/3$. -/
noncomputable def invasionAlpha (D_i D_g : ℝ) : ℝ :=
  2 / 3 - invasionOmega D_i D_g / 3
theorem invasionAlpha_def :
    invasionAlpha = fun D_i D_g ↦ 2 / 3 - invasionOmega D_i D_g / 3 := rfl
@[simp, grind =] theorem invasionAlpha_apply (D_i D_g : ℝ) :
    invasionAlpha D_i D_g = 2 / 3 - invasionOmega D_i D_g / 3 := rfl

/-- Upper diffusivity root $\beta = 2/3 + \omega/3$. -/
noncomputable def invasionBeta (D_i D_g : ℝ) : ℝ :=
  2 / 3 + invasionOmega D_i D_g / 3
theorem invasionBeta_def :
    invasionBeta = fun D_i D_g ↦ 2 / 3 + invasionOmega D_i D_g / 3 := rfl
@[simp, grind =] theorem invasionBeta_apply (D_i D_g : ℝ) :
    invasionBeta D_i D_g = 2 / 3 + invasionOmega D_i D_g / 3 := rfl

/-- Interior bistable reaction root $\gamma = (k_i - \lambda_i)/(k_i - \lambda_i + \lambda_g)$. -/
def invasionGamma (lam_i lam_g k_i : ℝ) : ℝ :=
  (k_i - lam_i) / (k_i - lam_i + lam_g)
theorem invasionGamma_def :
    invasionGamma = fun lam_i lam_g k_i ↦ (k_i - lam_i) / (k_i - lam_i + lam_g) := rfl
@[simp, grind =] theorem invasionGamma_apply (lam_i lam_g k_i : ℝ) :
    invasionGamma lam_i lam_g k_i = (k_i - lam_i) / (k_i - lam_i + lam_g) := rfl

/-- Admissibility condition on the reaction parameters ensuring a bistable reaction with interior
zero strictly between $\alpha$ and $\beta$. -/
def IsInvasionReactionAdmissible (D_i D_g lam_i lam_g k_i k_g : ℝ) : Prop :=
  k_g = 0 ∧ 0 < lam_g ∧
    (1 - invasionOmega D_i D_g) / (2 + invasionOmega D_i D_g) < lam_g / (k_i - lam_i) ∧
    lam_g / (k_i - lam_i) < (1 + invasionOmega D_i D_g) / (2 - invasionOmega D_i D_g)
theorem isInvasionReactionAdmissible_def (D_i D_g lam_i lam_g k_i k_g : ℝ) :
    IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g =
      (k_g = 0 ∧ 0 < lam_g ∧
        (1 - invasionOmega D_i D_g) / (2 + invasionOmega D_i D_g) < lam_g / (k_i - lam_i) ∧
        lam_g / (k_i - lam_i) < (1 + invasionOmega D_i D_g) / (2 - invasionOmega D_i D_g)) := rfl
@[simp, grind =] theorem isInvasionReactionAdmissible_iff {D_i D_g lam_i lam_g k_i k_g : ℝ} :
    IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g ↔
      k_g = 0 ∧ 0 < lam_g ∧
        (1 - invasionOmega D_i D_g) / (2 + invasionOmega D_i D_g) < lam_g / (k_i - lam_i) ∧
        lam_g / (k_i - lam_i) < (1 + invasionOmega D_i D_g) / (2 - invasionOmega D_i D_g) :=
  Iff.rfl

/-! ### 2. Parameter Characterizations of Conditions `(P)`, `(g)`, and `(R)` -/

/-- When $0 < D_g$ and $4D_g < D_i$, the spread parameter $\omega$ lies strictly in $(0, 1)$. -/
theorem invasionOmega_mem_Ioo {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    invasionOmega D_i D_g ∈ Ioo (0 : ℝ) 1 := by
  have hquot_pos : 0 < (D_i - 4 * D_g) / (D_i - D_g) := div_pos (by linarith) (by linarith)
  have hquot_lt : (D_i - 4 * D_g) / (D_i - D_g) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  rw [invasionOmega_apply]
  exact ⟨Real.sqrt_pos.mpr hquot_pos, by simpa using Real.sqrt_lt_sqrt hquot_pos.le hquot_lt⟩

/-- Squared identity $\omega^2 = (D_i - 4D_g)/(D_i - D_g)$ when $0 < D_g$ and $4D_g < D_i$. -/
theorem sq_invasionOmega {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    invasionOmega D_i D_g ^ 2 = (D_i - 4 * D_g) / (D_i - D_g) := by
  rw [invasionOmega_apply, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- Factored form $D(u) = 3(D_i - D_g)(u - \alpha)(u - \beta)$ when $0 < D_g$ and $4D_g < D_i$. -/
theorem invasionDiffusivity_eq_mul_roots {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (u : ℝ) :
    invasionDiffusivity D_i D_g u =
      3 * (D_i - D_g) * (u - invasionAlpha D_i D_g) * (u - invasionBeta D_i D_g) := by
  have hden : D_i - D_g ≠ 0 := by linarith
  have hsq := sq_invasionOmega hDg hDi
  rw [invasionDiffusivity_apply, invasionAlpha_apply, invasionBeta_apply]
  calc D_i * (1 - 4 * u + 3 * u ^ 2) + D_g * (4 * u - 3 * u ^ 2)
      = (D_i - D_g) * (3 * u ^ 2 - 4 * u + (4 - (D_i - 4 * D_g) / (D_i - D_g)) / 3) := by
        field_simp [hden]; ring
    _ = 3 * (D_i - D_g) * (u - (2 / 3 - invasionOmega D_i D_g / 3)) *
          (u - (2 / 3 + invasionOmega D_i D_g / 3)) := by rw [← hsq]; ring

/-- Ordering $0 < \alpha < \beta < 1$ when $0 < D_g$ and $4D_g < D_i$. -/
theorem invasionAlpha_lt_invasionBeta {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    0 < invasionAlpha D_i D_g ∧ invasionAlpha D_i D_g < invasionBeta D_i D_g ∧
      invasionBeta D_i D_g < 1 := by
  obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
  rw [invasionAlpha_apply, invasionBeta_apply]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit satisfaction of `IsConditionP` at $(\alpha, \beta)$ when $0 < D_g$ and
$4D_g < D_i$. -/
theorem isConditionP_invasionPotential {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    IsConditionP (invasionPotential D_i D_g) (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := by
  obtain ⟨hα0, hαβ, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hE : 0 < 3 * (D_i - D_g) := by linarith
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hu with ⟨hu0, huα⟩ | ⟨hβu, hu1⟩
    · rw [diffusivity_invasionPotential D_i D_g u ⟨hu0.le, (huα.trans (hαβ.trans hβ1)).le⟩,
        invasionDiffusivity_eq_mul_roots hDg hDi u, mul_assoc]
      exact mul_pos hE (mul_pos_of_neg_of_neg (sub_neg.mpr huα) (sub_neg.mpr (huα.trans hαβ)))
    · rw [diffusivity_invasionPotential D_i D_g u ⟨((hα0.trans hαβ).trans hβu).le, hu1.le⟩,
        invasionDiffusivity_eq_mul_roots hDg hDi u, mul_assoc]
      exact mul_pos hE (mul_pos (sub_pos.mpr (hαβ.trans hβu)) (sub_pos.mpr hβu))
  · rw [diffusivity_invasionPotential D_i D_g u ⟨(hα0.trans hu.1).le, (hu.2.trans hβ1).le⟩,
      invasionDiffusivity_eq_mul_roots hDg hDi u, mul_assoc]
    exact mul_neg_of_pos_of_neg hE (mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr hu.2))

private theorem transfer_isConditionP_invasion {P : ℝ → ℝ} {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hD : EqOn (diffusivity P) (invasionDiffusivity D_i D_g) (Icc 0 1)) :
    IsConditionP P (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := by
  obtain ⟨hα, hαβ, hβ⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have h0 := isConditionP_invasionPotential hDg hDi
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have huIcc : u ∈ Icc (0 : ℝ) 1 := hu.elim (fun h ↦ ⟨h.1.le, (h.2.trans (hαβ.trans hβ)).le⟩)
      (fun h ↦ ⟨((hα.trans hαβ).trans h.1).le, h.2.le⟩)
    rw [hD huIcc, ← diffusivity_invasionPotential D_i D_g u huIcc]; exact h0.1 u hu
  · have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨(hα.trans hu.1).le, (hu.2.trans hβ).le⟩
    rw [hD huIcc, ← diffusivity_invasionPotential D_i D_g u huIcc]; exact h0.2 u hu

/-- Equivalence of `IsConditionP` with $0 < D_g \wedge 4D_g < D_i$ for any $C^2$ potential whose
diffusivity on $[0, 1]$ equals `invasionDiffusivity D_i D_g`. -/
theorem isConditionP_of_eqOn_invasionDiffusivity_iff {P : ℝ → ℝ} {D_i D_g : ℝ}
    (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hD : EqOn (diffusivity P) (invasionDiffusivity D_i D_g) (Icc 0 1)) :
    (∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧ IsConditionP P α β) ↔ 0 < D_g ∧ 4 * D_g < D_i := by
  constructor
  · rintro ⟨α, β, hα, hαβ, hβ, hcondP⟩
    have hDα : invasionDiffusivity D_i D_g α = 0 :=
      hD ⟨hα.le, (hαβ.trans hβ).le⟩ ▸ diffusivity_alpha_eq_zero hP hα hαβ hβ hcondP
    have hDβ : invasionDiffusivity D_i D_g β = 0 :=
      hD ⟨(hα.trans hαβ).le, hβ.le⟩ ▸ diffusivity_beta_eq_zero hP hα hαβ hβ hcondP
    let u₁ : ℝ := α / 2
    have hu₁_mem : u₁ ∈ Ioo 0 α := ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩
    have hDu₁_pos : 0 < invasionDiffusivity D_i D_g u₁ :=
      hD ⟨hu₁_mem.1.le, (hu₁_mem.2.trans (hαβ.trans hβ)).le⟩ ▸ hcondP.1 u₁ (Or.inl hu₁_mem)
    let u₂ : ℝ := (α + β) / 2
    have hu₂_mem : u₂ ∈ Ioo α β := ⟨by dsimp [u₂]; linarith, by dsimp [u₂]; linarith⟩
    have hDu₂_neg : invasionDiffusivity D_i D_g u₂ < 0 :=
      hD ⟨(hα.trans hu₂_mem.1).le, (hu₂_mem.2.trans hβ).le⟩ ▸ hcondP.2 u₂ hu₂_mem
    rw [invasionDiffusivity_apply] at hDα hDβ hDu₁_pos hDu₂_neg
    have hdiff : (D_i - D_g) * (β - α) * (3 * (α + β) - 4) = 0 := by linear_combination hDβ - hDα
    have hE_ne : D_i - D_g ≠ 0 := fun hE0 ↦ by
      rw [sub_eq_zero.mp hE0] at hDu₁_pos hDu₂_neg; linarith
    have hsum : α + β = 4 / 3 := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact absurd h1 (mul_ne_zero hE_ne (sub_ne_zero.mpr hαβ.ne'))
      · linarith
    have hb_eq : β = 4 / 3 - α := by linarith
    have hE_pos : 0 < D_i - D_g := by
      have hmid : D_i * (1 - 4 * u₂ + 3 * u₂ ^ 2) + D_g * (4 * u₂ - 3 * u₂ ^ 2) =
          3 * (D_i - D_g) * ((u₂ - α) * (u₂ - β)) +
            (D_i * (1 - 4 * α + 3 * α ^ 2) + D_g * (4 * α - 3 * α ^ 2)) := by
        dsimp [u₂]; rw [hb_eq]; ring
      rw [hmid, hDα, add_zero] at hDu₂_neg
      have hprod_neg := mul_neg_of_pos_of_neg (sub_pos.mpr hu₂_mem.1) (sub_neg.mpr hu₂_mem.2)
      by_contra! hle
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 3 * (D_i - D_g) ≤ 0) hprod_neg.le]
    have hdisc : 4 * (D_i - 4 * D_g) = 9 * (D_i - D_g) * (β - α) ^ 2 := by
      have hid : 4 * (D_i - 4 * D_g) = 9 * (D_i - D_g) * ((4 / 3 - α) - α) ^ 2 -
          12 * (D_i * (1 - 4 * α + 3 * α ^ 2) + D_g * (4 * α - 3 * α ^ 2)) := by ring
      rw [hid, hDα, mul_zero, sub_zero, ← hb_eq]
    have hDi4 : 4 * D_g < D_i := by
      linarith [mul_pos (by linarith : 0 < 9 * (D_i - D_g)) (sq_pos_of_pos (sub_pos.mpr hαβ))]
    have hba_sq : (β - α) ^ 2 < 4 / 9 := by nlinarith [sub_pos.mpr hαβ]
    exact ⟨by nlinarith, hDi4⟩
  · rintro ⟨hDg, hDi⟩
    obtain ⟨hα, hαβ, hβ⟩ := invasionAlpha_lt_invasionBeta hDg hDi
    exact ⟨_, _, hα, hαβ, hβ, transfer_isConditionP_invasion hDg hDi hD⟩

/-- Parameter characterization of condition `(P)` for `invasionPotential D_i D_g`. -/
theorem invasion_isConditionP_iff (D_i D_g : ℝ) :
    (∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
      IsConditionP (invasionPotential D_i D_g) α β) ↔ 0 < D_g ∧ 4 * D_g < D_i :=
  isConditionP_of_eqOn_invasionDiffusivity_iff (contDiffOn_invasionPotential D_i D_g)
    (fun u hu ↦ diffusivity_invasionPotential D_i D_g u hu)

/-- Uniqueness of $(\alpha, \beta)$ satisfying `IsConditionP` for any $C^2$ antiderivative of
`invasionDiffusivity D_i D_g`. -/
theorem eq_invasionAlpha_invasionBeta_of_isConditionP {P : ℝ → ℝ} {D_i D_g α β : ℝ}
    (hP : ContDiffOn ℝ 2 P (Icc 0 1))
    (hD : EqOn (diffusivity P) (invasionDiffusivity D_i D_g) (Icc 0 1))
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1) (hcondP : IsConditionP P α β) :
    α = invasionAlpha D_i D_g ∧ β = invasionBeta D_i D_g := by
  obtain ⟨hDg, hDi⟩ := (isConditionP_of_eqOn_invasionDiffusivity_iff hP hD).mp
    ⟨α, β, hα, hαβ, hβ, hcondP⟩
  obtain ⟨hα', hαβ', hβ'⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hcond' := transfer_isConditionP_invasion hDg hDi hD
  have hset : ({α, β} : Set ℝ) = {invasionAlpha D_i D_g, invasionBeta D_i D_g} := by
    rw [← diffusivity_zero_set_Ioo hP hα hαβ hβ hcondP,
      ← diffusivity_zero_set_Ioo hP hα' hαβ' hβ' hcond']
  have hmemα : α ∈ ({invasionAlpha D_i D_g, invasionBeta D_i D_g} : Set ℝ) :=
    hset ▸ mem_insert α {β}
  have hmemβ : β ∈ ({invasionAlpha D_i D_g, invasionBeta D_i D_g} : Set ℝ) :=
    hset ▸ mem_insert_of_mem α (mem_singleton β)
  simp only [mem_insert_iff, mem_singleton_iff] at hmemα hmemβ
  rcases hmemα with rfl | rfl <;> rcases hmemβ with h1 | h2
  · exact absurd h1 hαβ.ne'
  · exact ⟨rfl, h2⟩
  · linarith
  · linarith

/-- Under $0 < D_g$, $4D_g < D_i$, and `IsInvasionReactionAdmissible`, the isolated net mortality
$k_i - \lambda_i$ is strictly positive. -/
theorem sub_pos_of_isInvasionReactionAdmissible {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    0 < k_i - lam_i := by
  obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨_, hlam_g, hlow, _⟩ := hadm
  have hquot_pos : 0 < lam_g / (k_i - lam_i) :=
    lt_trans (div_pos (by linarith) (by linarith)) hlow
  by_contra! hle
  exact (div_nonpos_of_nonneg_of_nonpos hlam_g.le hle).not_gt hquot_pos

/-- Factored form $g(u) = (k_i - \lambda_i + \lambda_g) u(1 - u)(u - \gamma)$ when $k_g = 0$ and
$k_i - \lambda_i + \lambda_g \ne 0$. -/
theorem invasionReaction_eq_mul_roots {lam_i lam_g k_i : ℝ} (hsum : k_i - lam_i + lam_g ≠ 0)
    (u : ℝ) :
    invasionReaction lam_i lam_g k_i 0 u =
      (k_i - lam_i + lam_g) * u * (1 - u) * (u - invasionGamma lam_i lam_g k_i) := by
  rw [invasionReaction_apply, invasionGamma_apply]; field_simp [hsum]; ring

/-- Under $0 < D_g$, $4D_g < D_i$, and `IsInvasionReactionAdmissible`, the threshold $\gamma$
satisfies $0 < \alpha < \gamma < \beta < 1$ and `IsConditionG`. -/
theorem isOrderedThresholds_and_isConditionG_invasionReaction {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    IsOrderedThresholds (invasionAlpha D_i D_g) (invasionGamma lam_i lam_g k_i)
        (invasionBeta D_i D_g) ∧
      IsConditionG (invasionReaction lam_i lam_g k_i k_g) (invasionGamma lam_i lam_g k_i) := by
  have hki := sub_pos_of_isInvasionReactionAdmissible hDg hDi hadm
  obtain ⟨rfl, hlam_g, hlow, hhigh⟩ := hadm
  obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, _, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  set om := invasionOmega D_i D_g
  have hsum : 0 < k_i - lam_i + lam_g := by linarith
  have hhigh' := (div_lt_div_iff₀ hki (by linarith : 0 < 2 - om)).mp hhigh
  have hlow' := (div_lt_div_iff₀ (by linarith : 0 < 2 + om) hki).mp hlow
  have hαγ : invasionAlpha D_i D_g < invasionGamma lam_i lam_g k_i := by
    rw [invasionAlpha_apply, invasionGamma_apply]
    change 2 / 3 - om / 3 < (k_i - lam_i) / (k_i - lam_i + lam_g)
    rw [show (2 : ℝ) / 3 - om / 3 = (2 - om) / 3 by ring, div_lt_div_iff₀ (by norm_num) hsum]
    linarith
  have hγβ : invasionGamma lam_i lam_g k_i < invasionBeta D_i D_g := by
    rw [invasionGamma_apply, invasionBeta_apply]
    change (k_i - lam_i) / (k_i - lam_i + lam_g) < 2 / 3 + om / 3
    rw [show (2 : ℝ) / 3 + om / 3 = (2 + om) / 3 by ring, div_lt_div_iff₀ hsum (by norm_num)]
    linarith
  refine ⟨⟨hα0, hαγ, hγβ, hβ1⟩, by simp, by simp, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [invasionReaction_eq_mul_roots hsum.ne' u]
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hsum hu.1) (by linarith [hu.2, hγβ, hβ1])) (sub_neg.mpr hu.2)
  · rw [invasionReaction_eq_mul_roots hsum.ne' u]
    exact mul_pos (mul_pos (mul_pos hsum ((hα0.trans hαγ).trans hu.1))
      (sub_pos.mpr hu.2)) (sub_pos.mpr hu.1)

/-- Parameter characterization of condition `(g)` with $0 < \alpha < \gamma < \beta < 1$ for
`invasionReaction`. -/
theorem invasion_isConditionG_iff {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (lam_i lam_g k_i k_g : ℝ) :
    (∃ γ : ℝ, IsOrderedThresholds (invasionAlpha D_i D_g) γ (invasionBeta D_i D_g) ∧
      IsConditionG (invasionReaction lam_i lam_g k_i k_g) γ) ↔
      IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g := by
  constructor
  · rintro ⟨γ, ⟨hα0, hαγ, hγβ, hβ1⟩, hG⟩
    have hkg : k_g = 0 := by
      have h1 := hG.2.1
      simp only [invasionReaction_apply, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, zero_sub, mul_one, neg_eq_zero] at h1
      exact h1
    subst hkg
    have hγ0 : 0 < γ := hα0.trans hαγ
    have hγ1 : γ < 1 := hγβ.trans hβ1
    have hgγ := hG.zero_at_gamma
      (contDiff_invasionReaction lam_i lam_g k_i 0).continuous.continuousOn hγ0 hγ1
    have hlin_zero : (k_i - lam_i + lam_g) * γ - (k_i - lam_i) = 0 := by
      have hfac : invasionReaction lam_i lam_g k_i 0 γ =
          γ * (1 - γ) * ((k_i - lam_i + lam_g) * γ - (k_i - lam_i)) := by
        rw [invasionReaction_apply]; ring
      rw [hfac] at hgγ
      exact (mul_eq_zero.mp hgγ).resolve_left (mul_ne_zero hγ0.ne' (sub_pos.mpr hγ1).ne')
    let u₀ : ℝ := (γ + 1) / 2
    have hu₀ : u₀ ∈ Ioo γ 1 := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
    have hgu₀ := hG.2.2.2 u₀ hu₀
    have hsum_pos : 0 < k_i - lam_i + lam_g := by
      have hfac : invasionReaction lam_i lam_g k_i 0 u₀ =
          (u₀ * (1 - u₀) * (u₀ - γ)) * (k_i - lam_i + lam_g) +
            u₀ * (1 - u₀) * ((k_i - lam_i + lam_g) * γ - (k_i - lam_i)) := by
        rw [invasionReaction_apply]; ring
      rw [hfac, hlin_zero, mul_zero, add_zero] at hgu₀
      have hpos := mul_pos (mul_pos (hγ0.trans hu₀.1) (sub_pos.mpr hu₀.2)) (sub_pos.mpr hu₀.1)
      by_contra! hle
      exact (mul_nonpos_of_nonneg_of_nonpos hpos.le hle).not_gt hgu₀
    have hki_pos : 0 < k_i - lam_i := by
      rw [show k_i - lam_i = (k_i - lam_i + lam_g) * γ by linarith]; exact mul_pos hsum_pos hγ0
    have hlam_g_pos : 0 < lam_g := by
      rw [show lam_g = (k_i - lam_i + lam_g) * (1 - γ) by linarith]
      exact mul_pos hsum_pos (sub_pos.mpr hγ1)
    obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
    set om := invasionOmega D_i D_g
    have hαγ' : (2 - om) / 3 < γ := by rw [invasionAlpha_apply] at hαγ; linarith
    have hγβ' : γ < (2 + om) / 3 := by rw [invasionBeta_apply] at hγβ; linarith
    refine ⟨rfl, hlam_g_pos, (div_lt_div_iff₀ (by linarith) hki_pos).mpr ?_,
      (div_lt_div_iff₀ hki_pos (by linarith)).mpr ?_⟩
    · linarith [mul_lt_mul_of_pos_left hγβ' hsum_pos]
    · linarith [mul_lt_mul_of_pos_left hαγ' hsum_pos]
  · exact fun hadm ↦ ⟨_, isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm⟩

/-- Uniqueness of the interior zero $\gamma$ in `IsConditionG` for `invasionReaction`. -/
theorem eq_invasionGamma_of_isConditionG {D_i D_g lam_i lam_g k_i k_g γ : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hord : IsOrderedThresholds (invasionAlpha D_i D_g) γ (invasionBeta D_i D_g))
    (hG : IsConditionG (invasionReaction lam_i lam_g k_i k_g) γ) :
    γ = invasionGamma lam_i lam_g k_i := by
  have hadm := (invasion_isConditionG_iff hDg hDi lam_i lam_g k_i k_g).mp ⟨γ, hord, hG⟩
  obtain ⟨hord', hG'⟩ := isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm
  have hcont : ContinuousOn (invasionReaction lam_i lam_g k_i k_g) (Icc 0 1) :=
    (contDiff_invasionReaction lam_i lam_g k_i k_g).continuous.continuousOn
  have hγ0 : 0 < γ := hord.1.trans hord.2.1
  have hγ1 : γ < 1 := hord.2.2.1.trans hord.2.2.2
  have hgγ := hG.zero_at_gamma hcont hγ0 hγ1
  rcases (hG'.eq_zero_iff_of_mem_Icc hcont (hord'.1.trans hord'.2.1)
    (hord'.2.2.1.trans hord'.2.2.2) ⟨hγ0.le, hγ1.le⟩).mp hgγ with rfl | h | rfl
  · exact absurd rfl hγ0.ne'
  · exact h
  · exact absurd rfl hγ1.ne

/-- Standing condition `(R)` holds for the invasion model under $0 < D_g$, $4D_g < D_i$, and
`IsInvasionReactionAdmissible`. -/
theorem invasion_isConditionR {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    IsConditionR (invasionPotential D_i D_g) (invasionReaction lam_i lam_g k_i k_g) := by
  have hP := contDiffOn_invasionPotential D_i D_g
  have hg : ContinuousOn (invasionReaction lam_i lam_g k_i k_g) (Icc 0 1) :=
    (contDiff_invasionReaction lam_i lam_g k_i k_g).continuous.continuousOn
  obtain ⟨hα0, hαβ, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hcondP := isConditionP_invasionPotential hDg hDi
  obtain ⟨hord, hG⟩ := isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm
  refine ⟨hP, hg, ?_, ?_⟩
  · refine ((finite_singleton _).insert _ |>.insert _ |>.insert _).subset
      (s := {0, 1, invasionAlpha D_i D_g, invasionBeta D_i D_g}) fun u ⟨hu, hDu⟩ ↦ ?_
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hu.1.eq_or_lt with rfl | hu0; · exact Or.inl rfl
    rcases hu.2.eq_or_lt with rfl | hu1; · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr
      ((diffusivity_eq_zero_iff_of_mem_Ioo hP hα0 hαβ hβ1 hcondP ⟨hu0, hu1⟩).mp hDu))
  · rw [hG.zero_set_Icc hg (hord.1.trans hord.2.1) (hord.2.2.1.trans hord.2.2.2)]
    exact (finite_singleton _).insert _ |>.insert _

/-- Strict potential gain $P(0) < P(1)$ for `invasionPotential D_i D_g` when $0 < D_g$. -/
theorem invasionPotential_zero_lt_one {D_i D_g : ℝ} (hDg : 0 < D_g) :
    invasionPotential D_i D_g 0 < invasionPotential D_i D_g 1 := by
  have h0 : invasionPotential D_i D_g 0 = 0 := by simp
  have h1 : invasionPotential D_i D_g 1 = D_g := by simp; ring
  linarith

/-! ### 3. Explicit Admissible Interval, Map `η`, Continuous Diffusivity, and Jump Maximization -/

/-- Quadratic discriminant $\Delta_u = -3u^2 + 4u - 4/3 + 4\omega^2/3$ governing equal-potential
roots. -/
def invasionDiscriminant (om u : ℝ) : ℝ :=
  -3 * u ^ 2 + 4 * u - 4 / 3 + 4 * om ^ 2 / 3
theorem invasionDiscriminant_def (om : ℝ) :
    invasionDiscriminant om = fun u ↦ -3 * u ^ 2 + 4 * u - 4 / 3 + 4 * om ^ 2 / 3 := rfl
@[simp, grind =] theorem invasionDiscriminant_apply (om u : ℝ) :
    invasionDiscriminant om u = -3 * u ^ 2 + 4 * u - 4 / 3 + 4 * om ^ 2 / 3 := rfl

/-- Explicit right-state map $\eta_\omega(u) = (2 - u + \sqrt{\Delta_u})/2$. -/
noncomputable def invasionEta (om u : ℝ) : ℝ :=
  (2 - u + Real.sqrt (invasionDiscriminant om u)) / 2
theorem invasionEta_def (om : ℝ) :
    invasionEta om = fun u ↦ (2 - u + Real.sqrt (invasionDiscriminant om u)) / 2 := rfl
@[simp, grind =] theorem invasionEta_apply (om u : ℝ) :
    invasionEta om u = (2 - u + Real.sqrt (invasionDiscriminant om u)) / 2 := rfl

/-- Right endpoint of the admissible left-state interval $\mathcal{I}_\omega$. -/
noncomputable def invasionRightEndpoint (om : ℝ) : ℝ :=
  if om ≤ 1 / 2 then 2 / 3 - om / 3
  else 1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)
theorem invasionRightEndpoint_def :
    invasionRightEndpoint = fun om ↦
      if om ≤ 1 / 2 then 2 / 3 - om / 3
      else 1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) := rfl
@[simp, grind =] theorem invasionRightEndpoint_apply (om : ℝ) :
    invasionRightEndpoint om =
      if om ≤ 1 / 2 then 2 / 3 - om / 3
      else 1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) := rfl

/-- Explicit admissible left-state interval $\mathcal{I}_\omega$. -/
def invasionInterval (om : ℝ) : Set ℝ :=
  Icc (2 / 3 - 2 * om / 3) (invasionRightEndpoint om)
theorem invasionInterval_def (om : ℝ) :
    invasionInterval om = Icc (2 / 3 - 2 * om / 3) (invasionRightEndpoint om) := rfl
@[simp, grind =] theorem mem_invasionInterval_iff {om u : ℝ} :
    u ∈ invasionInterval om ↔ 2 / 3 - 2 * om / 3 ≤ u ∧ u ≤ invasionRightEndpoint om := Iff.rfl

/-- Explicit jump amplitude $j_\omega(u) = \eta_\omega(u) - u$. -/
noncomputable def invasionJump (om u : ℝ) : ℝ :=
  invasionEta om u - u
theorem invasionJump_def (om : ℝ) :
    invasionJump om = fun u ↦ invasionEta om u - u := rfl
@[simp, grind =] theorem invasionJump_apply (om u : ℝ) :
    invasionJump om u = invasionEta om u - u := rfl

private theorem invasionPotential_eq_omega_form {D_i D_g : ℝ} (hDg : 0 < D_g)
    (hDi : 4 * D_g < D_i) (u : ℝ) :
    invasionPotential D_i D_g u =
      (D_i - D_g) * u * (u ^ 2 - 2 * u + (4 - invasionOmega D_i D_g ^ 2) / 3) := by
  have hden : D_i - D_g ≠ 0 := by linarith
  rw [invasionPotential_apply, sq_invasionOmega hDg hDi]; field_simp [hden]; ring

private theorem invasionPotential_sub_eq_quad {D_i D_g : ℝ} (hDg : 0 < D_g)
    (hDi : 4 * D_g < D_i) (u v : ℝ) :
    invasionPotential D_i D_g u - invasionPotential D_i D_g v =
      (D_i - D_g) * (u - v) *
        ((v - (2 - u) / 2) ^ 2 - invasionDiscriminant (invasionOmega D_i D_g) u / 4) := by
  rw [invasionPotential_eq_omega_form hDg hDi u, invasionPotential_eq_omega_form hDg hDi v,
    invasionDiscriminant_apply]; ring

private theorem invasionDiscriminant_eq_roots (om u : ℝ) :
    invasionDiscriminant om u =
      3 * (u - (2 / 3 - 2 * om / 3)) * (2 / 3 + 2 * om / 3 - u) := by
  rw [invasionDiscriminant_apply]; ring

private theorem invasionDiscriminant_nonneg_of_mem {om u : ℝ} (hom : 0 < om)
    (hu : u ∈ Icc (2 / 3 - 2 * om / 3) (2 / 3 - om / 3)) :
    0 ≤ invasionDiscriminant om u := by
  rw [invasionDiscriminant_eq_roots]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1)) (by linarith [hu.2])

private theorem invasionRightEndpoint_bounds_gt_half {om : ℝ} (hom : om ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < 2 / 3 - 2 * om / 3 ∧
      2 / 3 - 2 * om / 3 < 1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) ∧
      1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) < 2 / 3 - om / 3 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4om : 0 < 4 * om ^ 2 - 1 := by nlinarith [hom.1]
  have hsq_om : Real.sqrt (4 * om ^ 2 - 1) ^ 2 = 4 * om ^ 2 - 1 := Real.sq_sqrt h4om.le
  have hlt_right : Real.sqrt (4 * om ^ 2 - 1) < (4 * om - 1) * Real.sqrt 3 / 3 := by
    have hrhs_pos : 0 < (4 * om - 1) * Real.sqrt 3 / 3 :=
      div_pos (mul_pos (by linarith [hom.1]) hpos3) (by norm_num)
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hom.2.ne), hsq3, hsq_om,
      sq_nonneg ((4 * om - 1) * Real.sqrt 3 / 3 - Real.sqrt (4 * om ^ 2 - 1))]
  have hgt_left : (2 * om - 1) * Real.sqrt 3 / 3 < Real.sqrt (4 * om ^ 2 - 1) := by
    have hdiff_sq : ((2 * om - 1) * Real.sqrt 3 / 3) ^ 2 < Real.sqrt (4 * om ^ 2 - 1) ^ 2 := by
      rw [div_pow, mul_pow, hsq3, hsq_om]; nlinarith [hom.1]
    nlinarith [Real.sqrt_pos.mpr h4om]
  refine ⟨by linarith [hom.2], ?_, ?_⟩
  · have hdiv : Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) < (4 * om - 1) / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := mul_lt_mul_of_pos_right hlt_right hpos3
      rw [div_mul_eq_mul_div, mul_assoc, ← sq, hsq3] at hmul; linarith
    linarith
  · have hdiv : (2 * om - 1) / 6 < Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have hmul := mul_lt_mul_of_pos_right hgt_left hpos3
      rw [div_mul_eq_mul_div, mul_assoc, ← sq, hsq3] at hmul; linarith
    linarith

/-- Inclusion `invasionInterval om ⊆ Icc (2/3 - 2*om/3) (2/3 - om/3)` for $\omega \in (0, 1)$. -/
theorem invasionInterval_subset_Icc {om : ℝ} (hom : om ∈ Ioo (0 : ℝ) 1) :
    invasionInterval om ⊆ Icc (2 / 3 - 2 * om / 3) (2 / 3 - om / 3) := fun u hu ↦ by
  rw [mem_invasionInterval_iff, invasionRightEndpoint_apply] at hu
  refine ⟨hu.1, ?_⟩
  split_ifs at hu with hle
  · exact hu.2
  · push Not at hle; exact hu.2.trans (invasionRightEndpoint_bounds_gt_half ⟨hle, hom.2⟩).2.2.le

/-- Explicit potential difference $P(1) - P(\alpha) = -(D_i - D_g)(1 + \omega)(2\omega^2 +
\omega - 1)/27$. -/
theorem invasionPotential_one_sub_alpha {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    invasionPotential D_i D_g 1 - invasionPotential D_i D_g (invasionAlpha D_i D_g) =
      -(D_i - D_g) * (1 + invasionOmega D_i D_g) *
        (2 * invasionOmega D_i D_g ^ 2 + invasionOmega D_i D_g - 1) / 27 := by
  rw [invasionPotential_eq_omega_form hDg hDi 1,
    invasionPotential_eq_omega_form hDg hDi (invasionAlpha D_i D_g), invasionAlpha_apply]; ring

/-- Equivalence $P(\alpha) \le P(1) \iff \omega \le 1/2$ when $0 < D_g$ and $4D_g < D_i$. -/
theorem invasionPotential_alpha_le_one_iff {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    invasionPotential D_i D_g (invasionAlpha D_i D_g) ≤ invasionPotential D_i D_g 1 ↔
      invasionOmega D_i D_g ≤ 1 / 2 := by
  obtain ⟨hom0, _⟩ := invasionOmega_mem_Ioo hDg hDi
  have hsub := invasionPotential_one_sub_alpha hDg hDi
  set om := invasionOmega D_i D_g
  have hpos : 0 < (D_i - D_g) * (1 + om) / 27 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hrew : invasionPotential D_i D_g 1 - invasionPotential D_i D_g (invasionAlpha D_i D_g) =
      ((D_i - D_g) * (1 + om) / 27) * ((1 - 2 * om) * (1 + om)) := by rw [hsub]; ring
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hnn : 0 ≤ ((D_i - D_g) * (1 + om) / 27) * ((1 - 2 * om) * (1 + om)) := by linarith
    have hfac := nonneg_of_mul_nonneg_right hnn hpos
    nlinarith
  · linarith [mul_nonneg hpos.le (mul_nonneg (by linarith : 0 ≤ 1 - 2 * om)
      (by linarith : 0 ≤ 1 + om))]

/-- Strict inequality $P(0) < P(\beta)$ when $0 < D_g$ and $4D_g < D_i$. -/
theorem invasionPotential_zero_lt_beta {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    invasionPotential D_i D_g 0 < invasionPotential D_i D_g (invasionBeta D_i D_g) := by
  obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, hαβ, _⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  rw [show invasionPotential D_i D_g 0 = 0 by simp,
    invasionPotential_eq_omega_form hDg hDi (invasionBeta D_i D_g)]
  set om := invasionOmega D_i D_g; set β := invasionBeta D_i D_g
  have hquad : 0 < β ^ 2 - 2 * β + (4 - om ^ 2) / 3 := by
    rw [show β ^ 2 - 2 * β + (4 - om ^ 2) / 3 = (β - 1) ^ 2 + (1 - om ^ 2) / 3 by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (by nlinarith) (by norm_num))
  exact mul_pos (mul_pos (by linarith) (hα0.trans hαβ)) hquad

private theorem invasionEta_ge_beta {D_i D_g u : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hu : u ∈ Icc (2 / 3 - 2 * invasionOmega D_i D_g / 3) (invasionAlpha D_i D_g)) :
    invasionBeta D_i D_g ≤ invasionEta (invasionOmega D_i D_g) u := by
  obtain ⟨hom0, _⟩ := invasionOmega_mem_Ioo hDg hDi
  set om := invasionOmega D_i D_g
  rw [invasionBeta_apply, invasionEta_apply]
  have hsq : (u + 2 * om / 3 - 2 / 3) ^ 2 ≤ invasionDiscriminant om u := by
    have hid : invasionDiscriminant om u - (u + 2 * om / 3 - 2 / 3) ^ 2 =
        4 * (u - (2 / 3 - 2 * om / 3)) * (2 / 3 + om / 3 - u) := by
      rw [invasionDiscriminant_apply]; ring
    have hu2 : u ≤ 2 / 3 - om / 3 := by change u ≤ invasionAlpha D_i D_g; exact hu.2
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hu.1))
      (by linarith : 0 ≤ 2 / 3 + om / 3 - u)
    linarith
  linarith [Real.le_sqrt_of_sq_le hsq]

private theorem invasionEta_le_one_iff {om u : ℝ} (hom : om ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Icc (2 / 3 - 2 * om / 3) (2 / 3 - om / 3)) :
    invasionEta om u ≤ 1 ↔ u ≤ invasionRightEndpoint om := by
  have hu_pos : 0 < u := by linarith [hom.2, hu.1]
  have heta_iff : invasionEta om u ≤ 1 ↔ invasionDiscriminant om u ≤ u ^ 2 := by
    rw [invasionEta_apply]
    exact ⟨fun h ↦ (Real.sqrt_le_iff.mp (by linarith)).2,
      fun h ↦ by linarith [Real.sqrt_le_iff.mpr ⟨hu_pos.le, h⟩]⟩
  rw [heta_iff, invasionRightEndpoint_apply]
  have hid : u ^ 2 - invasionDiscriminant om u = (2 * u - 1) ^ 2 - (4 * om ^ 2 - 1) / 3 := by
    rw [invasionDiscriminant_apply]; ring
  split_ifs with hle
  · refine ⟨fun _ ↦ hu.2, fun _ ↦ ?_⟩
    nlinarith [sq_nonneg (2 * u - 1), hom.1, hle]
  · push Not at hle
    have h4om : 0 < 4 * om ^ 2 - 1 := by nlinarith [hle]
    set r := Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr h4om)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    have hr_sq : (2 * r) ^ 2 = (4 * om ^ 2 - 1) / 3 := by
      have h2r : 2 * r = Real.sqrt (4 * om ^ 2 - 1) / Real.sqrt 3 := by dsimp only [r]; ring
      rw [h2r, div_pow, Real.sq_sqrt h4om.le, Real.sq_sqrt (by norm_num)]
    have hu_lt_plus : 2 * u - 1 < 2 * r := by linarith [hu.2, hle, hr_pos]
    refine ⟨fun hΔ ↦ ?_, fun hur ↦ ?_⟩
    · have hsq : (2 * r) ^ 2 ≤ (2 * u - 1) ^ 2 := by linarith
      nlinarith [sq_nonneg (2 * u - 1 + 2 * r)]
    · have hneg : 2 * u - 1 ≤ -2 * r := by linarith
      nlinarith

private theorem invasionPotential_invasionEta {D_i D_g u : ℝ} (hDg : 0 < D_g)
    (hDi : 4 * D_g < D_i)
    (hu : u ∈ Icc (2 / 3 - 2 * invasionOmega D_i D_g / 3) (invasionAlpha D_i D_g)) :
    invasionPotential D_i D_g (invasionEta (invasionOmega D_i D_g) u) =
      invasionPotential D_i D_g u := by
  obtain ⟨hom0, _⟩ := invasionOmega_mem_Ioo hDg hDi
  set om := invasionOmega D_i D_g
  have hΔ_nn := invasionDiscriminant_nonneg_of_mem hom0 hu
  have hsub := invasionPotential_sub_eq_quad hDg hDi u (invasionEta om u)
  have hsq : (invasionEta om u - (2 - u) / 2) ^ 2 - invasionDiscriminant om u / 4 = 0 := by
    rw [invasionEta_apply,
      show (2 - u + Real.sqrt (invasionDiscriminant om u)) / 2 - (2 - u) / 2 =
        Real.sqrt (invasionDiscriminant om u) / 2 by ring,
      div_pow, Real.sq_sqrt hΔ_nn]
    norm_num
  rw [hsq, mul_zero] at hsub; linarith

/-- Explicit formula `admissibleInterval (invasionPotential D_i D_g) α β = invasionInterval ω`
when $0 < D_g$ and $4D_g < D_i$. -/
theorem admissibleInterval_invasionPotential {D_i D_g : ℝ} (hDg : 0 < D_g)
    (hDi : 4 * D_g < D_i) :
    admissibleInterval (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) =
      invasionInterval (invasionOmega D_i D_g) := by
  have hom := invasionOmega_mem_Ioo hDg hDi
  set om := invasionOmega D_i D_g
  set α := invasionAlpha D_i D_g
  set β := invasionBeta D_i D_g
  ext u
  rw [mem_admissibleInterval_iff]
  constructor
  · rintro ⟨hu0α, v, hvβ1, hPuv⟩
    have hu_ge : 2 / 3 - 2 * om / 3 ≤ u := by
      by_contra! hlt
      have hΔ_neg : invasionDiscriminant om u < 0 := by
        rw [invasionDiscriminant_eq_roots]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hlt)) (by linarith [hom.1])
      have huv : u < v := by
        linarith [(invasionAlpha_lt_invasionBeta hDg hDi).2.1, hu0α.2, hvβ1.1]
      have hsub := invasionPotential_sub_eq_quad hDg hDi u v
      have hpos_q : 0 < (v - (2 - u) / 2) ^ 2 - invasionDiscriminant om u / 4 := by
        nlinarith [sq_nonneg (v - (2 - u) / 2)]
      have hneg_prod := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by linarith : 0 < D_i - D_g) (sub_neg.mpr huv)) hpos_q
      linarith
    have hu_sub : u ∈ Icc (2 / 3 - 2 * om / 3) (2 / 3 - om / 3) := ⟨hu_ge, hu0α.2⟩
    have hv_eq : v = invasionEta om u := by
      have hsub := invasionPotential_sub_eq_quad hDg hDi u v
      rw [hPuv, sub_self] at hsub
      have huv_ne : (D_i - D_g) * (u - v) ≠ 0 :=
        mul_ne_zero (by linarith)
          (by linarith [(invasionAlpha_lt_invasionBeta hDg hDi).2.1, hu0α.2, hvβ1.1])
      have hq0 := (mul_eq_zero.mp hsub.symm).resolve_left huv_ne
      have hsq_eq : (v - (2 - u) / 2) ^ 2 = (Real.sqrt (invasionDiscriminant om u) / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (invasionDiscriminant_nonneg_of_mem hom.1 hu_sub)]; linarith
      have hv_ge : 0 ≤ v - (2 - u) / 2 := by
        have hβ : 2 / 3 + om / 3 ≤ v := hvβ1.1
        linarith [hu_ge]
      have h := eq_of_sq_eq_sq_of_nonneg hv_ge (by positivity) hsq_eq
      rw [invasionEta_apply]; linarith
    exact ⟨hu_ge, (invasionEta_le_one_iff hom hu_sub).mp (hv_eq ▸ hvβ1.2)⟩
  · intro hu_mem
    have hu_sub : u ∈ Icc (2 / 3 - 2 * om / 3) α := invasionInterval_subset_Icc hom hu_mem
    exact ⟨⟨by linarith [hom.2, hu_sub.1], hu_sub.2⟩, invasionEta om u,
      ⟨invasionEta_ge_beta hDg hDi hu_sub, (invasionEta_le_one_iff hom hu_sub).mpr hu_mem.2⟩,
      (invasionPotential_invasionEta hDg hDi hu_sub).symm⟩

/-- On `invasionInterval ω`, `admissibleMap (invasionPotential D_i D_g) β` agrees with
`invasionEta ω`. -/
theorem eqOn_admissibleMap_invasionEta {D_i D_g : ℝ} (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    EqOn (admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g))
      (invasionEta (invasionOmega D_i D_g)) (invasionInterval (invasionOmega D_i D_g)) :=
  fun u hu ↦ by
    have hom := invasionOmega_mem_Ioo hDg hDi
    obtain ⟨hα0, hαβ, _⟩ := invasionAlpha_lt_invasionBeta hDg hDi
    have hu_sub : u ∈ Icc (2 / 3 - 2 * invasionOmega D_i D_g / 3) (invasionAlpha D_i D_g) :=
      invasionInterval_subset_Icc hom hu
    have hpair : IsAdmissibleShockPair (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) u (invasionEta (invasionOmega D_i D_g) u) :=
      ⟨⟨by linarith [hom.2, hu_sub.1], hu_sub.2⟩,
        ⟨invasionEta_ge_beta hDg hDi hu_sub, (invasionEta_le_one_iff hom hu_sub).mpr hu.2⟩,
        (invasionPotential_invasionEta hDg hDi hu_sub).symm⟩
    exact ((isAdmissibleShockPair_iff_admissibleMap (contDiffOn_invasionPotential D_i D_g)
      hα0 hαβ (isConditionP_invasionPotential hDg hDi)).mp hpair).2.symm

/-- Case $\omega \in (0, 1/2]$: explicit left and right admissible intervals
`[α - ω/3, α]` and `[β, β + ω/3]`. -/
theorem admissibleIntervals_invasion_of_omega_le_half {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) (hle : invasionOmega D_i D_g ≤ 1 / 2) :
    admissibleInterval (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) =
      Icc (invasionAlpha D_i D_g - invasionOmega D_i D_g / 3) (invasionAlpha D_i D_g) ∧
    admissibleRightInterval (invasionPotential D_i D_g) (invasionAlpha D_i D_g)
        (invasionBeta D_i D_g) =
      Icc (invasionBeta D_i D_g) (invasionBeta D_i D_g + invasionOmega D_i D_g / 3) := by
  obtain ⟨hom0, _⟩ := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, hαβ, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hP := contDiffOn_invasionPotential D_i D_g
  have hcondP := isConditionP_invasionPotential hDg hDi
  set P := invasionPotential D_i D_g; set om := invasionOmega D_i D_g
  set α := invasionAlpha D_i D_g; set β := invasionBeta D_i D_g
  have hleft : admissibleInterval P α β = Icc (α - om / 3) α := by
    rw [admissibleInterval_invasionPotential hDg hDi, invasionInterval_def,
      invasionRightEndpoint_apply]
    split_ifs with h
    · have h1 : 2 / 3 - 2 * om / 3 = α - om / 3 := by dsimp only [α]; rw [invasionAlpha_apply]; ring
      rw [h1]; rfl
    · exact absurd hle h
  refine ⟨hleft, ?_⟩
  rw [← image_admissibleMap hP hα0 hαβ hcondP]
  have hcont := continuousOn_admissibleMap hP hα0 hαβ hβ1 hcondP
  have hmono := (strictMonoOn_admissibleMap hP hα0 hαβ hβ1 hcondP).monotoneOn
  rw [hleft] at hcont hmono ⊢
  rw [hcont.image_Icc_of_monotoneOn (by linarith) hmono]
  have heq := eqOn_admissibleMap_invasionEta hDg hDi
  have ha_mem : α - om / 3 ∈ invasionInterval om := by
    rw [← admissibleInterval_invasionPotential hDg hDi, hleft]; exact left_mem_Icc.mpr (by linarith)
  have hb_mem : α ∈ invasionInterval om := by
    rw [← admissibleInterval_invasionPotential hDg hDi, hleft]
    exact right_mem_Icc.mpr (by linarith)
  rw [heq ha_mem, heq hb_mem]
  have hval_a : invasionEta om (α - om / 3) = β := by
    dsimp only [α, β]; rw [invasionAlpha_apply, invasionBeta_apply, invasionEta_apply]
    rw [show invasionDiscriminant om (2 / 3 - om / 3 - om / 3) = 0 by
      rw [invasionDiscriminant_apply]; ring, Real.sqrt_zero]; ring
  have hval_b : invasionEta om α = β + om / 3 := by
    dsimp only [α, β]; rw [invasionAlpha_apply, invasionBeta_apply, invasionEta_apply]
    rw [show invasionDiscriminant om (2 / 3 - om / 3) = om ^ 2 by
      rw [invasionDiscriminant_apply]; ring, Real.sqrt_sq hom0.le]; ring
  rw [hval_a, hval_b]

/-- Case $\omega \in (1/2, 1)$: explicit left and right admissible intervals, with
$\mathcal{I}_\omega \subseteq (0, \alpha)$ and $\mathcal{J}_\omega = [\beta, 1]$. -/
theorem admissibleIntervals_invasion_of_half_lt_omega {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) (hgt : 1 / 2 < invasionOmega D_i D_g) :
    let om := invasionOmega D_i D_g
    let α := invasionAlpha D_i D_g
    let β := invasionBeta D_i D_g
    admissibleInterval (invasionPotential D_i D_g) α β =
      Icc (α - om / 3) (1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)) ∧
    admissibleInterval (invasionPotential D_i D_g) α β ⊆ Ioo 0 α ∧
    admissibleRightInterval (invasionPotential D_i D_g) α β = Icc β 1 := by
  obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, hαβ, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hP := contDiffOn_invasionPotential D_i D_g
  have hcondP := isConditionP_invasionPotential hDg hDi
  set P := invasionPotential D_i D_g; set om := invasionOmega D_i D_g
  set α := invasionAlpha D_i D_g; set β := invasionBeta D_i D_g
  set u_max := 1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)
  have hbds := invasionRightEndpoint_bounds_gt_half ⟨hgt, hom1⟩
  change 0 < 2 / 3 - 2 * om / 3 ∧ 2 / 3 - 2 * om / 3 < u_max ∧ u_max < 2 / 3 - om / 3 at hbds
  have h1 : 2 / 3 - 2 * om / 3 = α - om / 3 := by dsimp only [α]; rw [invasionAlpha_apply]; ring
  have hleft : admissibleInterval P α β = Icc (α - om / 3) u_max := by
    rw [admissibleInterval_invasionPotential hDg hDi, invasionInterval_def,
      invasionRightEndpoint_apply]
    split_ifs with hle
    · linarith
    · rw [h1]
  have hsub_Ioo : admissibleInterval P α β ⊆ Ioo 0 α := by
    rw [hleft]; exact fun u hu ↦ ⟨by linarith [hbds.1, h1, hu.1], lt_of_le_of_lt hu.2 hbds.2.2⟩
  refine ⟨hleft, hsub_Ioo, ?_⟩
  rw [← image_admissibleMap hP hα0 hαβ hcondP]
  have hcont := continuousOn_admissibleMap hP hα0 hαβ hβ1 hcondP
  have hmono := (strictMonoOn_admissibleMap hP hα0 hαβ hβ1 hcondP).monotoneOn
  rw [hleft] at hcont hmono ⊢
  have hab_le : α - om / 3 ≤ u_max := by linarith [hbds.2.1, h1]
  rw [hcont.image_Icc_of_monotoneOn hab_le hmono]
  have heq := eqOn_admissibleMap_invasionEta hDg hDi
  have ha_mem : α - om / 3 ∈ invasionInterval om := by
    rw [← admissibleInterval_invasionPotential hDg hDi, hleft]; exact left_mem_Icc.mpr hab_le
  have hb_mem : u_max ∈ invasionInterval om := by
    rw [← admissibleInterval_invasionPotential hDg hDi, hleft]; exact right_mem_Icc.mpr hab_le
  rw [heq ha_mem, heq hb_mem]
  have hval_a : invasionEta om (α - om / 3) = β := by
    dsimp only [α, β]; rw [invasionAlpha_apply, invasionBeta_apply, invasionEta_apply]
    rw [show invasionDiscriminant om (2 / 3 - om / 3 - om / 3) = 0 by
      rw [invasionDiscriminant_apply]; ring, Real.sqrt_zero]; ring
  have hval_b : invasionEta om u_max = 1 := by
    have hu_pos : 0 < u_max := by linarith [hbds.1, hbds.2.1]
    have h4om : 0 < 4 * om ^ 2 - 1 := by nlinarith [hgt]
    have hΔu : invasionDiscriminant om u_max = u_max ^ 2 := by
      have hid : u_max ^ 2 - invasionDiscriminant om u_max =
          (2 * u_max - 1) ^ 2 - (4 * om ^ 2 - 1) / 3 := by rw [invasionDiscriminant_apply]; ring
      have hsq : (2 * u_max - 1) ^ 2 = (4 * om ^ 2 - 1) / 3 := by
        have h2u : 2 * u_max - 1 = -(Real.sqrt (4 * om ^ 2 - 1) / Real.sqrt 3) := by
          dsimp only [u_max]; ring
        rw [h2u, neg_sq, div_pow, Real.sq_sqrt h4om.le, Real.sq_sqrt (by norm_num)]
      linarith
    rw [invasionEta_apply, hΔu, Real.sqrt_sq hu_pos.le]; ring
  rw [hval_a, hval_b]

/-- Continuous-diffusivity root characterization: for $u \in \mathcal{I}_\omega$,
$D(u) = D(\eta(u)) \iff u = 2/3 - \omega/\sqrt{3}$. -/
theorem invasionDiffusivity_eq_admissibleMap_iff {D_i D_g u : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hu : u ∈ invasionInterval (invasionOmega D_i D_g)) :
    let P := invasionPotential D_i D_g
    diffusivity P u = diffusivity P (admissibleMap P (invasionBeta D_i D_g) u) ↔
      u = 2 / 3 - invasionOmega D_i D_g / Real.sqrt 3 := by
  have hom := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, hαβ, hβ1⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  set P := invasionPotential D_i D_g; set om := invasionOmega D_i D_g
  set α := invasionAlpha D_i D_g; set β := invasionBeta D_i D_g
  have hu_adm : u ∈ admissibleInterval P α β := by
    rwa [admissibleInterval_invasionPotential hDg hDi]
  have hv_Icc : admissibleMap P β u ∈ Icc β 1 := admissibleMap_mem_Icc hu_adm
  have hu_Icc01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu_adm.1.1, hu_adm.1.2.trans (hαβ.trans hβ1).le⟩
  have hv_Icc01 : admissibleMap P β u ∈ Icc (0 : ℝ) 1 :=
    ⟨((hα0.trans hαβ).trans_le hv_Icc.1).le, hv_Icc.2⟩
  set v := invasionEta om u
  have heq_v : admissibleMap P β u = v := eqOn_admissibleMap_invasionEta hDg hDi hu
  change diffusivity P u = diffusivity P (admissibleMap P β u) ↔ u = 2 / 3 - om / Real.sqrt 3
  rw [diffusivity_invasionPotential D_i D_g u hu_Icc01,
    diffusivity_invasionPotential D_i D_g (admissibleMap P β u) hv_Icc01, heq_v,
    invasionDiffusivity_eq_mul_roots hDg hDi u, invasionDiffusivity_eq_mul_roots hDg hDi v]
  rw [heq_v] at hv_Icc
  have huv_lt : u < v := lt_of_le_of_lt hu_adm.1.2 (lt_of_lt_of_le hαβ hv_Icc.1)
  have hfac : 3 * (D_i - D_g) * (u - α) * (u - β) - 3 * (D_i - D_g) * (v - α) * (v - β) =
      3 * (D_i - D_g) * (u - v) * (u + v - 4 / 3) := by
    dsimp only [α, β]; rw [invasionAlpha_apply, invasionBeta_apply]; ring
  have hsum_iff : 3 * (D_i - D_g) * (u - α) * (u - β) = 3 * (D_i - D_g) * (v - α) * (v - β) ↔
      u + v = 4 / 3 := by
    refine ⟨fun heq ↦ ?_, fun hsum ↦ ?_⟩
    · have h0 : 3 * (D_i - D_g) * (u - v) * (u + v - 4 / 3) = 0 := by linarith
      have hnz : 3 * (D_i - D_g) * (u - v) ≠ 0 :=
        mul_ne_zero (by linarith) (sub_ne_zero.mpr huv_lt.ne)
      linarith [(mul_eq_zero.mp h0).resolve_left hnz]
    · rw [hsum, sub_self, mul_zero] at hfac; linarith
  rw [hsum_iff]
  have hu_sub := invasionInterval_subset_Icc hom hu
  have hΔ_nn := invasionDiscriminant_nonneg_of_mem hom.1 hu_sub
  have hu23 : 0 < 2 / 3 - u := by linarith [hom.1, hu_sub.2]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hid_Δ : invasionDiscriminant om u - (2 / 3 - u) ^ 2 =
      4 * ((om / Real.sqrt 3) ^ 2 - (2 / 3 - u) ^ 2) := by
    rw [div_pow, hsq3, invasionDiscriminant_apply]; ring
  refine ⟨fun hsum ↦ ?_, fun hu_eq ↦ ?_⟩
  · have hsqrt_eq : Real.sqrt (invasionDiscriminant om u) = 2 / 3 - u := by
      dsimp only [v] at hsum; rw [invasionEta_apply] at hsum; linarith
    have hsq_eq : invasionDiscriminant om u = (2 / 3 - u) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt hΔ_nn]
    have h := eq_of_sq_eq_sq_of_nonneg (div_pos hom.1 hpos3).le hu23.le (by linarith)
    linarith
  · have hsq_om : (om / Real.sqrt 3) ^ 2 = (2 / 3 - u) ^ 2 := by rw [hu_eq]; ring
    have hΔ_eq : invasionDiscriminant om u = (2 / 3 - u) ^ 2 := by linarith
    dsimp only [v]; rw [invasionEta_apply, hΔ_eq, Real.sqrt_sq hu23.le]; ring

/-- Membership characterization: $2/3 - \omega/\sqrt{3} \in \mathcal{I}_\omega \iff
\omega \le 1/\sqrt{3}$ for $\omega \in (0, 1)$. -/
theorem continuousDiffusivityRoot_mem_invasionInterval_iff {om : ℝ} (hom : om ∈ Ioo (0 : ℝ) 1) :
    2 / 3 - om / Real.sqrt 3 ∈ invasionInterval om ↔ om ≤ 1 / Real.sqrt 3 := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt3_2 : Real.sqrt 3 < 2 := by nlinarith
  have hlt3_3 : Real.sqrt 3 < 3 := by nlinarith
  have hleft : 2 / 3 - 2 * om / 3 ≤ 2 / 3 - om / Real.sqrt 3 := by
    have hdiv : om / Real.sqrt 3 ≤ 2 * om / 3 := by
      rw [div_le_div_iff₀ hpos3 (by norm_num)]; nlinarith [hom.1]
    linarith
  rw [mem_invasionInterval_iff, and_iff_right hleft, invasionRightEndpoint_apply]
  split_ifs with hle
  · have hright : 2 / 3 - om / Real.sqrt 3 ≤ 2 / 3 - om / 3 := by
      have hdiv : om / 3 ≤ om / Real.sqrt 3 := by
        rw [div_le_div_iff₀ (by norm_num) hpos3]; nlinarith [hom.1]
      linarith
    have hom_le : om ≤ 1 / Real.sqrt 3 :=
      hle.trans ((div_le_div_iff₀ (by norm_num) hpos3).mpr (by linarith))
    exact ⟨fun _ ↦ hom_le, fun _ ↦ hright⟩
  · push Not at hle
    have hdiff_id : (1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)) -
        (2 / 3 - om / Real.sqrt 3) =
        (2 * om - Real.sqrt 3 / 3 - Real.sqrt (4 * om ^ 2 - 1)) / (2 * Real.sqrt 3) := by
      field_simp [hpos3.ne']; ring
    have h2om_pos : 0 < 2 * om - Real.sqrt 3 / 3 := by linarith
    have hrew : (2 / 3 - om / Real.sqrt 3 ≤
        1 / 2 - Real.sqrt (4 * om ^ 2 - 1) / (2 * Real.sqrt 3)) ↔
        Real.sqrt (4 * om ^ 2 - 1) ≤ 2 * om - Real.sqrt 3 / 3 := by
      rw [← sub_nonneg, hdiff_id, div_nonneg_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨by linarith, by positivity⟩⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · exfalso; linarith
    have hrhs : (2 * om - Real.sqrt 3 / 3) ^ 2 =
        4 * om ^ 2 - 4 / 3 * (om * Real.sqrt 3) + 1 / 3 := by ring_nf; rw [hsq3]; ring
    rw [hrew, Real.sqrt_le_left h2om_pos.le, hrhs, le_div_iff₀ hpos3]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Right state `admissibleMap P β (2/3 - ω/√3) = 2/3 + ω/√3` when $\omega \le 1/\sqrt{3}$. -/
theorem admissibleMap_continuousDiffusivityRoot {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hle : invasionOmega D_i D_g ≤ 1 / Real.sqrt 3) :
    admissibleMap (invasionPotential D_i D_g) (invasionBeta D_i D_g)
      (2 / 3 - invasionOmega D_i D_g / Real.sqrt 3) =
      2 / 3 + invasionOmega D_i D_g / Real.sqrt 3 := by
  have hom := invasionOmega_mem_Ioo hDg hDi
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set om := invasionOmega D_i D_g
  have hmem := (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mpr hle
  rw [eqOn_admissibleMap_invasionEta hDg hDi hmem, invasionEta_apply]
  have hΔ : invasionDiscriminant om (2 / 3 - om / Real.sqrt 3) = (om / Real.sqrt 3) ^ 2 := by
    rw [invasionDiscriminant_apply]
    calc -3 * (2 / 3 - om / Real.sqrt 3) ^ 2 + 4 * (2 / 3 - om / Real.sqrt 3) - 4 / 3 +
            4 * om ^ 2 / 3
        = -3 * (om / Real.sqrt 3) ^ 2 + 4 * om ^ 2 / 3 := by ring
      _ = (om / Real.sqrt 3) ^ 2 := by rw [div_pow, hsq3]; ring
  rw [hΔ, Real.sqrt_sq (div_pos hom.1 hpos3).le]; ring

/-- Existence of an admissible shock pair with continuous diffusivity $D(\varphi_\ell) =
D(\varphi_r)$ holds if and only if $\omega \le 1/\sqrt{3}$. -/
theorem exists_admissibleShockPair_diffusivity_eq_iff {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i) :
    let P := invasionPotential D_i D_g
    (∃ φ_l φ_r : ℝ,
      IsAdmissibleShockPair P (invasionAlpha D_i D_g) (invasionBeta D_i D_g) φ_l φ_r ∧
        diffusivity P φ_l = diffusivity P φ_r) ↔
      invasionOmega D_i D_g ≤ 1 / Real.sqrt 3 := by
  have hom := invasionOmega_mem_Ioo hDg hDi
  obtain ⟨hα0, hαβ, _⟩ := invasionAlpha_lt_invasionBeta hDg hDi
  have hP := contDiffOn_invasionPotential D_i D_g
  have hcondP := isConditionP_invasionPotential hDg hDi
  set P := invasionPotential D_i D_g; set om := invasionOmega D_i D_g
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro ⟨φ_l, φ_r, hpair, hD⟩
    obtain ⟨hmem, rfl⟩ := (isAdmissibleShockPair_iff_admissibleMap hP hα0 hαβ hcondP).mp hpair
    rw [admissibleInterval_invasionPotential hDg hDi] at hmem
    have hroot := (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem).mp hD
    exact (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mp (hroot ▸ hmem)
  · set u_star := 2 / 3 - om / Real.sqrt 3
    have hmem := (continuousDiffusivityRoot_mem_invasionInterval_iff hom).mpr hle
    have hmem' : u_star ∈ admissibleInterval P (invasionAlpha D_i D_g) (invasionBeta D_i D_g) := by
      rwa [admissibleInterval_invasionPotential hDg hDi]
    exact ⟨u_star, admissibleMap P (invasionBeta D_i D_g) u_star,
      (isAdmissibleShockPair_iff_admissibleMap hP hα0 hαβ hcondP).mpr ⟨hmem', rfl⟩,
      (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem).mpr rfl⟩

/-- For $\omega \in (0, 1/\sqrt{3}]$, $u^* = 2/3 - \omega/\sqrt{3} \in \mathcal{I}_\omega$ is the
unique global maximizer of `invasionJump ω` on $\mathcal{I}_\omega$. -/
theorem invasionJump_lt_of_ne {om : ℝ}
    (hom : om ∈ Ioc (0 : ℝ) (1 / Real.sqrt 3)) :
    let u_star := 2 / 3 - om / Real.sqrt 3
    u_star ∈ invasionInterval om ∧
      ∀ u ∈ invasionInterval om, u ≠ u_star →
        invasionJump om u < invasionJump om u_star := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hom_lt1 : om < 1 := hom.2.trans_lt ((div_lt_one hpos3).mpr (by nlinarith))
  set u_star := 2 / 3 - om / Real.sqrt 3
  have hmem_star : u_star ∈ invasionInterval om :=
    (continuousDiffusivityRoot_mem_invasionInterval_iff ⟨hom.1, hom_lt1⟩).mpr hom.2
  refine ⟨hmem_star, fun u hu hne ↦ ?_⟩
  have hu_sub := invasionInterval_subset_Icc ⟨hom.1, hom_lt1⟩ hu
  have hΔ_nn := invasionDiscriminant_nonneg_of_mem hom.1 hu_sub
  set A := 2 - 3 * u
  set B := Real.sqrt (invasionDiscriminant om u)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hsum_sq : A ^ 2 + 3 * B ^ 2 = 4 * om ^ 2 := by
    dsimp only [A, B]; rw [Real.sq_sqrt hΔ_nn, invasionDiscriminant_apply]; ring
  have hcs : 3 * (A + B) ^ 2 + (A - 3 * B) ^ 2 = 16 * om ^ 2 := by linear_combination 4 * hsum_sq
  have hΔ_star : invasionDiscriminant om u_star = (om / Real.sqrt 3) ^ 2 := by
    dsimp only [u_star]; rw [invasionDiscriminant_apply]
    calc -3 * (2 / 3 - om / Real.sqrt 3) ^ 2 + 4 * (2 / 3 - om / Real.sqrt 3) - 4 / 3 +
            4 * om ^ 2 / 3
        = -3 * (om / Real.sqrt 3) ^ 2 + 4 * om ^ 2 / 3 := by ring
      _ = (om / Real.sqrt 3) ^ 2 := by rw [div_pow, hsq3]; ring
  have hj_star : invasionJump om u_star = 2 * om / Real.sqrt 3 := by
    rw [invasionJump_apply, invasionEta_apply, hΔ_star, Real.sqrt_sq (div_pos hom.1 hpos3).le]
    dsimp only [u_star]; ring
  have hj_u : invasionJump om u = (A + B) / 2 := by
    rw [invasionJump_apply, invasionEta_apply]; dsimp only [A, B]; ring
  have hA3B_ne : A - 3 * B ≠ 0 := fun h0 ↦ by
    have hAB : A = 3 * B := sub_eq_zero.mp h0
    have hB_sq : B ^ 2 = (om / Real.sqrt 3) ^ 2 := by
      rw [div_pow, hsq3]; rw [hAB] at hsum_sq; linarith
    have hB_eq := eq_of_sq_eq_sq_of_nonneg hB_nn (div_pos hom.1 hpos3).le hB_sq
    have hA_eq : 2 - 3 * u = 3 * (om / Real.sqrt 3) := hAB.trans (by rw [hB_eq])
    exact hne (by dsimp only [u_star]; linarith)
  have hlt_sq : 3 * (A + B) ^ 2 < 16 * om ^ 2 := by nlinarith [sq_pos_of_ne_zero hA3B_ne]
  have hrhs_sq : 3 * (4 * om / Real.sqrt 3) ^ 2 = 16 * om ^ 2 := by rw [div_pow, hsq3]; ring
  have hAB_lt : A + B < 4 * om / Real.sqrt 3 := by
    by_contra! hge
    have hle := pow_le_pow_left₀ (div_pos (by linarith [hom.1]) hpos3).le hge 2
    linarith
  have hhalf_div : (4 * om / Real.sqrt 3) / 2 = 2 * om / Real.sqrt 3 := by ring
  rw [hj_u, hj_star]; linarith

/-- For $\omega \in (1/\sqrt{3}, 1)$, `invasionJump ω` is strictly increasing on
$\mathcal{I}_\omega$. -/
theorem strictMonoOn_invasionJump {om : ℝ}
    (hom : om ∈ Ioo (1 / Real.sqrt 3) 1) :
    StrictMonoOn (invasionJump om) (invasionInterval om) := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hom_pos : 0 < om := lt_trans (div_pos zero_lt_one hpos3) hom.1
  have hb_lt_star : invasionRightEndpoint om < 2 / 3 - om / Real.sqrt 3 := by
    by_contra! hge
    have hmem : 2 / 3 - om / Real.sqrt 3 ∈ invasionInterval om := by
      refine ⟨?_, hge⟩
      have hdiv : om / Real.sqrt 3 ≤ 2 * om / 3 := by
        rw [div_le_div_iff₀ hpos3 (by norm_num)]; nlinarith
      linarith
    exact hom.1.not_ge ((continuousDiffusivityRoot_mem_invasionInterval_iff ⟨hom_pos, hom.2⟩).mp
      hmem)
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  have hu₁_sub := invasionInterval_subset_Icc ⟨hom_pos, hom.2⟩ hu₁
  have hu₂_sub := invasionInterval_subset_Icc ⟨hom_pos, hom.2⟩ hu₂
  have hu₂_lt : u₂ < 2 / 3 - om / Real.sqrt 3 := lt_of_le_of_lt hu₂.2 hb_lt_star
  set A₁ := 2 - 3 * u₁; set A₂ := 2 - 3 * u₂
  set B₁ := Real.sqrt (invasionDiscriminant om u₁)
  set B₂ := Real.sqrt (invasionDiscriminant om u₂)
  have h3om : 3 * (om / Real.sqrt 3) = Real.sqrt 3 * om := by
    field_simp [hpos3.ne']; ring_nf; rw [hsq3]
  have hA₂_gt : Real.sqrt 3 * om < A₂ := by dsimp only [A₂]; linarith
  have hA₁_gt : A₂ < A₁ := by dsimp only [A₁, A₂]; linarith
  have hsq₁ : A₁ ^ 2 + 3 * B₁ ^ 2 = 4 * om ^ 2 := by
    dsimp only [A₁, B₁]
    rw [Real.sq_sqrt (invasionDiscriminant_nonneg_of_mem hom_pos hu₁_sub),
      invasionDiscriminant_apply]; ring
  have hsq₂ : A₂ ^ 2 + 3 * B₂ ^ 2 = 4 * om ^ 2 := by
    dsimp only [A₂, B₂]
    rw [Real.sq_sqrt (invasionDiscriminant_nonneg_of_mem hom_pos hu₂_sub),
      invasionDiscriminant_apply]; ring
  have hB₂_pos : 0 < B₂ := Real.sqrt_pos.mpr <| by
    rw [invasionDiscriminant_eq_roots]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_lt hu₁.1 hu₁₂)))
      (by linarith [hu₂_sub.2])
  have h3B_lt : ∀ {A B : ℝ}, Real.sqrt 3 * om < A → 0 ≤ B → A ^ 2 + 3 * B ^ 2 = 4 * om ^ 2 →
      3 * B < Real.sqrt 3 * om := fun {A B} hA hB hsq ↦ by
    have hAsq : 3 * om ^ 2 < A ^ 2 := by
      have : (Real.sqrt 3 * om) ^ 2 = 3 * om ^ 2 := by rw [mul_pow, hsq3]
      nlinarith [mul_pos hpos3 hom_pos]
    have hBsq : (Real.sqrt 3 * B) ^ 2 < om ^ 2 := by rw [mul_pow, hsq3]; linarith
    have hlt : Real.sqrt 3 * B < om := by nlinarith [mul_nonneg hpos3.le hB]
    have hmul := mul_lt_mul_of_pos_left hlt hpos3
    rw [← mul_assoc, ← sq, hsq3] at hmul; exact hmul
  have hsum_B : 3 * (B₂ + B₁) < A₁ + A₂ := by
    linarith [h3B_lt (hA₂_gt.trans hA₁_gt) (Real.sqrt_nonneg _) hsq₁,
      h3B_lt hA₂_gt hB₂_pos.le hsq₂]
  have hdiff_sq : 3 * (B₂ - B₁) * (B₂ + B₁) = (A₁ - A₂) * (A₁ + A₂) := by
    linear_combination hsq₂ - hsq₁
  have hBB_pos : 0 < B₂ + B₁ := add_pos_of_pos_of_nonneg hB₂_pos (Real.sqrt_nonneg _)
  have hAA_pos : 0 < (A₁ - A₂) * (A₁ + A₂) :=
    mul_pos (by linarith) (by linarith [mul_pos hpos3 hom_pos])
  have hB_diff_pos : 0 < B₂ - B₁ := by
    by_contra! hle
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hBB_pos.le).not_gt (hdiff_sq ▸ hAA_pos)
  have hmul_lt : (A₁ - A₂) * (A₁ + A₂) < (B₂ - B₁) * (A₁ + A₂) := by
    calc (A₁ - A₂) * (A₁ + A₂) = (B₂ - B₁) * (3 * (B₂ + B₁)) := by linear_combination -hdiff_sq
      _ < (B₂ - B₁) * (A₁ + A₂) := mul_lt_mul_of_pos_left hsum_B hB_diff_pos
  have hAB := lt_of_mul_lt_mul_right hmul_lt (by linarith [mul_pos hpos3 hom_pos])
  rw [invasionJump_apply, invasionJump_apply, invasionEta_apply, invasionEta_apply]
  dsimp only [A₁, A₂, B₁, B₂] at hAB; linarith

/-- For $\omega \in (1/\sqrt{3}, 1)$, `invasionRightEndpoint ω` is the unique global maximizer of
`invasionJump ω` on $\mathcal{I}_\omega$. -/
theorem invasionJump_lt_rightEndpoint_of_ne {om : ℝ}
    (hom : om ∈ Ioo (1 / Real.sqrt 3) 1) :
    let u_star := invasionRightEndpoint om
    u_star ∈ invasionInterval om ∧
      ∀ u ∈ invasionInterval om, u ≠ u_star →
        invasionJump om u < invasionJump om u_star := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hhalf_lt : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hpos3]; nlinarith
  have hbds := invasionRightEndpoint_bounds_gt_half ⟨hhalf_lt.trans hom.1, hom.2⟩
  have hmem : invasionRightEndpoint om ∈ invasionInterval om := by
    rw [mem_invasionInterval_iff, invasionRightEndpoint_apply]
    split_ifs with hle
    · linarith [hhalf_lt.trans hom.1]
    · exact ⟨hbds.2.1.le, le_rfl⟩
  exact ⟨hmem, fun u hu hne ↦ strictMonoOn_invasionJump hom hu hmem (lt_of_le_of_ne hu.2 hne)⟩

/-- Critical threshold coincidence at $\omega = 1/\sqrt{3}$: $1/3$ equals both the
continuous-diffusivity root and `invasionRightEndpoint (1 / √3)`, satisfies
$D(1/3) = D(\eta(1/3))$, and uniquely maximizes `invasionJump`. -/
theorem invasion_critical_omega_summary {D_i D_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hom_eq : invasionOmega D_i D_g = 1 / Real.sqrt 3) :
    let P := invasionPotential D_i D_g
    let om := invasionOmega D_i D_g
    (1 / 3 : ℝ) = 2 / 3 - om / Real.sqrt 3 ∧
      (1 / 3 : ℝ) = invasionRightEndpoint om ∧
      (1 / 3 : ℝ) ∈ invasionInterval om ∧
      diffusivity P (1 / 3) = diffusivity P (admissibleMap P (invasionBeta D_i D_g) (1 / 3)) ∧
      ∀ u ∈ invasionInterval om, u ≠ 1 / 3 → invasionJump om u < invasionJump om (1 / 3) := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set om := invasionOmega D_i D_g
  have h1 : (1 / 3 : ℝ) = 2 / 3 - om / Real.sqrt 3 := by
    rw [hom_eq, div_div, ← sq, hsq3]; norm_num
  have hhalf_lt : (1 / 2 : ℝ) < om := by
    rw [hom_eq, div_lt_div_iff₀ (by norm_num) hpos3]; nlinarith
  have h2 : (1 / 3 : ℝ) = invasionRightEndpoint om := by
    rw [invasionRightEndpoint_apply]
    split_ifs with hle
    · linarith
    · rw [hom_eq, show 4 * (1 / Real.sqrt 3) ^ 2 - 1 = (1 / Real.sqrt 3) ^ 2 by
        rw [div_pow, one_pow, hsq3]; norm_num, Real.sqrt_sq (div_pos zero_lt_one hpos3).le]
      field_simp [hpos3.ne']; rw [hsq3]; norm_num
  obtain ⟨hmem_star, hmax⟩ := invasionJump_lt_of_ne (om := om) ⟨by linarith, hom_eq.le⟩
  rw [← h1] at hmem_star hmax
  exact ⟨h1, h2, hmem_star, (invasionDiffusivity_eq_admissibleMap_iff hDg hDi hmem_star).mpr h1,
    hmax⟩

/-! ### 4. Flux Supremum Estimates for Speed Bounds -/

private theorem fluxBoundSup_le_of_le_mul {b L : ℝ} {K : ℝ → ℝ} (hb : b < 1)
    (hK_cont : ContinuousOn K (Icc b 1)) (hK_pos : ∀ u ∈ Ioo b 1, 0 < K u)
    (hL0 : 0 ≤ L) (hL : ∀ u ∈ Ioc b 1, K u ≤ L * (u - b)) :
    fluxBoundSup b K ≤ L := by
  rw [fluxBoundSup_def]
  refine csSup_le ⟨_, ⟨1, ⟨hb, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hint := intervalIntegrable_div_sub hb hK_cont hK_pos ⟨L, hL0, hL⟩ hφ
  have hle : ∫ σ in b..φ, K σ / (σ - b) ≤ ∫ _ in b..φ, L := by
    refine intervalIntegral.integral_mono_on hφ.1.le hint intervalIntegrable_const fun σ hσ ↦ ?_
    rcases eq_or_lt_of_le hσ.1 with rfl | hbσ
    · simpa [sub_self] using hL0
    · exact (div_le_iff₀ (sub_pos.mpr hbσ)).mpr (hL σ ⟨hbσ, hσ.2.trans hφ.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [inv_mul_le_iff₀ (sub_pos.mpr hφ.1)]; linarith

private theorem invasion_flux_right_props {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let β := invasionBeta D_i D_g
    invasionBeta D_i D_g < 1 ∧
      ContinuousOn (fun u ↦ diffusivity P u * g u) (Icc β 1) ∧
      (∀ u ∈ Ioo β 1, 0 < diffusivity P u * g u) ∧
      0 ≤ β * lam_g * D_g ∧
      (∀ u ∈ Ioc β 1, diffusivity P u * g u ≤ β * lam_g * D_g * (u - β)) := by
  have hki := sub_pos_of_isInvasionReactionAdmissible hDg hDi hadm
  obtain ⟨hord, hG⟩ := isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm
  obtain ⟨rfl, hlam_g, _, _⟩ := hadm
  obtain ⟨hom0, _⟩ := invasionOmega_mem_Ioo hDg hDi
  have hP := contDiffOn_invasionPotential D_i D_g
  have hcondP := isConditionP_invasionPotential hDg hDi
  set P := invasionPotential D_i D_g; set g := invasionReaction lam_i lam_g k_i 0
  set α := invasionAlpha D_i D_g; set β := invasionBeta D_i D_g
  set γ := invasionGamma lam_i lam_g k_i
  have hα0 : 0 < α := hord.1; have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have hβ1 : β < 1 := hord.2.2.2; have hsum : 0 < k_i - lam_i + lam_g := by linarith
  have hD1 : 3 * (D_i - D_g) * (1 - α) * (1 - β) = D_g := by
    have h := invasionDiffusivity_eq_mul_roots hDg hDi 1; rw [invasionDiffusivity_apply] at h
    linarith
  have hg1 : (k_i - lam_i + lam_g) * (1 - γ) = lam_g := by
    dsimp only [γ]; rw [invasionGamma_apply]; field_simp [hsum.ne']; ring
  refine ⟨hβ1, ((continuousOn_diffusivity hP).mono (Icc_subset_Icc_left (hα0.trans hαβ).le)).mul
    (contDiff_invasionReaction lam_i lam_g k_i 0).continuous.continuousOn,
    fun u hu ↦ mul_pos (hcondP.1 u (Or.inr hu)) (hG.2.2.2 u ⟨hord.2.2.1.trans hu.1, hu.2⟩),
    mul_nonneg (mul_nonneg (hα0.trans hαβ).le hlam_g.le) hDg.le, fun u hu ↦ ?_⟩
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨((hα0.trans hαβ).trans hu.1).le, hu.2⟩
  dsimp only [g]
  rw [diffusivity_invasionPotential D_i D_g u hu01,
    invasionDiffusivity_eq_mul_roots hDg hDi u, invasionReaction_eq_mul_roots hsum.ne' u]
  have hβ_gt_half : 1 / 2 < β := by dsimp only [β]; rw [invasionBeta_apply]; linarith
  have hu_quad : u * (1 - u) ≤ β * (1 - β) := by
    have hid : β * (1 - β) - u * (1 - u) = (u - β) * (u + β - 1) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hu.1.le) (by linarith [hu.1] : 0 ≤ u + β - 1)]
  have hprod_le : (u * (1 - u)) * ((u - α) * (u - γ)) ≤
      (β * (1 - β)) * ((1 - α) * (1 - γ)) := by
    refine mul_le_mul hu_quad ?_
      (mul_nonneg (sub_nonneg.mpr (hαβ.trans hu.1).le) (sub_nonneg.mpr (hord.2.2.1.trans hu.1).le))
      (mul_nonneg (hα0.trans hαβ).le (sub_nonneg.mpr hβ1.le))
    exact mul_le_mul (sub_le_sub_right hu.2 α) (sub_le_sub_right hu.2 γ)
      (sub_nonneg.mpr (hord.2.2.1.trans hu.1).le) (sub_nonneg.mpr (hαβ.trans hβ1).le)
  have hcoeff_pos : 0 ≤ 3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - β) :=
    mul_nonneg (mul_nonneg (by linarith) hsum.le) (sub_nonneg.mpr hu.1.le)
  calc 3 * (D_i - D_g) * (u - α) * (u - β) * ((k_i - lam_i + lam_g) * u * (1 - u) * (u - γ))
      = (3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - β)) *
          ((u * (1 - u)) * ((u - α) * (u - γ))) := by ring
    _ ≤ (3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - β)) *
          ((β * (1 - β)) * ((1 - α) * (1 - γ))) := mul_le_mul_of_nonneg_left hprod_le hcoeff_pos
    _ = β * ((k_i - lam_i + lam_g) * (1 - γ)) * (3 * (D_i - D_g) * (1 - α) * (1 - β)) *
          (u - β) := by ring
    _ = β * lam_g * D_g * (u - β) := by rw [hg1, hD1]

/-- Upper flux-supremum estimate on $(\beta, 1]$:
`fluxBoundSup β (fun u ↦ diffusivity P u * g u) < λ_g * D_g`. -/
theorem fluxBoundSup_invasion_right_lt {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    fluxBoundSup (invasionBeta D_i D_g) (fun u ↦ diffusivity P u * g u) < lam_g * D_g := by
  obtain ⟨hβ1, hK_cont, hK_pos, hL0, hL⟩ := invasion_flux_right_props hDg hDi hadm
  exact (fluxBoundSup_le_of_le_mul hβ1 hK_cont hK_pos hL0 hL).trans_lt
    (by nlinarith [mul_pos hadm.2.1 hDg])

/-- Explicit upper bound `criticalFluxSpeed β (fun u ↦ diffusivity P u * g u) < 2 * √(λ_g * D_g)`
on the right critical speed. -/
theorem criticalFluxSpeed_invasion_right_lt {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    criticalFluxSpeed (invasionBeta D_i D_g) (fun u ↦ diffusivity P u * g u) <
      2 * Real.sqrt (lam_g * D_g) := by
  obtain ⟨hβ1, hK_cont, hK_pos, hL0, hL⟩ := invasion_flux_right_props hDg hDi hadm
  have hflux_pos := fluxBoundSup_pos hβ1 hK_cont hK_pos ⟨_, hL0, hL⟩
  exact (criticalFluxSpeed_le_two_mul_sqrt hβ1 hK_cont hK_pos ⟨_, hL0, hL⟩).trans_lt
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hflux_pos.le
      (fluxBoundSup_invasion_right_lt hDg hDi hadm)) (by norm_num))

private theorem invasion_flux_left_props {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    let b := 1 - invasionAlpha D_i D_g
    b < 1 ∧
      ContinuousOn (fun u ↦ diffusivity (tildeFun P) u * tildeFun g u) (Icc b 1) ∧
      (∀ u ∈ Ioo b 1, 0 < diffusivity (tildeFun P) u * tildeFun g u) ∧
      0 ≤ (3 / 4) * (D_i - D_g) * (k_i - lam_i) ∧
      (∀ u ∈ Ioc b 1,
        diffusivity (tildeFun P) u * tildeFun g u ≤
          (3 / 4) * (D_i - D_g) * (k_i - lam_i) * (u - b)) := by
  have hki := sub_pos_of_isInvasionReactionAdmissible hDg hDi hadm
  obtain ⟨hord, hG⟩ := isOrderedThresholds_and_isConditionG_invasionReaction hDg hDi hadm
  obtain ⟨rfl, hlam_g, _, _⟩ := hadm
  have hP := contDiffOn_invasionPotential D_i D_g
  have hcondP := isConditionP_invasionPotential hDg hDi
  set P := invasionPotential D_i D_g; set g := invasionReaction lam_i lam_g k_i 0
  set α := invasionAlpha D_i D_g; set β := invasionBeta D_i D_g
  set γ := invasionGamma lam_i lam_g k_i
  have hα0 : 0 < α := hord.1; have hαβ : α < β := hord.2.1.trans hord.2.2.1
  have hβ1 : β < 1 := hord.2.2.2; have hb1 : 1 - α < 1 := sub_lt_self 1 hα0
  have hsum : 0 < k_i - lam_i + lam_g := by linarith
  have hP_tilde := contDiffOn_tildeFun hP
  have hcondP_tilde := hcondP.tilde hα0 hαβ hβ1 hP
  have hgγ : (k_i - lam_i + lam_g) * γ = k_i - lam_i := by
    dsimp only [γ]; rw [invasionGamma_apply]; field_simp [hsum.ne']
  refine ⟨hb1, ((continuousOn_diffusivity hP_tilde).mono
      (Icc_subset_Icc_left (sub_nonneg.mpr (hαβ.trans hβ1).le))).mul
      (continuousOn_tildeFun
        (contDiff_invasionReaction lam_i lam_g k_i 0).continuous.continuousOn |>.mono
          (Icc_subset_Icc_left (sub_nonneg.mpr (hαβ.trans hβ1).le))),
    fun u hu ↦ mul_pos (hcondP_tilde.1 u (Or.inr hu))
      (hG.tilde.2.2.2 u ⟨hord.tilde.2.2.1.trans hu.1, hu.2⟩),
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hki.le, fun u hu ↦ ?_⟩
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hαβ, hβ1, hu.1], hu.2⟩
  set s := 1 - u
  have hs0 : 0 ≤ s := sub_nonneg.mpr hu.2
  have hsα : s < α := by dsimp only [s]; linarith [hu.1]
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, (hsα.trans (hαβ.trans hβ1)).le⟩
  rw [diffusivity_tildeFun hP u hu01, barFun_apply, tildeFun_apply]
  change diffusivity P s * -g s ≤ _
  dsimp only [g]
  rw [diffusivity_invasionPotential D_i D_g s hs01,
    invasionDiffusivity_eq_mul_roots hDg hDi s, invasionReaction_eq_mul_roots hsum.ne' s]
  have hs_quad : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hprod_le : (s * (1 - s)) * ((β - s) * (γ - s)) ≤ (1 / 4) * (1 * γ) := by
    refine mul_le_mul hs_quad ?_
      (mul_nonneg (sub_nonneg.mpr (hsα.trans hαβ).le) (sub_nonneg.mpr (hsα.trans hord.2.1).le))
      (by norm_num)
    exact mul_le_mul (by linarith) (by linarith)
      (sub_nonneg.mpr (hsα.trans hord.2.1).le) zero_le_one
  have hcoeff_pos : 0 ≤ 3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - (1 - α)) :=
    mul_nonneg (mul_nonneg (by linarith) hsum.le) (sub_nonneg.mpr hu.1.le)
  calc 3 * (D_i - D_g) * (s - α) * (s - β) * -((k_i - lam_i + lam_g) * s * (1 - s) * (s - γ))
      = (3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - (1 - α))) *
          ((s * (1 - s)) * ((β - s) * (γ - s))) := by dsimp only [s]; ring
    _ ≤ (3 * (D_i - D_g) * (k_i - lam_i + lam_g) * (u - (1 - α))) * ((1 / 4) * (1 * γ)) :=
        mul_le_mul_of_nonneg_left hprod_le hcoeff_pos
    _ = (3 / 4) * (D_i - D_g) * ((k_i - lam_i + lam_g) * γ) * (u - (1 - α)) := by ring
    _ = (3 / 4) * (D_i - D_g) * (k_i - lam_i) * (u - (1 - α)) := by rw [hgγ]

/-- Dual flux-supremum estimate on $(1 - \alpha, 1]$ corresponding to $[0, \alpha)$:
`fluxBoundSup (1 - α) (fun u ↦ diffusivity (tildeFun P) u * tildeFun g u) < D_i * (k_i - λ_i)`. -/
theorem fluxBoundSup_invasion_left_lt {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    fluxBoundSup (1 - invasionAlpha D_i D_g)
      (fun u ↦ diffusivity (tildeFun P) u * tildeFun g u) < D_i * (k_i - lam_i) := by
  have hki := sub_pos_of_isInvasionReactionAdmissible hDg hDi hadm
  obtain ⟨hb1, hK_cont, hK_pos, hL0, hL⟩ := invasion_flux_left_props hDg hDi hadm
  exact (fluxBoundSup_le_of_le_mul hb1 hK_cont hK_pos hL0 hL).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) hki)

/-- Explicit upper bound `criticalFluxSpeed (1 - α) (fun u ↦ diffusivity (tildeFun P) u *
tildeFun g u) < 2 * √(D_i * (k_i - λ_i))` on the reflected left critical speed. -/
theorem criticalFluxSpeed_invasion_left_lt {D_i D_g lam_i lam_g k_i k_g : ℝ}
    (hDg : 0 < D_g) (hDi : 4 * D_g < D_i)
    (hadm : IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) :
    let P := invasionPotential D_i D_g
    let g := invasionReaction lam_i lam_g k_i k_g
    criticalFluxSpeed (1 - invasionAlpha D_i D_g)
      (fun u ↦ diffusivity (tildeFun P) u * tildeFun g u) <
      2 * Real.sqrt (D_i * (k_i - lam_i)) := by
  obtain ⟨hb1, hK_cont, hK_pos, hL0, hL⟩ := invasion_flux_left_props hDg hDi hadm
  have hflux_pos := fluxBoundSup_pos hb1 hK_cont hK_pos ⟨_, hL0, hL⟩
  exact (criticalFluxSpeed_le_two_mul_sqrt hb1 hK_cont hK_pos ⟨_, hL0, hL⟩).trans_lt
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hflux_pos.le
      (fluxBoundSup_invasion_left_lt hDg hDi hadm)) (by norm_num))

/-- Concrete parameter inhabitation across all three $\omega$ regimes: $\omega \le 1/2$,
$\omega = 1/\sqrt{3}$, and $\omega > 1/\sqrt{3}$. -/
theorem exists_invasionParameters_all_regimes :
    (∃ D_i D_g lam_i lam_g k_i k_g : ℝ, 0 < D_g ∧ 4 * D_g < D_i ∧
      invasionOmega D_i D_g ≤ 1 / 2 ∧
      IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) ∧
    (∃ D_i D_g lam_i lam_g k_i k_g : ℝ, 0 < D_g ∧ 4 * D_g < D_i ∧
      invasionOmega D_i D_g = 1 / Real.sqrt 3 ∧
      IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) ∧
    (∃ D_i D_g lam_i lam_g k_i k_g : ℝ, 0 < D_g ∧ 4 * D_g < D_i ∧
      1 / Real.sqrt 3 < invasionOmega D_i D_g ∧
      IsInvasionReactionAdmissible D_i D_g lam_i lam_g k_i k_g) := by
  have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨5, 1, 1, 1 / 2, 2, 0, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨11 / 2, 1, 1, 1 / 2, 2, 0, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨7, 1, 1, 1 / 2, 2, 0, by norm_num, by norm_num, ?_, ?_⟩⟩
  · rw [invasionOmega_apply, show (5 - 4 * (1 : ℝ)) / (5 - 1) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [isInvasionReactionAdmissible_iff, invasionOmega_apply,
      show (5 - 4 * (1 : ℝ)) / (5 - 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [invasionOmega_apply, show (11 / 2 - 4 * (1 : ℝ)) / (11 / 2 - 1) =
      (1 / Real.sqrt 3) ^ 2 by rw [div_pow, one_pow, hsq3]; norm_num,
      Real.sqrt_sq (div_pos zero_lt_one hpos3).le]
  · have hom : invasionOmega (11 / 2) 1 = 1 / Real.sqrt 3 := by
      rw [invasionOmega_apply, show (11 / 2 - 4 * (1 : ℝ)) / (11 / 2 - 1) =
        (1 / Real.sqrt 3) ^ 2 by rw [div_pow, one_pow, hsq3]; norm_num,
        Real.sqrt_sq (div_pos zero_lt_one hpos3).le]
    have hom_lt1 : (1 / Real.sqrt 3 : ℝ) < 1 := (div_lt_one hpos3).mpr (by nlinarith)
    have hom_pos : (0 : ℝ) < 1 / Real.sqrt 3 := div_pos zero_lt_one hpos3
    rw [isInvasionReactionAdmissible_iff, hom]
    refine ⟨rfl, by norm_num, ?_, ?_⟩
    · rw [show (1 / 2 : ℝ) / (2 - 1) = 1 / 2 by norm_num,
        div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    · rw [show (1 / 2 : ℝ) / (2 - 1) = 1 / 2 by norm_num,
        div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [invasionOmega_apply, one_div, ← Real.sqrt_inv]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · obtain ⟨hom0, hom1⟩ := invasionOmega_mem_Ioo (D_i := 7) (D_g := 1) (by norm_num) (by norm_num)
    rw [isInvasionReactionAdmissible_iff]
    refine ⟨rfl, by norm_num, ?_, ?_⟩
    · rw [show (1 / 2 : ℝ) / (2 - 1) = 1 / 2 by norm_num,
        div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    · rw [show (1 / 2 : ℝ) / (2 - 1) = 1 / 2 by norm_num,
        div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

end

end Papers.arxiv_2604_19595
