module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Epidemic
   Control using Stackelberg Mean Field Game with Budget Constraint", arXiv:2609.19641,
   https://arxiv.org/abs/2609.19641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19641.SMFEWellPosedness
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Necessary Pontryagin Conditions Support: Gateaux Stability and Hamiltonian Taylor Bounds

Perturbation stability, interior unclamping, and exact second-order Hamiltonian Taylor remainder
infrastructure supporting the Stackelberg mean-field equilibrium (SMFE) Pontryagin necessary
conditions (`Theorem 3.1`, completed in `SMFENecessaryEq`) for *Epidemic Control using
Stackelberg Mean Field Game with Budget Constraint* (`arXiv:2609.19641`) in Lean with standard
axioms.

## Main declarations

- `convexBlendPolicy`, `isAdmissiblePolicy_convexBlendPolicy`: convex policy perturbations
  `(1 - ε) θ* + ε θ` preserving `[0, 1]^3 × [0, V]`.
- `minorEquil_sub_le_of_pointwise`, `minorEquil_convexBlend_sub_le`,
  `IsInteriorMinorResp`, `alphaHatS_convexBlend_mem_Icc`: $O(\varepsilon)$ Lipschitz stability of
  `(p_ε, u_ε)` under convex control perturbations and uniform unclamping of `α̂_t(S)`.
- `hamiltonianCtrlGrad`, `inner_hamiltonianCtrlGrad`, `abs_hamiltonianCtrlGrad_le`: control
  gradient `∇_{(λ, v)} H` and uniform coordinate bounds along admissible trajectories.
- `exists_hamiltonian_taylor_bound`, `principalTerminalCost_sub_ge`: uniform second-order Taylor
  remainder bound for `principalHamiltonian` and terminal budget convexity inequality.

## Source correspondence

- `main.tex`:
  - Section `Main Theoretical Results` (preliminary estimates for Theorem 3.1):
    `minorEquil_convexBlend_sub_le`, `alphaHatS_convexBlend_mem_Icc`,
    `exists_hamiltonian_taylor_bound`.

## Formalization Notes

See `SMFENecessaryEq` and `README.md#formalization-notes` for Theorem 3.1 (`eq:smfe_control`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_19641

section GateauxAndAdjointDuality

/-! ### 1. Convex Control Perturbations and $O(\varepsilon)$ Stability -/

/-- Convex combination policy `(1 - ε) θ* + ε θ` on `ℝ`. -/
def convexBlendPolicy (θStar θ : PrincipalPolicy) (ε : ℝ) : PrincipalPolicy where
  lS t := (1 - ε) * θStar.lS t + ε * θ.lS t
  lI t := (1 - ε) * θStar.lI t + ε * θ.lI t
  lR t := (1 - ε) * θStar.lR t + ε * θ.lR t
  v t := (1 - ε) * θStar.v t + ε * θ.v t

@[simp, grind =] theorem convexBlendPolicy_lS (θStar θ : PrincipalPolicy) (ε t : ℝ) :
    (convexBlendPolicy θStar θ ε).lS t = (1 - ε) * θStar.lS t + ε * θ.lS t := rfl
@[simp, grind =] theorem convexBlendPolicy_lI (θStar θ : PrincipalPolicy) (ε t : ℝ) :
    (convexBlendPolicy θStar θ ε).lI t = (1 - ε) * θStar.lI t + ε * θ.lI t := rfl
@[simp, grind =] theorem convexBlendPolicy_lR (θStar θ : PrincipalPolicy) (ε t : ℝ) :
    (convexBlendPolicy θStar θ ε).lR t = (1 - ε) * θStar.lR t + ε * θ.lR t := rfl
@[simp, grind =] theorem convexBlendPolicy_v (θStar θ : PrincipalPolicy) (ε t : ℝ) :
    (convexBlendPolicy θStar θ ε).v t = (1 - ε) * θStar.v t + ε * θ.v t := rfl

/-- Admissibility of `convexBlendPolicy θ* θ ε` for any `ε ∈ [0, 1]` and admissible `θ*, θ`. -/
theorem isAdmissiblePolicy_convexBlendPolicy {prm : ModelParams} {θStar θ : PrincipalPolicy}
    (hStar : IsAdmissiblePolicy prm θStar) (hθ : IsAdmissiblePolicy prm θ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsAdmissiblePolicy prm (convexBlendPolicy θStar θ ε) := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hconv {a b l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
      (1 - ε) * a + ε * b ∈ Icc l u :=
    ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  refine ⟨(measurable_const.mul hStar.1).add (measurable_const.mul hθ.1),
    (measurable_const.mul hStar.2.1).add (measurable_const.mul hθ.2.1),
    (measurable_const.mul hStar.2.2.1).add (measurable_const.mul hθ.2.2.1),
    (measurable_const.mul hStar.2.2.2.1).add (measurable_const.mul hθ.2.2.2.1), fun t ht => ?_⟩
  have hbStar := hStar.2.2.2.2 t ht
  have hbθ := hθ.2.2.2.2 t ht
  exact ⟨hconv hbStar.1 hbθ.1, hconv hbStar.2.1 hbθ.2.1,
    hconv hbStar.2.2.1 hbθ.2.2.1, hconv hbStar.2.2.2 hbθ.2.2.2⟩

/-- Pointwise control difference `(δλ^S, δλ^I, δλ^R, δv)` evaluated at `t` inside `PolicyVec`. -/
def policyDiffVec (θStar θ : PrincipalPolicy) (t : ℝ) : PolicyVec :=
  WithLp.toLp 2 ![θ.lS t - θStar.lS t, θ.lI t - θStar.lI t,
    θ.lR t - θStar.lR t, θ.v t - θStar.v t]

@[simp, grind =] theorem policyDiffVec_zero (θStar θ : PrincipalPolicy) (t : ℝ) :
    policyDiffVec θStar θ t 0 = θ.lS t - θStar.lS t := rfl
@[simp, grind =] theorem policyDiffVec_one (θStar θ : PrincipalPolicy) (t : ℝ) :
    policyDiffVec θStar θ t 1 = θ.lI t - θStar.lI t := rfl
@[simp, grind =] theorem policyDiffVec_two (θStar θ : PrincipalPolicy) (t : ℝ) :
    policyDiffVec θStar θ t 2 = θ.lR t - θStar.lR t := rfl
@[simp, grind =] theorem policyDiffVec_three (θStar θ : PrincipalPolicy) (t : ℝ) :
    policyDiffVec θStar θ t 3 = θ.v t - θStar.v t := rfl

theorem abs_coord_sub_blend_le {a b : ℝ} {ε d : ℝ} (hε : 0 ≤ ε) (h : |a - b| ≤ d) :
    |((1 - ε) * b + ε * a) - b| ≤ ε * d := by
  rw [show (1 - ε) * b + ε * a - b = ε * (a - b) by ring, abs_mul, abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left h hε

private lemma abs_minorHjb_policy_envelope_sub_le' (beta l₁ l₂ Z₁ Z₂ : ℝ) (hbeta : 0 ≤ beta)
    (hl₁ : l₁ ∈ Icc 0 1) (hl₂ : l₂ ∈ Icc 0 1) (w : StateDist) :
    let a l Z0 := clamp01 (minorAlphaHatS beta l 1 Z0 (w .S) (w .I))
    let F l Z0 a' := (l - a') ^ 2 + beta * a' * Z0 * (w .I - w .S)
    |F l₁ Z₁ (a l₁ Z₁) - F l₂ Z₂ (a l₂ Z₂)| ≤
      2 * |l₁ - l₂| + beta * |w .I - w .S| * |Z₁ - Z₂| := by
  intro a F
  have h1 : F l₁ Z₁ (a l₁ Z₁) ≤ F l₁ Z₁ (a l₂ Z₂) := by
    have hgap := minorHjb_quad_opt_gap beta l₁ Z₁ w (a := a l₂ Z₂) (clamp01_mem_Icc _)
    have ha1 : a l₁ Z₁ = clamp01 (l₁ + beta * Z₁ * (w .S - w .I) / 2) := by
      simp only [a, minorAlphaHatS_def, one_mul]
    rw [← ha1] at hgap; linarith [sq_nonneg (a l₂ Z₂ - a l₁ Z₁)]
  have h2 : F l₂ Z₂ (a l₂ Z₂) ≤ F l₂ Z₂ (a l₁ Z₁) := by
    have hgap := minorHjb_quad_opt_gap beta l₂ Z₂ w (a := a l₁ Z₁) (clamp01_mem_Icc _)
    have ha2 : a l₂ Z₂ = clamp01 (l₂ + beta * Z₂ * (w .S - w .I) / 2) := by
      simp only [a, minorAlphaHatS_def, one_mul]
    rw [← ha2] at hgap; linarith [sq_nonneg (a l₁ Z₁ - a l₂ Z₂)]
  have hF_diff (a' : ℝ) (ha' : a' ∈ Icc 0 1) :
      |F l₁ Z₁ a' - F l₂ Z₂ a'| ≤ 2 * |l₁ - l₂| + beta * |w .I - w .S| * |Z₁ - Z₂| := by
    have hsum : |(l₁ - a') + (l₂ - a')| ≤ 2 := by
      have h1a : |l₁ - a'| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hl₁.1, ha'.2], by linarith [hl₁.2, ha'.1]⟩
      have h2a : |l₂ - a'| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hl₂.1, ha'.2], by linarith [hl₂.2, ha'.1]⟩
      exact (abs_add_le _ _).trans (by linarith)
    have hsq : |(l₁ - a') ^ 2 - (l₂ - a') ^ 2| ≤ 2 * |l₁ - l₂| := by
      rw [show (l₁ - a') ^ 2 - (l₂ - a') ^ 2 = ((l₁ - a') + (l₂ - a')) * (l₁ - l₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have hmul : |beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S)| ≤
        beta * |w .I - w .S| * |Z₁ - Z₂| := by
      rw [show beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S) =
          beta * a' * (w .I - w .S) * (Z₁ - Z₂) by ring, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hbeta, abs_of_nonneg ha'.1]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left ha'.2 hbeta).trans_eq (mul_one _)) (abs_nonneg _)))
        (abs_nonneg _)
    rw [show F l₁ Z₁ a' - F l₂ Z₂ a' =
        ((l₁ - a') ^ 2 - (l₂ - a') ^ 2) +
          (beta * a' * Z₁ * (w .I - w .S) - beta * a' * Z₂ * (w .I - w .S)) by dsimp only [F]; ring]
    exact (abs_add_le _ _).trans (add_le_add hsq hmul)
  rw [abs_le]; constructor
  · have h := (abs_le.mp (hF_diff (a l₁ Z₁) (clamp01_mem_Icc _))).1; linarith
  · have h := (abs_le.mp (hF_diff (a l₂ Z₂) (clamp01_mem_Icc _))).2; linarith

private lemma norm_minorHjbSol_sub_le' {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {Z₁ Z₂ : ℝ → ℝ} {dθ dZ : ℝ} (hθ₁ : IsAdmissiblePolicy prm θ₁)
    (hθ₂ : IsAdmissiblePolicy prm θ₂) (hZm₁ : Measurable ((Icc 0 prm.T).indicator Z₁))
    (hZm₂ : Measurable ((Icc 0 prm.T).indicator Z₂))
    (hZb₁ : ∀ s ∈ Icc 0 prm.T, Z₁ s ∈ Icc 0 1) (hZb₂ : ∀ s ∈ Icc 0 prm.T, Z₂ s ∈ Icc 0 1)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ)
    (hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ dZ) :
    ∀ t ∈ Icc 0 prm.T, ‖minorHjbSol prm θ₁ Z₁ t - minorHjbSol prm θ₂ Z₂ t‖ ≤
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        ((2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ) := by
  let u₁ := minorHjbSol prm θ₁ Z₁; let u₂ := minorHjbSol prm θ₂ Z₂
  have hf₁ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ₁ Z₁
    (hθ₁.1.indicator measurableSet_Icc) (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁
  have hf₂ := isCaratheodoryLipschitzOn_minorHjbRhs prm θ₂ Z₂
    (hθ₂.1.indicator measurableSet_Icc) (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂
  have hu₂_int := hf₂.integrableOn_comp (continuousOn_minorHjbSol prm θ₂ Z₂)
  have hbound := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁
    (continuousOn_minorHjbSol prm θ₁ Z₁) (continuousOn_minorHjbSol prm θ₂ Z₂) hu₂_int
    (fun r hr => by
      rw [minorHjbSol_terminal]
      exact minorHjbSol_eq_sub_intervalIntegral (hθ₁.1.indicator measurableSet_Icc)
        (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁ r hr)
    (fun r hr => by
      rw [minorHjbSol_terminal]
      exact minorHjbSol_eq_sub_intervalIntegral (hθ₂.1.indicator measurableSet_Icc)
        (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂ r hr)
  let K : ℝ := (2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ
  have hdθ0 : 0 ≤ dθ := (abs_nonneg _).trans (hdθ 0 (left_mem_Icc.mpr prm.hT.le)).1
  have hdZ0 : 0 ≤ dZ := (abs_nonneg _).trans (hdZ 0 (left_mem_Icc.mpr prm.hT.le))
  have hK0 : 0 ≤ K := by
    have hb := prm.hbeta.le; have hc := prm.hcI.le; have hT := prm.hT.le
    dsimp only [K]; positivity
  intro t ht
  have hd_le : ∀ s ∈ Icc t prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖ ≤ K := fun s hs => by
    have hs0 : s ∈ Icc 0 prm.T := ⟨ht.1.trans hs.1, hs.2⟩
    have hθ₁s := hθ₁.2.2.2.2 s hs0; have hθ₂s := hθ₂.2.2.2.2 s hs0
    have huS := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .S
    have huI := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .I
    have huR := minorHjbSol_mem_Icc hθ₂ hZm₂ hZb₂ hs0 .R
    have hIS : |u₂ s .I - u₂ s .S| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [huI.1, huS.2], by linarith [huI.2, huS.1]⟩
    have hSR : |u₂ s .S - u₂ s .R| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [huS.1, huR.2], by linarith [huS.2, huR.1]⟩
    have hF := abs_minorHjb_policy_envelope_sub_le' prm.beta (θ₁.lS s) (θ₂.lS s) (Z₁ s) (Z₂ s)
      prm.hbeta.le hθ₁s.1 hθ₂s.1 (u₂ s)
    have hv_term : |(θ₁.v s - θ₂.v s) * (u₂ s .S - u₂ s .R)| ≤ prm.cI * prm.T * dθ := by
      rw [abs_mul]; exact (mul_le_mul (hdθ s hs0).2 hSR (abs_nonneg _) hdθ0).trans_eq
        (mul_comm _ _)
    have hS : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .S| ≤ K := by
      simp only [PiLp.sub_apply, minorHjbRhs_apply_S, minorBestRespS_apply,
        clamp01_eq_self hθ₁s.1, clamp01_eq_self hθ₂s.1, clamp01_eq_self (hZb₁ s hs0),
        clamp01_eq_self (hZb₂ s hs0), clampBox_eq_self prm.hV.le hθ₁s.2.2.2,
        clampBox_eq_self prm.hV.le hθ₂s.2.2.2]
      rw [show prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s) (u₂ s .S) (u₂ s .I)) *
            Z₁ s * (u₂ s .S - u₂ s .I) + θ₁.v s * (u₂ s .S - u₂ s .R) -
            (θ₁.lS s - clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
              (u₂ s .S) (u₂ s .I))) ^ 2 -
          (prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s) (u₂ s .S) (u₂ s .I)) *
            Z₂ s * (u₂ s .S - u₂ s .I) + θ₂.v s * (u₂ s .S - u₂ s .R) -
            (θ₂.lS s - clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
              (u₂ s .S) (u₂ s .I))) ^ 2) =
          (θ₁.v s - θ₂.v s) * (u₂ s .S - u₂ s .R) -
            (((θ₁.lS s - clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
                (u₂ s .S) (u₂ s .I))) ^ 2 +
              prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₁.lS s) 1 (Z₁ s)
                (u₂ s .S) (u₂ s .I)) * Z₁ s * (u₂ s .I - u₂ s .S)) -
             ((θ₂.lS s - clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
                (u₂ s .S) (u₂ s .I))) ^ 2 +
              prm.beta * clamp01 (minorAlphaHatS prm.beta (θ₂.lS s) 1 (Z₂ s)
                (u₂ s .S) (u₂ s .I)) * Z₂ s * (u₂ s .I - u₂ s .S))) by ring]
      have hF' : |_ - _| ≤ 2 * dθ + prm.beta * (prm.cI * prm.T) * dZ :=
        hF.trans (add_le_add (mul_le_mul_of_nonneg_left (hdθ s hs0).1 zero_le_two)
          (mul_le_mul (mul_le_mul_of_nonneg_left hIS prm.hbeta.le) (hdZ s hs0)
            (abs_nonneg _) (mul_nonneg prm.hbeta.le (mul_nonneg prm.hcI.le prm.hT.le))))
      exact (abs_sub _ _).trans (by dsimp only [K]; linarith [hv_term, hF'])
    have hI : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .I| = 0 := by
      simp [PiLp.sub_apply]
    have hR : |(minorHjbRhs prm θ₁ Z₁ s (u₂ s) - minorHjbRhs prm θ₂ Z₂ s (u₂ s)) .R| = 0 := by
      simp [PiLp.sub_apply]
    exact (norm_stateDist_le_sum_abs _).trans (by rw [hI, hR]; linarith [hS])
  have hdiff_i : IntervalIntegrable (fun s => ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖) volume t prm.T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.2]
    exact MeasureTheory.IntegrableOn.mono_set
      (((hf₁.integrableOn_comp (continuousOn_minorHjbSol prm θ₂ Z₂)).sub hu₂_int).norm)
      (Icc_subset_Icc_left ht.1)
  have hint_le : ∫ s in t..prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
      minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖ ≤ prm.T * K := by
    have h1 := intervalIntegral.integral_mono_on ht.2 hdiff_i intervalIntegrable_const hd_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1) hK0)
  have hexp_le : Real.exp (∫ s in t..prm.T, minorOdeLip prm) ≤
      Real.exp (minorOdeLip prm * prm.T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (sub_le_self prm.T ht.1)
      (minorOdeLip_nonneg prm)).trans_eq (mul_comm _ _))
  have hb := hbound t ht
  rw [minorHjbSol_terminal, minorHjbSol_terminal, sub_self, norm_zero, zero_add] at hb
  calc ‖u₁ t - u₂ t‖
    _ ≤ (∫ s in t..prm.T, ‖minorHjbRhs prm θ₁ Z₁ s (u₂ s) -
          minorHjbRhs prm θ₂ Z₂ s (u₂ s)‖) * Real.exp (∫ s in t..prm.T, minorOdeLip prm) := hb
    _ ≤ (prm.T * K) * Real.exp (minorOdeLip prm * prm.T) :=
        mul_le_mul hint_le hexp_le (Real.exp_pos _).le (mul_nonneg prm.hT.le hK0)
    _ = prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * dZ) := by
        dsimp only [K]; ring

private lemma norm_minorStateFlow_bestResp_sub_le' {prm : ModelParams} {θ₁ θ₂ : PrincipalPolicy}
    {Z₁ Z₂ : ℝ → ℝ} {dθ dZ dU : ℝ} (hθ₁ : IsAdmissiblePolicy prm θ₁)
    (hθ₂ : IsAdmissiblePolicy prm θ₂) (hZm₁ : Measurable ((Icc 0 prm.T).indicator Z₁))
    (hZm₂ : Measurable ((Icc 0 prm.T).indicator Z₂))
    (hZb₁ : ∀ s ∈ Icc 0 prm.T, Z₁ s ∈ Icc 0 1) (hZb₂ : ∀ s ∈ Icc 0 prm.T, Z₂ s ∈ Icc 0 1)
    (hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ)
    (hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ dZ)
    (hdU : ∀ s ∈ Icc 0 prm.T, ‖minorHjbSol prm θ₁ Z₁ s - minorHjbSol prm θ₂ Z₂ s‖ ≤ dU) :
    let u₁ := minorHjbSol prm θ₁ Z₁; let u₂ := minorHjbSol prm θ₂ Z₂
    let α₁ := (Icc 0 prm.T).indicator (minorBestRespControl prm θ₁ Z₁ u₁)
    let α₂ := (Icc 0 prm.T).indicator (minorBestRespControl prm θ₂ Z₂ u₂)
    ∀ t ∈ Icc 0 prm.T, ‖minorStateFlow prm θ₁ Z₁ α₁ t - minorStateFlow prm θ₂ Z₂ α₂ t‖ ≤
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        ((2 + 2 * prm.beta) * dθ +
          2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ + 2 * prm.beta ^ 2 * dU) := by
  intro u₁ u₂ α₁ α₂
  have hα₁ := isAdmissibleMinorControl_indicator_minorBestRespControl hθ₁ hZm₁
    (continuousOn_minorHjbSol prm θ₁ Z₁)
  have hα₂ := isAdmissibleMinorControl_indicator_minorBestRespControl hθ₂ hZm₂
    (continuousOn_minorHjbSol prm θ₂ Z₂)
  have ha₁ := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ₁ Z₁ α₁
    (hθ₁.2.2.2.1.indicator measurableSet_Icc) hZm₁
    (((measurable_minorControl_iff α₁).mp hα₁.1 HealthState.S).indicator measurableSet_Icc)
  have ha₂ := isLocallyIntegrableGenerator_clampedMinorGenerator prm θ₂ Z₂ α₂
    (hθ₂.2.2.2.1.indicator measurableSet_Icc) hZm₂
    (((measurable_minorControl_iff α₂).mp hα₂.1 HealthState.S).indicator measurableSet_Icc)
  let p₁ := minorStateFlow prm θ₁ Z₁ α₁; let p₂ := minorStateFlow prm θ₂ Z₂ α₂
  have haSm₁ : Measurable ((Icc 0 prm.T).indicator fun s => α₁ s .S) :=
    ((measurable_minorControl_iff α₁).mp hα₁.1 HealthState.S).indicator measurableSet_Icc
  have haSm₂ : Measurable ((Icc 0 prm.T).indicator fun s => α₂ s .S) :=
    ((measurable_minorControl_iff α₂).mp hα₂.1 HealthState.S).indicator measurableSet_Icc
  have hf₁ := isCaratheodoryLipschitzOn_minorKfpRhs hθ₁ hZm₁ hZb₁ haSm₁
    (fun s hs => hα₁.2 s hs .S)
  have hp₂_int := minorKfpRhs_integrableOn_of_continuousOn hθ₂ hZm₂ haSm₂
    (fun s hs => abs_le.mpr ⟨by linarith [(hZb₂ s hs).1], (hZb₂ s hs).2⟩)
    (fun s hs => abs_le.mpr ⟨by linarith [(hα₂.2 s hs .S).1], (hα₂.2 s hs .S).2⟩)
    (continuousOn_minorStateFlow ha₂)
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hf₁
    (continuousOn_minorStateFlow ha₁) (continuousOn_minorStateFlow ha₂) hp₂_int
    (fun r hr => by
      rw [minorStateFlow_zero]
      exact minorStateFlow_eq_add_intervalIntegral hθ₁ hZm₁ hZb₁ hα₁ hr)
    (fun r hr => by
      rw [minorStateFlow_zero]
      exact minorStateFlow_eq_add_intervalIntegral hθ₂ hZm₂ hZb₂ hα₂ hr)
  let K : ℝ := (2 + 2 * prm.beta) * dθ +
    2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ + 2 * prm.beta ^ 2 * dU
  have hdθ0 : 0 ≤ dθ := (abs_nonneg _).trans (hdθ 0 (left_mem_Icc.mpr prm.hT.le)).1
  have hdZ0 : 0 ≤ dZ := (abs_nonneg _).trans (hdZ 0 (left_mem_Icc.mpr prm.hT.le))
  have hdU0 : 0 ≤ dU := (norm_nonneg _).trans (hdU 0 (left_mem_Icc.mpr prm.hT.le))
  have hK0 : 0 ≤ K := by
    have hb := prm.hbeta.le; have hc := prm.hcI.le; have hT := prm.hT.le
    dsimp only [K]; positivity
  intro t ht
  have hd_le : ∀ s ∈ Icc 0 t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
      (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S)
      (p₂ s)‖ ≤ K := fun s hs => by
    have hs0 : s ∈ Icc 0 prm.T := ⟨hs.1, hs.2.trans ht.2⟩
    have hθ₁s := hθ₁.2.2.2.2 s hs0; have hθ₂s := hθ₂.2.2.2.2 s hs0
    have hp₂s := simplexSet_mem_Icc (minorStateFlow_mem_simplex ha₂ hs0.1) HealthState.S
    have hp₂_abs : |p₂ s .S| ≤ 1 := abs_le.mpr ⟨by linarith [hp₂s.1], hp₂s.2⟩
    have hu₁S := minorHjbSol_mem_Icc hθ₁ hZm₁ hZb₁ hs0 .S
    have hu₁I := minorHjbSol_mem_Icc hθ₁ hZm₁ hZb₁ hs0 .I
    have hu₁_diff : |u₁ s .S - u₁ s .I| ≤ prm.cI * prm.T :=
      abs_le.mpr ⟨by linarith [hu₁S.1, hu₁I.2], by linarith [hu₁S.2, hu₁I.1]⟩
    have ha_diff : |α₁ s .S - α₂ s .S| ≤
        dθ + prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by
      simp only [α₁, α₂, Set.indicator_of_mem hs0, minorBestRespControl_apply_S,
        minorBestRespS_apply, clamp01_eq_self hθ₁s.1, clamp01_eq_self hθ₂s.1,
        clamp01_eq_self (hZb₁ s hs0), clamp01_eq_self (hZb₂ s hs0), minorAlphaHatS_def, one_mul]
      refine (abs_clamp01_sub_le _ _).trans ?_
      rw [show (θ₁.lS s + prm.beta * Z₁ s * (u₁ s .S - u₁ s .I) / 2) -
            (θ₂.lS s + prm.beta * Z₂ s * (u₂ s .S - u₂ s .I) / 2) =
          (θ₁.lS s - θ₂.lS s) + (prm.beta / 2) * ((Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
            Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)) by simp only [PiLp.sub_apply]; ring]
      have hZu : |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
          Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)| ≤ prm.cI * prm.T * dZ + 2 * dU := by
        have h1 : |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I)| ≤ prm.cI * prm.T * dZ := by
          rw [abs_mul]; exact (mul_le_mul (hdZ s hs0) hu₁_diff (abs_nonneg _)
            ((abs_nonneg _).trans (hdZ s hs0))).trans_eq (mul_comm _ _)
        have h2 : |Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)| ≤ 2 * dU := by
          rw [abs_mul, abs_of_nonneg (hZb₂ s hs0).1]
          have hsub : |(u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I| ≤ 2 * dU := (abs_sub _ _).trans (by
            linarith [abs_coord_le_norm (u₁ s - u₂ s) .S, abs_coord_le_norm (u₁ s - u₂ s) .I,
              hdU s hs0])
          exact (mul_le_mul (hZb₂ s hs0).2 hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hZu' : |prm.beta / 2 * ((Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
          Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I))| ≤
          prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by
        rw [abs_mul, abs_of_nonneg (by linarith [prm.hbeta])]
        calc (prm.beta / 2) * |(Z₁ s - Z₂ s) * (u₁ s .S - u₁ s .I) +
              Z₂ s * ((u₁ s - u₂ s) .S - (u₁ s - u₂ s) .I)|
          _ ≤ (prm.beta / 2) * (prm.cI * prm.T * dZ + 2 * dU) :=
              mul_le_mul_of_nonneg_left hZu (by linarith [prm.hbeta])
          _ = prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU := by ring
      exact (abs_add_le _ _).trans (by linarith [(hdθ s hs0).1, hZu'])
    have haZ_diff : |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| ≤ |α₁ s .S - α₂ s .S| + |Z₁ s - Z₂ s| := by
      rw [show α₁ s .S * Z₁ s - α₂ s .S * Z₂ s =
          (α₁ s .S - α₂ s .S) * Z₁ s + α₂ s .S * (Z₁ s - Z₂ s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hZb₁ s hs0).1, abs_of_nonneg (hα₂.2 s hs0 .S).1]
      exact add_le_add ((mul_le_mul_of_nonneg_left (hZb₁ s hs0).2 (abs_nonneg _)).trans_eq
        (mul_one _)) ((mul_le_mul_of_nonneg_right (hα₂.2 s hs0 .S).2 (abs_nonneg _)).trans_eq
          (one_mul _))
    have hmain : prm.beta * |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| * |p₂ s .S| +
        |θ₁.v s - θ₂.v s| * |p₂ s .S| ≤ K / 2 := by
      have h1 : prm.beta * |α₁ s .S * Z₁ s - α₂ s .S * Z₂ s| * |p₂ s .S| ≤
          prm.beta * (dθ + prm.beta * prm.cI * prm.T / 2 * dZ + prm.beta * dU + dZ) :=
        (mul_le_mul_of_nonneg_left hp₂_abs (mul_nonneg prm.hbeta.le (abs_nonneg _))).trans
          ((mul_one _).trans_le (mul_le_mul_of_nonneg_left
            (haZ_diff.trans (add_le_add ha_diff (hdZ s hs0))) prm.hbeta.le))
      have h2 : |θ₁.v s - θ₂.v s| * |p₂ s .S| ≤ dθ :=
        (mul_le_mul (hdθ s hs0).2 hp₂_abs (abs_nonneg _) hdθ0).trans_eq (mul_one _)
      dsimp only [K]; linarith
    have hS : |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .S| ≤ K / 2 := by
      simp only [PiLp.sub_apply, minorKfpRhs_apply_S]
      rw [show -prm.beta * α₁ s .S * Z₁ s * p₂ s .S - θ₁.v s * p₂ s .S + prm.eta * p₂ s .R -
            (-prm.beta * α₂ s .S * Z₂ s * p₂ s .S - θ₂.v s * p₂ s .S + prm.eta * p₂ s .R) =
          -(prm.beta * (α₁ s .S * Z₁ s - α₂ s .S * Z₂ s) * p₂ s .S) -
            (θ₁.v s - θ₂.v s) * p₂ s .S by ring]
      refine ((abs_sub _ _).trans (add_le_add (by rw [abs_neg, abs_mul, abs_mul,
        abs_of_nonneg prm.hbeta.le]) (by rw [abs_mul]))).trans hmain
    have hI : |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
        minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .I| +
        |(minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) -
          minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)) .R| ≤ K / 2 := by
      simp only [PiLp.sub_apply, minorKfpRhs_apply_I, minorKfpRhs_apply_R]
      rw [show prm.beta * α₁ s .S * Z₁ s * p₂ s .S - prm.gamma * p₂ s .I -
            (prm.beta * α₂ s .S * Z₂ s * p₂ s .S - prm.gamma * p₂ s .I) =
          prm.beta * (α₁ s .S * Z₁ s - α₂ s .S * Z₂ s) * p₂ s .S by ring,
        show prm.gamma * p₂ s .I + θ₁.v s * p₂ s .S - prm.eta * p₂ s .R -
            (prm.gamma * p₂ s .I + θ₂.v s * p₂ s .S - prm.eta * p₂ s .R) =
          (θ₁.v s - θ₂.v s) * p₂ s .S by ring,
        abs_mul, abs_mul, abs_of_nonneg prm.hbeta.le, abs_mul]
      exact hmain
    exact (norm_stateDist_le_sum_abs _).trans (by linarith [hS, hI])
  have hdiff_i : IntervalIntegrable (fun s => ‖minorKfpRhs prm.beta prm.gamma prm.eta
      (θ₁.v s) (Z₁ s) (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta
      (θ₂.v s) (Z₂ s) (α₂ s .S) (p₂ s)‖) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact MeasureTheory.IntegrableOn.mono_set
      (((hf₁.integrableOn_comp (continuousOn_minorStateFlow ha₂)).sub hp₂_int).norm)
      (Icc_subset_Icc_right ht.2)
  have hint_le : ∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
      (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s) (α₂ s .S)
      (p₂ s)‖ ≤ prm.T * K := by
    have h1 := intervalIntegral.integral_mono_on ht.1 hdiff_i intervalIntegrable_const hd_le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ht.2 hK0)
  have hexp_le : Real.exp (∫ s in (0 : ℝ)..t, minorOdeLip prm) ≤
      Real.exp (minorOdeLip prm * prm.T) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ht.2
      (minorOdeLip_nonneg prm)).trans_eq (mul_comm _ _))
  have hb := hbound t ht
  rw [minorStateFlow_zero, minorStateFlow_zero, sub_self, norm_zero, zero_add] at hb
  calc ‖p₁ t - p₂ t‖
    _ ≤ (∫ s in (0 : ℝ)..t, ‖minorKfpRhs prm.beta prm.gamma prm.eta (θ₁.v s) (Z₁ s)
          (α₁ s .S) (p₂ s) - minorKfpRhs prm.beta prm.gamma prm.eta (θ₂.v s) (Z₂ s)
          (α₂ s .S) (p₂ s)‖) * Real.exp (∫ s in (0 : ℝ)..t, minorOdeLip prm) := hb
    _ ≤ (prm.T * K) * Real.exp (minorOdeLip prm * prm.T) :=
        mul_le_mul hint_le hexp_le (Real.exp_pos _).le (mul_nonneg prm.hT.le hK0)
    _ = prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + 2 * prm.beta) * dθ +
            2 * prm.beta * (1 + prm.beta * prm.cI * prm.T / 2) * dZ + 2 * prm.beta ^ 2 * dU) := by
        dsimp only [K]; ring

theorem minorEquilZ_def (prm : ModelParams) (θ : PrincipalPolicy) (t : ℝ) :
    minorEquilZ prm θ t = θ.lI t * minorEquilP prm θ t .I := rfl

/-- Quantitative $O(d_\theta)$ sup-norm stability of `(minorEquilP, minorEquilU)` for arbitrary
measurable admissible policies `θ₁, θ₂` with pointwise separation bounded by `dθ`. -/
theorem minorEquil_sub_le_of_pointwise {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θ₁ θ₂ : PrincipalPolicy} (hθ₁ : IsAdmissiblePolicy prm θ₁) (hθ₂ : IsAdmissiblePolicy prm θ₂)
    {dθ : ℝ}
    (hd : ∀ t ∈ Icc 0 prm.T, |θ₁.lS t - θ₂.lS t| ≤ dθ ∧ |θ₁.lI t - θ₂.lI t| ≤ dθ ∧
      |θ₁.lR t - θ₂.lR t| ≤ dθ ∧ |θ₁.v t - θ₂.v t| ≤ dθ) :
    (∀ t ∈ Icc 0 prm.T, ‖minorEquilP prm θ₁ t - minorEquilP prm θ₂ t‖ ≤
        minorLipPConst prm * dθ) ∧
      (∀ t ∈ Icc 0 prm.T, ‖minorEquilU prm θ₁ t - minorEquilU prm θ₂ t‖ ≤
        minorLipUConst prm * dθ) := by
  let p₁ := minorEquilPMap prm θ₁
  let p₂ := minorEquilPMap prm θ₂
  let Z₁ := minorEquilZ prm θ₁
  let Z₂ := minorEquilZ prm θ₂
  let Δp := dist p₁ p₂
  have hdθ : ∀ s ∈ Icc 0 prm.T, |θ₁.lS s - θ₂.lS s| ≤ dθ ∧ |θ₁.v s - θ₂.v s| ≤ dθ :=
    fun s hs => ⟨(hd s hs).1, (hd s hs).2.2.2⟩
  have hdZ : ∀ s ∈ Icc 0 prm.T, |Z₁ s - Z₂ s| ≤ dθ + Δp := fun s hs => by
    have hp₁I := simplexSet_mem_Icc (minorEquilP_mem_simplex prm θ₁ hs) HealthState.I
    have hl₂I := (hθ₂.2.2.2.2 s hs).2.1
    have h1 : |θ₁.lI s - θ₂.lI s| * |minorEquilP prm θ₁ s .I| ≤ dθ :=
      (mul_le_mul (hd s hs).2.1 (abs_le.mpr ⟨by linarith [hp₁I.1], hp₁I.2⟩) (abs_nonneg _)
        ((abs_nonneg _).trans (hd s hs).2.1)).trans_eq (mul_one _)
    have h2 : |θ₂.lI s| * |minorEquilP prm θ₁ s .I - minorEquilP prm θ₂ s .I| ≤ Δp := by
      have hp_sub : |minorEquilP prm θ₁ s .I - minorEquilP prm θ₂ s .I| ≤ Δp := by
        rw [minorEquilP_eqOn_minorEquilPMap prm θ₁ hs, minorEquilP_eqOn_minorEquilPMap prm θ₂ hs]
        exact (abs_coord_le_norm (p₁ ⟨s, hs⟩ - p₂ ⟨s, hs⟩) .I).trans
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _)
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [hl₂I.1], hl₂I.2⟩) hp_sub (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    rw [show Z₁ s - Z₂ s = (θ₁.lI s - θ₂.lI s) * minorEquilP prm θ₁ s .I +
        θ₂.lI s * (minorEquilP prm θ₁ s .I - minorEquilP prm θ₂ s .I) by
      dsimp only [Z₁, Z₂]
      rw [minorEquilZ_def prm θ₁ s, minorEquilZ_def prm θ₂ s]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact add_le_add h1 h2)
  have hu_bound := norm_minorHjbSol_sub_le' hθ₁ hθ₂ (measurable_indicator_minorEquilZ hθ₁)
    (measurable_indicator_minorEquilZ hθ₂) (fun s hs => minorEquilZ_mem_Icc hθ₁ hs)
    (fun s hs => minorEquilZ_mem_Icc hθ₂ hs) hdθ hdZ
  have hu_bound' : ∀ s ∈ Icc 0 prm.T,
      ‖minorHjbSol prm θ₁ Z₁ s - minorHjbSol prm θ₂ Z₂ s‖ ≤
        prm.T * Real.exp (minorOdeLip prm * prm.T) *
          ((2 + (1 + prm.beta) * prm.cI * prm.T) * dθ + prm.beta * prm.cI * prm.T * Δp) :=
    fun s hs => (hu_bound s hs).trans_eq (by ring)
  have hp_bound := norm_minorStateFlow_bestResp_sub_le' hθ₁ hθ₂
    (measurable_indicator_minorEquilZ hθ₁) (measurable_indicator_minorEquilZ hθ₂)
    (fun s hs => minorEquilZ_mem_Icc hθ₁ hs) (fun s hs => minorEquilZ_mem_Icc hθ₂ hs)
    hdθ hdZ hu_bound'
  have hflow₁ := (isMFNE_minorEquil hshort hθ₁).2.1
  have hflow₂ := (isMFNE_minorEquil hshort hθ₂).2.1
  have hd0 : 0 ≤ dθ := (abs_nonneg _).trans (hd 0 (left_mem_Icc.mpr prm.hT.le)).1
  have hΔp_le : Δp ≤ minorContractFactor prm * Δp +
      prm.T * Real.exp (minorOdeLip prm * prm.T) *
        (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
          2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
            (2 + (1 + prm.beta) * prm.cI * prm.T)) * dθ := by
    have hnonneg : 0 ≤ minorContractFactor prm * Δp +
        prm.T * Real.exp (minorOdeLip prm * prm.T) *
          (2 + 4 * prm.beta + prm.beta ^ 2 * prm.cI * prm.T +
            2 * prm.beta ^ 2 * prm.T * Real.exp (minorOdeLip prm * prm.T) *
              (2 + (1 + prm.beta) * prm.cI * prm.T)) * dθ := by
      have h1 := minorContractFactor_nonneg prm; have hb := prm.hbeta.le
      have hc := prm.hcI.le; have hT := prm.hT.le
      have hE : 0 ≤ Real.exp (minorOdeLip prm * prm.T) := (Real.exp_pos _).le
      have hΔ : 0 ≤ Δp := dist_nonneg; positivity
    refine (ContinuousMap.dist_le hnonneg).mpr fun t => ?_
    rw [dist_eq_norm, ← minorEquilP_eqOn_minorEquilPMap prm θ₁ t.2,
      ← minorEquilP_eqOn_minorEquilPMap prm θ₂ t.2, ← hflow₁ t.2, ← hflow₂ t.2]
    exact (hp_bound t.1 t.2).trans_eq (by rw [minorContractFactor_def]; ring)
  have hp_lip : Δp ≤ minorLipPConst prm * dθ := by
    have h1m : 0 < 1 - minorContractFactor prm := sub_pos.mpr hshort
    rw [minorLipPConst_def, div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hu_lip : ∀ t ∈ Icc 0 prm.T,
      ‖minorEquilU prm θ₁ t - minorEquilU prm θ₂ t‖ ≤ minorLipUConst prm * dθ := fun t ht => by
    have hT0 : 0 ≤ prm.T * Real.exp (minorOdeLip prm * prm.T) :=
      mul_nonneg prm.hT.le (Real.exp_pos _).le
    have hbc0 : 0 ≤ prm.beta * prm.cI * prm.T :=
      mul_nonneg (mul_nonneg prm.hbeta.le prm.hcI.le) prm.hT.le
    exact ((hu_bound' t ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp_lip hbc0)) hT0)).trans_eq
      (by rw [minorLipUConst_def]; ring)
  refine ⟨fun t ht => ?_, hu_lip⟩
  rw [minorEquilP_eqOn_minorEquilPMap prm θ₁ ht, minorEquilP_eqOn_minorEquilPMap prm θ₂ ht,
    ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist _).trans hp_lip

/-- Specialization of `minorEquil_sub_le_of_pointwise` to convex perturbations
`θ_ε = convexBlendPolicy θ* θ ε`, giving uniform $O(\varepsilon)$ bounds with `dθ = max 1 V`. -/
theorem minorEquil_convexBlend_sub_le {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θStar θ : PrincipalPolicy} (hStar : IsAdmissiblePolicy prm θStar)
    (hθ : IsAdmissiblePolicy prm θ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let θε := convexBlendPolicy θStar θ ε
    let D := max (1 : ℝ) prm.V
    (∀ t ∈ Icc 0 prm.T, ‖minorEquilP prm θε t - minorEquilP prm θStar t‖ ≤
        minorLipPConst prm * (ε * D)) ∧
      (∀ t ∈ Icc 0 prm.T, ‖minorEquilU prm θε t - minorEquilU prm θStar t‖ ≤
        minorLipUConst prm * (ε * D)) := by
  intro θε D
  refine minorEquil_sub_le_of_pointwise hshort
    (isAdmissiblePolicy_convexBlendPolicy hStar hθ hε0 hε1) hStar fun t ht => ?_
  have hbStar := hStar.2.2.2.2 t ht
  have hbθ := hθ.2.2.2.2 t ht
  have h1D : (1 : ℝ) ≤ D := le_max_left _ _
  have hVD : prm.V ≤ D := le_max_right _ _
  refine ⟨abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.1.1, hbStar.1.2],
      by linarith [hbθ.1.2, hbStar.1.1]⟩).trans h1D),
    abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.2.1.1, hbStar.2.1.2],
      by linarith [hbθ.2.1.2, hbStar.2.1.1]⟩).trans h1D),
    abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.2.2.1.1, hbStar.2.2.1.2],
      by linarith [hbθ.2.2.1.2, hbStar.2.2.1.1]⟩).trans h1D),
    abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.2.2.2.1, hbStar.2.2.2.2],
      by linarith [hbθ.2.2.2.2, hbStar.2.2.2.1]⟩).trans hVD)⟩

/-! ### 2. Exact First-Order Cost Expansion and Clamping-Free Adjoint Duality -/

/-- Pointwise interior condition for the minor-agent best-response socialization rate
`α̂_t(S)` along `(θ, minorEquilP prm θ, minorEquilU prm θ)`: either strictly inside `(0, 1)` on
`[0, T]` or uniform across `t ∈ [0, T]` inside `[δ, 1 - δ]` for some `δ > 0`. -/
def IsInteriorMinorResp (prm : ModelParams) (θ : PrincipalPolicy) : Prop :=
  ∃ δ > 0, ∀ t ∈ Icc 0 prm.T,
    minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (minorEquilP prm θ t .I)
      (minorEquilU prm θ t .S) (minorEquilU prm θ t .I) ∈ Icc δ (1 - δ)

theorem isInteriorMinorResp_def (prm : ModelParams) (θ : PrincipalPolicy) :
    IsInteriorMinorResp prm θ = (∃ δ > 0, ∀ t ∈ Icc 0 prm.T,
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (minorEquilP prm θ t .I)
        (minorEquilU prm θ t .S) (minorEquilU prm θ t .I) ∈ Icc δ (1 - δ)) := rfl

/-- When `t ↦ α̂_t(S)` is continuous on `[0, T]` and strictly inside `(0, 1)` pointwise on `[0, T]`,
compactness gives a uniform interior margin `δ > 0` (`IsInteriorMinorResp`). -/
theorem IsInteriorMinorResp.of_continuousOn_Ioo {prm : ModelParams} {θ : PrincipalPolicy}
    (hcont : ContinuousOn (fun t => minorAlphaHatS prm.beta (θ.lS t) (θ.lI t)
      (minorEquilP prm θ t .I) (minorEquilU prm θ t .S) (minorEquilU prm θ t .I)) (Icc 0 prm.T))
    (hIoo : ∀ t ∈ Icc 0 prm.T,
      minorAlphaHatS prm.beta (θ.lS t) (θ.lI t) (minorEquilP prm θ t .I)
        (minorEquilU prm θ t .S) (minorEquilU prm θ t .I) ∈ Ioo 0 1) :
    IsInteriorMinorResp prm θ := by
  let g : ℝ → ℝ := fun t => minorAlphaHatS prm.beta (θ.lS t) (θ.lI t)
    (minorEquilP prm θ t .I) (minorEquilU prm θ t .S) (minorEquilU prm θ t .I)
  have hne : (Icc 0 prm.T).Nonempty := ⟨0, left_mem_Icc.mpr prm.hT.le⟩
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  let δ := min (g t₁) (1 - g t₂)
  have hδ : 0 < δ := lt_min (hIoo t₁ ht₁).1 (sub_pos.mpr (hIoo t₂ ht₂).2)
  refine ⟨δ, hδ, fun t ht => ⟨(min_le_left _ _).trans (hmin ht), ?_⟩⟩
  have h1 : δ ≤ 1 - g t₂ := min_le_right _ _
  have h2 : g t ≤ g t₂ := hmax ht
  linarith

/-- For small `ε > 0`, `IsInteriorMinorResp prm θ*` guarantees that the unclamped `minorAlphaHatS`
along the convex perturbation `θ_ε` stays in `[0, 1]` on `[0, T]`. -/
theorem alphaHatS_convexBlend_mem_Icc {prm : ModelParams} (hshort : IsShortMinorHorizon prm)
    {θStar θ : PrincipalPolicy} (hStar : IsAdmissiblePolicy prm θStar)
    (hθ : IsAdmissiblePolicy prm θ) (hInt : IsInteriorMinorResp prm θStar) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ → ∀ t ∈ Icc 0 prm.T,
      let θε := convexBlendPolicy θStar θ ε
      minorAlphaHatS prm.beta (θε.lS t) (θε.lI t) (minorEquilP prm θε t .I)
        (minorEquilU prm θε t .S) (minorEquilU prm θε t .I) ∈ Icc 0 1 := by
  rcases hInt with ⟨δ, hδ, hmem⟩
  let D := max (1 : ℝ) prm.V
  let C_α : ℝ := D + prm.beta * (prm.cI * prm.T) * (D + minorLipPConst prm * D) +
    prm.beta * minorLipUConst prm * D
  have hC_pos : 0 < C_α := by
    have hD : 1 ≤ D := le_max_left _ _
    have h1 := prm.hbeta.le; have h2 := prm.hcI.le; have h3 := prm.hT.le
    have h4 := minorLipPConst_nonneg hshort; have h5 := minorLipUConst_nonneg hshort
    dsimp only [C_α]; positivity
  refine ⟨min 1 (δ / C_α), lt_min zero_lt_one (div_pos hδ hC_pos), ?_⟩
  intro ε hε0 hε_le t ht
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hεδ : ε * C_α ≤ δ := by
    have h := hε_le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right h hC_pos.le).trans_eq (div_mul_cancel₀ δ hC_pos.ne')
  obtain ⟨hp_b, hu_b⟩ := minorEquil_convexBlend_sub_le hshort hStar hθ hε0 hε1
  set θε := convexBlendPolicy θStar θ ε
  have hθε := isAdmissiblePolicy_convexBlendPolicy hStar hθ hε0 hε1
  have hbt := hStar.2.2.2.2 t ht; have hbθ := hθ.2.2.2.2 t ht
  have hlS : |θε.lS t - θStar.lS t| ≤ ε * D :=
    abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.1.1, hbt.1.2],
      by linarith [hbθ.1.2, hbt.1.1]⟩).trans (le_max_left _ _))
  have hlI : |θε.lI t - θStar.lI t| ≤ ε * D :=
    abs_coord_sub_blend_le hε0 ((abs_le.mpr ⟨by linarith [hbθ.2.1.1, hbt.2.1.2],
      by linarith [hbθ.2.1.2, hbt.2.1.1]⟩).trans (le_max_left _ _))
  have hpI_mem := simplexSet_mem_Icc (minorEquilP_mem_simplex prm θε ht) .I
  have hpI_abs : |minorEquilP prm θε t .I| ≤ 1 := abs_le.mpr ⟨by linarith [hpI_mem.1], hpI_mem.2⟩
  have hpI_diff : |minorEquilP prm θε t .I - minorEquilP prm θStar t .I| ≤
      minorLipPConst prm * (ε * D) :=
    (abs_coord_le_norm (minorEquilP prm θε t - minorEquilP prm θStar t) .I).trans (hp_b t ht)
  have huS := minorEquilU_mem_Icc hStar ht .S; have huI := minorEquilU_mem_Icc hStar ht .I
  have huStar_diff : |minorEquilU prm θStar t .S - minorEquilU prm θStar t .I| ≤ prm.cI * prm.T :=
    abs_le.mpr ⟨by linarith [huS.1, huI.2], by linarith [huS.2, huI.1]⟩
  have hu_diff : |(minorEquilU prm θε t .S - minorEquilU prm θε t .I) -
      (minorEquilU prm θStar t .S - minorEquilU prm θStar t .I)| ≤
      2 * (minorLipUConst prm * (ε * D)) := by
    rw [show (minorEquilU prm θε t .S - minorEquilU prm θε t .I) -
        (minorEquilU prm θStar t .S - minorEquilU prm θStar t .I) =
      (minorEquilU prm θε t - minorEquilU prm θStar t) .S -
        (minorEquilU prm θε t - minorEquilU prm θStar t) .I by simp only [PiLp.sub_apply]; ring]
    exact (abs_sub _ _).trans (by
      linarith [abs_coord_le_norm (minorEquilU prm θε t - minorEquilU prm θStar t) .S,
        abs_coord_le_norm (minorEquilU prm θε t - minorEquilU prm θStar t) .I, hu_b t ht])
  have hZ_diff : |θε.lI t * minorEquilP prm θε t .I - θStar.lI t * minorEquilP prm θStar t .I| ≤
      ε * (D + minorLipPConst prm * D) := by
    rw [show θε.lI t * minorEquilP prm θε t .I - θStar.lI t * minorEquilP prm θStar t .I =
      (θε.lI t - θStar.lI t) * minorEquilP prm θε t .I +
        θStar.lI t * (minorEquilP prm θε t .I - minorEquilP prm θStar t .I) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hbt.2.1.1]
    have h1 := (mul_le_mul hlI hpI_abs (abs_nonneg _) (mul_nonneg hε0 (by positivity))).trans_eq
      (mul_one _)
    have h2 := (mul_le_mul hbt.2.1.2 hpI_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith
  have hdiff : |minorAlphaHatS prm.beta (θε.lS t) (θε.lI t) (minorEquilP prm θε t .I)
        (minorEquilU prm θε t .S) (minorEquilU prm θε t .I) -
      minorAlphaHatS prm.beta (θStar.lS t) (θStar.lI t) (minorEquilP prm θStar t .I)
        (minorEquilU prm θStar t .S) (minorEquilU prm θStar t .I)| ≤ ε * C_α := by
    rw [minorAlphaHatS_def, minorAlphaHatS_def]
    set Zε := θε.lI t * minorEquilP prm θε t .I
    set Zs := θStar.lI t * minorEquilP prm θStar t .I
    set dUε := minorEquilU prm θε t .S - minorEquilU prm θε t .I
    set dUs := minorEquilU prm θStar t .S - minorEquilU prm θStar t .I
    rw [show (θε.lS t + prm.beta * Zε * dUε / 2) - (θStar.lS t + prm.beta * Zs * dUs / 2) =
      (θε.lS t - θStar.lS t) + (prm.beta / 2) * ((Zε - Zs) * dUs + Zε * (dUε - dUs)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (div_pos prm.hbeta zero_lt_two)]
    have hZε_b : |Zε| ≤ 1 := by
      have hbtε := (hθε.2.2.2.2 t ht).2.1
      rw [show Zε = θε.lI t * minorEquilP prm θε t .I from rfl, abs_mul, abs_of_nonneg hbtε.1]
      exact (mul_le_mul hbtε.2 hpI_abs (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    have hprod : |(Zε - Zs) * dUs + Zε * (dUε - dUs)| ≤
        (prm.cI * prm.T) * (ε * (D + minorLipPConst prm * D)) +
          2 * (minorLipUConst prm * (ε * D)) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := (mul_le_mul hZ_diff huStar_diff (abs_nonneg _)
        (mul_nonneg hε0 (add_nonneg (by positivity)
          (mul_nonneg (minorLipPConst_nonneg hshort) (by positivity))))).trans_eq (mul_comm _ _)
      have h2 := (mul_le_mul hZε_b hu_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact add_le_add h1 h2
    have hmul := mul_le_mul_of_nonneg_left hprod (div_nonneg prm.hbeta.le zero_le_two)
    dsimp only [C_α]
    have h1 : |θε.lS t - θStar.lS t| ≤ ε * D := hlS
    have h2 : prm.beta / 2 * (prm.cI * prm.T * (ε * (D + minorLipPConst prm * D)) +
        2 * (minorLipUConst prm * (ε * D))) =
        prm.beta * (prm.cI * prm.T) * (ε * (D + minorLipPConst prm * D)) / 2 +
        prm.beta * minorLipUConst prm * (ε * D) := by ring
    have hnn : 0 ≤ prm.beta * (prm.cI * prm.T) * (ε * (D + minorLipPConst prm * D)) / 2 := by
      have h1 := prm.hbeta.le; have h2 := prm.hcI.le; have h3 := prm.hT.le
      have h4 := minorLipPConst_nonneg hshort; positivity
    linarith [hmul, h1, h2, hnn]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
  have hmemt := hmem t ht
  exact ⟨by linarith [hmemt.1], by linarith [hmemt.2]⟩

/-- Full 4-component gradient `∇_{(λ, v)} H` of `principalHamiltonian` at `(p, u, φ, ψ, χ, λ, v)`.
-/
noncomputable def hamiltonianCtrlGrad (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : PolicyVec :=
  WithLp.toLp 2 ![
    prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1,
    hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
      (hamiltonianRHS prm p chi).2,
    prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi),
    prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) +
      (u .S - u .R) * psi .S - prm.mv * p .S * chi]

theorem hamiltonianCtrlGrad_def (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) :
    hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v = WithLp.toLp 2 ![
      prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1,
      hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
        (hamiltonianRHS prm p chi).2,
      prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi),
      prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) +
        (u .S - u .R) * psi .S - prm.mv * p .S * chi] := rfl

@[simp, grind =] theorem hamiltonianCtrlGrad_zero (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 0 =
      prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1 := rfl
@[simp, grind =] theorem hamiltonianCtrlGrad_one (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 1 =
      hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
        (hamiltonianRHS prm p chi).2 := rfl
@[simp, grind =] theorem hamiltonianCtrlGrad_two (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 2 =
      prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi) := rfl
@[simp, grind =] theorem hamiltonianCtrlGrad_three (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) : hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 3 =
      prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) +
        (u .S - u .R) * psi .S - prm.mv * p .S * chi := rfl

/-- Coordinate expansion of the inner product with `hamiltonianCtrlGrad`. -/
theorem inner_hamiltonianCtrlGrad (prm : ModelParams) (p u phi psi : StateDist)
    (chi lS lI lR v : ℝ) (y : PolicyVec) :
    ⟪hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v, y⟫_ℝ =
      (prm.KS * lS + hamiltonianQ prm.beta p u phi psi * lI - (hamiltonianRHS prm p chi).1) *
          y 0 +
        (hamiltonianQ prm.beta p u phi psi * lS + hamiltonianN prm p u phi psi * lI -
            (hamiltonianRHS prm p chi).2) * y 1 +
        (prm.KR * lR - (prm.KR * prm.barLR - prm.mR * p .R * chi)) * y 2 +
        (prm.Kv * (v - prm.barV) - p .S * (phi .S - phi .R) +
            (u .S - u .R) * psi .S - prm.mv * p .S * chi) * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, hamiltonianCtrlGrad_zero, hamiltonianCtrlGrad_one,
    hamiltonianCtrlGrad_two, hamiltonianCtrlGrad_three, mul_comm]

private structure QuadRule where
  B : ℝ
  K : ℝ
  C : ℝ
  hB : 0 ≤ B
  hK : 0 ≤ K
  hC : 0 ≤ C

private def QuadRule.Eval (r : QuadRule) (v₀ v₁ dv M : ℝ) : Prop :=
  |v₀| ≤ r.B ∧ |v₁| ≤ r.B ∧ |v₁ - v₀| ≤ r.K * M ∧ |v₁ - v₀ - dv| ≤ r.C * M ^ 2

private def QuadRule.const (c : ℝ) : QuadRule :=
  ⟨|c|, 0, 0, abs_nonneg c, le_rfl, le_rfl⟩

private lemma QuadRule.eval_const (c M : ℝ) : (QuadRule.const c).Eval c c 0 M := by
  simp only [QuadRule.Eval, QuadRule.const, sub_self, abs_zero, zero_mul, le_refl, and_self]

private def QuadRule.var (B : ℝ) (hB : 0 ≤ B) : QuadRule := ⟨B, 1, 0, hB, zero_le_one, le_rfl⟩

private lemma QuadRule.eval_var {B x₀ x₁ M : ℝ} (hB : 0 ≤ B) (h0 : |x₀| ≤ B) (h1 : |x₁| ≤ B)
    (hL : |x₁ - x₀| ≤ M) : (QuadRule.var B hB).Eval x₀ x₁ (x₁ - x₀) M := by
  dsimp only [QuadRule.Eval, QuadRule.var]
  exact ⟨h0, h1, by simpa only [one_mul] using hL, by simp only [sub_self, abs_zero, zero_mul,
    le_rfl]⟩

private def QuadRule.add (r₁ r₂ : QuadRule) : QuadRule :=
  ⟨r₁.B + r₂.B, r₁.K + r₂.K, r₁.C + r₂.C, add_nonneg r₁.hB r₂.hB,
    add_nonneg r₁.hK r₂.hK, add_nonneg r₁.hC r₂.hC⟩

private lemma QuadRule.eval_add {r₁ r₂ : QuadRule} {a₀ a₁ da b₀ b₁ db M : ℝ}
    (ha : r₁.Eval a₀ a₁ da M) (hb : r₂.Eval b₀ b₁ db M) :
    (r₁.add r₂).Eval (a₀ + b₀) (a₁ + b₁) (da + db) M := by
  dsimp only [QuadRule.Eval, QuadRule.add]
  refine ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
    (abs_add_le _ _).trans (add_le_add ha.2.1 hb.2.1), ?_, ?_⟩
  · rw [show (a₁ + b₁) - (a₀ + b₀) = (a₁ - a₀) + (b₁ - b₀) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha.2.2.1 hb.2.2.1)
  · rw [show (a₁ + b₁) - (a₀ + b₀) - (da + db) = (a₁ - a₀ - da) + (b₁ - b₀ - db) by ring,
      add_mul]
    exact (abs_add_le _ _).trans (add_le_add ha.2.2.2 hb.2.2.2)

private def QuadRule.sub (r₁ r₂ : QuadRule) : QuadRule :=
  ⟨r₁.B + r₂.B, r₁.K + r₂.K, r₁.C + r₂.C, add_nonneg r₁.hB r₂.hB,
    add_nonneg r₁.hK r₂.hK, add_nonneg r₁.hC r₂.hC⟩

private lemma QuadRule.eval_sub {r₁ r₂ : QuadRule} {a₀ a₁ da b₀ b₁ db M : ℝ}
    (ha : r₁.Eval a₀ a₁ da M) (hb : r₂.Eval b₀ b₁ db M) :
    (r₁.sub r₂).Eval (a₀ - b₀) (a₁ - b₁) (da - db) M := by
  dsimp only [QuadRule.Eval, QuadRule.sub]
  refine ⟨(abs_sub _ _).trans (add_le_add ha.1 hb.1),
    (abs_sub _ _).trans (add_le_add ha.2.1 hb.2.1), ?_, ?_⟩
  · rw [show (a₁ - b₁) - (a₀ - b₀) = (a₁ - a₀) - (b₁ - b₀) by ring, add_mul]
    exact (abs_sub _ _).trans (add_le_add ha.2.2.1 hb.2.2.1)
  · rw [show (a₁ - b₁) - (a₀ - b₀) - (da - db) = (a₁ - a₀ - da) - (b₁ - b₀ - db) by ring,
      add_mul]
    exact (abs_sub _ _).trans (add_le_add ha.2.2.2 hb.2.2.2)

private def QuadRule.cmulB (Bc : ℝ) (hBc : 0 ≤ Bc) (r : QuadRule) : QuadRule :=
  ⟨Bc * r.B, Bc * r.K, Bc * r.C, mul_nonneg hBc r.hB, mul_nonneg hBc r.hK, mul_nonneg hBc r.hC⟩

private def QuadRule.cmul (c : ℝ) (r : QuadRule) : QuadRule :=
  r.cmulB |c| (abs_nonneg c)

private lemma QuadRule.eval_cmulB {r : QuadRule} {c Bc a₀ a₁ da M : ℝ}
    (hBc : 0 ≤ Bc) (hc : |c| ≤ Bc) (ha : r.Eval a₀ a₁ da M) :
    (r.cmulB Bc hBc).Eval (c * a₀) (c * a₁) (c * da) M := by
  dsimp only [QuadRule.Eval, QuadRule.cmulB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul hc ha.1 (abs_nonneg _) hBc
  · rw [abs_mul]; exact mul_le_mul hc ha.2.1 (abs_nonneg _) hBc
  · rw [show c * a₁ - c * a₀ = c * (a₁ - a₀) by ring, abs_mul, mul_assoc]
    exact mul_le_mul hc ha.2.2.1 (abs_nonneg _) hBc
  · rw [show c * a₁ - c * a₀ - c * da = c * (a₁ - a₀ - da) by ring, abs_mul, mul_assoc]
    exact mul_le_mul hc ha.2.2.2 (abs_nonneg _) hBc

private lemma QuadRule.eval_cmul {r : QuadRule} (c : ℝ) {a₀ a₁ da M : ℝ}
    (ha : r.Eval a₀ a₁ da M) :
    (r.cmul c).Eval (c * a₀) (c * a₁) (c * da) M :=
  QuadRule.eval_cmulB (abs_nonneg c) le_rfl ha

private def QuadRule.mul (r₁ r₂ : QuadRule) : QuadRule :=
  ⟨r₁.B * r₂.B, r₁.K * r₂.B + r₁.B * r₂.K, r₁.B * r₂.C + r₂.B * r₁.C + r₁.K * r₂.K,
    mul_nonneg r₁.hB r₂.hB,
    add_nonneg (mul_nonneg r₁.hK r₂.hB) (mul_nonneg r₁.hB r₂.hK),
    add_nonneg (add_nonneg (mul_nonneg r₁.hB r₂.hC) (mul_nonneg r₂.hB r₁.hC))
      (mul_nonneg r₁.hK r₂.hK)⟩

private lemma QuadRule.eval_mul {r₁ r₂ : QuadRule} {a₀ a₁ da b₀ b₁ db M : ℝ} (hM : 0 ≤ M)
    (ha : r₁.Eval a₀ a₁ da M) (hb : r₂.Eval b₀ b₁ db M) :
    (r₁.mul r₂).Eval (a₀ * b₀) (a₁ * b₁) (da * b₀ + a₀ * db) M := by
  dsimp only [QuadRule.Eval, QuadRule.mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_mul ha.1 hb.1 (abs_nonneg _) r₁.hB
  · rw [abs_mul]; exact mul_le_mul ha.2.1 hb.2.1 (abs_nonneg _) r₁.hB
  · rw [show a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ + a₀ * (b₁ - b₀) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha.2.2.1 hb.2.1 (abs_nonneg _) (mul_nonneg r₁.hK hM)
    have h2 := mul_le_mul ha.1 hb.2.2.1 (abs_nonneg _) r₁.hB
    exact (add_le_add h1 h2).trans_eq (by ring)
  · rw [show a₁ * b₁ - a₀ * b₀ - (da * b₀ + a₀ * db) =
        a₀ * (b₁ - b₀ - db) + (a₁ - a₀ - da) * b₀ + (a₁ - a₀) * (b₁ - b₀) by ring]
    have h12 : |a₀ * (b₁ - b₀ - db) + (a₁ - a₀ - da) * b₀| ≤
        (r₁.B * r₂.C + r₂.B * r₁.C) * M ^ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul ha.1 hb.2.2.2 (abs_nonneg _) r₁.hB
      have h2 := mul_le_mul ha.2.2.2 hb.1 (abs_nonneg _) (mul_nonneg r₁.hC (sq_nonneg M))
      exact (add_le_add h1 h2).trans_eq (by ring)
    have h3 : |(a₁ - a₀) * (b₁ - b₀)| ≤ r₁.K * r₂.K * M ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul ha.2.2.1 hb.2.2.1 (abs_nonneg _) (mul_nonneg r₁.hK hM)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h12 h3).trans_eq (by ring))

/-- Uniform second-order Taylor remainder bound for `principalHamiltonian` along bounded
state-adjoint-control trajectories. -/
theorem exists_hamiltonian_taylor_bound (prm : ModelParams) :
    ∃ C_H ≥ (0 : ℝ), ∀ (p₀ p₁ u₀ u₁ phi psi : StateDist) (chi lS₀ lS₁ lI₀ lI₁ lR₀ lR₁ v₀ v₁ M : ℝ),
      0 ≤ M →
      p₀ ∈ simplexSet → p₁ ∈ simplexSet →
      (∀ e, u₀ e ∈ Icc 0 (barU prm)) → (∀ e, u₁ e ∈ Icc 0 (barU prm)) →
      ‖phi‖ ≤ barPhi prm → ‖psi‖ ≤ barPsi prm → |chi| ≤ barChi prm →
      lS₀ ∈ Icc 0 1 → lS₁ ∈ Icc 0 1 → lI₀ ∈ Icc 0 1 → lI₁ ∈ Icc 0 1 →
      lR₀ ∈ Icc 0 1 → lR₁ ∈ Icc 0 1 → v₀ ∈ Icc 0 prm.V → v₁ ∈ Icc 0 prm.V →
      ‖p₁ - p₀‖ + ‖u₁ - u₀‖ + |lS₁ - lS₀| + |lI₁ - lI₀| + |lR₁ - lR₀| + |v₁ - v₀| ≤ M →
      |principalHamiltonian prm p₁ u₁ phi psi chi lS₁ lI₁ lR₁ v₁ -
          principalHamiltonian prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀ +
          (∑ e : HealthState, phiAdjointDrift prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀ e *
            (p₁ e - p₀ e)) +
          (∑ e : HealthState, psiAdjointDrift prm p₀ u₀ phi psi lS₀ lI₀ v₀ e *
            (u₁ e - u₀ e)) -
          ⟪hamiltonianCtrlGrad prm p₀ u₀ phi psi chi lS₀ lI₀ lR₀ v₀,
            WithLp.toLp 2 ![lS₁ - lS₀, lI₁ - lI₀, lR₁ - lR₀, v₁ - v₀]⟫_ℝ| ≤ C_H * M ^ 2 := by
  have hU0 := (barU_pos prm).le; have hPhi0 := barPhi_nonneg prm
  have hPsi0 := barPsi_nonneg prm; have hChi0 := (barChi_pos prm).le
  have hV0 := prm.hV.le
  let rp := QuadRule.var 1 zero_le_one
  let ru := QuadRule.var (barU prm) hU0
  let rl := QuadRule.var 1 zero_le_one
  let rv := QuadRule.var prm.V hV0
  let raHat := rl.add (((rl.mul rp).mul (ru.sub ru)).cmul (prm.beta / 2))
  let rRun :=
    (((rp.mul rp).cmul prm.Kp).add
      ((((rl.sub (.const prm.barLS)).mul (rl.sub (.const prm.barLS))).cmul ((1 / 2) * prm.KS)).add
       ((((rl.sub (.const prm.barLI)).mul (rl.sub (.const prm.barLI))).cmul ((1 / 2) * prm.KI)).add
        ((((rl.sub (.const prm.barLR)).mul (rl.sub (.const prm.barLR))).cmul ((1 / 2) * prm.KR)).add
         (((rv.sub (.const prm.barV)).mul (rv.sub (.const prm.barV))).cmul ((1 / 2) * prm.Kv))))))
  let rInf := (((raHat.mul rl).mul rp).mul rp).cmul prm.beta
  let rKfpS := ((rInf.cmul (-1)).sub (rv.mul rp)).add (rp.cmul prm.eta)
  let rKfpI := rInf.sub (rp.cmul prm.gamma)
  let rKfpR := ((rp.cmul prm.gamma).add (rv.mul rp)).sub (rp.cmul prm.eta)
  let rHjbS := (((((raHat.mul rl).mul rp).mul (ru.sub ru)).cmul prm.beta).add
    (rv.mul (ru.sub ru))).sub ((rl.sub raHat).mul (rl.sub raHat))
  let rHjbI := ((ru.sub ru).cmul prm.gamma).sub (.const prm.cI)
  let rHjbR := (ru.sub ru).cmul prm.eta
  let rBud := (((((QuadRule.const 1).sub rl).mul rp).cmul (-prm.mS)).sub
    ((((QuadRule.const 1).sub rl).mul rp).cmul prm.mI)).sub
    (((((QuadRule.const 1).sub rl).mul rp).cmul prm.mR).add ((rv.mul rp).cmul prm.mv))
  let rH := rRun.add (((rKfpS.cmulB (barPhi prm) hPhi0).add
    ((rKfpI.cmulB (barPhi prm) hPhi0).add (rKfpR.cmulB (barPhi prm) hPhi0))).add
    (((rHjbS.cmulB (barPsi prm) hPsi0).add
      ((rHjbI.cmulB (barPsi prm) hPsi0).add (rHjbR.cmulB (barPsi prm) hPsi0))).add
      (rBud.cmulB (barChi prm) hChi0)))
  refine ⟨rH.C, rH.hC, ?_⟩
  intro p₀ p₁ u₀ u₁ phi psi chi lS₀ lS₁ lI₀ lI₁ lR₀ lR₁ v₀ v₁ M hM hp₀ hp₁ hu₀ hu₁ hphi
    hpsi hchi hlS₀ hlS₁ hlI₀ hlI₁ hlR₀ hlR₁ hv₀ hv₁ hMle
  have hb_s (q : StateDist) (hq : q ∈ simplexSet) (e : HealthState) : |q e| ≤ 1 := by
    have hm := simplexSet_mem_Icc hq e; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hb_u (q : StateDist) (hq : ∀ e, q e ∈ Icc 0 (barU prm)) (e : HealthState) :
      |q e| ≤ barU prm := by
    have hm := hq e; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  have hb_01 {x : ℝ} (hx : x ∈ Icc 0 1) : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hb_V {x : ℝ} (hx : x ∈ Icc 0 prm.V) : |x| ≤ prm.V :=
    abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hnn : 0 ≤ ‖p₁ - p₀‖ ∧ 0 ≤ ‖u₁ - u₀‖ ∧ 0 ≤ |lS₁ - lS₀| ∧ 0 ≤ |lI₁ - lI₀| ∧
      0 ≤ |lR₁ - lR₀| ∧ 0 ≤ |v₁ - v₀| :=
    ⟨norm_nonneg _, norm_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  have hdp (e : HealthState) : |p₁ e - p₀ e| ≤ M :=
    (abs_coord_le_norm (p₁ - p₀) e).trans (by linarith)
  have hdu (e : HealthState) : |u₁ e - u₀ e| ≤ M :=
    (abs_coord_le_norm (u₁ - u₀) e).trans (by linarith)
  have hdlS : |lS₁ - lS₀| ≤ M := by linarith
  have hdlI : |lI₁ - lI₀| ≤ M := by linarith
  have hdlR : |lR₁ - lR₀| ≤ M := by linarith
  have hdv : |v₁ - v₀| ≤ M := by linarith
  have epS := QuadRule.eval_var zero_le_one (hb_s p₀ hp₀ .S) (hb_s p₁ hp₁ .S) (hdp .S)
  have epI := QuadRule.eval_var zero_le_one (hb_s p₀ hp₀ .I) (hb_s p₁ hp₁ .I) (hdp .I)
  have epR := QuadRule.eval_var zero_le_one (hb_s p₀ hp₀ .R) (hb_s p₁ hp₁ .R) (hdp .R)
  have euS := QuadRule.eval_var hU0 (hb_u u₀ hu₀ .S) (hb_u u₁ hu₁ .S) (hdu .S)
  have euI := QuadRule.eval_var hU0 (hb_u u₀ hu₀ .I) (hb_u u₁ hu₁ .I) (hdu .I)
  have euR := QuadRule.eval_var hU0 (hb_u u₀ hu₀ .R) (hb_u u₁ hu₁ .R) (hdu .R)
  have elS := QuadRule.eval_var zero_le_one (hb_01 hlS₀) (hb_01 hlS₁) hdlS
  have elI := QuadRule.eval_var zero_le_one (hb_01 hlI₀) (hb_01 hlI₁) hdlI
  have elR := QuadRule.eval_var zero_le_one (hb_01 hlR₀) (hb_01 hlR₁) hdlR
  have ev := QuadRule.eval_var hV0 (hb_V hv₀) (hb_V hv₁) hdv
  have ePhi (e : HealthState) : |phi e| ≤ barPhi prm := (abs_coord_le_norm phi e).trans hphi
  have ePsi (e : HealthState) : |psi e| ≤ barPsi prm := (abs_coord_le_norm psi e).trans hpsi
  have eaHat := QuadRule.eval_add elS (QuadRule.eval_cmul (prm.beta / 2)
    (QuadRule.eval_mul hM (QuadRule.eval_mul hM elI epI) (QuadRule.eval_sub euS euI)))
  have eRun := QuadRule.eval_add (QuadRule.eval_cmul prm.Kp (QuadRule.eval_mul hM epI epI))
    (QuadRule.eval_add
      (QuadRule.eval_cmul ((1 / 2) * prm.KS) (QuadRule.eval_mul hM
        (QuadRule.eval_sub elS (QuadRule.eval_const prm.barLS M))
        (QuadRule.eval_sub elS (QuadRule.eval_const prm.barLS M))))
      (QuadRule.eval_add
        (QuadRule.eval_cmul ((1 / 2) * prm.KI) (QuadRule.eval_mul hM
          (QuadRule.eval_sub elI (QuadRule.eval_const prm.barLI M))
          (QuadRule.eval_sub elI (QuadRule.eval_const prm.barLI M))))
        (QuadRule.eval_add
          (QuadRule.eval_cmul ((1 / 2) * prm.KR) (QuadRule.eval_mul hM
            (QuadRule.eval_sub elR (QuadRule.eval_const prm.barLR M))
            (QuadRule.eval_sub elR (QuadRule.eval_const prm.barLR M))))
          (QuadRule.eval_cmul ((1 / 2) * prm.Kv) (QuadRule.eval_mul hM
            (QuadRule.eval_sub ev (QuadRule.eval_const prm.barV M))
            (QuadRule.eval_sub ev (QuadRule.eval_const prm.barV M)))))))
  have eInf := QuadRule.eval_cmul prm.beta
    (QuadRule.eval_mul hM (QuadRule.eval_mul hM (QuadRule.eval_mul hM eaHat elI) epI) epS)
  have eKfpS := QuadRule.eval_add
    (QuadRule.eval_sub (QuadRule.eval_cmul (-1) eInf) (QuadRule.eval_mul hM ev epS))
    (QuadRule.eval_cmul prm.eta epR)
  have eKfpI := QuadRule.eval_sub eInf (QuadRule.eval_cmul prm.gamma epI)
  have eKfpR := QuadRule.eval_sub
    (QuadRule.eval_add (QuadRule.eval_cmul prm.gamma epI) (QuadRule.eval_mul hM ev epS))
    (QuadRule.eval_cmul prm.eta epR)
  have eHjbS := QuadRule.eval_sub
    (QuadRule.eval_add
      (QuadRule.eval_cmul prm.beta (QuadRule.eval_mul hM
        (QuadRule.eval_mul hM (QuadRule.eval_mul hM eaHat elI) epI) (QuadRule.eval_sub euS euI)))
      (QuadRule.eval_mul hM ev (QuadRule.eval_sub euS euR)))
    (QuadRule.eval_mul hM (QuadRule.eval_sub elS eaHat) (QuadRule.eval_sub elS eaHat))
  have eHjbI := QuadRule.eval_sub
    (QuadRule.eval_cmul prm.gamma (QuadRule.eval_sub euI euR)) (QuadRule.eval_const prm.cI M)
  have eHjbR := QuadRule.eval_cmul prm.eta (QuadRule.eval_sub euR euS)
  have eBud := QuadRule.eval_sub
    (QuadRule.eval_sub
      (QuadRule.eval_cmul (-prm.mS) (QuadRule.eval_mul hM
        (QuadRule.eval_sub (QuadRule.eval_const 1 M) elS) epS))
      (QuadRule.eval_cmul prm.mI (QuadRule.eval_mul hM
        (QuadRule.eval_sub (QuadRule.eval_const 1 M) elI) epI)))
    (QuadRule.eval_add
      (QuadRule.eval_cmul prm.mR (QuadRule.eval_mul hM
        (QuadRule.eval_sub (QuadRule.eval_const 1 M) elR) epR))
      (QuadRule.eval_cmul prm.mv (QuadRule.eval_mul hM ev epS)))
  have eH := QuadRule.eval_add eRun (QuadRule.eval_add
    (QuadRule.eval_add (QuadRule.eval_cmulB hPhi0 (ePhi .S) eKfpS)
      (QuadRule.eval_add (QuadRule.eval_cmulB hPhi0 (ePhi .I) eKfpI)
        (QuadRule.eval_cmulB hPhi0 (ePhi .R) eKfpR)))
    (QuadRule.eval_add
      (QuadRule.eval_add (QuadRule.eval_cmulB hPsi0 (ePsi .S) eHjbS)
        (QuadRule.eval_add (QuadRule.eval_cmulB hPsi0 (ePsi .I) eHjbI)
          (QuadRule.eval_cmulB hPsi0 (ePsi .R) eHjbR)))
      (QuadRule.eval_cmulB hChi0 hchi eBud)))
  convert eH.2.2.2 using 2
  rw [inner_hamiltonianCtrlGrad]
  simp only [principalHamiltonian_def, principalRunningCost_def, sum_healthState,
    kfpDriftVec_apply_S, kfpDriftVec_apply_I, kfpDriftVec_apply_R,
    hjbDriftVec_apply_S, hjbDriftVec_apply_I, hjbDriftVec_apply_R,
    minorAlphaHatS_def, phiAdjointDrift_def, psiAdjointDrift_def,
    hamiltonianQ_def, hamiltonianN_def, hamiltonianRHS_def,
    stateDistMk_apply_S, stateDistMk_apply_I, stateDistMk_apply_R, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Convexity subgradient inequality for `principalTerminalCost`. -/
theorem principalTerminalCost_sub_ge (prm : ModelParams) (B₀ B₁ : ℝ) :
    (2 * prm.Kb * min 0 B₀) * (B₁ - B₀) ≤
      principalTerminalCost prm B₁ - principalTerminalCost prm B₀ := by
  simp only [principalTerminalCost_def]
  have hKb := prm.hKb.le
  rcases le_total 0 B₀ with h0 | h0
  · rw [min_eq_left h0, mul_zero, zero_mul, sub_nonneg, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero]
    exact mul_nonneg hKb (sq_nonneg _)
  · rw [min_eq_right h0]
    rcases le_total 0 B₁ with h1 | h1
    · rw [min_eq_left h1, zero_pow two_ne_zero, mul_zero]
      nlinarith [mul_nonneg hKb (sq_nonneg B₀), mul_nonneg hKb (mul_nonneg (neg_nonneg.mpr h0) h1)]
    · rw [min_eq_right h1]
      have hsq : 0 ≤ prm.Kb * (B₁ - B₀) ^ 2 := mul_nonneg hKb (sq_nonneg _)
      linarith

/-- Uniform pointwise bound on `|hamiltonianCtrlGrad ... i|` (`i < 4`) on admissible inputs. -/
theorem abs_hamiltonianCtrlGrad_le (prm : ModelParams) :
    ∃ B_g ≥ (0 : ℝ), ∀ {p u phi psi : StateDist} {chi lS lI lR v : ℝ},
      p ∈ simplexSet → (∀ e, u e ∈ Icc 0 (barU prm)) → ‖phi‖ ≤ barPhi prm →
      ‖psi‖ ≤ barPsi prm → |chi| ≤ barChi prm →
      lS ∈ Icc 0 1 → lI ∈ Icc 0 1 → lR ∈ Icc 0 1 → v ∈ Icc 0 prm.V →
      ∀ i : Fin 4, |hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v i| ≤ B_g := by
  let B₀ := prm.KS + hamiltonianQBound prm + prm.KS * prm.barLS + prm.mS * barChi prm
  let B₁ := hamiltonianQBound prm + (prm.KI + hamiltonianNDevBound prm) +
    prm.KI * prm.barLI + prm.mI * barChi prm
  let B₂ := prm.KR + prm.KR * prm.barLR + prm.mR * barChi prm
  let B₃ := prm.Kv * (prm.V + prm.barV) + 2 * barPhi prm + barU prm * barPsi prm +
    prm.mv * barChi prm
  refine ⟨B₀ + B₁ + B₂ + B₃, ?_, ?_⟩
  · have := prm.hKS.le; have := prm.hKI.le; have := prm.hKR.le; have := prm.hKv.le
    have := prm.hmS.le; have := prm.hmI.le; have := prm.hmR.le; have := prm.hmv.le
    have := prm.hbarLS.le; have := prm.hbarLI.le; have := prm.hbarLR.le; have := prm.hbarV.le
    have := prm.hV.le; have := hamiltonianQBound_nonneg prm
    have := hamiltonianNDevBound_nonneg prm; have := barPhi_nonneg prm
    have := barPsi_nonneg prm; have := (barU_pos prm).le; have := (barChi_pos prm).le
    dsimp only [B₀, B₁, B₂, B₃]; positivity
  intro p u phi psi chi lS lI lR v hp hu hφ hψ hχ hlS hlI hlR hv i
  have hp_b (e : HealthState) : |p e| ≤ 1 := by
    have m := simplexSet_mem_Icc hp e; exact abs_le.mpr ⟨by linarith [m.1], m.2⟩
  have hq := abs_hamiltonianQ_le hp hu hφ hψ
  have hn : |hamiltonianN prm p u phi psi| ≤ prm.KI + hamiltonianNDevBound prm := by
    have h1 := (abs_sub_abs_le_abs_sub _ prm.KI).trans (abs_hamiltonianN_sub_le hp hu hφ hψ)
    rw [abs_of_pos prm.hKI] at h1; linarith
  have hb (a b : ℝ) (ha : |a| ≤ b) {c : ℝ} (hc : c ∈ Icc 0 1) (hb0 : 0 ≤ b) : |a * c| ≤ b := by
    rw [abs_mul, abs_of_nonneg hc.1]
    exact (mul_le_mul ha hc.2 hc.1 hb0).trans_eq (mul_one _)
  have hq0 := hamiltonianQBound_nonneg prm; have hn0 := hamiltonianNDevBound_nonneg prm
  have hχ0 := (barChi_pos prm).le
  fin_cases i
  · change |hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 0| ≤ B₀ + B₁ + B₂ + B₃
    rw [hamiltonianCtrlGrad_zero, hamiltonianRHS_def]
    have h1 : |prm.KS * lS| ≤ prm.KS := hb _ _ (by rw [abs_of_pos prm.hKS]) hlS prm.hKS.le
    have h2 : |hamiltonianQ prm.beta p u phi psi * lI| ≤ hamiltonianQBound prm :=
      hb _ _ hq hlI hq0
    have h3 : |prm.KS * prm.barLS - prm.mS * p .S * chi| ≤
        prm.KS * prm.barLS + prm.mS * barChi prm := (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_pos (mul_pos prm.hKS prm.hbarLS)])
      (by rw [abs_mul, abs_mul, abs_of_pos prm.hmS]
          exact mul_le_mul ((mul_le_mul_of_nonneg_left (hp_b .S) prm.hmS.le).trans_eq (mul_one _))
            hχ (abs_nonneg _) prm.hmS.le))
    have g0 := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    have : 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ := by
      have := prm.hKI.le; have := prm.hKR.le; have := prm.hKv.le; have := prm.hmI.le
      have := prm.hmR.le; have := prm.hmv.le; have := prm.hbarLI.le; have := prm.hbarLR.le
      have := prm.hbarV.le; have := prm.hV.le; have := barPhi_nonneg prm
      have := barPsi_nonneg prm; have := (barU_pos prm).le
      dsimp only [B₁, B₂, B₃]; exact ⟨by positivity, by positivity, by positivity⟩
    dsimp only [B₀]; linarith
  · change |hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 1| ≤ B₀ + B₁ + B₂ + B₃
    rw [hamiltonianCtrlGrad_one, hamiltonianRHS_def]
    have h1 := hb _ _ hq hlS hq0
    have h2 := hb _ _ hn hlI (add_nonneg prm.hKI.le hn0)
    have h3 : |prm.KI * prm.barLI - prm.mI * p .I * chi| ≤
        prm.KI * prm.barLI + prm.mI * barChi prm := (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_pos (mul_pos prm.hKI prm.hbarLI)])
      (by rw [abs_mul, abs_mul, abs_of_pos prm.hmI]
          exact mul_le_mul ((mul_le_mul_of_nonneg_left (hp_b .I) prm.hmI.le).trans_eq (mul_one _))
            hχ (abs_nonneg _) prm.hmI.le))
    have g1 := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    have : 0 ≤ B₀ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ := by
      have := prm.hKS.le; have := prm.hKR.le; have := prm.hKv.le; have := prm.hmS.le
      have := prm.hmR.le; have := prm.hmv.le; have := prm.hbarLS.le; have := prm.hbarLR.le
      have := prm.hbarV.le; have := prm.hV.le; have := barPhi_nonneg prm
      have := barPsi_nonneg prm; have := (barU_pos prm).le
      dsimp only [B₀, B₂, B₃]; exact ⟨by positivity, by positivity, by positivity⟩
    dsimp only [B₁]; linarith
  · change |hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 2| ≤ B₀ + B₁ + B₂ + B₃
    rw [hamiltonianCtrlGrad_two]
    have h1 : |prm.KR * lR| ≤ prm.KR := hb _ _ (by rw [abs_of_pos prm.hKR]) hlR prm.hKR.le
    have h3 : |prm.KR * prm.barLR - prm.mR * p .R * chi| ≤
        prm.KR * prm.barLR + prm.mR * barChi prm := (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_pos (mul_pos prm.hKR prm.hbarLR)])
      (by rw [abs_mul, abs_mul, abs_of_pos prm.hmR]
          exact mul_le_mul ((mul_le_mul_of_nonneg_left (hp_b .R) prm.hmR.le).trans_eq (mul_one _))
            hχ (abs_nonneg _) prm.hmR.le))
    have g2 := (abs_sub _ _).trans (add_le_add h1 h3)
    have : 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₃ := by
      have := prm.hKS.le; have := prm.hKI.le; have := prm.hKv.le; have := prm.hmS.le
      have := prm.hmI.le; have := prm.hmv.le; have := prm.hbarLS.le; have := prm.hbarLI.le
      have := prm.hbarV.le; have := prm.hV.le; have := barPhi_nonneg prm
      have := barPsi_nonneg prm; have := (barU_pos prm).le
      dsimp only [B₀, B₁, B₃]; exact ⟨by positivity, by positivity, by positivity⟩
    dsimp only [B₂]; linarith
  · change |hamiltonianCtrlGrad prm p u phi psi chi lS lI lR v 3| ≤ B₀ + B₁ + B₂ + B₃
    rw [hamiltonianCtrlGrad_three]
    have h1 : |prm.Kv * (v - prm.barV)| ≤ prm.Kv * (prm.V + prm.barV) := by
      rw [abs_mul, abs_of_pos prm.hKv]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hv.1, hv.2, prm.hbarV],
        by linarith [hv.1, hv.2, prm.hbarV]⟩) prm.hKv.le
    have h2 : |p .S * (phi .S - phi .R)| ≤ 2 * barPhi prm := by
      rw [abs_mul]
      exact (mul_le_mul (hp_b .S) ((abs_sub _ _).trans (by
        linarith [(abs_coord_le_norm phi .S).trans hφ, (abs_coord_le_norm phi .R).trans hφ]))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : |(u .S - u .R) * psi .S| ≤ barU prm * barPsi prm := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [(hu .S).1, (hu .R).2],
        by linarith [(hu .S).2, (hu .R).1]⟩) ((abs_coord_le_norm psi .S).trans hψ)
        (abs_nonneg _) (barU_pos prm).le
    have h4 : |prm.mv * p .S * chi| ≤ prm.mv * barChi prm := by
      rw [abs_mul, abs_mul, abs_of_pos prm.hmv]
      exact mul_le_mul ((mul_le_mul_of_nonneg_left (hp_b .S) prm.hmv.le).trans_eq (mul_one _))
        hχ (abs_nonneg _) prm.hmv.le
    have g3 := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)) h4)
    have : 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ := by
      have := prm.hKS.le; have := prm.hKI.le; have := prm.hKR.le; have := prm.hmS.le
      have := prm.hmI.le; have := prm.hmR.le; have := prm.hbarLS.le; have := prm.hbarLI.le
      have := prm.hbarLR.le; dsimp only [B₀, B₁, B₂]
      exact ⟨by positivity, by positivity, by positivity⟩
    dsimp only [B₃]; linarith

end GateauxAndAdjointDuality

end Papers.arxiv_2609_19641
