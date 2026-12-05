/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02137.MartingalePolicyEval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Martingale Characterization of Policy Improvement for ART-RL

Formalization of the critic martingale orthogonality converse
(`tendsto_criticOrthogonalitySum_eq_zero_of_pde`) and Theorem 3(ii)
(`tendsto_actorOrthogonalitySum`, `thm_martingale_policy_improvement`) from Section 5.1 of
`arXiv:2607.02137v1` (`main_v1.tex`).

## Main declarations

- `tendsto_criticOrthogonalitySum_eq_zero_of_pde`: converse of Theorem 3(i) showing any classical
  `IsPolicyEvalPDESolution` with Lipschitz partials satisfies critic orthogonality as `N → ∞`.
- `tendsto_actorOrthogonalitySum`: convergence of `actorOrthogonalitySum` to the policy-gradient
  integral weighted by `lam / ‖Q‖`.
- `thm_martingale_policy_improvement`: Theorem 3(ii) characterizing `improvedPolicyMean` via actor
  orthogonality when `0 < lam`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

open scoped NNReal Topology

namespace Papers.arxiv_2607_02137

/-! ### 1. Bounded-Lipschitz Combinators and Rollout Orthogonality Expansion -/

section BLipHelpers

private structure BLip (H : Type*) [NormedAddCommGroup H] (f : ℝ × H × ℝ → ℝ) where
  (M L : ℝ) (bd : ∀ p, |f p| ≤ M)
  (lip : ∀ p₁ p₂ : ℝ × H × ℝ,
    |f p₁ - f p₂| ≤ L * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|))

private noncomputable def clampIcc (s₀ T t : ℝ) : ℝ := max s₀ (min t T)
private lemma clampIcc_mem {s₀ T : ℝ} (hsT : s₀ ≤ T) (t : ℝ) : clampIcc s₀ T t ∈ Icc s₀ T :=
  ⟨le_max_left _ _, max_le hsT (min_le_right _ _)⟩
private lemma clampIcc_eq_self {s₀ T t : ℝ} (ht : t ∈ Icc s₀ T) : clampIcc s₀ T t = t := by
  dsimp only [clampIcc]; rw [min_eq_left ht.2, max_eq_right ht.1]
private lemma abs_clampIcc_sub {s₀ T t₁ t₂ : ℝ} :
    |clampIcc s₀ T t₁ - clampIcc s₀ T t₂| ≤ |t₁ - t₂| :=
  (abs_max_sub_max_le_max s₀ (min t₁ T) s₀ (min t₂ T)).trans <| by
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact (abs_min_sub_min_le_max t₁ T t₂ T).trans_eq <| by
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

private def blipConst {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    BLip H (fun _ : ℝ × H × ℝ ↦ c) := ⟨|c|, 0, fun _ ↦ le_rfl, fun _ _ ↦ by simp⟩
private def blipLin {H : Type*} [NormedAddCommGroup H] {f g : ℝ × H × ℝ → ℝ}
    (a b : ℝ) (bf : BLip H f) (bg : BLip H g) : BLip H (fun p ↦ a * f p + b * g p) :=
  ⟨|a| * bf.M + |b| * bg.M, |a| * bf.L + |b| * bg.L, fun p ↦ (abs_add_le _ _).trans
    (by rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (bf.bd p) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (bg.bd p) (abs_nonneg _))),
    fun p₁ p₂ ↦ by
      rw [show a * f p₁ + b * g p₁ - (a * f p₂ + b * g p₂) =
        a * (f p₁ - f p₂) + b * (g p₁ - g p₂) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (bf.lip p₁ p₂) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (bg.lip p₁ p₂) (abs_nonneg _))).trans_eq (by ring)⟩
private def blipMul {H : Type*} [NormedAddCommGroup H] {f g : ℝ × H × ℝ → ℝ}
    (bf : BLip H f) (bg : BLip H g) : BLip H (fun p ↦ f p * g p) :=
  ⟨bf.M * bg.M, bf.L * bg.M + bf.M * bg.L, fun p ↦ (abs_mul _ _).trans_le
    (mul_le_mul (bf.bd p) (bg.bd p) (abs_nonneg _) ((abs_nonneg _).trans (bf.bd p))),
    fun p₁ p₂ ↦ by
      have hMf : 0 ≤ bf.M := (abs_nonneg _).trans (bf.bd (0, 0, 0))
      have hLf : 0 ≤ bf.L := by simpa using (abs_nonneg _).trans (bf.lip (0, 0, 0) (1, 0, 0))
      rw [show f p₁ * g p₁ - f p₂ * g p₂ = (f p₁ - f p₂) * g p₁ + f p₂ * (g p₁ - g p₂) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact (add_le_add (mul_le_mul (bf.lip p₁ p₂) (bg.bd p₁) (abs_nonneg _)
        (mul_nonneg hLf (by positivity)))
        (mul_le_mul (bf.bd p₂) (bg.lip p₁ p₂) (abs_nonneg _) hMf)).trans_eq (by ring)⟩
private def blipInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : ℝ × H × ℝ → H} {M_u M_v L_u L_v : ℝ}
    (hu_bd : ∀ p, ‖u p‖ ≤ M_u) (hv_bd : ∀ p, ‖v p‖ ≤ M_v)
    (hu_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      ‖u p₁ - u p₂‖ ≤ L_u * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|))
    (hv_lip : ∀ p₁ p₂ : ℝ × H × ℝ,
      ‖v p₁ - v p₂‖ ≤ L_v * (|p₁.1 - p₂.1| + ‖p₁.2.1 - p₂.2.1‖ + |p₁.2.2 - p₂.2.2|)) :
    BLip H (fun p ↦ inner ℝ (u p) (v p)) :=
  ⟨M_u * M_v, L_u * M_v + M_u * L_v, fun p ↦ (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hu_bd p) (hv_bd p) (norm_nonneg _) ((norm_nonneg _).trans (hu_bd (0, 0, 0)))),
    fun p₁ p₂ ↦ by
      have hMu : 0 ≤ M_u := (norm_nonneg _).trans (hu_bd (0, 0, 0))
      have hLu : 0 ≤ L_u := by simpa using (norm_nonneg _).trans (hu_lip (0, 0, 0) (1, 0, 0))
      rw [show inner ℝ (u p₁) (v p₁) - inner ℝ (u p₂) (v p₂) =
        inner ℝ (u p₁ - u p₂) (v p₁) + inner ℝ (u p₂) (v p₁ - v p₂) by
          rw [inner_sub_left, inner_sub_right]; ring]
      exact (abs_add_le _ _).trans <| (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hu_lip p₁ p₂) (hv_bd p₁) (norm_nonneg _) (mul_nonneg hLu (by positivity))))
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hu_bd p₂) (hv_lip p₁ p₂) (norm_nonneg _) hMu))).trans_eq (by ring)⟩
private def blipMu {H : Type*} [NormedAddCommGroup H] {μ : ℝ → H → ℝ → ℝ} {M_μ L_μ L_t : ℝ}
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_s : ∀ t x₁ x₂ ψ₁ ψ₂, |μ t x₁ ψ₁ - μ t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_t : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|) :
    BLip H (fun p : ℝ × H × ℝ ↦ μ p.1 p.2.1 p.2.2) :=
  ⟨M_μ, max L_t L_μ, fun p ↦ hμ_bd _ _ _, fun p₁ p₂ ↦
    (abs_sub_le (μ p₁.1 p₁.2.1 p₁.2.2) (μ p₂.1 p₁.2.1 p₁.2.2) _).trans <| by
      have ht := mul_le_mul_of_nonneg_right (le_max_left L_t L_μ) (abs_nonneg (p₁.1 - p₂.1))
      have hs := mul_le_mul_of_nonneg_right (le_max_right L_t L_μ)
        (add_nonneg (norm_nonneg (p₁.2.1 - p₂.2.1)) (abs_nonneg (p₁.2.2 - p₂.2.2)))
      linarith [hμ_t p₁.1 p₂.1 p₁.2.1 p₁.2.2, hμ_s p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2]⟩
private def blipQNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {M_Q L_Q : ℝ} (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    BLip H (fun p : ℝ × H × ℝ ↦ ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖) :=
  ⟨M_Q, L_Q, fun p ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hQ_bd _ _, fun p₁ p₂ ↦ by
    have hL : 0 ≤ L_Q := by
      simpa only [sub_self, norm_zero, zero_sub, abs_neg, abs_one, zero_add, mul_one] using
        (norm_nonneg _).trans (hQ_lip (0 : H) 0 0 1)
    exact (abs_norm_sub_norm_le _ _).trans ((hQ_lip _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (p₁.1 - p₂.1)]) hL))⟩

end BLipHelpers

section RolloutOrthoExpansion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private structure RolloutOrthoHyp (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (μ vbar : ℝ → H → ℝ → ℝ) (lam s₀ : ℝ) where
  (c_Q M_Q M_F M_μ M_vt M_vx M_vψ C_J : ℝ)
  (hlam : 0 ≤ lam) (hv_c1 : IsStateTimeC1 s₀ T vbar) (hc_Q : 0 < c_Q)
  (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
  (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
  (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
  (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
  (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
  (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ) (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
  (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
  (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
  (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
  (hC_J : 0 ≤ C_J)
  (hTaylor : ∀ {t h : ℝ} {x v : H} {ψ θ : ℝ},
    t ∈ Icc s₀ T → t + h ∈ Icc s₀ T → 0 ≤ h → ‖v‖ ≤ M_F →
    |(vbar (t + h) (x + h • (θ • v)) (ψ + h * θ) + lam * (t + h)) -
        (vbar t x ψ + lam * t) -
        h * (deriv (fun τ ↦ vbar τ x ψ + lam * τ) t +
          inner ℝ (gradient (fun y' ↦ vbar t y' ψ + lam * t) x) (θ • v) +
          deriv (fun ψ' ↦ vbar t x ψ' + lam * t) ψ * θ)| ≤ C_J * h ^ 2 * (1 + θ ^ 2))

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private lemma policyEvalPDE_on_Icc {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μ : ℝ → H → ℝ → ℝ} {s₀ : ℝ} {vbar : ℝ → H → ℝ → ℝ} {L_t : ℝ}
    (hs₀T : s₀ < T) (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar)
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|) :
    ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ vbar τ x ψ) t +
        (inner ℝ (gradient (fun y ↦ vbar t y ψ) x) (probFlowField T f g Shat x ψ) +
          deriv (fun ψ' ↦ vbar t x ψ') ψ - γ) * μ t x ψ -
        ‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 = 0 := by
  rw [isPolicyEvalPDESolution_iff, isStateTimeC1_iff] at hv
  obtain ⟨⟨_, hv_dt, hv_dx, hv_dψ, _⟩, hv_pde, _⟩ := hv; intro t ht x ψ
  have hμ_cont : Continuous (fun τ : ℝ ↦ μ τ x ψ) := Metric.continuous_iff.mpr fun τ ε hε ↦ by
    have hpos : (0 : ℝ) < max L_t 1 := by positivity
    refine ⟨ε / max L_t 1, div_pos hε hpos, fun τ' hτ' ↦ ?_⟩
    exact ((hμ_lip_time _ _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (abs_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left
        (Real.dist_eq _ _ ▸ hτ') hpos).trans_eq (by field_simp [hpos.ne']))
  let res : ℝ → ℝ := fun τ ↦ deriv (fun τ' ↦ vbar τ' x ψ) τ +
    (inner ℝ (gradient (fun y ↦ vbar τ y ψ) x) (probFlowField T f g Shat x ψ) +
      deriv (fun ψ' ↦ vbar τ x ψ') ψ - γ) * μ τ x ψ -
    ‖eulerErrorCoeff T f g Shat x ψ‖ * μ τ x ψ ^ 2
  have hres_cont : ContinuousOn res (Icc s₀ T) :=
    let hp : Continuous (fun τ : ℝ ↦ (τ, x, ψ)) := continuous_id.prodMk continuous_const
    let hm : MapsTo (fun τ ↦ (τ, x, ψ)) (Icc s₀ T) (Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ) :=
      fun _ hτ ↦ ⟨hτ, trivial, trivial⟩
    ((hv_dt.comp hp.continuousOn hm).add ((((hv_dx.comp hp.continuousOn hm).inner (𝕜 := ℝ)
      continuousOn_const).add (hv_dψ.comp hp.continuousOn hm) |>.sub continuousOn_const).mul
        hμ_cont.continuousOn)).sub (continuousOn_const.mul (hμ_cont.continuousOn.pow 2))
  have hend : ∀ a ∈ Icc s₀ T, NeBot (𝓝[Ioo s₀ T] a) → res a = 0 := fun a ha _ ↦
    tendsto_nhds_unique
      ((hres_cont a ha).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr'
        (eventually_mem_nhdsWithin.mono fun τ hτ ↦ (hv_pde τ hτ x ψ).symm))
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · exact hend s₀ (left_mem_Icc.mpr hs₀T.le) (left_nhdsWithin_Ioo_neBot hs₀T)
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · exact hend t (right_mem_Icc.mpr hs₀T.le) (right_nhdsWithin_Ioo_neBot hs₀T)
    · exact hv_pde t ⟨hlt1, hlt2⟩ x ψ

omit [BorelSpace H] [SecondCountableTopology H] in
private lemma mk_rolloutOrthoHyp {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} (γ : ℝ)
    {μ vbar : ℝ → H → ℝ → ℝ} {lam s₀ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ : ℝ}
    (hlam : 0 ≤ lam) (hv_c1 : IsStateTimeC1 s₀ T vbar) (hc_Q : 0 < c_Q)
    (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) (hM_F : 0 ≤ M_F) :
    Nonempty (RolloutOrthoHyp T f g Shat γ μ vbar lam s₀) := by
  obtain ⟨hJ_c1, hJ_dt⟩ := isStateTimeC1_add_mul_fst (c := lam) hv_c1
  obtain ⟨C_J, hC_J, hTaylor⟩ := isStateTimeC1_euler_taylor_rem hJ_c1
    (fun t₁ ht₁ t₂ ht₂ _ _ _ _ ↦ by
      rw [hJ_dt t₁ ht₁, hJ_dt t₂ ht₂, add_sub_add_right_eq_sub]
      exact hvt_lip _ ht₁ _ ht₂ _ _ _ _)
    (fun _ ht₁ _ ht₂ _ _ _ _ ↦ by
      simp only [gradient, fderiv_add_const]; exact hvx_lip _ ht₁ _ ht₂ _ _ _ _)
    (fun _ ht₁ _ ht₂ _ _ _ _ ↦ by
      simp only [deriv_add_const]; exact hvψ_lip _ ht₁ _ ht₂ _ _ _ _) hM_F
  exact ⟨⟨c_Q, M_Q, M_F, M_μ, M_vt, M_vx, M_vψ, C_J, hlam, hv_c1, hc_Q, hQ_lb, hQ_bd, hQ_meas,
    hF_bd, hF_meas, hμ_bd, hμ_meas, hvt_bd, hvx_bd, hvψ_bd, hC_J, hTaylor⟩⟩

private lemma rollout_step_orthogonality_bound {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ vbar : ℝ → H → ℝ → ℝ} {lam s₀ s : ℝ} {y : H} {φ M_A : ℝ}
    (ctx : RolloutOrthoHyp T f g Shat γ μ vbar lam s₀)
    (hs₀s : s₀ ≤ s) (hsT : s < T) (N : ℕ) (hN : 1 ≤ N) (k : Fin N)
    {A : H × ℝ → ℝ} (hA_meas : Measurable A) (hA_bd : ∀ p, |A p| ≤ M_A)
    (m : ℕ) (hm : m = 0 ∨ m = 1) :
    let h : ℝ := (T - s) / N; let tk : ℝ := s + (k.1 : ℝ) * h; let P := gaussianNoiseMeasure N
    let st := rolloutState T f g Shat μ lam s h N y φ k.1
    let st1 := rolloutState T f g Shat μ lam s h N y φ (k.1 + 1)
    let θ := rolloutControl T f g Shat μ lam s h N y φ k.1
    let q : H × ℝ → ℝ := fun p ↦ ‖eulerErrorCoeff T f g Shat p.1 p.2‖
    let σ : H × ℝ → ℝ := fun p ↦ Real.sqrt (lam / q p)
    let b : H × ℝ → ℝ := fun p ↦
      inner ℝ (gradient (fun y' ↦ vbar tk y' p.2) p.1) (probFlowField T f g Shat p.1 p.2) +
        deriv (fun ψ' ↦ vbar tk p.1 ψ') p.2 - γ
    let target : H × ℝ → ℝ := fun p ↦ if m = 0 then
        deriv (fun τ ↦ vbar τ p.1 p.2) tk + b p * μ tk p.1 p.2 - q p * μ tk p.1 p.2 ^ 2
      else (b p - 2 * q p * μ tk p.1 p.2) * σ p
    Integrable (fun ω ↦ A (st ω) * ω ⟨k.1, k.2⟩ ^ m *
      (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st1 ω).1 (st1 ω).2 +
          lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h) -
        (vbar tk (st ω).1 (st ω).2 + lam * tk) - (q (st ω) * θ ω ^ 2 + γ * θ ω) * h)) P ∧
      Integrable (fun ω ↦ h * (A (st ω) * target (st ω))) P ∧
      |∫ ω, A (st ω) * ω ⟨k.1, k.2⟩ ^ m *
          (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st1 ω).1 (st1 ω).2 +
              lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h) -
            (vbar tk (st ω).1 (st ω).2 + lam * tk) - (q (st ω) * θ ω ^ 2 + γ * θ ω) * h) ∂P -
          ∫ ω, h * (A (st ω) * target (st ω)) ∂P| ≤
        M_A * ctx.C_J * (2 * (1 + 2 * ctx.M_μ ^ 2) + 8 * Real.sqrt (lam / ctx.c_Q) ^ 2) *
          h ^ 2 := by
  intro h tk P st st1 θ q σ b target
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hsT) (Nat.cast_pos.mpr hN)
  have htk1_eq : s + ((k.1 + 1 : ℕ) : ℝ) * h = tk + h := by push_cast; dsimp only [tk]; ring
  obtain ⟨htk_mem, htk1_mem'⟩ := step_time_mem_Icc hs₀s hsT hN k
  have htk1_mem : tk + h ∈ Icc s₀ T := htk1_eq ▸ htk1_mem'
  let J : ℝ → H → ℝ → ℝ := fun t x ψ ↦ vbar t x ψ + lam * t
  obtain ⟨hJ_c1, hJ_dt⟩ := isStateTimeC1_add_mul_fst (c := lam) ctx.hv_c1
  let z : (Fin N → ℝ) → ℝ := fun ω ↦ ω ⟨k.1, k.2⟩
  have hθ_eq : ∀ ω, θ ω = μ tk (st ω).1 (st ω).2 + σ (st ω) * z ω := fun ω ↦ by
    dsimp only [θ, st, tk, σ, q, z]; rw [rolloutControl_apply]; simp [k.2]
  have hσ_sq : ∀ p, q p * σ p ^ 2 = lam := fun p ↦ by
    dsimp only [σ]; rw [Real.sq_sqrt (div_nonneg ctx.hlam (norm_nonneg _))]
    exact mul_div_cancel₀ _ (ctx.hc_Q.trans_le (ctx.hQ_lb p.1 p.2)).ne'
  have hM_A : 0 ≤ M_A := (abs_nonneg _).trans (hA_bd (0, 0))
  have hM_Q : 0 ≤ ctx.M_Q := ctx.hc_Q.le.trans ((ctx.hQ_lb y φ).trans (ctx.hQ_bd y φ))
  have hM_μ : 0 ≤ ctx.M_μ := (abs_nonneg _).trans (ctx.hμ_bd 0 y φ)
  have hM_vx : 0 ≤ ctx.M_vx := (norm_nonneg _).trans (ctx.hvx_bd tk htk_mem y φ)
  let M_σ := Real.sqrt (lam / ctx.c_Q)
  have hσ_bd : ∀ p, |σ p| ≤ M_σ := fun p ↦ (abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ctx.hlam ctx.hc_Q (ctx.hQ_lb p.1 p.2))
  let vt : H × ℝ → ℝ := fun p ↦ deriv (fun τ ↦ vbar τ p.1 p.2) tk
  let vx : H × ℝ → H := fun p ↦ gradient (fun y' ↦ vbar tk y' p.2) p.1
  let vψ : H × ℝ → ℝ := fun p ↦ deriv (fun ψ' ↦ vbar tk p.1 ψ') p.2
  let U₀ : H × ℝ → ℝ := fun p ↦ h * (A p * (vt p + b p * μ tk p.1 p.2 - q p * μ tk p.1 p.2 ^ 2))
  let U₁ : H × ℝ → ℝ := fun p ↦ h * (A p * ((b p - 2 * q p * μ tk p.1 p.2) * σ p))
  obtain ⟨_, hv_dt_c, hv_dx_c, hv_dψ_c, _⟩ := isStateTimeC1_iff.mp ctx.hv_c1
  have hq_m : Measurable q := continuous_norm.measurable.comp ctx.hQ_meas
  have hσ_m : Measurable σ := Real.continuous_sqrt.measurable.comp (measurable_const.div hq_m)
  have hvt_m : Measurable vt := measurable_slice_continuousOn hv_dt_c htk_mem
  have hvx_m : Measurable vx := measurable_slice_continuousOn hv_dx_c htk_mem
  have hvψ_m : Measurable vψ := measurable_slice_continuousOn hv_dψ_c htk_mem
  have hb_m : Measurable b := ((continuous_inner.measurable.comp
    (hvx_m.prodMk ctx.hF_meas)).add hvψ_m).sub (measurable_const : Measurable (fun _ : H × ℝ ↦ γ))
  have hU₀_m : Measurable U₀ := measurable_const.mul (hA_meas.mul
    ((hvt_m.add (hb_m.mul (ctx.hμ_meas tk))).sub (hq_m.mul ((ctx.hμ_meas tk).pow_const 2))))
  have hU₁_m : Measurable U₁ := measurable_const.mul
    (hA_meas.mul ((hb_m.sub ((measurable_const.mul hq_m).mul (ctx.hμ_meas tk))).mul hσ_m))
  let M_b := ctx.M_vx * ctx.M_F + ctx.M_vψ + |γ|
  have hM_b : 0 ≤ M_b := add_nonneg (add_nonneg (mul_nonneg hM_vx
    ((norm_nonneg _).trans (ctx.hF_bd y φ))) ((abs_nonneg _).trans (ctx.hvψ_bd tk htk_mem y φ)))
    (abs_nonneg _)
  have hb_bd : ∀ p, |b p| ≤ M_b := fun p ↦ (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul (ctx.hvx_bd tk htk_mem p.1 p.2)
      (ctx.hF_bd p.1 p.2) (norm_nonneg _) hM_vx)) (ctx.hvψ_bd tk htk_mem p.1 p.2))) le_rfl)
  have hU₀_bd : ∀ p, |U₀ p| ≤ |h| * (M_A * (ctx.M_vt + M_b * ctx.M_μ + ctx.M_Q * ctx.M_μ ^ 2)) :=
    fun p ↦ by
      dsimp only [U₀, vt]; rw [abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hA_bd p) ((abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (ctx.hvt_bd tk htk_mem p.1 p.2)
          ((abs_mul _ _).trans_le (mul_le_mul (hb_bd p) (ctx.hμ_bd _ _ _) (abs_nonneg _) hM_b))))
        (by rw [abs_mul, abs_pow, abs_of_nonneg (norm_nonneg _)]
            exact mul_le_mul (ctx.hQ_bd _ _) (pow_le_pow_left₀ (abs_nonneg _) (ctx.hμ_bd _ _ _) 2)
              (sq_nonneg _) hM_Q))) (abs_nonneg _) hM_A) (abs_nonneg _)
  have hU₁_bd : ∀ p, |U₁ p| ≤ |h| * (M_A * ((M_b + 2 * ctx.M_Q * ctx.M_μ) * M_σ)) := fun p ↦ by
    dsimp only [U₁]; rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hA_bd p) ((abs_mul _ _).trans_le (mul_le_mul
      ((abs_sub _ _).trans (add_le_add (hb_bd p) (by
        rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ctx.hQ_bd _ _) zero_le_two) (ctx.hμ_bd _ _ _)
          (abs_nonneg _) (mul_nonneg zero_le_two hM_Q))))
      (hσ_bd p) (abs_nonneg _) (by positivity))) (abs_nonneg _) hM_A) (abs_nonneg _)
  have hst_m := measurable_rolloutState lam s h N y φ ctx.hF_meas ctx.hQ_meas
    (fun _ ↦ ctx.hμ_meas _) k.1
  have hU_int : ∀ {U : H × ℝ → ℝ} {M_U : ℝ}, Measurable U → (∀ p, |U p| ≤ M_U) →
      ∀ j : ℕ, Integrable (fun ω ↦ U (st ω) * z ω ^ j) P := fun hUm hUb j ↦
    ((integrable_pow_gaussianNoise ⟨k.1, k.2⟩ j).norm.const_mul _).mono'
      ((hUm.comp hst_m).mul ((measurable_pi_apply _).pow_const j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hUb _) (abs_nonneg _))
  let R : (Fin N → ℝ) → ℝ := fun ω ↦ A (st ω) * z ω ^ m *
    (J (tk + h) (st1 ω).1 (st1 ω).2 - J tk (st ω).1 (st ω).2 -
      h * (deriv (fun τ ↦ J τ (st ω).1 (st ω).2) tk +
        inner ℝ (gradient (fun y' ↦ J tk y' (st ω).2) (st ω).1)
          (θ ω • probFlowField T f g Shat (st ω).1 (st ω).2) +
        deriv (fun ψ' ↦ J tk (st ω).1 ψ') (st ω).2 * θ ω))
  let D : (Fin N → ℝ) → ℝ := fun ω ↦ (U₀ (st ω) * z ω ^ m + U₁ (st ω) * z ω ^ (m + 1)) +
    ((h * lam) * (A (st ω) * z ω ^ m) - (h * lam) * (A (st ω) * z ω ^ (m + 2)))
  have hlin_eq : ∀ ω, A (st ω) * z ω ^ m * (h * (deriv (fun τ ↦ J τ (st ω).1 (st ω).2) tk +
        inner ℝ (gradient (fun y' ↦ J tk y' (st ω).2) (st ω).1)
          (θ ω • probFlowField T f g Shat (st ω).1 (st ω).2) +
        deriv (fun ψ' ↦ J tk (st ω).1 ψ') (st ω).2 * θ ω) -
      (q (st ω) * θ ω ^ 2 + γ * θ ω) * h) = D ω := fun ω ↦ by
    rw [hJ_dt tk htk_mem, show gradient (fun y' ↦ J tk y' (st ω).2) (st ω).1 = vx (st ω) by
        simp only [J, vx, gradient, fderiv_add_const],
      show deriv (fun ψ' ↦ J tk (st ω).1 ψ') (st ω).2 = vψ (st ω) by
        simp only [J, vψ, deriv_add_const], inner_smul_right, hθ_eq ω]
    have hsq := hσ_sq (st ω); dsimp only [D, U₀, U₁, b, vt, vx, vψ]
    rw [show z ω ^ (m + 1) = z ω ^ m * z ω by ring,
      show z ω ^ (m + 2) = z ω ^ m * z ω ^ 2 by ring]
    linear_combination -h * A (st ω) * z ω ^ (m + 2) * hsq
  have hD0 := hU_int hU₀_m hU₀_bd m; have hD1 := hU_int hU₁_m hU₁_bd (m + 1)
  have hD2a := (hU_int hA_meas hA_bd m).const_mul (h * lam)
  have hD2b := (hU_int hA_meas hA_bd (m + 2)).const_mul (h * lam)
  have hD_int : Integrable D P := (hD0.add hD1).add (hD2a.sub hD2b)
  have htarget_int : Integrable (fun ω ↦ h * (A (st ω) * target (st ω))) P := by
    rcases hm with rfl | rfl
    · simpa only [target, ↓reduceIte, pow_zero, mul_one] using hU_int hU₀_m hU₀_bd 0
    · simpa only [target, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, pow_zero,
        mul_one] using hU_int hU₁_m hU₁_bd 0
  have hD_eq : ∫ ω, D ω ∂P = ∫ ω, h * (A (st ω) * target (st ω)) ∂P := by
    have hD01_2 : ∫ ω, D ω ∂P =
        (∫ ω, (U₀ (st ω) * z ω ^ m + U₁ (st ω) * z ω ^ (m + 1)) ∂P) +
        ∫ ω, ((h * lam) * (A (st ω) * z ω ^ m) - (h * lam) * (A (st ω) * z ω ^ (m + 2))) ∂P :=
      integral_add (f := fun ω ↦ U₀ (st ω) * z ω ^ m + U₁ (st ω) * z ω ^ (m + 1))
        (g := fun ω ↦ (h * lam) * (A (st ω) * z ω ^ m) - (h * lam) * (A (st ω) * z ω ^ (m + 2)))
        (hD0.add hD1) (hD2a.sub hD2b)
    have hD0_1 : ∫ ω, (U₀ (st ω) * z ω ^ m + U₁ (st ω) * z ω ^ (m + 1)) ∂P =
        (∫ ω, U₀ (st ω) * z ω ^ m ∂P) + ∫ ω, U₁ (st ω) * z ω ^ (m + 1) ∂P :=
      integral_add (f := fun ω ↦ U₀ (st ω) * z ω ^ m) (g := fun ω ↦ U₁ (st ω) * z ω ^ (m + 1))
        hD0 hD1
    have hD2_ab : ∫ ω, ((h * lam) * (A (st ω) * z ω ^ m) -
          (h * lam) * (A (st ω) * z ω ^ (m + 2))) ∂P =
        (∫ ω, (h * lam) * (A (st ω) * z ω ^ m) ∂P) -
        ∫ ω, (h * lam) * (A (st ω) * z ω ^ (m + 2)) ∂P :=
      integral_sub (f := fun ω ↦ (h * lam) * (A (st ω) * z ω ^ m))
        (g := fun ω ↦ (h * lam) * (A (st ω) * z ω ^ (m + 2))) hD2a hD2b
    rw [hD01_2, hD0_1, hD2_ab, integral_const_mul, integral_const_mul]
    have hz_eq := fun {U : H × ℝ → ℝ} {M_U : ℝ} (hUm : Measurable U) (hUb : ∀ p, |U p| ≤ M_U)
        (p : ℕ) ↦ integral_rolloutState_mul_noise_pow (T := T) (f := f) (g := g) (Shat := Shat)
        (μ := μ) lam s h k.2 y φ ctx.hF_meas ctx.hQ_meas (fun _ ↦ ctx.hμ_meas _) hUm hUb p
    have hz1 : ∫ ω : Fin N → ℝ, ω ⟨k.1, k.2⟩ ∂(gaussianNoiseMeasure N) = 0 := by
      simpa only [pow_one] using
        (integral_coord_pow_gaussianNoise ⟨k.1, k.2⟩ 1).trans (by simp [integral_id_gaussianReal])
    rcases hm with rfl | rfl
    · simp_rw [show ∀ ω, h * (A (st ω) * target (st ω)) = U₀ (st ω) from fun _ ↦ by
        simp [target, U₀, vt], zero_add, pow_zero, mul_one]
      rw [hz_eq hU₁_m hU₁_bd 1, hz_eq hA_meas hA_bd 2]
      simp_rw [pow_one, hz1, integral_coord_sq_gaussianNoise]; ring
    · simp_rw [show ∀ ω, h * (A (st ω) * target (st ω)) = U₁ (st ω) from fun _ ↦ by
        dsimp only [target, U₁, vx, vψ]; simp]
      rw [hz_eq hU₀_m hU₀_bd 1, hz_eq hU₁_m hU₁_bd 2, hz_eq hA_meas hA_bd 1,
        hz_eq hA_meas hA_bd 3]
      simp_rw [pow_one, hz1, integral_coord_sq_gaussianNoise,
        show ∫ ω : Fin N → ℝ, ω ⟨k.1, k.2⟩ ^ 3 ∂(gaussianNoiseMeasure N) = 0 by
          rw [integral_coord_pow_gaussianNoise _ 3]
          simpa [centralMoment, integral_id_gaussianReal] using
            TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1]; ring
  have hR_m : Measurable R := by
    have hJc := (isStateTimeC1_iff.mp hJ_c1).1
    have hθ_m := measurable_rolloutControl lam s h N y φ ctx.hF_meas ctx.hQ_meas
      (fun _ ↦ ctx.hμ_meas _) k.1
    have hJt_m : Measurable (fun p : H × ℝ ↦ deriv (fun τ ↦ J τ p.1 p.2) tk) :=
      (show (fun p : H × ℝ ↦ vt p + lam) = fun p ↦ deriv (fun τ ↦ J τ p.1 p.2) tk from
        funext fun p ↦ (hJ_dt tk htk_mem p.1 p.2).symm) ▸ (hvt_m.add measurable_const)
    have hJx_m : Measurable (fun p : H × ℝ ↦ gradient (fun y' ↦ J tk y' p.2) p.1) :=
      (show vx = fun p : H × ℝ ↦ gradient (fun y' ↦ J tk y' p.2) p.1 from
        funext fun p ↦ by simp only [J, vx, gradient, fderiv_add_const]) ▸ hvx_m
    have hJψ_m : Measurable (fun p : H × ℝ ↦ deriv (fun ψ' ↦ J tk p.1 ψ') p.2) := by
      simpa only [J, deriv_add_const] using hvψ_m
    exact ((hA_meas.comp hst_m).mul ((measurable_pi_apply _).pow_const m)).mul
      (((measurable_slice_continuousOn hJc htk1_mem).comp (measurable_rolloutState lam s h N y φ
          ctx.hF_meas ctx.hQ_meas (fun _ ↦ ctx.hμ_meas _) (k.1 + 1))).sub
        ((measurable_slice_continuousOn hJc htk_mem).comp hst_m) |>.sub
      (measurable_const.mul (((hJt_m.comp hst_m).add (continuous_inner.measurable.comp
        ((hJx_m.comp hst_m).prodMk (hθ_m.smul (ctx.hF_meas.comp hst_m))))).add
          ((hJψ_m.comp hst_m).mul hθ_m))))
  let dom : (Fin N → ℝ) → ℝ := fun ω ↦ M_A * ctx.C_J * h ^ 2 *
    ((1 + 2 * ctx.M_μ ^ 2) * |z ω| ^ m + 2 * M_σ ^ 2 * |z ω| ^ (m + 2))
  have hz_abs_int : ∀ p : ℕ, Integrable (fun ω ↦ |z ω| ^ p) P := fun p ↦ by
    simpa only [Real.norm_eq_abs, abs_pow] using (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ p).norm
  have hdom_int : Integrable dom P :=
    (((hz_abs_int m).const_mul _).add ((hz_abs_int (m + 2)).const_mul _)).const_mul _
  have hR_bd : ∀ ω, |R ω| ≤ dom ω := fun ω ↦ by
    have hsucc := rolloutState_succ_eq_rolloutControl T f g Shat μ lam s h N y φ k.1 ω
    have hθ_sq : θ ω ^ 2 ≤ 2 * ctx.M_μ ^ 2 + 2 * M_σ ^ 2 * z ω ^ 2 := by
      rw [hθ_eq ω]
      have hsq2 : (σ (st ω) * z ω) ^ 2 ≤ M_σ ^ 2 * z ω ^ 2 := by
        rw [mul_pow, ← sq_abs (σ _)]; gcongr; exact hσ_bd _
      nlinarith [sq_nonneg (μ tk (st ω).1 (st ω).2 - σ (st ω) * z ω),
        (sq_abs (μ tk (st ω).1 (st ω).2)).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (ctx.hμ_bd _ _ _) 2)]
    dsimp only [R, dom]; rw [abs_mul, abs_mul, abs_pow, show (st1 ω).1 = (st ω).1 +
      h • (θ ω • probFlowField T f g Shat (st ω).1 (st ω).2) by dsimp only [st1, st, θ]; rw [hsucc],
      show (st1 ω).2 = (st ω).2 + h * θ ω by dsimp only [st1, st, θ]; rw [hsucc]]
    calc |A (st ω)| * |z ω| ^ m * |J (tk + h) _ _ - J tk _ _ - _|
      _ ≤ M_A * |z ω| ^ m * (ctx.C_J * h ^ 2 * (1 + θ ω ^ 2)) := mul_le_mul
          (mul_le_mul_of_nonneg_right (hA_bd _) (pow_nonneg (abs_nonneg _) m))
          (ctx.hTaylor htk_mem htk1_mem hh_pos.le (ctx.hF_bd (st ω).1 (st ω).2)
            (x := (st ω).1) (ψ := (st ω).2) (θ := θ ω))
          (abs_nonneg _) (mul_nonneg hM_A (pow_nonneg (abs_nonneg _) m))
      _ ≤ M_A * |z ω| ^ m * (ctx.C_J * h ^ 2 * (1 + (2 * ctx.M_μ ^ 2 + 2 * M_σ ^ 2 * z ω ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hθ_sq)
            (mul_nonneg ctx.hC_J (sq_nonneg h))) (mul_nonneg hM_A (pow_nonneg (abs_nonneg _) m))
      _ = M_A * ctx.C_J * h ^ 2 * ((1 + 2 * ctx.M_μ ^ 2) * |z ω| ^ m +
            2 * M_σ ^ 2 * (|z ω| ^ m * |z ω| ^ 2)) := by rw [← sq_abs (z ω)]; ring
      _ = _ := by rw [← pow_add]
  have hR_int : Integrable R P := hdom_int.mono' hR_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_bd ω)
  rw [show (fun ω : Fin N → ℝ ↦ A (st ω) * ω ⟨k.1, k.2⟩ ^ m *
      (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st1 ω).1 (st1 ω).2 +
          lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h) - (vbar tk (st ω).1 (st ω).2 + lam * tk) -
        (q (st ω) * θ ω ^ 2 + γ * θ ω) * h)) = fun ω ↦ D ω + R ω from funext fun ω ↦ by
    rw [← hlin_eq ω]; dsimp only [R, J, tk]; rw [htk1_eq]; ring]
  refine ⟨hD_int.add hR_int, htarget_int, ?_⟩
  rw [integral_add hD_int hR_int, hD_eq, add_sub_cancel_left]
  refine (abs_integral_le_integral_abs.trans (integral_mono hR_int.abs hdom_int hR_bd)).trans ?_
  dsimp only [dom]; rw [integral_const_mul, integral_add ((hz_abs_int m).const_mul _)
    ((hz_abs_int (m + 2)).const_mul _), integral_const_mul, integral_const_mul]
  have h_est : (1 + 2 * ctx.M_μ ^ 2) * ∫ ω, |z ω| ^ m ∂P +
      2 * M_σ ^ 2 * ∫ ω, |z ω| ^ (m + 2) ∂P ≤ 2 * (1 + 2 * ctx.M_μ ^ 2) + 8 * M_σ ^ 2 := by
    rcases hm with rfl | rfl
    · have h0 : ∫ ω, |z ω| ^ 0 ∂P = 1 := by simp [probReal_univ]
      have h2 : ∫ ω, |z ω| ^ 2 ∂P = 1 := by
        simp_rw [sq_abs]; exact integral_coord_sq_gaussianNoise ⟨k.1, k.2⟩
      rw [h0, h2]; nlinarith [sq_nonneg ctx.M_μ, sq_nonneg M_σ]
    · have h4 : ∫ ω, z ω ^ 4 ∂P = 3 := by
        rw [integral_coord_pow_gaussianNoise _ 4]
        simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      have h1 : ∫ ω, |z ω| ^ 1 ∂P ≤ 2 :=
        (integral_mono (hz_abs_int 1) ((integrable_const (1 : ℝ)).add
          (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 2)) fun ω ↦ by
            dsimp only [Pi.add_apply]; rw [pow_one]
            nlinarith [sq_abs (z ω), sq_nonneg (|z ω| - 1)]).trans_eq <|
          (integral_add (integrable_const (1 : ℝ))
            (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 2)).trans
            (by rw [integral_const, probReal_univ, one_smul, integral_coord_sq_gaussianNoise]
                norm_num)
      have h3 : ∫ ω, |z ω| ^ 3 ∂P ≤ 4 :=
        (integral_mono (hz_abs_int 3) ((integrable_const (1 : ℝ)).add
          (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 4)) fun ω ↦ by
            dsimp only [Pi.add_apply]; rcases le_total |z ω| 1 with hle | _
            · exact (pow_le_one₀ (abs_nonneg _) hle).trans
                (le_add_of_nonneg_right (by positivity))
            · have : |z ω| ^ 4 = z ω ^ 4 := by
                rw [show |z ω| ^ 4 = (|z ω| ^ 2) ^ 2 by ring, sq_abs]; ring
              nlinarith [pow_nonneg (abs_nonneg (z ω)) 3]).trans_eq <|
          (integral_add (integrable_const (1 : ℝ))
            (integrable_pow_gaussianNoise ⟨k.1, k.2⟩ 4)).trans
            (by rw [integral_const, probReal_univ, one_smul, h4]; norm_num)
      nlinarith [sq_nonneg ctx.M_μ, sq_nonneg M_σ]
  exact (mul_le_mul_of_nonneg_left h_est
    (mul_nonneg (mul_nonneg hM_A ctx.hC_J) (sq_nonneg h))).trans_eq (by ring)

private lemma rollout_sum_orthogonality_tendsto {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ vbar : ℝ → H → ℝ → ℝ} {lam s₀ s : ℝ} {y : H} {φ M_A : ℝ}
    (ctx : RolloutOrthoHyp T f g Shat γ μ vbar lam s₀)
    (hs₀s : s₀ ≤ s) (hsT : s < T) {A : ℝ → H × ℝ → ℝ} (hA_meas : ∀ t : ℝ, Measurable (A t))
    (hA_bd : ∀ t p, |A t p| ≤ M_A) (hM_A : 0 ≤ M_A) (m : ℕ) (hm : m = 0 ∨ m = 1) :
    Tendsto (fun N : ℕ ↦
      let h : ℝ := (T - s) / N; let q : H × ℝ → ℝ := fun p ↦ ‖eulerErrorCoeff T f g Shat p.1 p.2‖
      let target : ℝ → H × ℝ → ℝ := fun tk p ↦ if m = 0 then
          deriv (fun τ ↦ vbar τ p.1 p.2) tk + (inner ℝ (gradient (fun y' ↦ vbar tk y' p.2) p.1)
            (probFlowField T f g Shat p.1 p.2) + deriv (fun ψ' ↦ vbar tk p.1 ψ') p.2 - γ) *
            μ tk p.1 p.2 - q p * μ tk p.1 p.2 ^ 2
        else (inner ℝ (gradient (fun y' ↦ vbar tk y' p.2) p.1)
            (probFlowField T f g Shat p.1 p.2) + deriv (fun ψ' ↦ vbar tk p.1 ψ') p.2 - γ -
            2 * q p * μ tk p.1 p.2) * Real.sqrt (lam / q p)
      let st := rolloutState T f g Shat μ lam s h N y φ
      let θ := rolloutControl T f g Shat μ lam s h N y φ
      (∫ ω, ∑ k : Fin N, A (s + (k.1 : ℝ) * h) (st k.1 ω) * ω ⟨k.1, k.2⟩ ^ m *
          (vbar (s + ((k.1 + 1 : ℕ) : ℝ) * h) (st (k.1 + 1) ω).1 (st (k.1 + 1) ω).2 +
              lam * (s + ((k.1 + 1 : ℕ) : ℝ) * h) -
            (vbar (s + (k.1 : ℝ) * h) (st k.1 ω).1 (st k.1 ω).2 + lam * (s + (k.1 : ℝ) * h)) -
            (q (st k.1 ω) * θ k.1 ω ^ 2 + γ * θ k.1 ω) * h) ∂(gaussianNoiseMeasure N)) -
        ∫ ω, ∑ k : Fin N, h * (A (s + (k.1 : ℝ) * h) (st k.1 ω) *
          target (s + (k.1 : ℝ) * h) (st k.1 ω)) ∂(gaussianNoiseMeasure N)) atTop (𝓝 0) := by
  let C_rem := M_A * ctx.C_J * (2 * (1 + 2 * ctx.M_μ ^ 2) + 8 * Real.sqrt (lam / ctx.c_Q) ^ 2)
  have hC_rem : 0 ≤ C_rem := by have := ctx.hC_J; positivity
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ (T - s) * C_rem * ((T - s) / N))
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) ?_
  · dsimp only; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; let h : ℝ := (T - s) / N
    have hstep := fun k : Fin N ↦ rollout_step_orthogonality_bound (y := y) (φ := φ) ctx hs₀s hsT
      N hN k (hA_meas (s + (k.1 : ℝ) * h)) (hA_bd _) m hm
    rw [Real.norm_eq_abs, integral_finsetSum _ fun k _ ↦ (hstep k).1,
      integral_finsetSum _ fun k _ ↦ (hstep k).2.1, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, _|
      _ ≤ ∑ k : Fin N, |∫ ω, _ ∂(gaussianNoiseMeasure N) - ∫ ω, _ ∂(gaussianNoiseMeasure N)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, C_rem * h ^ 2 := Finset.sum_le_sum fun k _ ↦ (hstep k).2.2
      _ = (T - s) * C_rem * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hNh : (N : ℝ) * h = T - s := by dsimp only [h]; field_simp [hN_pos.ne']
          rw [← hNh]; ring
  · simpa only [mul_zero] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (T - s) * C_rem) atTop (𝓝 ((T - s) * C_rem))).mul
      ((tendsto_const_nhds (x := T - s)).div_atTop tendsto_natCast_atTop_atTop)

end RolloutOrthoExpansion

/-! ### 2. Converse of Theorem 3(i) and Theorem 3(ii): Martingale Policy Improvement -/

section Theorem3ConverseAndImprovement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- **Martingale critic orthogonality from the policy-evaluation PDE**: if `vbar` solves
`IsPolicyEvalPDESolution` with globally bounded and Lipschitz spatial/time partials on
`[s₀, T] × H × ℝ` and `J(t, x, ψ) = vbar(t, x, ψ) + lam * t`, then for every bounded Lipschitz
test function `ξ` and `s ∈ [s₀, T]`, the critic orthogonality sum converges to `0` as `N → ∞`. -/
theorem tendsto_criticOrthogonalitySum_eq_zero_of_pde {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ : ℝ} {μ vbar ξ : ℝ → H → ℝ → ℝ} {lam s₀ s : ℝ} {y : H} {φ : ℝ}
    {c_Q M_Q M_F M_μ M_vt M_vx M_vψ L_vt L_vx L_vψ L_t M_ξ L_ξ : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam)
    (hv : IsPolicyEvalPDESolution T f g Shat γ μ s₀ vbar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_meas : Measurable (fun p : H × ℝ ↦ eulerErrorCoeff T f g Shat p.1 p.2))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_meas : Measurable (fun p : H × ℝ ↦ probFlowField T f g Shat p.1 p.2))
    (hμ_bd : ∀ t x ψ, |μ t x ψ| ≤ M_μ)
    (hμ_meas : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μ t p.1 p.2))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μ t₁ x ψ - μ t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hξ_bd : ∀ t (x : H) (ψ : ℝ), |ξ t x ψ| ≤ M_ξ)
    (hξ_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |ξ t₁ x₁ ψ₁ - ξ t₂ x₂ ψ₂| ≤ L_ξ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun N : ℕ ↦
      criticOrthogonalitySum T f g Shat γ μ lam (fun t x ψ ↦ vbar t x ψ + lam * t) ξ s N y φ)
      atTop (𝓝 (0 : ℝ)) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt
  · simp [criticOrthogonalitySum_apply, rolloutState_step_zero]
  obtain ⟨ctx⟩ := mk_rolloutOrthoHyp γ hlam (isPolicyEvalPDESolution_iff.mp hv).1 hc_Q
    hQ_lb hQ_bd hQ_meas hF_bd hF_meas hμ_bd hμ_meas hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip
    ((norm_nonneg _).trans (hF_bd y φ))
  have hpde_icc := policyEvalPDE_on_Icc (hs₀s.trans_lt hsT_lt) hv hμ_lip_time
  refine (rollout_sum_orthogonality_tendsto (y := y) (φ := φ) ctx hs₀s hsT_lt
    (A := fun t p ↦ ξ t p.1 p.2)
    (fun t ↦ ((continuous_of_lip3 (fun p₁ p₂ ↦ hξ_lip p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2)).comp
      (continuous_const.prodMk continuous_id)).measurable)
    (fun t p ↦ hξ_bd t p.1 p.2) ((abs_nonneg _).trans (hξ_bd s y φ)) 0 (Or.inl rfl)).congr'
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  dsimp only; simp only [↓reduceIte, pow_zero, mul_one]
  simp_rw [fun (k : Fin N) (ω : Fin N → ℝ) ↦ hpde_icc _ (step_time_mem_Icc hs₀s hsT_lt hN k).1
    (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).1
    (rolloutState T f g Shat μ lam s ((T - s) / N) N y φ k.1 ω).2, mul_zero,
    Finset.sum_const_zero, integral_zero, sub_zero]
  rw [criticOrthogonalitySum_apply]

/-- **Actor orthogonality convergence**: under bounded Lipschitz regularity of `Q, F, μhat, η`
and `C¹` bounded Lipschitz partial derivatives of `vbar` on `[s₀, T] × H × ℝ`,
`actorOrthogonalitySum` converges as `N → ∞` to the pathwise integral against `(lam / ‖Q‖)`
times the policy-gradient gap `⟨∇ₓ vbar, F⟩ + ∂_ψ vbar - γ - 2 ‖Q‖ μhat`. -/
theorem tendsto_actorOrthogonalitySum {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μhat vbar η : ℝ → H → ℝ → ℝ} {lam s₀ s : ℝ} {y : H} {φ : ℝ} {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ M_η L_η : ℝ}
    (hs₀s : s₀ ≤ s) (hsT : s ≤ T) (hlam : 0 ≤ lam) (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μhat s xStar ψStar)
    (hc_Q : 0 < c_Q) (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μhat t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |μhat t x₁ ψ₁ - μhat t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μhat t₁ x ψ - μhat t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hη_bd : ∀ t (x : H) (ψ : ℝ), |η t x ψ| ≤ M_η)
    (hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂| ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) :
    Tendsto (fun N : ℕ ↦
      actorOrthogonalitySum T f g Shat γ μhat lam (fun t x ψ ↦ vbar t x ψ + lam * t) η s N y φ)
      atTop
      (𝓝 (∫ t in s..T,
        η t (xStar t) (ψStar t) * (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
          (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              μhat t (xStar t) (ψStar t)))) := by
  rcases eq_or_lt_of_le hsT with rfl | hsT_lt
  · simp [actorOrthogonalitySum_apply, rolloutState_step_zero]
  have hs₀T : s₀ < T := hs₀s.trans_lt hsT_lt; have hm0 := left_mem_Icc.mpr hs₀T.le
  have hL_F : 0 ≤ L_F := by simpa using (norm_nonneg _).trans (hF_lip 0 0 0 1)
  have hL_vx : 0 ≤ L_vx := by simpa using (norm_nonneg _).trans (hvx_lip s₀ hm0 s₀ hm0 0 0 0 1)
  have hL_vψ : 0 ≤ L_vψ := by simpa using (abs_nonneg _).trans (hvψ_lip s₀ hm0 s₀ hm0 0 0 0 1)
  let bq := blipQNorm hQ_bd hQ_lip
  let b1 := blipInner
    (u := fun p : ℝ × H × ℝ ↦ gradient (fun y' ↦ vbar (clampIcc s₀ T p.1) y' p.2.2) p.2.1)
    (v := fun p : ℝ × H × ℝ ↦ probFlowField T f g Shat p.2.1 p.2.2)
    (fun p ↦ hvx_bd _ (clampIcc_mem hs₀T.le _) _ _) (fun p ↦ hF_bd _ _)
    (fun p₁ p₂ ↦ (hvx_lip _ (clampIcc_mem hs₀T.le _) _ (clampIcc_mem hs₀T.le _) _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add abs_clampIcc_sub le_rfl) le_rfl) hL_vx))
    (fun p₁ p₂ ↦ (hF_lip _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (p₁.1 - p₂.1)]) hL_F))
  let bvψ : BLip H (fun p : ℝ × H × ℝ ↦
      deriv (fun ψ' ↦ vbar (clampIcc s₀ T p.1) p.2.1 ψ') p.2.2) :=
    ⟨M_vψ, L_vψ, fun p ↦ hvψ_bd _ (clampIcc_mem hs₀T.le _) _ _,
      fun p₁ p₂ ↦ (hvψ_lip _ (clampIcc_mem hs₀T.le _) _ (clampIcc_mem hs₀T.le _) _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add abs_clampIcc_sub le_rfl) le_rfl)
          hL_vψ)⟩
  let bfac := blipLin 1 (-1) (blipLin 1 (-1) (blipLin 1 1 b1 bvψ) (blipConst γ))
    (blipMul (blipMul (blipConst 2) bq) (blipMu hμ_bd hμ_lip_state hμ_lip_time))
  let bvar : BLip H (fun p : ℝ × H × ℝ ↦ lam / ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖) :=
    ⟨lam / c_Q, lam * L_Q / c_Q ^ 2, fun p ↦ (abs_of_nonneg (div_nonneg hlam
      (norm_nonneg _))).trans_le (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb _ _)), fun p₁ p₂ ↦ by
      let q₁ := ‖eulerErrorCoeff T f g Shat p₁.2.1 p₁.2.2‖
      let q₂ := ‖eulerErrorCoeff T f g Shat p₂.2.1 p₂.2.2‖
      have hq1 : 0 < q₁ := hc_Q.trans_le (hQ_lb _ _)
      have hq2 : 0 < q₂ := hc_Q.trans_le (hQ_lb _ _)
      rw [show lam / q₁ - lam / q₂ = lam * (q₂ - q₁) / (q₁ * q₂) by field_simp [hq1.ne', hq2.ne'],
        abs_div, abs_mul, abs_of_nonneg hlam, abs_of_nonneg (mul_pos hq1 hq2).le, abs_sub_comm q₂]
      have hq_lip := bq.lip p₁ p₂; dsimp only [bq, blipQNorm] at hq_lip
      have hc2 : c_Q ^ 2 ≤ q₁ * q₂ := by
        rw [sq]; exact mul_le_mul (hQ_lb _ _) (hQ_lb _ _) hc_Q.le hq1.le
      exact ((div_le_div_of_nonneg_left (mul_nonneg hlam (abs_nonneg _)) (sq_pos_of_pos hc_Q)
        hc2).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq_lip hlam)
          (sq_nonneg _))).trans_eq (by ring)⟩
  let G : ℝ × H × ℝ → ℝ := fun p ↦
    (η p.1 p.2.1 p.2.2 * (lam / ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖)) *
      (1 * (1 * (1 * inner ℝ (gradient (fun y' ↦ vbar (clampIcc s₀ T p.1) y' p.2.2) p.2.1)
          (probFlowField T f g Shat p.2.1 p.2.2) +
        1 * deriv (fun ψ' ↦ vbar (clampIcc s₀ T p.1) p.2.1 ψ') p.2.2) + (-1) * γ) +
        (-1) * (2 * ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖ * μhat p.1 p.2.1 p.2.2))
  let bG : BLip H G := blipMul (blipMul ⟨M_η, L_η, fun p ↦ hη_bd _ _ _,
    fun p₁ p₂ ↦ hη_lip _ _ _ _ _ _⟩ bvar) bfac
  have hG_eq : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), G (t, x, ψ) =
      η t x ψ * (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' ψ) x) (probFlowField T f g Shat x ψ) +
          deriv (fun ψ' ↦ vbar t x ψ') ψ - γ -
          2 * ‖eulerErrorCoeff T f g Shat x ψ‖ * μhat t x ψ) := fun t ht x ψ ↦ by
    dsimp only [G]; rw [clampIcc_eq_self ht]; ring
  have hQ_m := (continuous_of_lip_state hQ_lip).measurable
  have hF_m := (continuous_of_lip_state hF_lip).measurable
  have hμ_m : ∀ t : ℝ, Measurable (fun p : H × ℝ ↦ μhat t p.1 p.2) :=
    fun t ↦ (continuous_of_lip_state (hμ_lip_state t)).measurable
  have hσ_bd : ∀ x ψ, Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat x ψ‖) ≤
      Real.sqrt (lam / c_Q) := fun x ψ ↦
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlam hc_Q (hQ_lb x ψ))
  have hriem := tendsto_expectation_riemann_sum hsT_lt hlam hx0 hψ0 htraj hQ_m hF_bd hF_lip hμ_bd
    hμ_lip_state hμ_lip_time hc_Q hQ_lb (G := G) bG.bd bG.lip
  have hM_η : 0 ≤ M_η := (abs_nonneg _).trans (hη_bd s y φ)
  let A : ℝ → H × ℝ → ℝ := fun t p ↦
    η t p.1 p.2 * Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖)
  obtain ⟨ctx⟩ := mk_rolloutOrthoHyp γ hlam hv_c1 hc_Q hQ_lb hQ_bd hQ_m hF_bd hF_m
    hμ_bd hμ_m hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip ((norm_nonneg _).trans (hF_bd y φ))
  have hdiff_tend : Tendsto (fun N : ℕ ↦
      actorOrthogonalitySum T f g Shat γ μhat lam (fun t x ψ ↦ vbar t x ψ + lam * t) η s N y φ -
        ∫ ω, ∑ k : Fin N, ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N),
          rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω)
          ∂(gaussianNoiseMeasure N)) atTop (𝓝 0) := by
    refine (rollout_sum_orthogonality_tendsto (y := y) (φ := φ) ctx hs₀s hsT_lt (A := A)
      (fun t ↦ (((continuous_of_lip3
        (fun p₁ p₂ ↦ hη_lip p₁.1 p₂.1 p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2)).comp
        (continuous_const.prodMk continuous_id)).measurable).mul
        (Real.continuous_sqrt.measurable.comp
          (measurable_const.div (continuous_norm.measurable.comp hQ_m))))
      (fun t p ↦ (abs_mul _ _).trans_le (mul_le_mul (hη_bd t p.1 p.2)
        ((abs_of_nonneg (Real.sqrt_nonneg _)).symm ▸ hσ_bd p.1 p.2) (abs_nonneg _) hM_η))
      (mul_nonneg hM_η (Real.sqrt_nonneg _)) 1 (Or.inr rfl)).congr'
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    dsimp only; simp only [one_ne_zero, ↓reduceIte]; rw [actorOrthogonalitySum_apply]
    have h1 : ∀ (k : Fin N) (ω : Fin N → ℝ), η (s + (k.1 : ℝ) * ((T - s) / N))
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2 *
        (rolloutControl T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω -
          μhat (s + (k.1 : ℝ) * ((T - s) / N))
            (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).1
            (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω).2) =
        A (s + (k.1 : ℝ) * ((T - s) / N))
          (rolloutState T f g Shat μhat lam s ((T - s) / N) N y φ k.1 ω) * ω ⟨k.1, k.2⟩ ^ 1 :=
      fun k ω ↦ by dsimp only [A]; rw [rolloutControl_apply]; simp [k.2]; ring
    have h2 : ∀ (k : Fin N) (p : H × ℝ), ((T - s) / N) * (A (s + (k.1 : ℝ) * ((T - s) / N)) p *
        ((inner ℝ (gradient (fun y' ↦ vbar (s + (k.1 : ℝ) * ((T - s) / N)) y' p.2) p.1)
              (probFlowField T f g Shat p.1 p.2) +
            deriv (fun ψ' ↦ vbar (s + (k.1 : ℝ) * ((T - s) / N)) p.1 ψ') p.2 - γ -
            2 * ‖eulerErrorCoeff T f g Shat p.1 p.2‖ *
              μhat (s + (k.1 : ℝ) * ((T - s) / N)) p.1 p.2) *
          Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖))) =
        ((T - s) / N) * G (s + (k.1 : ℝ) * ((T - s) / N), p) := fun k p ↦ by
      rw [hG_eq _ (step_time_mem_Icc hs₀s hsT_lt hN k).1 p.1 p.2]; dsimp only [A]
      have hsq : Real.sqrt (lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖) ^ 2 =
          lam / ‖eulerErrorCoeff T f g Shat p.1 p.2‖ :=
        Real.sq_sqrt (div_nonneg hlam (norm_nonneg _))
      linear_combination ((T - s) / N) * η (s + (k.1 : ℝ) * ((T - s) / N)) p.1 p.2 *
        (inner ℝ (gradient (fun y' ↦ vbar (s + (k.1 : ℝ) * ((T - s) / N)) y' p.2) p.1)
            (probFlowField T f g Shat p.1 p.2) +
          deriv (fun ψ' ↦ vbar (s + (k.1 : ℝ) * ((T - s) / N)) p.1 ψ') p.2 - γ -
          2 * ‖eulerErrorCoeff T f g Shat p.1 p.2‖ *
            μhat (s + (k.1 : ℝ) * ((T - s) / N)) p.1 p.2) * hsq
    simp_rw [h1, h2]
  have hlim_eq : ∫ t in s..T, G (t, xStar t, ψStar t) = ∫ t in s..T,
      η t (xStar t) (ψStar t) * (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ * μhat t (xStar t) (ψStar t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hsT_lt.le] at ht; exact hG_eq t ⟨hs₀s.trans ht.1, ht.2⟩ (xStar t) (ψStar t)
  have hsum := hdiff_tend.add hriem; rw [zero_add, hlim_eq] at hsum
  exact hsum.congr fun N ↦ sub_add_cancel _ _

/-- **Martingale policy improvement characterization**: when `0 < lam`, if the actor orthogonality
sum vanishes as `N → ∞` for every bounded Lipschitz test function `η` from every initial condition
`(s, y, φ)` with `s ∈ [s₀, T)`, then `μhat` coincides on `[s₀, T] × H × ℝ` with the improved
policy mean `improvedPolicyMean T f g Shat γ vbar`. -/
theorem thm_martingale_policy_improvement {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {γ : ℝ}
    {μhat vbar : ℝ → H → ℝ → ℝ} {lam s₀ : ℝ}
    {c_Q M_Q L_Q M_F L_F M_μ L_μ L_t M_vt M_vx M_vψ L_vt L_vx L_vψ : ℝ}
    (hs₀T : s₀ < T) (hlam : 0 < lam) (hc_Q : 0 < c_Q)
    (hQ_lb : ∀ x ψ, c_Q ≤ ‖eulerErrorCoeff T f g Shat x ψ‖)
    (hQ_bd : ∀ x ψ, ‖eulerErrorCoeff T f g Shat x ψ‖ ≤ M_Q)
    (hQ_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖eulerErrorCoeff T f g Shat x₁ ψ₁ - eulerErrorCoeff T f g Shat x₂ ψ₂‖ ≤
        L_Q * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hF_bd : ∀ x ψ, ‖probFlowField T f g Shat x ψ‖ ≤ M_F)
    (hF_lip : ∀ x₁ x₂ ψ₁ ψ₂,
      ‖probFlowField T f g Shat x₁ ψ₁ - probFlowField T f g Shat x₂ ψ₂‖ ≤
        L_F * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_bd : ∀ t x ψ, |μhat t x ψ| ≤ M_μ)
    (hμ_lip_state : ∀ t x₁ x₂ ψ₁ ψ₂,
      |μhat t x₁ ψ₁ - μhat t x₂ ψ₂| ≤ L_μ * (‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hμ_lip_time : ∀ t₁ t₂ x ψ, |μhat t₁ x ψ - μhat t₂ x ψ| ≤ L_t * |t₁ - t₂|)
    (hv_c1 : IsStateTimeC1 s₀ T vbar)
    (hvt_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun τ ↦ vbar τ x ψ) t| ≤ M_vt)
    (hvx_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), ‖gradient (fun y ↦ vbar t y ψ) x‖ ≤ M_vx)
    (hvψ_bd : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), |deriv (fun ψ' ↦ vbar t x ψ') ψ| ≤ M_vψ)
    (hvt_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun τ ↦ vbar τ x₁ ψ₁) t₁ - deriv (fun τ ↦ vbar τ x₂ ψ₂) t₂| ≤
        L_vt * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvx_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      ‖gradient (fun y ↦ vbar t₁ y ψ₁) x₁ - gradient (fun y ↦ vbar t₂ y ψ₂) x₂‖ ≤
        L_vx * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hvψ_lip : ∀ t₁ ∈ Icc s₀ T, ∀ t₂ ∈ Icc s₀ T, ∀ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
      |deriv (fun ψ' ↦ vbar t₁ x₁ ψ') ψ₁ - deriv (fun ψ' ↦ vbar t₂ x₂ ψ') ψ₂| ≤
        L_vψ * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|))
    (hexist : ∀ s ∈ Ico s₀ T, ∀ (y : H) (φ : ℝ), ∃ (xStar : ℝ → H) (ψStar : ℝ → ℝ),
      xStar s = y ∧ ψStar s = φ ∧ IsExploratoryTrajectory T f g Shat μhat s xStar ψStar)
    (horth : ∀ (η : ℝ → H → ℝ → ℝ) (M_η L_η : ℝ),
      (∀ t (x : H) (ψ : ℝ), |η t x ψ| ≤ M_η) →
      (∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
        |η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂| ≤ L_η * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|)) →
      ∀ s ∈ Ico s₀ T, ∀ (y : H) (φ : ℝ),
        Tendsto (fun N : ℕ ↦
          actorOrthogonalitySum T f g Shat γ μhat lam (fun t x ψ ↦ vbar t x ψ + lam * t)
            η s N y φ)
          atTop (𝓝 (0 : ℝ))) :
    ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      μhat t x ψ = improvedPolicyMean T f g Shat γ vbar t x ψ := by
  let μtilde := improvedPolicyMean T f g Shat γ vbar
  let S : Set (ℝ × H × ℝ) := Icc s₀ T ×ˢ Set.univ ×ˢ Set.univ
  obtain ⟨_, _, hv_dx_cont, hv_dψ_cont, _⟩ := isStateTimeC1_iff.mp hv_c1
  have hμhat_cont := continuous_of_lip3 (blipMu hμ_bd hμ_lip_state hμ_lip_time).lip
  have hμtilde_cont : ContinuousOn (fun p : ℝ × H × ℝ ↦ μtilde p.1 p.2.1 p.2.2) S :=
    (funext fun p ↦ improvedPolicyMean_apply _ _ _ _ _ _ _ _ _ :
        (fun p : ℝ × H × ℝ ↦ μtilde p.1 p.2.1 p.2.2) = fun p ↦
          (inner ℝ (gradient (fun y' ↦ vbar p.1 y' p.2.2) p.2.1)
              (probFlowField T f g Shat p.2.1 p.2.2) +
            deriv (fun ψ' ↦ vbar p.1 p.2.1 ψ') p.2.2 - γ) /
            (2 * ‖eulerErrorCoeff T f g Shat p.2.1 p.2.2‖)) ▸
      (((hv_dx_cont.inner (𝕜 := ℝ) ((continuous_of_lip_state hF_lip).comp
          continuous_snd).continuousOn).add hv_dψ_cont).sub continuousOn_const).div
        (continuous_const.mul ((continuous_of_lip_state hQ_lip).comp
          continuous_snd).norm).continuousOn
        fun p _ ↦ mul_ne_zero two_ne_zero (hc_Q.trans_le (hQ_lb p.2.1 p.2.2)).ne'
  have h_ico : ∀ s ∈ Ico s₀ T, ∀ (y : H) (φ : ℝ), μhat s y φ = μtilde s y φ := by
    intro s hs y φ; by_contra hne
    let sign := if 0 < μtilde s y φ - μhat s y φ then (1 : ℝ) else -1
    have hsign_abs : |sign| = 1 := by dsimp only [sign]; split_ifs <;> simp
    have hsign_pos : 0 < sign * (μtilde s y φ - μhat s y φ) := by
      dsimp only [sign]; split_ifs with h
      · simpa only [one_mul] using h
      · linarith [lt_of_le_of_ne (not_lt.mp h) (sub_ne_zero.mpr (Ne.symm hne))]
    let W : ℝ × H × ℝ → ℝ := fun p ↦ sign * (μtilde p.1 p.2.1 p.2.2 - μhat p.1 p.2.1 p.2.2)
    have hW_cont : ContinuousOn W S :=
      continuousOn_const.mul (hμtilde_cont.sub hμhat_cont.continuousOn)
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hW_cont (s, y, φ)
      ⟨⟨hs.1, hs.2.le⟩, trivial, trivial⟩ (W (s, y, φ) / 2) (half_pos hsign_pos)
    let η : ℝ → H → ℝ → ℝ := fun t x ψ ↦ sign * max 0 (1 - dist (t, x, ψ) (s, y, φ) / r)
    have hη_bd : ∀ t (x : H) (ψ : ℝ), |η t x ψ| ≤ 1 := fun t x ψ ↦ by
      rw [abs_mul, hsign_abs, one_mul, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hr_pos.le))
    have hη_lip : ∀ t₁ t₂ (x₁ x₂ : H) (ψ₁ ψ₂ : ℝ),
        |η t₁ x₁ ψ₁ - η t₂ x₂ ψ₂| ≤ (1 / r) * (|t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂|) :=
      fun t₁ t₂ x₁ x₂ ψ₁ ψ₂ ↦ by
        dsimp only [η]; rw [← mul_sub, abs_mul, hsign_abs, one_mul]
        have hm1 : |max (0 : ℝ) (1 - dist (t₁, x₁, ψ₁) (s, y, φ) / r) -
              max 0 (1 - dist (t₂, x₂, ψ₂) (s, y, φ) / r)| ≤
            |dist (t₂, x₂, ψ₂) (s, y, φ) - dist (t₁, x₁, ψ₁) (s, y, φ)| / r :=
          ((abs_max_sub_max_le_max 0 _ 0 _).trans (by
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])).trans_eq <| by
            rw [show 1 - dist (t₁, x₁, ψ₁) (s, y, φ) / r -
                  (1 - dist (t₂, x₂, ψ₂) (s, y, φ) / r) =
                  (dist (t₂, x₂, ψ₂) (s, y, φ) - dist (t₁, x₁, ψ₁) (s, y, φ)) / r by ring,
              abs_div, abs_of_pos hr_pos]
        have hp : dist (t₁, x₁, ψ₁) (t₂, x₂, ψ₂) ≤ |t₁ - t₂| + ‖x₁ - x₂‖ + |ψ₁ - ψ₂| := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, Real.dist_eq]
          exact max_le (by linarith [norm_nonneg (x₁ - x₂), abs_nonneg (ψ₁ - ψ₂)])
            (max_le (by linarith [abs_nonneg (t₁ - t₂), abs_nonneg (ψ₁ - ψ₂)])
              (by linarith [abs_nonneg (t₁ - t₂), norm_nonneg (x₁ - x₂)]))
        exact hm1.trans ((div_le_div_of_nonneg_right ((abs_dist_sub_le _ _ _).trans_eq
          (dist_comm _ _) |>.trans hp) hr_pos.le).trans_eq (by ring))
    obtain ⟨xStar, ψStar, hx0, hψ0, htraj⟩ := hexist s hs y φ
    have hint0 := tendsto_nhds_unique (tendsto_actorOrthogonalitySum (γ := γ) hs.1 hs.2.le hlam.le
      hx0 hψ0 htraj hc_Q hQ_lb hQ_bd hQ_lip hF_bd hF_lip hμ_bd hμ_lip_state hμ_lip_time hv_c1
      hvt_bd hvx_bd hvψ_bd hvt_lip hvx_lip hvψ_lip hη_bd hη_lip)
      (horth η 1 (1 / r) hη_bd hη_lip s hs y φ)
    let integrand : ℝ → ℝ := fun t ↦
      η t (xStar t) (ψStar t) * (lam / ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖) *
        (inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
            (probFlowField T f g Shat (xStar t) (ψStar t)) +
          deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
          2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ * μhat t (xStar t) (ψStar t))
    have hint_eq : ∀ t : ℝ, integrand t = 2 * lam *
        (max 0 (1 - dist (t, xStar t, ψStar t) (s, y, φ) / r) * W (t, xStar t, ψStar t)) :=
      fun t ↦ by
        have hq_nz := (hc_Q.trans_le (hQ_lb (xStar t) (ψStar t))).ne'
        have hgap : inner ℝ (gradient (fun y' ↦ vbar t y' (ψStar t)) (xStar t))
              (probFlowField T f g Shat (xStar t) (ψStar t)) +
            deriv (fun ψ' ↦ vbar t (xStar t) ψ') (ψStar t) - γ -
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ * μhat t (xStar t) (ψStar t) =
            2 * ‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
              (μtilde t (xStar t) (ψStar t) - μhat t (xStar t) (ψStar t)) := by
          dsimp only [μtilde]; rw [improvedPolicyMean_apply]; field_simp [hq_nz]
        dsimp only [integrand, η, W]; rw [hgap]; field_simp [hq_nz]
    have htraj_art := isExploratoryTrajectory_iff.mp htraj; rw [isArtTrajectory_iff] at htraj_art
    have hpath_cont : ContinuousOn (fun t ↦ (t, xStar t, ψStar t)) (Icc s T) :=
      continuousOn_id.prodMk (htraj_art.1.prodMk htraj_art.2.1)
    have hint_cont : ContinuousOn integrand (Icc s T) := (funext hint_eq : integrand = _) ▸
      continuousOn_const.mul ((ContinuousOn.sup continuousOn_const (continuousOn_const.sub
        (((continuous_id.dist continuous_const).div_const r).comp_continuousOn hpath_cont))).mul
        (hW_cont.comp hpath_cont fun t ht ↦ ⟨⟨hs.1.trans ht.1, ht.2⟩, trivial, trivial⟩))
    have hint_nn : ∀ t ∈ Ioc s T, 0 ≤ integrand t := fun t ht ↦ by
      rw [hint_eq t]; refine mul_nonneg (by positivity) ?_
      by_cases hdist : dist (t, xStar t, ψStar t) (s, y, φ) < r
      · have hlt := hr (t, xStar t, ψStar t) ⟨⟨hs.1.trans ht.1.le, ht.2⟩, trivial, trivial⟩ hdist
        rw [Real.dist_eq] at hlt
        exact mul_nonneg (le_max_left _ _) (by linarith [(abs_lt.mp hlt).1])
      · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hr_pos).mpr (not_lt.mp hdist))), zero_mul]
    exact absurd hint0 (intervalIntegral.integral_pos hs.2 hint_cont hint_nn
      ⟨s, left_mem_Icc.mpr hs.2.le, by
        rw [hint_eq s, hx0, hψ0, dist_self, zero_div, sub_zero, max_eq_right zero_le_one, one_mul]
        exact mul_pos (by positivity) hsign_pos⟩).ne'
  intro t ht x ψ; rcases eq_or_lt_of_le ht.2 with htT | hlt
  · subst htT
    have hpath : Continuous (fun τ : ℝ ↦ (τ, x, ψ)) := continuous_id.prodMk continuous_const
    have : NeBot (𝓝[Ioo s₀ t] t) := right_nhdsWithin_Ioo_neBot hs₀T
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hμhat_cont.comp hpath).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hμtilde_cont.comp hpath.continuousOn (fun τ hτ ↦ ⟨hτ, trivial, trivial⟩) t
        (right_mem_Icc.mpr hs₀T.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
      (eventually_mem_nhdsWithin.mono fun τ hτ ↦ h_ico τ ⟨hτ.1.le, hτ.2⟩ x ψ)
  · exact h_ico t ⟨ht.1, hlt⟩ x ψ

end Theorem3ConverseAndImprovement

end Papers.arxiv_2607_02137

end
