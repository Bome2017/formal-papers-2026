module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Nicolas Loizou, "Dual-Anchor
   Acceleration Is Near-Optimal for Stochastic Monotone Root-Finding", arXiv:2609.36033,
   https://arxiv.org/abs/2609.36033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36033.IdealResolvent

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inner-Loop Approximate Resolvent Analysis and Condition 4.1 Verification

This module establishes the deterministic and `L^2` error estimates for the inner-loop
approximate resolvent subroutine `approxResolvent`, verifies Condition 4.1
(`IsGenRandomOperatorCond`) for `approxResolvent`, and proves the oracle-call complexity bound
for Algorithm 1 from Yoon and Loizou, *Dual-Anchor Acceleration Is Near-Optimal for Stochastic
Monotone Root-Finding* (`arXiv:2609.36033`).

## Main declarations

- `Papers.arxiv_2609_36033.approxResolventStep_dist_resolvent_le`: deterministic inner-loop
  error bound (`eq:wj-pj-resolvent-diff`).
- `Papers.arxiv_2609_36033.memLp_approxResolventIterate`,
  `Papers.arxiv_2609_36033.memLp_approxResolvent`: square-integrability of approximate
  resolvent iterates.
- `Papers.arxiv_2609_36033.approxResolventIterate_dist_xstar_lpNorm_le`,
  `Papers.arxiv_2609_36033.approx_vs_ideal_l2`: `L^2` distance to `xstar` and `L^2`
  approximation error relative to `idealResolvent` (`eq:app-local-streaming`).
- `Papers.arxiv_2609_36033.approxResolvent_bias_le`,
  `Papers.arxiv_2609_36033.approxResolvent_stab_le`,
  `Papers.arxiv_2609_36033.approxResolvent_satisfies_cond`: verification of Condition 4.1
  (`IsGenRandomOperatorCond`, `lem:actual-resolvent`).
- `Papers.arxiv_2609_36033.sum_inv_log_add_two_le`,
  `Papers.arxiv_2609_36033.approxResolventOracleCalls_le`: oracle evaluation complexity bound
  for one call to `approxResolvent` (`Algorithm~\ref{alg:resolvent}`).

## Source correspondence

- `eq:wj-pj-resolvent-diff` (`sections/appendix.tex`):
  `approxResolventStep_dist_resolvent_le`.
- `eq:wj-pj-dist-max` (`sections/appendix.tex`):
  `approxResolventIterate_dist_xstar_lpNorm_le`.
- `eq:app-local-streaming` (`sections/appendix.tex`): `approx_vs_ideal_l2`.
- `lem:actual-resolvent` (`sections/monotone.tex`, `sections/appendix.tex`):
  `approxResolvent_bias_le`, `approxResolvent_stab_le`, `approxResolvent_satisfies_cond`.
- `Algorithm~\ref{alg:resolvent}` complexity (`sections/monotone.tex`,
  `sections/appendix.tex`): `sum_inv_log_add_two_le`, `approxResolventOracleCalls_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_36033

section ApproxResolvent

private lemma gamma_pos (j : ℕ) : 0 < 2 / ((j : ℝ) + 2) := by positivity

private lemma gamma_le_one (j : ℕ) : 2 / ((j : ℝ) + 2) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith

section Helpers

private lemma lpNorm_two_eq_sqrt_integral {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {f : Ω → H} (hf : AEStronglyMeasurable f P) :
    lpNorm f 2 P = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have h := lpNorm_nnreal_eq_integral_norm_rpow (p := (2 : ℝ≥0)) (by norm_num) hf
  change lpNorm f 2 P = (∫ x, ‖f x‖ ^ (2 : ℝ) ∂P) ^ (2 : ℝ)⁻¹ at h
  simp only [Real.rpow_two] at h
  rw [h, ← one_div, Real.sqrt_eq_rpow]

private lemma sq_lpNorm_two {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {f : Ω → H} (hf : AEStronglyMeasurable f P) :
    lpNorm f 2 P ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [lpNorm_two_eq_sqrt_integral hf]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma lpNorm_nonneg_mul_add_le {Ω H₁ H₂ H₃ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂] [NormedAddCommGroup H₃]
    {P : Measure Ω} {h : Ω → H₁} {f : Ω → H₂} {g : Ω → H₃} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : MemLp h 2 P) (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hae : ∀ᵐ ω ∂P, ‖h ω‖ ≤ a * ‖f ω‖ + b * ‖g ω‖) :
    lpNorm h 2 P ≤ a * lpNorm f 2 P + b * lpNorm g 2 P := by
  have hm : lpNorm h 2 P ≤ lpNorm (fun ω ↦ a * ‖f ω‖ + b * ‖g ω‖) 2 P := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact (ENNReal.toReal_le_toReal hh.eLpNorm_ne_top
      ((hf.norm.const_mul a).add (hg.norm.const_mul b)).eLpNorm_ne_top).2
      (eLpNorm_mono_ae_real hh.aestronglyMeasurable hae)
  have ht := lpNorm_add_le (hf.norm.const_mul a) (g := fun ω ↦ b * ‖g ω‖) one_le_two
  have hs1 : lpNorm (fun ω ↦ a * ‖f ω‖) 2 P = a * lpNorm f 2 P := by
    change lpNorm (a • fun ω ↦ ‖f ω‖) 2 P = _
    rw [lpNorm_const_smul, lpNorm_norm hf.aestronglyMeasurable]
    simp only [coe_nnNorm, Real.norm_of_nonneg ha]
  have hs2 : lpNorm (fun ω ↦ b * ‖g ω‖) 2 P = b * lpNorm g 2 P := by
    change lpNorm (b • fun ω ↦ ‖g ω‖) 2 P = _
    rw [lpNorm_const_smul, lpNorm_norm hg.aestronglyMeasurable]
    simp only [coe_nnNorm, Real.norm_of_nonneg hb]
  exact hm.trans (ht.trans_eq (by rw [hs1, hs2]))

private lemma integral_sq_add_young_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {f₁ f₂ : Ω → H} {c : ℝ} (hc : 0 < c)
    (h₁ : MemLp f₁ 2 P) (h₂ : MemLp f₂ 2 P) :
    ∫ ω, ‖f₁ ω + f₂ ω‖ ^ 2 ∂P ≤
      (1 + c) * ∫ ω, ‖f₁ ω‖ ^ 2 ∂P + (1 + c⁻¹) * ∫ ω, ‖f₂ ω‖ ^ 2 ∂P := by
  have htri := lpNorm_add_le h₁ (g := f₂) one_le_two
  have hpow := pow_le_pow_left₀ (lpNorm_nonneg (f := f₁ + f₂)) htri 2
  have heq : c * (c * lpNorm f₁ 2 P ^ 2 - 2 * lpNorm f₁ 2 P * lpNorm f₂ 2 P +
      c⁻¹ * lpNorm f₂ 2 P ^ 2) = (c * lpNorm f₁ 2 P - lpNorm f₂ 2 P) ^ 2 := by
    field_simp [hc.ne']; ring
  have hy : (lpNorm f₁ 2 P + lpNorm f₂ 2 P) ^ 2 ≤
      (1 + c) * lpNorm f₁ 2 P ^ 2 + (1 + c⁻¹) * lpNorm f₂ 2 P ^ 2 := by
    linarith [nonneg_of_mul_nonneg_right (heq ▸ sq_nonneg (c * lpNorm f₁ 2 P - lpNorm f₂ 2 P)) hc]
  have hcomb := hpow.trans hy
  rw [sq_lpNorm_two (h₁.add h₂).aestronglyMeasurable, sq_lpNorm_two h₁.aestronglyMeasurable,
    sq_lpNorm_two h₂.aestronglyMeasurable] at hcomb
  exact hcomb

private lemma norm_sub_sq_le_two_sum {H : Type*} [NormedAddCommGroup H] (u v xstar : H) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 := by
  have htri : ‖u - v‖ ≤ ‖u - xstar‖ + ‖v - xstar‖ := by
    rw [norm_sub_rev v xstar]; exact norm_sub_le_norm_sub_add_norm_sub u xstar v
  linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u - xstar‖ - ‖v - xstar‖)]

private lemma affine_sub_lpNorm_le {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P] {w : Ω → H} {u xstar : H} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hw : MemLp (fun ω ↦ w ω - xstar) 2 P) :
    lpNorm (fun ω ↦ ((1 - γ) • w ω + γ • u) - xstar) 2 P ≤
      (1 - γ) * lpNorm (fun ω ↦ w ω - xstar) 2 P + γ * ‖u - xstar‖ := by
  have heq : (fun ω ↦ ((1 - γ) • w ω + γ • u) - xstar) =
      (1 - γ) • (fun ω ↦ w ω - xstar) + (fun _ ↦ γ • (u - xstar)) := by
    ext ω; dsimp only [Pi.add_apply, Pi.smul_apply]; module
  rw [heq]
  have ht := lpNorm_add_le (hw.const_smul (1 - γ)) (g := fun _ : Ω ↦ γ • (u - xstar)) one_le_two
  rw [lpNorm_const_smul, lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero P)
      (γ • (u - xstar)),
    probReal_univ, Real.one_rpow, mul_one, norm_smul, Real.norm_of_nonneg hγ0] at ht
  simpa only [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hγ1)] using ht

private lemma oracle_at_xstar_lpNorm_le {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
    {P : Measure Ω} {ξ : Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ : ℝ} {xstar : H}
    (hOrac : IsStochasticOracle P ξ F_oracle F σ) (hF0 : F xstar = 0) :
    lpNorm (fun ω ↦ F_oracle (ξ ω) xstar) 2 P ≤ σ := by
  rw [lpNorm_two_eq_sqrt_integral (hOrac.memLp_oracle xstar).aestronglyMeasurable]
  have hvar := hOrac.var_le xstar
  simp only [hF0, sub_zero] at hvar
  exact Real.sqrt_le_iff.mpr ⟨hOrac.sigma_nonneg, hvar⟩

private lemma lipschitz_norm_at_le {H : Type*} [NormedAddCommGroup H]
    {G : H → H} {L : ℝ} (hL : 0 < L) (hlip : LipschitzWith L.toNNReal G) (p xstar : H) :
    ‖G p‖ ≤ L * ‖p - xstar‖ + ‖G xstar‖ := by
  have hG := hlip.dist_le_mul p xstar
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hG
  linarith [norm_le_insert' (G p) (G xstar)]

private lemma approx_rho_denom_bounds {B : ℕ} (hB : 1 ≤ B) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2) ≤ 3 / 4 ∧
      (1 + ρ / 8) * (4 / ((B : ℝ) + 1) + ρ / ((B : ℝ) + 1) ^ 2) ≤ 6 / ((B : ℝ) + 1) ∧
      (1 + ρ / 8) / (2 * ((B : ℝ) + 1) ^ 2) ≤ 3 / 4 ∧
      4 * (1 + ρ / 8) / ((B : ℝ) + 1) ^ 2 ≤ 6 / ((B : ℝ) + 1) := by
  have hB1 : (2 : ℝ) ≤ (B : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ B + 1)
  have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by linarith
  have hsq : (4 : ℝ) ≤ ((B : ℝ) + 1) ^ 2 := by nlinarith
  have hnum : 1 + ρ / 8 ≤ 9 / 8 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2) ≤ (9 / 8) / 16 :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      _ ≤ 3 / 4 := by norm_num
  · have hdiv : ρ / ((B : ℝ) + 1) ^ 2 ≤ (1 / 2) / ((B : ℝ) + 1) := by
      have h_id : 1 / ((B : ℝ) + 1) ^ 2 = (1 / ((B : ℝ) + 1)) / ((B : ℝ) + 1) := by
        field_simp [hB1_pos.ne']
      calc ρ / ((B : ℝ) + 1) ^ 2 ≤ 1 / ((B : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right hρ1 (sq_nonneg _)
        _ = (1 / ((B : ℝ) + 1)) / ((B : ℝ) + 1) := h_id
        _ ≤ (1 / 2) / ((B : ℝ) + 1) :=
            div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hB1) hB1_pos.le
    have h1 : 4 / ((B : ℝ) + 1) + ρ / ((B : ℝ) + 1) ^ 2 ≤ (9 / 2) / ((B : ℝ) + 1) := by
      have : (4 : ℝ) / ((B : ℝ) + 1) + (1 / 2) / ((B : ℝ) + 1) = (9 / 2) / ((B : ℝ) + 1) := by ring
      linarith
    calc (1 + ρ / 8) * (4 / ((B : ℝ) + 1) + ρ / ((B : ℝ) + 1) ^ 2)
        ≤ (9 / 8) * ((9 / 2) / ((B : ℝ) + 1)) := by gcongr
      _ = (81 / 16) / ((B : ℝ) + 1) := by ring
      _ ≤ 6 / ((B : ℝ) + 1) := div_le_div_of_nonneg_right (by norm_num) hB1_pos.le
  · calc (1 + ρ / 8) / (2 * ((B : ℝ) + 1) ^ 2) ≤ (9 / 8) / 8 :=
          div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      _ ≤ 3 / 4 := by norm_num
  · have h94 : (9 / 2) / (2 * ((B : ℝ) + 1)) = (9 / 4) / ((B : ℝ) + 1) := by
      field_simp [hB1_pos.ne']; ring
    calc 4 * (1 + ρ / 8) / ((B : ℝ) + 1) ^ 2 ≤ (9 / 2) / (2 * ((B : ℝ) + 1)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
      _ = (9 / 4) / ((B : ℝ) + 1) := h94
      _ ≤ 6 / ((B : ℝ) + 1) := div_le_div_of_nonneg_right (by norm_num) hB1_pos.le

end Helpers

/-- Deterministic inner-loop error bound for `approxResolventStep` against the exact resolvent. -/
theorem approxResolventStep_dist_resolvent_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → H} {L α ρ : ℝ}
    (hL : 0 < L) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ)
    (hmono : IsMonotoneOperator G) (hlip : LipschitzWith L.toNNReal G) (j : ℕ) (p : H) :
    ‖approxResolventStep G α (2 / ((j : ℝ) + 2)) p (innerLoopCount ρ j) -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun G)
          (α * (2 / ((j : ℝ) + 2))) p‖ ≤
      (ρ / (16 * ((j : ℝ) + 2))) * (α * (2 / ((j : ℝ) + 2))) * ‖G p‖ := by
  let γ : ℝ := 2 / ((j : ℝ) + 2)
  let β : ℝ := α * γ
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hβ_pos : 0 < β := mul_pos hα_pos (gamma_pos j)
  have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hmono hlip.continuous
  let p_star : H := MonotoneOperator.resolvent (MonotoneOperator.ofFun G) β p
  have hp_star_eq : p_star + β • G p_star = p := by
    obtain ⟨w, hw, heq⟩ := (hmax.eq_resolvent_iff hβ_pos).mp rfl
    rw [MonotoneOperator.mem_ofFun_iff] at hw; subst hw; exact heq
  let Φ : H → H := fun q ↦ p - β • G q
  have hΦ_fix : Φ p_star = p_star := by dsimp only [Φ]; rw [← hp_star_eq, add_sub_cancel_right]
  have hΦ_lip : ∀ q₁ q₂ : H, ‖Φ q₁ - Φ q₂‖ ≤ (1 / ((j : ℝ) + 2)) * ‖q₁ - q₂‖ := by
    intro q₁ q₂
    have hsub : Φ q₁ - Φ q₂ = -(β • (G q₁ - G q₂)) := by dsimp only [Φ]; rw [smul_sub]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
    have hG := hlip.dist_le_mul q₁ q₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hG
    have hfac : β * L = 1 / ((j : ℝ) + 2) := by
      dsimp only [β, γ]; rw [hα]; field_simp [hL.ne', (by positivity : (j : ℝ) + 2 ≠ 0)]
    calc β * ‖G q₁ - G q₂‖ ≤ β * (L * ‖q₁ - q₂‖) := mul_le_mul_of_nonneg_left hG hβ_pos.le
      _ = (1 / ((j : ℝ) + 2)) * ‖q₁ - q₂‖ := by rw [← mul_assoc, hfac]
  have hiter_le : ∀ n : ℕ, ‖Nat.iterate Φ n p - p_star‖ ≤
      (1 / ((j : ℝ) + 2)) ^ n * ‖p - p_star‖ := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
        rw [Function.iterate_succ_apply']
        calc ‖Φ (Φ^[r] p) - p_star‖ = ‖Φ (Φ^[r] p) - Φ p_star‖ := by rw [hΦ_fix]
          _ ≤ (1 / ((j : ℝ) + 2)) * ‖Φ^[r] p - p_star‖ := hΦ_lip _ _
          _ ≤ (1 / ((j : ℝ) + 2)) * ((1 / ((j : ℝ) + 2)) ^ r * ‖p - p_star‖) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = (1 / ((j : ℝ) + 2)) ^ (r + 1) * ‖p - p_star‖ := by rw [pow_succ']; ring
  let m : ℕ := innerLoopCount ρ j
  have hlog_den_pos : 0 < Real.log ((j : ℝ) + 2) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hm_log : Real.log (16 / ρ) ≤ Real.log (((j : ℝ) + 2) ^ m) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog_den_pos).mp (Nat.le_ceil _)
  have hexp_le : 16 / ρ ≤ ((j : ℝ) + 2) ^ m := by
    rwa [Real.log_le_log_iff (div_pos (by norm_num) hρ0) (by positivity)] at hm_log
  have hpow_le : (1 / ((j : ℝ) + 2)) ^ (m + 1) ≤ ρ / (16 * ((j : ℝ) + 2)) := by
    have hinv : (((j : ℝ) + 2) ^ m)⁻¹ ≤ (16 / ρ)⁻¹ := inv_anti₀ (div_pos (by norm_num) hρ0) hexp_le
    rw [inv_div] at hinv
    have hpow_eq : (1 / ((j : ℝ) + 2)) ^ (m + 1) = (((j : ℝ) + 2) ^ m)⁻¹ * ((j : ℝ) + 2)⁻¹ := by
      rw [one_div, inv_pow, pow_succ, mul_inv]
    have hmul := mul_le_mul_of_nonneg_right hinv (by positivity : 0 ≤ ((j : ℝ) + 2)⁻¹)
    rw [← hpow_eq] at hmul
    exact hmul.trans_eq (by field_simp)
  have hdisp : ‖p - p_star‖ ≤ β * ‖G p‖ := norm_sub_resolvent_le hmax hβ_pos p
  have h_step := hiter_le (m + 1)
  change ‖approxResolventStep G α γ p m - p_star‖ ≤ (1 / ((j : ℝ) + 2)) ^ (m + 1) * ‖p - p_star‖
    at h_step
  calc ‖approxResolventStep G α γ p m - p_star‖
      ≤ (1 / ((j : ℝ) + 2)) ^ (m + 1) * ‖p - p_star‖ := h_step
    _ ≤ (ρ / (16 * ((j : ℝ) + 2))) * (β * ‖G p‖) :=
        mul_le_mul hpow_le hdisp (norm_nonneg _) (by positivity)
    _ = (ρ / (16 * ((j : ℝ) + 2))) * β * ‖G p‖ := by ring

private lemma iIndep_blockSigma_of_pairwise_disjoint {Ω ι κ Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
    {Z : ι → Ω → Ξ} (hZ : ProbabilityTheory.iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S : κ → Set ι} (hS : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    ProbabilityTheory.iIndep (fun k : κ ↦ TauCeti.Probability.blockSigma Z (S k)) P := by
  classical
  let m_i : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (Z i) inferInstance
  let π_i : ι → Set (Set Ω) := fun i ↦ {s | MeasurableSet[m_i i] s}
  let π : κ → Set (Set Ω) := fun k ↦ piiUnionInter π_i (S k)
  refine ProbabilityTheory.iIndepSets.iIndep (m := fun k ↦ TauCeti.Probability.blockSigma Z (S k))
    (fun k ↦ TauCeti.Probability.blockSigma_le (S k) fun i _ ↦ hZ_meas i) π
    (fun k ↦ isPiSystem_piiUnionInter π_i
      (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m_i i)) (S k))
    (fun k ↦ by
      rw [TauCeti.Probability.blockSigma_def]
      exact (generateFrom_piiUnionInter_measurableSet m_i (S k)).symm) ?_
  rw [ProbabilityTheory.iIndepSets_iff]
  intro s f hf
  have hrep : ∀ k : κ, k ∈ s →
      ∃ (t : Finset ι) (_ : ↑t ⊆ S k) (g : ι → Set Ω) (_ : ∀ i ∈ t, MeasurableSet[m_i i] (g i)),
        f k = ⋂ i ∈ t, g i := fun k hk ↦ hf k hk
  choose t ht_sub g hg_meas hf_eq using fun k (hk : k ∈ s) ↦ hrep k hk
  let t' : κ → Finset ι := fun k ↦ if hk : k ∈ s then t k hk else ∅
  let g' : κ → ι → Set Ω := fun k i ↦ if hk : k ∈ s then g k hk i else Set.univ
  have ht'_eq : ∀ k (hk : k ∈ s), t' k = t k hk := fun k hk ↦ by dsimp only [t']; split_ifs; rfl
  have hg'_eq : ∀ k (hk : k ∈ s) i, g' k i = g k hk i := fun k hk i ↦ by
    dsimp only [g']; split_ifs; rfl
  have ht'_sub : ∀ k, (t' k : Set ι) ⊆ S k := fun k ↦ by
    dsimp only [t']; split_ifs with hk
    · exact ht_sub k hk
    · simp only [Finset.coe_empty, Set.empty_subset]
  have hg'_meas : ∀ k ∈ s, ∀ i ∈ t' k, MeasurableSet[m_i i] (g' k i) := fun k hk i hi ↦ by
    rw [ht'_eq k hk] at hi; rw [hg'_eq k hk]; exact hg_meas k hk i hi
  have hf_eq' : ∀ k ∈ s, f k = ⋂ i ∈ t' k, g' k i := fun k hk ↦ by
    rw [ht'_eq k hk, hf_eq k hk]; refine Set.iInter₂_congr fun i _ ↦ ?_; rw [hg'_eq k hk]
  let G : ι → Set Ω := fun i ↦ if h : ∃ k ∈ s, i ∈ t' k then g' h.choose i else Set.univ
  have hdisj_t' : (s : Set κ).PairwiseDisjoint t' := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Set.disjoint_left.mp (hS hne) (ht'_sub k₁ hi₁) (ht'_sub k₂ hi₂)
  have hG_eq : ∀ k ∈ s, ∀ i ∈ t' k, G i = g' k i := by
    intro k hk i hi
    have hex : ∃ k' ∈ s, i ∈ t' k' := ⟨k, hk, hi⟩
    have hk_eq : ∀ h : ∃ k' ∈ s, i ∈ t' k', h.choose = k := fun h ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_t' h.choose_spec.1 hk hne) h.choose_spec.2 hi
    change (if h : ∃ k ∈ s, i ∈ t' k then g' h.choose i else Set.univ) = g' k i
    simp only [hex, ↓reduceDIte, hk_eq]
  let all_i : Finset ι := s.biUnion t'
  have hall_eq : (⋂ k ∈ s, f k) = ⋂ i ∈ all_i, G i := by
    ext ω; simp only [Set.mem_iInter, all_i, Finset.mem_biUnion]
    refine ⟨fun hω i ⟨k, hk_s, hi_t⟩ ↦ ?_, fun hω k hk_s ↦ ?_⟩
    · rw [hG_eq k hk_s i hi_t]
      have hfω := hω k hk_s; rw [hf_eq' k hk_s] at hfω; exact Set.mem_iInter₂.mp hfω i hi_t
    · rw [hf_eq' k hk_s]
      exact Set.mem_iInter₂.mpr fun i hi_t ↦ (hG_eq k hk_s i hi_t) ▸ hω i ⟨k, hk_s, hi_t⟩
  have hG_meas : ∀ i ∈ all_i, MeasurableSet[m_i i] (G i) := by
    intro i hi; simp only [all_i, Finset.mem_biUnion] at hi
    obtain ⟨k, hk_s, hi_t⟩ := hi; rw [hG_eq k hk_s i hi_t]; exact hg'_meas k hk_s i hi_t
  rw [hall_eq, hZ.iIndep.meas_biInter hG_meas, Finset.prod_biUnion hdisj_t']
  refine Finset.prod_congr rfl fun k hk_s ↦ ?_
  have hprod_eq : ∏ i ∈ t' k, P (G i) = ∏ i ∈ t' k, P (g' k i) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hG_eq k hk_s i hi]
  rw [hprod_eq, ← hZ.iIndep.meas_biInter (hg'_meas k hk_s), ← hf_eq' k hk_s]

section ApproxBounds

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Square-integrability (`MemLp · 2 P`) of `approxResolventIterate` for `j ≤ B`. -/
theorem memLp_approxResolventIterate {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ}
    (hα : α = 1 / (2 * L)) {B : ℕ}
    (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    ∀ j ≤ B, MemLp (fun ω ↦ approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u j) 2 P := by
  intro j hj
  induction j with
  | zero => simpa only [approxResolventIterate_zero] using memLp_const u
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      have hL : 0 < L := (hSW r hrB).pos
      have hα_pos : 0 < α := by rw [hα]; positivity
      have hF : Measurable (Function.uncurry F_oracle) := (hOrac r hrB).jointly_meas
      have hξ : ∀ i < r + 1, Measurable (ξ i) := fun i hi ↦ (hOrac i (hi.trans_le hj)).meas_ξ
      have hmeas : Measurable
          (fun ω ↦ approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u (r + 1)) :=
        (measurable_approxResolvent (m_sub := inferInstance) hF hξ (B := r + 1) (ρ := ρ)
          (α := α)).comp (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω ↦ u))
      let γ : ℝ := 2 / ((r : ℝ) + 2)
      let β : ℝ := α * γ
      have hβ_pos : 0 < β := mul_pos hα_pos (gamma_pos r)
      let p : Ω → H :=
        fun ω ↦ (1 - γ) • approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u r + γ • u
      have hp_L2 : MemLp p 2 P := ((ih hrB.le).const_smul (1 - γ)).add (memLp_const (γ • u))
      have hF0_L2 : MemLp (fun ω ↦ F_oracle (ξ r ω) 0) 2 P := (hOrac r hrB).memLp_oracle 0
      refine ((hp_L2.norm.const_mul (1 + 2 * β * L)).add (hF0_L2.norm.const_mul (2 * β))).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [(hSW r hrB).2] with ω hω
      let Φ : H → H := fun q ↦ p ω - β • F_oracle (ξ r ω) q
      have hΦ_lip : ∀ q₁ q₂ : H, ‖Φ q₁ - Φ q₂‖ ≤ (1 / 2 : ℝ) * ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
        have hsub : Φ q₁ - Φ q₂ = -(β • (F_oracle (ξ r ω) q₁ - F_oracle (ξ r ω) q₂)) := by
          dsimp only [Φ]; rw [smul_sub]; abel
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
        have hG := hω.2.dist_le_mul q₁ q₂
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hG
        have hfac : β * L = 1 / ((r : ℝ) + 2) := by
          dsimp only [β, γ]; rw [hα]; field_simp [hL.ne', (by positivity : (r : ℝ) + 2 ≠ 0)]
        have hfac_le : β * L ≤ 1 / 2 := by
          rw [hfac, one_div, one_div]
          exact inv_anti₀ zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) r])
        calc β * ‖F_oracle (ξ r ω) q₁ - F_oracle (ξ r ω) q₂‖
            ≤ β * (L * ‖q₁ - q₂‖) := mul_le_mul_of_nonneg_left hG hβ_pos.le
          _ = (β * L) * ‖q₁ - q₂‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖q₁ - q₂‖ := mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
      have hstep_iter : ∀ n : ℕ, ‖Nat.iterate Φ n (p ω) - p ω‖ ≤
          2 * β * ‖F_oracle (ξ r ω) (p ω)‖ := by
        intro n
        induction n with
        | zero => simp only [Function.iterate_zero, id_eq, sub_self, norm_zero]; positivity
        | succ k ihk =>
            rw [Function.iterate_succ_apply']
            have h1 := hΦ_lip (Φ^[k] (p ω)) (p ω)
            have h2 : ‖Φ (p ω) - p ω‖ = β * ‖F_oracle (ξ r ω) (p ω)‖ := by
              dsimp only [Φ]
              rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hβ_pos.le]
            linarith [norm_sub_le_norm_sub_add_norm_sub (Φ (Φ^[k] (p ω))) (Φ (p ω)) (p ω)]
      have hFp := lipschitz_norm_at_le hL hω.2 (p ω) 0
      rw [sub_zero] at hFp
      have hmain := hstep_iter (innerLoopCount ρ r + 1)
      change ‖approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u (r + 1) - p ω‖ ≤
          2 * β * ‖F_oracle (ξ r ω) (p ω)‖ at hmain
      have htri := norm_le_insert'
        (approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u (r + 1)) (p ω)
      change ‖approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u (r + 1)‖ ≤
        (1 + 2 * β * L) * ‖p ω‖ + 2 * β * ‖F_oracle (ξ r ω) 0‖
      nlinarith

/-- `L^2` integrability of `approxResolvent`. -/
theorem memLp_approxResolvent {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ}
    (hα : α = 1 / (2 * L)) {B : ℕ}
    (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    MemLp (fun ω ↦ approxResolvent F_oracle (fun i ↦ ξ i ω) B ρ α u) 2 P :=
  memLp_approxResolventIterate hα hOrac hSW u B le_rfl

variable [CompleteSpace H]

/-- `L^2` distance bound to `xstar` for `approxResolventIterate`. -/
theorem approxResolventIterate_dist_xstar_lpNorm_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ} {xstar : H}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {B : ℕ}
    (hB : 1 ≤ B) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    ∀ j ≤ B,
      lpNorm (fun ω ↦ approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u j - xstar) 2 P ≤
        2 * (‖u - xstar‖ + α * σ) := by
  have hB0 : 0 < B := hB
  have hL0 : 0 < L := (hSW 0 hB0).pos
  have hα0 : 0 < α := by rw [hα]; positivity
  have hσ0 : 0 ≤ σ := (hOrac 0 hB0).sigma_nonneg
  intro j hj
  induction j with
  | zero =>
      have h0 : lpNorm (fun _ : Ω ↦ u - xstar) 2 P = ‖u - xstar‖ := by
        rw [lpNorm_const (by norm_num) (IsProbabilityMeasure.ne_zero P) (u - xstar),
          probReal_univ, Real.one_rpow, mul_one]
      simp only [approxResolventIterate_zero, h0]
      nlinarith [mul_nonneg hα0.le hσ0, norm_nonneg (u - xstar)]
  | succ r ih =>
      have hrB : r < B := Nat.lt_of_succ_le hj
      have hL : 0 < L := (hSW r hrB).pos
      let γ : ℝ := 2 / ((r : ℝ) + 2)
      have hγ_pos : 0 < γ := gamma_pos r
      have hγ_le : γ ≤ 1 := gamma_le_one r
      let w : ℕ → Ω → H := fun i ω ↦ approxResolventIterate F_oracle (fun s ↦ ξ s ω) ρ α u i
      let p : Ω → H := fun ω ↦ (1 - γ) • w r ω + γ • u
      have hw_L2 : MemLp (fun ω ↦ w r ω - xstar) 2 P :=
        (memLp_approxResolventIterate hα hOrac hSW u r hrB.le).sub (memLp_const xstar)
      have hw1_L2 : MemLp (fun ω ↦ w (r + 1) ω - xstar) 2 P :=
        (memLp_approxResolventIterate hα hOrac hSW u (r + 1) hj).sub (memLp_const xstar)
      have hp_L2 : MemLp (fun ω ↦ p ω - xstar) 2 P :=
        MemLp.ae_eq (Eventually.of_forall fun ω ↦ by
          dsimp only [p, Pi.add_apply, Pi.smul_apply]; module)
          ((hw_L2.const_smul (1 - γ)).add (memLp_const (γ • (u - xstar))))
      have hFstar_L2 : MemLp (fun ω ↦ F_oracle (ξ r ω) xstar) 2 P :=
        (hOrac r hrB).memLp_oracle xstar
      have hFstar_norm := oracle_at_xstar_lpNorm_le (hOrac r hrB) hF0
      have hae : ∀ᵐ ω ∂P, ‖w (r + 1) ω - xstar‖ ≤
          (1 + ρ * γ / 32) * ‖p ω - xstar‖ + (1 + ρ / 16) * (α * γ) * ‖F_oracle (ξ r ω) xstar‖ := by
        filter_upwards [(hSW r hrB).2] with ω hω
        have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hω.1 hω.2.continuous
        let J : H → H :=
          MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ r ω))) (α * γ)
        have h1 := approxResolventStep_dist_resolvent_le hL hα hρ0 hω.1 hω.2 r (p ω)
        have h2 : ‖J (p ω) - xstar‖ ≤ ‖p ω - xstar‖ + (α * γ) * ‖F_oracle (ξ r ω) xstar‖ := by
          have hres := hmax.isFirmlyNonexpansive_resolvent (mul_pos hα0 hγ_pos)
          have hJ := hres.lipschitzWith_one.dist_le_mul (p ω) xstar
          simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hJ
          have hdisp := norm_sub_resolvent_le hmax (mul_pos hα0 hγ_pos) xstar
          rw [norm_sub_rev] at hdisp
          linarith [norm_sub_le_norm_sub_add_norm_sub (J (p ω)) (J xstar) xstar]
        have h3 := lipschitz_norm_at_le hL hω.2 (p ω) xstar
        have hfac1 : (ρ / (16 * ((r : ℝ) + 2))) * (α * γ) * L ≤ ρ * γ / 32 := by
          have hle : (ρ / (16 * ((r : ℝ) + 2))) * (α * γ) * L = ρ * γ / (32 * ((r : ℝ) + 2)) := by
            dsimp only [γ]; rw [hα]; field_simp [hL.ne']; ring
          exact hle ▸ div_le_div_of_nonneg_left (mul_nonneg hρ0.le hγ_pos.le) (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) r])
        have hfac2 : 1 + ρ / (16 * ((r : ℝ) + 2)) ≤ 1 + ρ / 16 := by
          have := div_le_div_of_nonneg_left hρ0.le (by positivity : (0 : ℝ) < 16)
            (by linarith [Nat.cast_nonneg (α := ℝ) r] : (16 : ℝ) ≤ 16 * ((r : ℝ) + 2))
          linarith
        calc ‖w (r + 1) ω - xstar‖
            ≤ ‖w (r + 1) ω - J (p ω)‖ + ‖J (p ω) - xstar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ (ρ / (16 * ((r : ℝ) + 2))) * (α * γ) *
                  (L * ‖p ω - xstar‖ + ‖F_oracle (ξ r ω) xstar‖) +
                (‖p ω - xstar‖ + (α * γ) * ‖F_oracle (ξ r ω) xstar‖) :=
                add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h2
          _ = (1 + (ρ / (16 * ((r : ℝ) + 2))) * (α * γ) * L) * ‖p ω - xstar‖ +
                (1 + ρ / (16 * ((r : ℝ) + 2))) * (α * γ) * ‖F_oracle (ξ r ω) xstar‖ := by ring
          _ ≤ (1 + ρ * γ / 32) * ‖p ω - xstar‖ +
                (1 + ρ / 16) * (α * γ) * ‖F_oracle (ξ r ω) xstar‖ := by gcongr
      have hlp := lpNorm_nonneg_mul_add_le (by positivity : 0 ≤ 1 + ρ * γ / 32)
        (by positivity : 0 ≤ (1 + ρ / 16) * (α * γ)) hw1_L2 hp_L2 hFstar_L2 hae
      have hp_tri := affine_sub_lpNorm_le (u := u) (xstar := xstar) hγ_pos.le hγ_le hw_L2
      have hw_next : lpNorm (fun ω ↦ w (r + 1) ω - xstar) 2 P ≤
          (1 + ρ * γ / 32) * ((1 - γ) * lpNorm (fun ω ↦ w r ω - xstar) 2 P + γ * ‖u - xstar‖) +
            (1 + ρ / 16) * (α * γ) * σ :=
        hlp.trans (add_le_add (mul_le_mul_of_nonneg_left hp_tri (by positivity))
          (mul_le_mul_of_nonneg_left hFstar_norm (by positivity)))
      have hc1 : (1 + ρ * γ / 32) * (1 - γ) ≤ 1 - 3 * γ / 4 := by nlinarith [sq_nonneg γ]
      have hc2 : (1 + ρ * γ / 32) * γ ≤ 5 * γ / 4 := by nlinarith [sq_nonneg γ]
      have hc3 : (1 + ρ / 16) * (α * γ) * σ ≤ 3 * (α * γ) * σ / 2 := by
        nlinarith [mul_nonneg (mul_nonneg hα0.le hγ_pos.le) hσ0]
      have h_a := mul_le_mul_of_nonneg_right hc1
        (lpNorm_nonneg : 0 ≤ lpNorm (fun ω ↦ w r ω - xstar) 2 P)
      have h_b := mul_le_mul_of_nonneg_right hc2 (norm_nonneg (u - xstar))
      have h_ih := mul_le_mul_of_nonneg_left (ih hrB.le) (by linarith : 0 ≤ 1 - 3 * γ / 4)
      have h_u_nn : 0 ≤ (γ / 4) * ‖u - xstar‖ :=
        mul_nonneg (div_nonneg hγ_pos.le (by norm_num)) (norm_nonneg (u - xstar))
      nlinarith

/-- `L^2` approximation error between `approxResolvent` and `idealResolvent`:
$\sqrt{\mathbb{E}[\|w_B - z_B\|^2]} \le
\frac{\rho}{8 (B + 1)} (\|u - x_\star\| + 2 \alpha \sigma)$. -/
theorem approx_vs_ideal_l2 {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ} {xstar : H}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {B : ℕ}
    (hB : 1 ≤ B) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    Real.sqrt (∫ ω, ‖approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u -
        idealResolvent F_oracle (fun j ↦ ξ j ω) B α u‖ ^ 2 ∂P) ≤
      (ρ / (8 * ((B : ℝ) + 1))) * (‖u - xstar‖ + 2 * α * σ) := by
  have hB0 : 0 < B := hB
  have hL0 : 0 < L := (hSW 0 hB0).pos
  have hα0 : 0 < α := by rw [hα]; positivity
  have hσ0 : 0 ≤ σ := (hOrac 0 hB0).sigma_nonneg
  let w : ℕ → Ω → H := fun j ω ↦ approxResolventIterate F_oracle (fun i ↦ ξ i ω) ρ α u j
  let z : ℕ → Ω → H := fun j ω ↦ idealResolventIterate F_oracle (fun i ↦ ξ i ω) α u j
  have hw_L2 := memLp_approxResolventIterate (ρ := ρ) hα hOrac hSW u
  have hz_L2 := memLp_idealResolventIterate hα0 hOrac hSW u
  have hwz_L2 : ∀ j ≤ B, MemLp (fun ω ↦ w j ω - z j ω) 2 P := fun j hj ↦
    (hw_L2 j hj).sub (hz_L2 j hj)
  have hw_star := approxResolventIterate_dist_xstar_lpNorm_le hF0 hα hρ0 hρ1 hB hOrac hSW u
  let D : ℕ → ℝ := fun j ↦ lpNorm (fun ω ↦ w j ω - z j ω) 2 P
  have hstep : ∀ j < B, D (j + 1) ≤
      (1 - 2 / ((j : ℝ) + 2)) * D j +
        ((ρ / 8) * (‖u - xstar‖ + 2 * α * σ)) / ((j : ℝ) + 2) ^ 2 := by
    intro j hj
    have hL : 0 < L := (hSW j hj).pos
    let γ : ℝ := 2 / ((j : ℝ) + 2)
    have hγ_pos : 0 < γ := gamma_pos j
    have hγ_le : γ ≤ 1 := gamma_le_one j
    have h1γ_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ_le
    let p : Ω → H := fun ω ↦ (1 - γ) • w j ω + γ • u
    let p_ideal : Ω → H := fun ω ↦ (1 - γ) • z j ω + γ • u
    have hwj_star_L2 : MemLp (fun ω ↦ w j ω - xstar) 2 P :=
      (hw_L2 j hj.le).sub (memLp_const xstar)
    have hp_star_lp : lpNorm (fun ω ↦ p ω - xstar) 2 P ≤ 2 * (‖u - xstar‖ + α * σ) := by
      have ht := affine_sub_lpNorm_le (u := u) (xstar := xstar) hγ_pos.le hγ_le hwj_star_L2
      have hj_star := hw_star j hj.le
      nlinarith [mul_nonneg hα0.le hσ0, norm_nonneg (u - xstar)]
    have hp_L2 : MemLp (fun ω ↦ p ω - xstar) 2 P :=
      (((hw_L2 j hj.le).const_smul (1 - γ)).add (memLp_const (γ • u))).sub (memLp_const xstar)
    have hFstar_L2 : MemLp (fun ω ↦ F_oracle (ξ j ω) xstar) 2 P := (hOrac j hj).memLp_oracle xstar
    have hFstar_norm := oracle_at_xstar_lpNorm_le (hOrac j hj) hF0
    let c₀ : ℝ := (ρ / (16 * ((j : ℝ) + 2))) * (α * γ)
    have hc₀_nn : 0 ≤ c₀ := by positivity
    let tail : Ω → ℝ := fun ω ↦ c₀ * L * ‖p ω - xstar‖ + c₀ * ‖F_oracle (ξ j ω) xstar‖
    have htail_L2 : MemLp tail 2 P :=
      (hp_L2.norm.const_mul (c₀ * L)).add (hFstar_L2.norm.const_mul c₀)
    have hae : ∀ᵐ ω ∂P, ‖w (j + 1) ω - z (j + 1) ω‖ ≤
        (1 - γ) * ‖w j ω - z j ω‖ + 1 * ‖tail ω‖ := by
      filter_upwards [(hSW j hj).2] with ω hω
      have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hω.1 hω.2.continuous
      let J : H → H :=
        MonotoneOperator.resolvent (MonotoneOperator.ofFun (F_oracle (ξ j ω))) (α * γ)
      have h1 := approxResolventStep_dist_resolvent_le hL hα hρ0 hω.1 hω.2 j (p ω)
      change ‖w (j + 1) ω - J (p ω)‖ ≤ c₀ * ‖F_oracle (ξ j ω) (p ω)‖ at h1
      have h2 : ‖J (p ω) - z (j + 1) ω‖ ≤ (1 - γ) * ‖w j ω - z j ω‖ := by
        have hres := hmax.isFirmlyNonexpansive_resolvent (mul_pos hα0 hγ_pos)
        have hd := hres.lipschitzWith_one.dist_le_mul (p ω) (p_ideal ω)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hd
        have hp_diff : p ω - p_ideal ω = (1 - γ) • (w j ω - z j ω) := by
          dsimp only [p, p_ideal]; module
        rwa [hp_diff, norm_smul, Real.norm_of_nonneg h1γ_nn] at hd
      have h3 := lipschitz_norm_at_le hL hω.2 (p ω) xstar
      have h1' : ‖w (j + 1) ω - J (p ω)‖ ≤ tail ω := by
        dsimp only [tail]
        linarith [h1.trans (mul_le_mul_of_nonneg_left h3 hc₀_nn)]
      have htail_nn : ‖tail ω‖ = tail ω := Real.norm_of_nonneg (by dsimp only [tail]; positivity)
      linarith [norm_sub_le_norm_sub_add_norm_sub (w (j + 1) ω) (J (p ω)) (z (j + 1) ω)]
    have hlp1 := lpNorm_nonneg_mul_add_le h1γ_nn zero_le_one (hwz_L2 (j + 1) hj)
      (hwz_L2 j hj.le) htail_L2 hae
    have hlp2 := lpNorm_nonneg_mul_add_le (mul_nonneg hc₀_nn hL.le) hc₀_nn htail_L2
      hp_L2 hFstar_L2 (Eventually.of_forall fun ω ↦ by
        dsimp only [tail]; rw [Real.norm_of_nonneg (by positivity)])
    have hcomb : c₀ * L * (2 * (‖u - xstar‖ + α * σ)) + c₀ * σ =
        ((ρ / 8) * (‖u - xstar‖ + 2 * α * σ)) / ((j : ℝ) + 2) ^ 2 := by
      dsimp only [c₀, γ]; rw [hα]; field_simp [hL.ne']; ring
    nlinarith [mul_le_mul_of_nonneg_left hp_star_lp (mul_nonneg hc₀_nn hL.le),
      mul_le_mul_of_nonneg_left hFstar_norm hc₀_nn]
  have hB_le := telescoping_weighted_rec hB
    (mul_nonneg (by positivity : 0 ≤ ρ / 8) (by positivity : 0 ≤ ‖u - xstar‖ + 2 * α * σ)) hstep
  change lpNorm (fun ω ↦ w B ω - z B ω) 2 P ≤ _ at hB_le
  change Real.sqrt (∫ ω, ‖w B ω - z B ω‖ ^ 2 ∂P) ≤ _
  rw [← lpNorm_two_eq_sqrt_integral (hwz_L2 B le_rfl).aestronglyMeasurable]
  exact hB_le.trans_eq (by field_simp)

private lemma approx_sub_ideal_sq_integral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ} {xstar : H}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {B : ℕ}
    (hB : 1 ≤ B) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u : H) :
    ∫ ω, ‖approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u -
        idealResolvent F_oracle (fun j ↦ ξ j ω) B α u‖ ^ 2 ∂P ≤
      (ρ / (8 * ((B : ℝ) + 1))) ^ 2 * (2 * ‖u - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2) := by
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (approx_vs_ideal_l2 hF0 hα hρ0 hρ1 hB hOrac hSW u) 2
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hp
  have hq : (‖u - xstar‖ + 2 * α * σ) ^ 2 ≤ 2 * ‖u - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2 := by
    linarith [sq_nonneg (‖u - xstar‖ - 2 * α * σ)]
  exact hp.trans (mul_le_mul_of_nonneg_left hq (sq_nonneg _))

/-- Bias/variance bound for `approxResolvent` against `J_{α F}(v)`. -/
theorem approxResolvent_bias_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ} {xstar : H}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {B : ℕ}
    (hB : 1 ≤ B) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun (fun j : Fin B ↦ ξ j) P) (u v : H) :
    ∫ ω, ‖approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u -
        MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α v‖ ^ 2 ∂P ≤
      ‖u - v‖ ^ 2 + ρ * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) +
        6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1) := by
  have hB0 : 0 < B := hB
  have hL0 : 0 < L := (hSW 0 hB0).pos
  have hα0 : 0 < α := by rw [hα]; positivity
  let T_det := MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α
  let w : Ω → H := fun ω ↦ approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u
  let z : Ω → H := fun ω ↦ idealResolvent F_oracle (fun j ↦ ξ j ω) B α u
  have hw_L2 : MemLp w 2 P := memLp_approxResolvent hα hOrac hSW u
  have hz_L2 : MemLp z 2 P := memLp_idealResolvent hα0 hOrac hSW u
  have hy := integral_sq_add_young_le (c := ρ / 8) (by positivity)
    (hz_L2.sub (memLp_const (T_det v))) (hw_L2.sub hz_L2)
  dsimp only [Pi.sub_apply] at hy
  have hy_eq : ∀ ω : Ω, (z ω - T_det v) + (w ω - z ω) = w ω - T_det v := fun ω ↦ by abel
  simp_rw [hy_eq, inv_div] at hy
  have hid := (idealResolvent_comparison hB hα0 hOrac hSW hInd u v).2
  have hloc := approx_sub_ideal_sq_integral_le hF0 hα hρ0 hρ1 hB hOrac hSW u
  have huv_bnd : (ρ / 8) * ‖u - v‖ ^ 2 ≤
      (ρ / 4) * ‖u - xstar‖ ^ 2 + (ρ / 4) * ‖v - xstar‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_sum u v xstar)
      (by positivity : 0 ≤ ρ / 8)
    linarith
  have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hc_loc : (1 + 8 / ρ) * (ρ / (8 * ((B : ℝ) + 1))) ^ 2 =
      ρ * (1 + ρ / 8) / (8 * ((B : ℝ) + 1) ^ 2) := by
    field_simp [hρ0.ne', hB1_pos.ne']; ring
  obtain ⟨hterm_u, hterm_s, _, _⟩ := approx_rho_denom_bounds hB hρ0 hρ1
  have h1 := mul_le_mul_of_nonneg_left hid (by positivity : 0 ≤ 1 + ρ / 8)
  have h2 := mul_le_mul_of_nonneg_left hloc (by positivity : 0 ≤ 1 + 8 / ρ)
  rw [← mul_assoc, hc_loc] at h2
  have h12 : ∫ ω, ‖w ω - T_det v‖ ^ 2 ∂P ≤
      (1 + ρ / 8) * (‖u - v‖ ^ 2 + 4 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) +
        (ρ * (1 + ρ / 8) / (8 * ((B : ℝ) + 1) ^ 2)) *
          (2 * ‖u - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2) := by
    change ∫ ω, ‖w ω - T_det v‖ ^ 2 ∂P ≤
      (1 + ρ / 8) * ∫ ω, ‖z ω - T_det v‖ ^ 2 ∂P + (1 + 8 / ρ) * ∫ ω, ‖w ω - z ω‖ ^ 2 ∂P at hy
    change (1 + ρ / 8) * ∫ ω, ‖z ω - T_det v‖ ^ 2 ∂P ≤ _ at h1
    change (1 + 8 / ρ) * ∫ ω, ‖w ω - z ω‖ ^ 2 ∂P ≤ _ at h2
    linarith
  have halg1 : (1 + ρ / 8) * (‖u - v‖ ^ 2 + 4 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) +
      (ρ * (1 + ρ / 8) / (8 * ((B : ℝ) + 1) ^ 2)) * (2 * ‖u - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2) =
      ‖u - v‖ ^ 2 + (ρ / 8) * ‖u - v‖ ^ 2 +
        ρ * ((1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2)) * ‖u - xstar‖ ^ 2 +
        (1 + ρ / 8) * (4 / ((B : ℝ) + 1) + ρ / ((B : ℝ) + 1) ^ 2) * (α ^ 2 * σ ^ 2) := by
    field_simp [hB1_pos.ne']; ring
  rw [halg1] at h12
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm_u hρ0.le)
    (sq_nonneg ‖u - xstar‖)
  have hv_nn : 0 ≤ ρ * ‖v - xstar‖ ^ 2 := mul_nonneg hρ0.le (sq_nonneg _)
  have hs := mul_le_mul_of_nonneg_right hterm_s (mul_nonneg (sq_nonneg α) (sq_nonneg σ))
  have hs_eq : (6 : ℝ) / ((B : ℝ) + 1) * (α ^ 2 * σ ^ 2) = 6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1) := by
    ring
  have hcomb : ρ * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) =
      (ρ / 4) * ‖u - xstar‖ ^ 2 + ρ * (3 / 4) * ‖u - xstar‖ ^ 2 +
        (ρ / 4) * ‖v - xstar‖ ^ 2 + (3 / 4) * (ρ * ‖v - xstar‖ ^ 2) := by ring
  change ∫ ω, ‖w ω - T_det v‖ ^ 2 ∂P ≤ _
  linarith

/-- Stability bound for `approxResolvent`. -/
theorem approxResolvent_stab_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α ρ : ℝ} {xstar : H}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L)) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {B : ℕ}
    (hB : 1 ≤ B) (hOrac : ∀ j < B, IsStochasticOracle P (ξ j) F_oracle F σ)
    (hSW : ∀ j < B, IsSamplewiseMonotoneLipschitz P (ξ j) F_oracle L) (u v : H) :
    ∫ ω, ‖approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u -
        approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α v‖ ^ 2 ∂P ≤
      ‖u - v‖ ^ 2 +
        ρ * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2 + 6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) := by
  have hB0 : 0 < B := hB
  have hL0 : 0 < L := (hSW 0 hB0).pos
  have hα0 : 0 < α := by rw [hα]; positivity
  let wu : Ω → H := fun ω ↦ approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α u
  let wv : Ω → H := fun ω ↦ approxResolvent F_oracle (fun j ↦ ξ j ω) B ρ α v
  let zu : Ω → H := fun ω ↦ idealResolvent F_oracle (fun j ↦ ξ j ω) B α u
  let zv : Ω → H := fun ω ↦ idealResolvent F_oracle (fun j ↦ ξ j ω) B α v
  have hwu_L2 : MemLp wu 2 P := memLp_approxResolvent hα hOrac hSW u
  have hwv_L2 : MemLp wv 2 P := memLp_approxResolvent hα hOrac hSW v
  have hzu_L2 : MemLp zu 2 P := memLp_idealResolvent hα0 hOrac hSW u
  have hzv_L2 : MemLp zv 2 P := memLp_idealResolvent hα0 hOrac hSW v
  have hy := integral_sq_add_young_le (c := ρ / 8) (by positivity)
    (hzu_L2.sub hzv_L2) ((hwu_L2.sub hzu_L2).sub (hwv_L2.sub hzv_L2))
  dsimp only [Pi.sub_apply] at hy
  have hy_eq : ∀ ω : Ω, (zu ω - zv ω) + ((wu ω - zu ω) - (wv ω - zv ω)) = wu ω - wv ω :=
    fun ω ↦ by abel
  simp_rw [hy_eq, inv_div] at hy
  have hz_int : ∫ ω, ‖zu ω - zv ω‖ ^ 2 ∂P ≤ ‖u - v‖ ^ 2 := by
    have hae : (fun ω ↦ ‖zu ω - zv ω‖ ^ 2) ≤ᵐ[P] fun _ ↦ ‖u - v‖ ^ 2 :=
      (idealResolvent_nonexpansive_ae hα0 hSW u v).mono fun _ hω ↦
        pow_le_pow_left₀ (norm_nonneg _) hω 2
    simpa only [Pi.sub_apply, integral_const, probReal_univ, one_smul] using
      integral_mono_ae ((hzu_L2.sub hzv_L2).integrable_norm_pow (by norm_num))
        (integrable_const _) hae
  have herr_int : ∫ ω, ‖(wu ω - zu ω) - (wv ω - zv ω)‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖wu ω - zu ω‖ ^ 2 ∂P + ∫ ω, ‖wv ω - zv ω‖ ^ 2 ∂P) := by
    have hu_sq : Integrable (fun ω ↦ ‖wu ω - zu ω‖ ^ 2) P :=
      (hwu_L2.sub hzu_L2).integrable_norm_pow (by norm_num)
    have hv_sq : Integrable (fun ω ↦ ‖wv ω - zv ω‖ ^ 2) P :=
      (hwv_L2.sub hzv_L2).integrable_norm_pow (by norm_num)
    have hpt : ∀ ω : Ω, ‖(wu ω - zu ω) - (wv ω - zv ω)‖ ^ 2 ≤
        2 * (‖wu ω - zu ω‖ ^ 2 + ‖wv ω - zv ω‖ ^ 2) := fun ω ↦ by
      have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (wu ω - zu ω) (wv ω - zv ω)) 2
      linarith [sq_nonneg (‖wu ω - zu ω‖ - ‖wv ω - zv ω‖)]
    have hm := integral_mono (((hwu_L2.sub hzu_L2).sub (hwv_L2.sub hzv_L2)).integrable_norm_pow
      (by norm_num)) ((hu_sq.add hv_sq).const_mul 2) hpt
    have hsum := integral_add (f := fun ω ↦ ‖wu ω - zu ω‖ ^ 2) (g := fun ω ↦ ‖wv ω - zv ω‖ ^ 2)
      hu_sq hv_sq
    have hmul := integral_const_mul (2 : ℝ) (fun ω ↦ ‖wu ω - zu ω‖ ^ 2 + ‖wv ω - zv ω‖ ^ 2) (μ := P)
    change ∫ ω, ‖(wu ω - zu ω) - (wv ω - zv ω)‖ ^ 2 ∂P ≤
      ∫ ω, 2 * (‖wu ω - zu ω‖ ^ 2 + ‖wv ω - zv ω‖ ^ 2) ∂P at hm
    linarith
  have hloc_u := approx_sub_ideal_sq_integral_le hF0 hα hρ0 hρ1 hB hOrac hSW u
  have hloc_v := approx_sub_ideal_sq_integral_le hF0 hα hρ0 hρ1 hB hOrac hSW v
  have huv_bnd : (ρ / 8) * ‖u - v‖ ^ 2 ≤
      (ρ / 4) * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_sum u v xstar)
      (by positivity : 0 ≤ ρ / 8)
    linarith
  have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
  have hc_loc : 2 * (1 + 8 / ρ) * (ρ / (8 * ((B : ℝ) + 1))) ^ 2 =
      ρ * (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2) := by
    field_simp [hρ0.ne', hB1_pos.ne']; ring
  obtain ⟨_, _, hterm_uv, hterm_s⟩ := approx_rho_denom_bounds hB hρ0 hρ1
  have h1 := mul_le_mul_of_nonneg_left hz_int (by positivity : 0 ≤ 1 + ρ / 8)
  have h2 : (1 + 8 / ρ) * ∫ ω, ‖(wu ω - zu ω) - (wv ω - zv ω)‖ ^ 2 ∂P ≤
      (ρ * (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2)) *
        (2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 + 16 * α ^ 2 * σ ^ 2) := by
    calc (1 + 8 / ρ) * ∫ ω, ‖(wu ω - zu ω) - (wv ω - zv ω)‖ ^ 2 ∂P
        ≤ (1 + 8 / ρ) * (2 * ((ρ / (8 * ((B : ℝ) + 1))) ^ 2 *
            (2 * ‖u - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2 +
              (2 * ‖v - xstar‖ ^ 2 + 8 * α ^ 2 * σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left (herr_int.trans
              (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)) (by positivity)
      _ = (2 * (1 + 8 / ρ) * (ρ / (8 * ((B : ℝ) + 1))) ^ 2) *
            (2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 + 16 * α ^ 2 * σ ^ 2) := by ring
      _ = (ρ * (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2)) *
            (2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 + 16 * α ^ 2 * σ ^ 2) := by rw [hc_loc]
  have h12 : ∫ ω, ‖wu ω - wv ω‖ ^ 2 ∂P ≤ (1 + ρ / 8) * ‖u - v‖ ^ 2 +
      (ρ * (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2)) *
        (2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 + 16 * α ^ 2 * σ ^ 2) := by linarith
  have halg : (1 + ρ / 8) * ‖u - v‖ ^ 2 +
      (ρ * (1 + ρ / 8) / (4 * ((B : ℝ) + 1) ^ 2)) *
        (2 * ‖u - xstar‖ ^ 2 + 2 * ‖v - xstar‖ ^ 2 + 16 * α ^ 2 * σ ^ 2) =
      ‖u - v‖ ^ 2 + (ρ / 8) * ‖u - v‖ ^ 2 +
        ρ * ((1 + ρ / 8) / (2 * ((B : ℝ) + 1) ^ 2)) * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) +
        ρ * (4 * (1 + ρ / 8) / ((B : ℝ) + 1) ^ 2) * (α ^ 2 * σ ^ 2) := by
    field_simp [hB1_pos.ne']; ring
  rw [halg] at h12
  have huv2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm_uv hρ0.le)
    (by positivity : 0 ≤ ‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm_s hρ0.le)
    (mul_nonneg (sq_nonneg α) (sq_nonneg σ))
  have hs_eq : ρ * (6 / ((B : ℝ) + 1)) * (α ^ 2 * σ ^ 2) =
      ρ * (6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) := by ring
  have hcomb : ρ * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2 + 6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) =
      (ρ / 4) * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) +
        ρ * (3 / 4) * (‖u - xstar‖ ^ 2 + ‖v - xstar‖ ^ 2) +
        ρ * (6 * α ^ 2 * σ ^ 2 / ((B : ℝ) + 1)) := by ring
  change ∫ ω, ‖wu ω - wv ω‖ ^ 2 ∂P ≤ _
  linarith

/-- Verification of `IsGenRandomOperatorCond` for the approximate resolvent subroutine
`approxResolvent`. -/
theorem approxResolvent_satisfies_cond {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → Ξ} {F_oracle : Ξ → H → H} {F : H → H} {σ L α : ℝ} {xstar : H}
    {N_outer : ℕ} {B : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hF0 : F xstar = 0) (hα : α = 1 / (2 * L))
    (hB : ∀ k < N_outer, 1 ≤ B k) (hρ : ∀ k < N_outer, 0 < ρ k ∧ ρ k ≤ 1)
    (hOrac : ∀ k < N_outer, ∀ j < B k, IsStochasticOracle P (ξ k j) F_oracle F σ)
    (hSW : ∀ k < N_outer, ∀ j < B k, IsSamplewiseMonotoneLipschitz P (ξ k j) F_oracle L)
    (hInd : ProbabilityTheory.iIndepFun
      (fun p : (k' : Fin N_outer) × Fin (B k') ↦ ξ p.1 p.2) P) :
    IsGenRandomOperatorCond P
      (fun k ↦ TauCeti.Probability.blockSigma
        (fun p : (k' : ℕ) × Fin (B k') ↦ ξ p.1 p.2) {p | p.1 = k})
      N_outer
      (fun k ω u ↦ approxResolvent F_oracle (fun j ↦ ξ k j ω) (B k) (ρ k) α u)
      (MonotoneOperator.resolvent (MonotoneOperator.ofFun F) α)
      xstar ρ (fun k ↦ 6 * α ^ 2 * σ ^ 2 / ((B k : ℝ) + 1)) := by
  let Z : (k' : ℕ) × Fin (B k') → Ω → Ξ := fun p ↦ ξ p.1 p.2
  let Zfin : (k' : Fin N_outer) × Fin (B k') → Ω → Ξ := fun p ↦ ξ p.1 p.2
  have hZfin_meas : ∀ p, Measurable (Zfin p) := fun p ↦ (hOrac p.1.1 p.1.2 p.2.1 p.2.2).meas_ξ
  have hm_eq : ∀ k : Fin N_outer,
      TauCeti.Probability.blockSigma Z {p | p.1 = k} =
        TauCeti.Probability.blockSigma Zfin {p | p.1 = k} := fun k ↦ by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.Probability.blockSigma_le_iff]
      rintro ⟨k', j⟩ (rfl : k' = (k : ℕ))
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Zfin) (i := ⟨k, j⟩) rfl
    · rw [TauCeti.Probability.blockSigma_le_iff]
      rintro ⟨k', j⟩ (rfl : k' = k)
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := ⟨(k' : ℕ), j⟩) rfl
  refine
    { hm_le := fun k hk ↦ TauCeti.Probability.blockSigma_le_iff.mpr fun ⟨k', j⟩ hp ↦ by
        change k' = (k : ℕ) at hp; subst hp; exact (hOrac k' hk j.1 j.2).meas_ξ
      indep := by
        have hind_fin := iIndep_blockSigma_of_pairwise_disjoint hInd hZfin_meas
          (S := fun k : Fin N_outer ↦ {p : (k' : Fin N_outer) × Fin (B k') | p.1 = k})
          fun a b hab ↦ Set.disjoint_left.mpr fun p ha hb ↦ hab (ha.symm.trans hb)
        convert hind_fin using 2 with k; exact hm_eq k
      jointly_meas := fun k hk ↦
        measurable_approxResolvent (hOrac k hk 0 (hB k hk)).jointly_meas fun j hj ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := ⟨k, ⟨j, hj⟩⟩) rfl
      memLp_map := fun k hk u ↦ memLp_approxResolvent hα (hOrac k hk) (hSW k hk) u
      rho_nonneg := fun k hk ↦ (hρ k hk).1.le
      sigmaSq_nonneg := fun _ _ ↦ by positivity
      bias_le := fun k hk u v ↦
        approxResolvent_bias_le hF0 hα (hρ k hk).1 (hρ k hk).2 (hB k hk) (hOrac k hk) (hSW k hk)
          (hInd.precomp (g := fun j : Fin (B k) ↦ ⟨⟨k, hk⟩, j⟩)
            fun _ _ h ↦ by simpa using h) u v
      stab_le := fun k hk u v ↦
        approxResolvent_stab_le hF0 hα (hρ k hk).1 (hρ k hk).2 (hB k hk)
          (hOrac k hk) (hSW k hk) u v }

/-- Reciprocal logarithm sum bound:
$\sum_{j=0}^{B-1} \frac{1}{\log(j + 2)} \le \frac{3 (B + 1)}{\log(B + 1)}$ for all `B ≥ 1`. -/
theorem sum_inv_log_add_two_le {B : ℕ} (hB : 1 ≤ B) :
    ∑ j ∈ Finset.range B, (Real.log ((j : ℝ) + 2))⁻¹ ≤
      3 * ((B : ℝ) + 1) / Real.log ((B : ℝ) + 1) := by
  have hlog_B1_pos : 0 < Real.log ((B : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < B + 1))
  by_cases hB3 : B ≤ 3
  · have hle : ∀ j ∈ Finset.range B,
        (Real.log ((j : ℝ) + 2))⁻¹ ≤ 2 / Real.log ((B : ℝ) + 1) := fun j _ ↦ by
      have hj_le : (B : ℝ) + 1 ≤ ((j : ℝ) + 2) ^ 2 := by
        have : (B : ℝ) + 1 ≤ 4 := by exact_mod_cast (by omega : B + 1 ≤ 4)
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hlog_le : Real.log ((B : ℝ) + 1) ≤ 2 * Real.log ((j : ℝ) + 2) := by
        have := Real.log_le_log (by positivity) hj_le; rwa [Real.log_pow, Nat.cast_ofNat] at this
      rw [← one_div, div_le_div_iff₀ (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        hlog_B1_pos]
      linarith
    calc ∑ j ∈ Finset.range B, (Real.log ((j : ℝ) + 2))⁻¹
        ≤ (B : ℝ) * (2 / Real.log ((B : ℝ) + 1)) := by
          simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hle
      _ ≤ 3 * ((B : ℝ) + 1) / Real.log ((B : ℝ) + 1) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hlog_B1_pos]; linarith
  · have hB4 : 4 ≤ B := by omega
    let x : ℝ := Real.sqrt ((B : ℝ) + 1)
    have hx_sq : x ^ 2 = (B : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hx_gt2 : 2 < x := by
      have : (4 : ℝ) < (B : ℝ) + 1 := by exact_mod_cast (by omega : 4 < B + 1)
      nlinarith [Real.sqrt_nonneg ((B : ℝ) + 1)]
    have hx_pos : 0 < x := by linarith
    have hlog_x_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog_B1_eq : Real.log ((B : ℝ) + 1) = 2 * Real.log x := by
      rw [← hx_sq, Real.log_pow]; norm_num
    let s1 : Finset ℕ := (Finset.range B).filter (fun j ↦ x ≤ (j : ℝ) + 2)
    let s2 : Finset ℕ := (Finset.range B).filter (fun j ↦ (j : ℝ) + 2 < x)
    have hsplit : ∑ j ∈ Finset.range B, (Real.log ((j : ℝ) + 2))⁻¹ =
        ∑ j ∈ s1, (Real.log ((j : ℝ) + 2))⁻¹ + ∑ j ∈ s2, (Real.log ((j : ℝ) + 2))⁻¹ := by
      simpa only [s1, s2, not_le] using (Finset.sum_filter_add_sum_filter_not (Finset.range B)
        (fun j ↦ x ≤ (j : ℝ) + 2) (fun j ↦ (Real.log ((j : ℝ) + 2))⁻¹)).symm
    have hs1_sum : ∑ j ∈ s1, (Real.log ((j : ℝ) + 2))⁻¹ ≤ (2 * x ^ 2 - 2) / (2 * Real.log x) := by
      have hle : ∀ j ∈ s1, (Real.log ((j : ℝ) + 2))⁻¹ ≤ 2 / Real.log ((B : ℝ) + 1) := fun j hj ↦ by
        have h1 := inv_anti₀ hlog_x_pos (Real.log_le_log hx_pos (Finset.mem_filter.mp hj).2)
        rw [hlog_B1_eq]
        simpa only [one_div, div_eq_mul_inv] using h1.trans_eq (by field_simp [hlog_x_pos.ne'])
      calc ∑ j ∈ s1, (Real.log ((j : ℝ) + 2))⁻¹
          ≤ (s1.card : ℝ) * (2 / Real.log ((B : ℝ) + 1)) := by
            simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hle
        _ ≤ (B : ℝ) * (2 / Real.log ((B : ℝ) + 1)) := by
            gcongr
            exact_mod_cast (Finset.card_filter_le (Finset.range B) _).trans_eq (Finset.card_range B)
        _ = (2 * x ^ 2 - 2) / (2 * Real.log x) := by
            have hBx : (B : ℝ) = x ^ 2 - 1 := by linarith [hx_sq]
            rw [hlog_B1_eq, hBx]; ring
    have hs2_card : (s2.card : ℝ) ≤ x - 1 := by
      let m : ℕ := Nat.ceil (x - 2)
      have hsub : s2 ⊆ Finset.range m := fun j hj ↦ Finset.mem_range.mpr <|
        Nat.lt_of_not_ge fun hjm ↦ by
          have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjm
          linarith [(Finset.mem_filter.mp hj).2, Nat.le_ceil (x - 2)]
      have hcard_m : (s2.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range m)
      exact hcard_m.trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ x - 2 by linarith)])
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogx_bound : Real.log x ≤ x / 4 - 1 + 2 * Real.log 2 := by
      have hdiv := Real.log_le_sub_one_of_pos (show 0 < x / 4 by positivity)
      have hlog4 : Real.log (x / 4) = Real.log x - 2 * Real.log 2 := by
        rw [Real.log_div hx_pos.ne' (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have hs2_alg : 2 * (x - 1) * Real.log x ≤ (x ^ 2 + 2) * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_left hlogx_bound (by linarith : 0 ≤ 2 * (x - 1))
      have hcmp := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) ≤ Real.log 2)
        (by nlinarith : 0 ≤ x ^ 2 - 4 * x + 6)
      have hpos_p : 0 ≤ 0.19 * x ^ 2 - 0.26 * x + 2.14 := by nlinarith [sq_nonneg (x - 13 / 19)]
      linarith
    have hs2_sum : ∑ j ∈ s2, (Real.log ((j : ℝ) + 2))⁻¹ ≤ (x ^ 2 + 2) / (2 * Real.log x) := by
      have hle : ∀ j ∈ s2, (Real.log ((j : ℝ) + 2))⁻¹ ≤ (Real.log 2)⁻¹ := fun j _ ↦
        inv_anti₀ hlog2_pos
          (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      have hsum1 : ∑ j ∈ s2, (Real.log ((j : ℝ) + 2))⁻¹ ≤ (s2.card : ℝ) / Real.log 2 :=
        (Finset.sum_le_sum hle).trans_eq (by simp [div_eq_mul_inv])
      have hsum2 := div_le_div_of_nonneg_right hs2_card hlog2_pos.le
      have hsum3 : (x - 1) / Real.log 2 ≤ (x ^ 2 + 2) / (2 * Real.log x) := by
        rw [div_le_div_iff₀ hlog2_pos (by positivity)]; linarith
      exact hsum1.trans (hsum2.trans hsum3)
    rw [hsplit]
    calc ∑ j ∈ s1, (Real.log ((j : ℝ) + 2))⁻¹ + ∑ j ∈ s2, (Real.log ((j : ℝ) + 2))⁻¹
        ≤ (2 * x ^ 2 - 2) / (2 * Real.log x) + (x ^ 2 + 2) / (2 * Real.log x) :=
            add_le_add hs1_sum hs2_sum
      _ = 3 * x ^ 2 / (2 * Real.log x) := by ring
      _ = 3 * ((B : ℝ) + 1) / Real.log ((B : ℝ) + 1) := by rw [hx_sq, hlog_B1_eq]

/-- Oracle evaluation complexity bound for one call to `approxResolvent`: for `1 ≤ B` and
`0 < ρ ≤ 1`,
`(approxResolventOracleCalls B ρ : ℝ) ≤ 2 * B + 3 * (B + 1) * log(16 / ρ) / log(B + 1)`. -/
theorem approxResolventOracleCalls_le {B : ℕ} (hB : 1 ≤ B) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (approxResolventOracleCalls B ρ : ℝ) ≤
      2 * (B : ℝ) + 3 * ((B : ℝ) + 1) * Real.log (16 / ρ) / Real.log ((B : ℝ) + 1) := by
  have hlog_num_nn : 0 ≤ Real.log (16 / ρ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  rw [approxResolventOracleCalls_def, Nat.cast_sum]
  have hterm : ∀ j ∈ Finset.range B,
      ((innerLoopCount ρ j + 1 : ℕ) : ℝ) ≤ 2 + Real.log (16 / ρ) * (Real.log ((j : ℝ) + 2))⁻¹ := by
    intro j _
    have hlog_den_pos : 0 < Real.log ((j : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg hlog_num_nn hlog_den_pos.le : 0 ≤ Real.log (16 / ρ) / Real.log ((j : ℝ) + 2))
    push_cast; rw [innerLoopCount_def, div_eq_mul_inv] at *; linarith
  calc ∑ j ∈ Finset.range B, ((innerLoopCount ρ j + 1 : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.range B, (2 + Real.log (16 / ρ) * (Real.log ((j : ℝ) + 2))⁻¹) :=
          Finset.sum_le_sum hterm
    _ = 2 * (B : ℝ) + Real.log (16 / ρ) * ∑ j ∈ Finset.range B, (Real.log ((j : ℝ) + 2))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]; ring
    _ ≤ 2 * (B : ℝ) + Real.log (16 / ρ) * (3 * ((B : ℝ) + 1) / Real.log ((B : ℝ) + 1)) := by
          gcongr; exact sum_inv_log_add_two_le hB
    _ = 2 * (B : ℝ) + 3 * ((B : ℝ) + 1) * Real.log (16 / ρ) / Real.log ((B : ℝ) + 1) := by ring

end ApproxBounds

end ApproxResolvent

end Papers.arxiv_2609_36033
