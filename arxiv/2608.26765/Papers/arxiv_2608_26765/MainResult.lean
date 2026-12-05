module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26765.LocalHigherMoments
public import Papers.arxiv_2608_26765.LocalSecondMoment
public import Papers.arxiv_2608_26765.SharpSecondMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Joint Stationary-Bias Expansion and Canonical Source Decomposition

This module assembles the main theorem and corollaries of `arXiv:2608.26765v1` unconditionally
under standard Lean axioms:

* `biasRemainder`, `abs_biasRemainder_le_remScale`, `main_stationary_bias_expansion`: Section 4
  Theorem `\label{thm:main}` and
  Appendix H, establishing the uniform joint expansion
  $b_{\gamma,N,H} = -\frac{\tau\sigma^2}{4a^2}\frac{\gamma}{N} + B_{20}^{\mathrm{SCAF}}(H)\gamma^2
  + R_{\gamma,N,H}$ with $|R_{\gamma,N,H}| \le C_H(\gamma^2/N + \gamma^3)$.
* `normalizedBiasResidual`, `normalizedBiasResidual_sub_B20SCAF_le`,
  `normalizedBiasResidual_tendsto`: Equation `\label{eq:normalized-remainder}` and Appendix I
  Corollary `\label{cor:joint-limit}` along arbitrary joint sequences
  $\gamma_k \to 0$, $N_k \to \infty$ with no relative-rate condition, plus Proposition
  `\label{prop:uniformity}` (`uniform_smallStep_bias_expansion`).
* `main_bias_source_decomposition`: Appendix H Corollary `\label{cor:decomp}` connecting the exact
  local-noise and control-second-moment contributions in $\bar U_h$ to
  $B_{20}^{\mathrm{local}}(H) + B_{20}^{\mathrm{ctrl}}(H) = B_{20}^{\mathrm{SCAF}}(H)$.

## Source correspondence

* `sections/04_main_result.tex`: Theorem `\label{thm:main}`, Equations
  `\label{eq:main-expansion}`--`\label{eq:normalized-remainder}`.
* `sections/05_mechanism.tex`: source split `\label{eq:Blocal-main}`--`\label{eq:Bsum-main}`.
* `appendix/H_main_proof.tex`: Assembly proof and Corollary `\label{cor:decomp}`.
* `appendix/I_uniformity_and_semantics.tex`: Proposition `\label{prop:uniformity}` and Corollary
  `\label{cor:joint-limit}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section Helpers

private lemma sum_fin_cast (n : ℕ) :
    ∑ h : Fin n, (h.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_fin_cast_sq (n : ℕ) :
    ∑ h : Fin n, (h.1 : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

end Helpers

section MainExpansion

/-- Stationary-bias remainder $R_{\gamma, N, H}$ after subtracting the leading
$-\frac{\tau\sigma^2}{4a^2}\frac{\gamma}{N}$ and client-independent $B_{20}^{\mathrm{SCAF}}(H)
\gamma^2$ bias layers. -/
def biasRemainder (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) : ℝ :=
  stationaryBias obj noise N H γ -
    (-(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)) +
      B20SCAF obj noise H * γ ^ 2)

/-- Unfolding equation for `biasRemainder`. -/
theorem biasRemainder_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    biasRemainder obj noise N H γ =
      stationaryBias obj noise N H γ -
        (-(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)) +
          B20SCAF obj noise H * γ ^ 2) := by
  rfl

/-- Exact two-layer decomposition of `stationaryBias`. -/
theorem stationaryBias_eq_add_biasRemainder (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    stationaryBias obj noise N H γ =
      -(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)) +
        B20SCAF obj noise H * γ ^ 2 + biasRemainder obj noise N H γ := by
  rw [biasRemainder_def]
  ring

/-- Uniform joint remainder bound under the explicit common step-size threshold `gammaCoarse obj
H`. -/
theorem abs_biasRemainder_le_remScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |biasRemainder obj noise N H γ| ≤ C * remScale γ N := by
  obtain ⟨C_tay, hCtay0, hCtay⟩ := sum_avg_local_grad_taylor_rem_le obj noise hH
  obtain ⟨C_m, hCm0, hCm⟩ := sum_localMean_sub_le obj noise hH
  obtain ⟨C_M2, hCM20, hCM2⟩ := stationaryMoment_two_expansion obj noise hH
  obtain ⟨C_U, hCU0, hCU⟩ := localSecondMomentDiff_expansion obj noise hH
  have ha : 0 < obj.a := obj.a_pos
  have hH_pos : 0 < H := by omega
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.mpr hH_pos
  let C_num : ℝ :=
    C_tay + obj.a * C_m + (|obj.τ| / 2) * (H : ℝ) * C_M2 + (|obj.τ| / 2) * (H : ℝ) * C_U
  refine ⟨C_num / (obj.a * (H : ℝ)), by dsimp only [C_num]; positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hγ_stat : γ ≤ gammaStationary obj H := hγ.trans (gammaCoarse_le_gammaStationary obj H)
  let ν := stationaryRoundLaw obj noise N H γ
  let R_tay : ℝ := ∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
    ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
      obj.a * localIter obj γ p.1 p.2 c h.1 -
      (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν
  have hsplit_hc : ∀ (h : Fin H) (c : Fin N),
      ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
          obj.a * localIter obj γ p.1 p.2 c h.1 -
          (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν =
        ∫ p, deriv obj.f (localIter obj γ p.1 p.2 c h.1) ∂ν -
          obj.a * ∫ p, localIter obj γ p.1 p.2 c h.1 ∂ν -
          (obj.τ / 2) * ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 2 ∂ν := fun h c ↦ by
    have h1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        deriv obj.f (localIter obj γ p.1 p.2 c h.1)) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (obj.continuous_deriv.comp (continuous_localIter obj γ c h.1))
    have h2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        obj.a * localIter obj γ p.1 p.2 c h.1) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        (continuous_localIter obj γ c h.1)).const_mul obj.a
    have h3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ν :=
      (integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((continuous_localIter obj γ c h.1).pow 2)).const_mul (obj.τ / 2)
    have h12 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
          obj.a * localIter obj γ p.1 p.2 c h.1) ν := h1.sub h2
    rw [integral_sub h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul]
  have hU_sum_eq : ∀ h : Fin H,
      (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 2 ∂ν =
        stationaryMoment obj noise N H γ 2 + localSecondMomentDiff obj noise N H γ h.1 :=
    fun h ↦ by
      rw [localSecondMomentDiff_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN0.ne']
      ring
  have hR_tay : R_tay =
      -(obj.a * ∑ h : Fin H, localMean obj noise N H γ h.1 +
        (obj.τ / 2) * ((H : ℝ) * stationaryMoment obj noise N H γ 2 +
          ∑ h : Fin H, localSecondMomentDiff obj noise N H γ h.1)) := by
    have hstep : ∀ h : Fin H,
        (N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
                obj.a * localIter obj γ p.1 p.2 c h.1 -
                (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν =
          ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, deriv obj.f (localIter obj γ p.1 p.2 c h.1) ∂ν) -
            obj.a * localMean obj noise N H γ h.1 -
            (obj.τ / 2) * (stationaryMoment obj noise N H γ 2 +
              localSecondMomentDiff obj noise N H γ h.1) := fun h ↦ by
      simp_rw [hsplit_hc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [mul_sub, mul_sub, localMean_def, ← hU_sum_eq h]
      ring
    dsimp only [R_tay]
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hbal :
        (∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, deriv obj.f (localIter obj γ p.1 p.2 c h.1) ∂ν) = 0 :=
      stationary_mean_balance_stationaryLaw obj noise hN hH hγ0 hγ_stat
    rw [hbal, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring
  have hU_coeff :
      (obj.τ / 2) * (γ ^ 2 * noise.σ ^ 2 *
          ∑ h : Fin H, ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ))) =
        -(obj.a * (H : ℝ) * (B20SCAF obj noise H * γ ^ 2)) := by
    have hsum_h : ∑ h : Fin H, ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)) =
        ((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / 6 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_fin_cast, sum_fin_cast_sq]
      field_simp [hH0.ne']
      ring
    rw [hsum_h, B20SCAF_def]
    field_simp [ha.ne', hH0.ne']
    ring
  have hM2_coeff :
      (obj.τ / 2) * (H : ℝ) * (noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))) =
        -(obj.a * (H : ℝ) *
          (-(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)))) := by
    field_simp [ha.ne', hH0.ne', hN0.ne']
    ring
  have hrem_id :
      obj.a * (H : ℝ) * biasRemainder obj noise N H γ =
        -R_tay +
          obj.a * ((H : ℝ) * stationaryBias obj noise N H γ -
            ∑ h : Fin H, localMean obj noise N H γ h.1) -
          (obj.τ / 2) * (H : ℝ) * (stationaryMoment obj noise N H γ 2 -
            noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))) -
          (obj.τ / 2) * ∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
            γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ))) := by
    have hU_sum :
        (obj.τ / 2) * ∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
            γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ))) =
          (obj.τ / 2) * ∑ h : Fin H, localSecondMomentDiff obj noise N H γ h.1 -
            (obj.τ / 2) * (γ ^ 2 * noise.σ ^ 2 *
              ∑ h : Fin H, ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ))) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    have hU_coeff' : obj.a * (H : ℝ) * (B20SCAF obj noise H * γ ^ 2) =
        -((obj.τ / 2) * (γ ^ 2 * noise.σ ^ 2 *
          ∑ h : Fin H, ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))) := by
      linarith [hU_coeff]
    have hM2_coeff' : obj.a * (H : ℝ) *
          (-(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ))) =
        -((obj.τ / 2) * (H : ℝ) * (noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ)))) := by
      linarith [hM2_coeff]
    rw [biasRemainder_def, mul_sub, mul_add, hU_sum, hU_coeff', hM2_coeff', hR_tay]
    ring
  have h1 : |-R_tay| ≤ C_tay * remScale γ N := by
    rw [abs_neg]
    exact hCtay hN hγ0 hγ
  have h2 : |obj.a * ((H : ℝ) * stationaryBias obj noise N H γ -
        ∑ h : Fin H, localMean obj noise N H γ h.1)| ≤
      obj.a * C_m * remScale γ N := by
    rw [abs_mul, abs_of_pos ha, abs_sub_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCm hN hγ0 hγ) ha.le
  have h3 : |(obj.τ / 2) * (H : ℝ) * (stationaryMoment obj noise N H γ 2 -
        noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ)))| ≤
      (|obj.τ| / 2) * (H : ℝ) * C_M2 * remScale γ N := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hH0]
    exact (mul_le_mul_of_nonneg_left (hCM2 hN hγ0 hγ) (by positivity)).trans_eq (by ring)
  have h4 : |(obj.τ / 2) * ∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
        γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))| ≤
      (|obj.τ| / 2) * (H : ℝ) * C_U * remScale γ N := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_le :
        |∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
            γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))| ≤
          (H : ℝ) * (C_U * remScale γ N) := by
      calc |∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
              γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))|
          ≤ ∑ h : Fin H, |localSecondMomentDiff obj noise N H γ h.1 -
              γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _h : Fin H, (C_U * remScale γ N) :=
            Finset.sum_le_sum fun h _ ↦ hCU hN hγ0 hγ h.2.le
        _ = (H : ℝ) * (C_U * remScale γ N) := by simp
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  have htot : obj.a * (H : ℝ) * |biasRemainder obj noise N H γ| ≤ C_num * remScale γ N := by
    rw [← abs_of_pos (mul_pos ha hH0), ← abs_mul, hrem_id]
    have htri : |-R_tay + obj.a * ((H : ℝ) * stationaryBias obj noise N H γ -
            ∑ h : Fin H, localMean obj noise N H γ h.1) -
          (obj.τ / 2) * (H : ℝ) * (stationaryMoment obj noise N H γ 2 -
            noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ))) -
          (obj.τ / 2) * ∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
            γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))| ≤
        |-R_tay| +
          |obj.a * ((H : ℝ) * stationaryBias obj noise N H γ -
            ∑ h : Fin H, localMean obj noise N H γ h.1)| +
          |(obj.τ / 2) * (H : ℝ) * (stationaryMoment obj noise N H γ 2 -
            noise.σ ^ 2 / (2 * obj.a) * (γ / (N : ℝ)))| +
          |(obj.τ / 2) * ∑ h : Fin H, (localSecondMomentDiff obj noise N H γ h.1 -
            γ ^ 2 * noise.σ ^ 2 * ((h.1 : ℝ) + (h.1 : ℝ) ^ 2 / (H : ℝ)))| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    dsimp only [C_num]
    linarith
  refine le_of_mul_le_mul_left (htot.trans_eq ?_) (mul_pos ha hH0)
  field_simp [ha.ne', hH0.ne']

/-- Uniform joint stationary-bias expansion (`\label{thm:main}`, Equations
`\label{eq:main-expansion}` and `\label{eq:main-remainder}`, Proposition `\label{prop:uniformity}`):
for fixed $H \ge 2$ there exist $\gamma_{0, H} > 0$ and $C_H \ge 0$, independent of $N$ and
$\gamma$, such that for all $N \ge 2$ and $0 < \gamma \le \gamma_{0, H}$,
$b_{\gamma,N,H} = -\frac{\tau\sigma^2}{4a^2}\frac{\gamma}{N} -
\frac{\tau\sigma^2}{12a}\frac{(H-1)(5H-1)}{H}\gamma^2 + R_{\gamma,N,H}$ with
$|R_{\gamma,N,H}| \le C_H\bigl(\frac{\gamma^2}{N} + \gamma^3\bigr)$. -/
theorem main_stationary_bias_expansion (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
      stationaryBias obj noise N H γ =
        -(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)) -
          (obj.τ * noise.σ ^ 2) / (12 * obj.a) *
            (((H : ℝ) - 1) * (5 * (H : ℝ) - 1) / (H : ℝ)) * γ ^ 2 +
          biasRemainder obj noise N H γ ∧
      |biasRemainder obj noise N H γ| ≤ C * (γ ^ 2 / (N : ℝ) + γ ^ 3) := by
  obtain ⟨C, hC0, hC⟩ := abs_biasRemainder_le_remScale obj noise hH
  refine ⟨gammaCoarse obj H, gammaCoarse_pos obj (by omega), C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [stationaryBias_eq_add_biasRemainder, B20SCAF_def]
    ring
  · simpa only [remScale_def] using hC hN hγ0 hγ

/-- Uniform remainder bound stated directly on the bivariate scale `remScale` and threshold
`gammaCoarse obj H` (Proposition `\label{prop:uniformity}`). -/
theorem uniform_smallStep_bias_expansion (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    0 < gammaCoarse obj H ∧
      ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
        |biasRemainder obj noise N H γ| ≤ C * remScale γ N :=
  ⟨gammaCoarse_pos obj (by omega), abs_biasRemainder_le_remScale obj noise hH⟩

/-- Normalized residual after subtracting the known $\gamma / N$ layer and dividing by $\gamma^2$:
$C_{\gamma,N,H} := \frac{b_{\gamma,N,H} + \frac{\tau\sigma^2}{4a^2}\frac{\gamma}{N}}{\gamma^2}$. -/
def normalizedBiasResidual (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : ℝ :=
  (stationaryBias obj noise N H γ +
      (obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ))) / γ ^ 2

/-- Unfolding equation for `normalizedBiasResidual`. -/
theorem normalizedBiasResidual_def (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) :
    normalizedBiasResidual obj noise N H γ =
      (stationaryBias obj noise N H γ +
          (obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ))) / γ ^ 2 := by
  rfl

/-- Normalized residual bound:
$\left|\frac{b_{\gamma,N,H} + \frac{\tau\sigma^2}{4a^2}\frac{\gamma}{N}}{\gamma^2} -
B_{20}^{\mathrm{SCAF}}(H)\right| \le C_H\bigl(\frac{1}{N} + \gamma\bigr)$ uniformly for
$N \ge 2$ and $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem normalizedBiasResidual_sub_B20SCAF_le_of_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |normalizedBiasResidual obj noise N H γ - B20SCAF obj noise H| ≤
        C * ((1 : ℝ) / (N : ℝ) + γ) := by
  obtain ⟨C, hC0, hC⟩ := abs_biasRemainder_le_remScale obj noise hH
  refine ⟨C, hC0, fun N hN γ hγ0 hγ ↦ ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hid :
      normalizedBiasResidual obj noise N H γ - B20SCAF obj noise H =
        biasRemainder obj noise N H γ / γ ^ 2 := by
    rw [normalizedBiasResidual_def, biasRemainder_def]
    field_simp [hγ0.ne', hN0]
    ring
  have hscale : C * remScale γ N / γ ^ 2 = C * ((1 : ℝ) / (N : ℝ) + γ) := by
    rw [remScale_def]
    field_simp [hγ0.ne', hN0]
  rw [hid, abs_div, abs_of_pos hγ2, ← hscale]
  exact div_le_div_of_nonneg_right (hC hN hγ0 hγ) hγ2.le

/-- Existential small-step version of Equation `\label{eq:normalized-remainder}`. -/
theorem normalizedBiasResidual_sub_B20SCAF_le (obj : SmoothObjective)
    (noise : BoundedNoiseLaw) {H : ℕ} (hH : 2 ≤ H) :
    ∃ γ₀ > 0, ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ γ₀ →
      |normalizedBiasResidual obj noise N H γ - B20SCAF obj noise H| ≤
        C * ((1 : ℝ) / (N : ℝ) + γ) :=
  ⟨gammaCoarse obj H, gammaCoarse_pos obj (by omega),
    normalizedBiasResidual_sub_B20SCAF_le_of_le obj noise hH⟩

/-- Joint-limit characterization of the client-independent second-order coefficient: for any
sequences $\gamma_k \to 0$ with
$\gamma_k > 0$ eventually and integers $N_k \to \infty$, with fixed $H \ge 2$ and no relative-rate
condition, the normalized residual converges to $B_{20}^{\mathrm{SCAF}}(H)$. -/
theorem normalizedBiasResidual_tendsto (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) (γ : ℕ → ℝ) (N : ℕ → ℕ)
    (hγ_pos : ∀ᶠ k in atTop, 0 < γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0))
    (hN_lim : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ normalizedBiasResidual obj noise (N k) H (γ k))
      atTop (𝓝 (B20SCAF obj noise H)) := by
  obtain ⟨C, hC0, hC⟩ := normalizedBiasResidual_sub_B20SCAF_le_of_le obj noise hH
  have hγ_coarse : ∀ᶠ k in atTop, γ k ≤ gammaCoarse obj H :=
    hγ_lim (Iic_mem_nhds (gammaCoarse_pos obj (by omega)))
  have hN_ge : ∀ᶠ k in atTop, 2 ≤ N k := hN_lim.eventually_ge_atTop 2
  have hbound : ∀ᶠ k in atTop,
      |normalizedBiasResidual obj noise (N k) H (γ k) - B20SCAF obj noise H| ≤
        C * ((1 : ℝ) / (N k : ℝ) + γ k) := by
    filter_upwards [hγ_pos, hγ_coarse, hN_ge] with k hk_pos hk_le hk_N
    exact hC hk_N hk_pos hk_le
  have hN_real : Tendsto (fun k ↦ (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN_lim
  have hinv_N : Tendsto (fun k ↦ (1 : ℝ) / (N k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_real
  have hlim_rhs : Tendsto (fun k ↦ C * ((1 : ℝ) / (N k : ℝ) + γ k)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (hinv_N.add hγ_lim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun k ↦ abs_nonneg _) hbound hlim_rhs

end MainExpansion

section SourceDecomposition

/-- Canonical source-wise decomposition induced by the exact square identity `\label{eq:D2-exact}`
and control second moment `\label{eq:QH-uniform}` (Appendix H Corollary `\label{cor:decomp}`):
the direct local-noise contribution $h \sigma^2$ yields `B20Local`, the persistent control
contribution $h^2 \frac{\sigma^2}{H}$ yields `B20Ctrl`, their sum equals `B20SCAF`, and the
stationary bias splits cleanly into leading $\gamma/N$, direct local-noise, control-moment, and
uniform $O_H(r_{\gamma,N})$ remainder parts. -/
theorem main_bias_source_decomposition (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    (-(obj.τ / (2 * obj.a * (H : ℝ))) * (noise.σ ^ 2 * ∑ h : Fin H, (h.1 : ℝ)) =
        B20Local obj noise H) ∧
      (-(obj.τ / (2 * obj.a * (H : ℝ))) *
          ((noise.σ ^ 2 / (H : ℝ)) * ∑ h : Fin H, (h.1 : ℝ) ^ 2) =
        B20Ctrl obj noise H) ∧
      (B20Local obj noise H + B20Ctrl obj noise H = B20SCAF obj noise H) ∧
      (∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
        |stationaryBias obj noise N H γ -
            (-(obj.τ * noise.σ ^ 2) / (4 * obj.a ^ 2) * (γ / (N : ℝ)) +
              (B20Local obj noise H + B20Ctrl obj noise H) * γ ^ 2)| ≤
          C * remScale γ N ∧
        |localSecondMomentDiff obj noise N H γ H -
            γ ^ 2 * ((H : ℝ) ^ 2 * stationaryControlMoment2 obj noise N H γ +
              (H : ℝ) * noise.σ ^ 2)| ≤
          C * remScale γ N) := by
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : obj.a ≠ 0 := obj.a_pos.ne'
  have hloc_id :
      -(obj.τ / (2 * obj.a * (H : ℝ))) * (noise.σ ^ 2 * ∑ h : Fin H, (h.1 : ℝ)) =
        B20Local obj noise H := by
    rw [sum_fin_cast, B20Local_def]
    field_simp [hH0, ha0]
    ring
  have hctrl_id :
      -(obj.τ / (2 * obj.a * (H : ℝ))) *
          ((noise.σ ^ 2 / (H : ℝ)) * ∑ h : Fin H, (h.1 : ℝ) ^ 2) =
        B20Ctrl obj noise H := by
    rw [sum_fin_cast_sq, B20Ctrl_def]
    field_simp [hH0, ha0]
    ring
  have hsum_id : B20Local obj noise H + B20Ctrl obj noise H = B20SCAF obj noise H :=
    (B20SCAF_eq_add obj noise (by omega)).symm
  obtain ⟨C₁, hC₁0, hC₁⟩ := abs_biasRemainder_le_remScale obj noise hH
  obtain ⟨C₂, hC₂0, hC₂⟩ := localSecondMomentDiff_sub_QH_le obj noise hH
  refine ⟨hloc_id, hctrl_id, hsum_id, max C₁ C₂, by positivity, fun N hN γ hγ0 hγ ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hsum_id]
    exact (hC₁ hN hγ0 hγ).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (remScale_nonneg hγ0.le N))
  · exact (hC₂ hN hγ0 hγ (le_refl H)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (remScale_nonneg hγ0.le N))

end SourceDecomposition

end Papers.arxiv_2608_26765
