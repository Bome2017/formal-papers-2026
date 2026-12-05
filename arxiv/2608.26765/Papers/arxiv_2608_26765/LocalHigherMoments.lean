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

public import Papers.arxiv_2608_26765.GlobalMoments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Higher Moments and $C^5$ Gradient Taylor Control

This module formalizes Appendix G (`appendix/G_local_higher_moments_taylor.tex`) of
`arXiv:2608.26765v1` unconditionally under standard Lean axioms, placing the local signed cubic
and fourth-moment gradient Taylor remainder terms inside the uniform bivariate remainder
$O_H(r_{\gamma,N})$ without requiring noise symmetry or the sharp second-moment expansion.
(The companion displacement fourth-moment bound `\label{lem:disp4}` is established as
`local_displacement_fourth_moment_le` in `MeanBootstrap.lean`.)

## Main declarations

* `avg_local_cube_moment_le_remScale`: uniform signed client-averaged local cubic moment bound
  $\left|\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^3]\right| \le C_H r_{\gamma,N}$
  for $h \le H$.
* `avg_local_fourth_moment_le_fourthScale`: uniform client-averaged local fourth moment bound
  $\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^4] \le C_H v_{\gamma,N}$ for $h \le H$.
* `sum_avg_local_grad_taylor_rem_le`: uniform $C^5$ gradient Taylor remainder control
  $\left|\sum_{h=0}^{H-1} \frac{1}{N}\sum_{c=1}^N
  \mathbb{E}\bigl[f'(\theta_{c,h}) - a \theta_{c,h} - \frac{\tau}{2}\theta_{c,h}^2\bigr]\right|
  \le C_H r_{\gamma,N}$.

## Source correspondence

* `appendix/G_local_higher_moments_taylor.tex`: Lemmas `\label{lem:disp4}` (via
  `local_displacement_fourth_moment_le` and `SmoothObjective.abs_rho5_le` for
  `\label{eq:grad-taylor}`), and `\label{lem:G7}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section LocalHigherMoments

private lemma pow_le_pow_of_le_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {a b : ℕ}
    (hab : a ≤ b) : γ ^ b ≤ γ ^ a := by
  calc γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    _ ≤ γ ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hγ0 hγ1) (pow_nonneg hγ0 a)
    _ = γ ^ a := mul_one _

/-- Uniform client-averaged signed local cubic moment bound:
$\left|\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^3]\right| \le C_H r_{\gamma,N}$ for all
$h \le H$, $N \ge 2$, and $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem avg_local_cube_moment_le_remScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        |(N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (localIter obj γ p.1 p.2 c h) ^ 3 ∂(stationaryRoundLaw obj noise N H γ)| ≤
          C * remScale γ N := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := abs_stationaryMoment_three_le_remScale obj noise hH
  obtain ⟨C_xδ, hCxδ0, hCxδ⟩ := abs_integral_fst_sq_mul_avgLocalDiff_le obj noise hH
  obtain ⟨C_xD, hCxD0, hCxD⟩ := avg_integral_abs_fst_mul_sq_localDiff_le obj noise hH
  obtain ⟨C_D2, hCD20, hCD2⟩ := local_displacement_second_moment_le obj noise hH
  obtain ⟨C_D4, hCD40, hCD4⟩ := local_displacement_fourth_moment_le obj noise hH
  refine ⟨C₃ + 3 * C_xδ + 3 * C_xD + (1 / 2 : ℝ) * (C_D2 + C_D4), by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN_pos : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ν := stationaryRoundLaw obj noise N H γ
  have havg_eq : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 3 ∂ν =
      stationaryMoment obj noise N H γ 3 +
        3 * ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν +
        3 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν) +
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν := by
    let hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
      continuous_fst.comp continuous_fst
    have hc_eq : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 3 ∂ν =
        stationaryMoment obj noise N H γ 3 +
          3 * ∫ p, p.1.1 ^ 2 * (localIter obj γ p.1 p.2 c h - p.1.1) ∂ν +
          3 * ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν +
          ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν := fun c ↦ by
      let δ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ localIter obj γ p.1 p.2 c h - p.1.1
      have hδ_cont : Continuous δ := (continuous_localIter obj γ c h).sub hx_cont
      have hid : (fun p : ZeroSumState N × NoiseArray N H ↦
            (localIter obj γ p.1 p.2 c h) ^ 3) =
          fun p ↦ p.1.1 ^ 3 + 3 * (p.1.1 ^ 2 * δ p) + 3 * (p.1.1 * δ p ^ 2) + δ p ^ 3 := by
        ext p; dsimp only [δ]; ring
      have hi0 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1 ^ 3) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hx_cont.pow 3)
      have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          3 * (p.1.1 ^ 2 * δ p)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul ((hx_cont.pow 2).mul hδ_cont))
      have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          3 * (p.1.1 * δ p ^ 2)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul (hx_cont.mul (hδ_cont.pow 2)))
      have hi3 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ δ p ^ 3) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hδ_cont.pow 3)
      have hi01 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          p.1.1 ^ 3 + 3 * (p.1.1 ^ 2 * δ p)) ν := hi0.add hi1
      have hi012 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          p.1.1 ^ 3 + 3 * (p.1.1 ^ 2 * δ p) + 3 * (p.1.1 * δ p ^ 2)) ν := hi01.add hi2
      rw [hid, integral_add hi012 hi3, integral_add hi01 hi2,
        integral_add hi0 hi1, integral_const_mul, integral_const_mul,
        integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 3)
          (continuous_fst.pow 3),
        ← stationaryMoment_def]
    have hint_c : ∀ c ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          p.1.1 ^ 2 * (localIter obj γ p.1 p.2 c h - p.1.1)) ν := fun c _ ↦
      integrable_stationaryRoundLaw_of_continuous obj noise
        ((hx_cont.pow 2).mul ((continuous_localIter obj γ c h).sub hx_cont))
    have havgδ : (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, p.1.1 ^ 2 * (localIter obj γ p.1 p.2 c h - p.1.1) ∂ν =
        ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν := by
      rw [← integral_finsetSum Finset.univ hint_c, ← integral_const_mul]
      congr 1; ext p; rw [avgLocalDiff_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hc_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hN0.ne']
    rw [show (N : ℝ)⁻¹ * (3 * ∑ c : Fin N,
          ∫ p, p.1.1 ^ 2 * (localIter obj γ p.1 p.2 c h - p.1.1) ∂ν) =
        3 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, p.1.1 ^ 2 * (localIter obj γ p.1 p.2 c h - p.1.1) ∂ν) by ring,
      havgδ]
    ring
  have ht3 : |(N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| ≤
      C_xD * remScale γ N := by
    have hc_abs : ∀ c : Fin N, |∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| ≤
        ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν := fun c ↦ by
      have hnorm : |∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| ≤
          ∫ p, |p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun p : ZeroSumState N × NoiseArray N H ↦
            p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2)
      refine hnorm.trans_eq ?_
      congr 1; ext p
      rw [abs_mul, abs_of_nonneg (sq_nonneg (localIter obj γ p.1 p.2 c h - p.1.1))]
    calc |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν|
        = (N : ℝ)⁻¹ * |∑ c : Fin N, ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
      _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N,
            |∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, |p.1.1| * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_abs c) (inv_nonneg.mpr hN0.le)
      _ ≤ C_xD * remScale γ N := hCxD hN hγ0 hγ hh
  have ht4 : |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| ≤
      (1 / 2 : ℝ) * (C_D2 + C_D4) * remScale γ N := by
    have hx_cont : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) :=
      continuous_fst.comp continuous_fst
    have hc_le : ∀ c : Fin N, |∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| ≤
        (1 / 2 : ℝ) * (γ * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν +
          γ⁻¹ * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) := fun c ↦ by
      let δ : ZeroSumState N × NoiseArray N H → ℝ := fun p ↦ localIter obj γ p.1 p.2 c h - p.1.1
      have hδ_cont : Continuous δ := (continuous_localIter obj γ c h).sub hx_cont
      have hnorm : |∫ p, δ p ^ 3 ∂ν| ≤ ∫ p, |δ p ^ 3| ∂ν := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p ↦ δ p ^ 3)
      have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
          |δ p ^ 3| ≤ (1 / 2 : ℝ) * (γ * δ p ^ 2 + γ⁻¹ * δ p ^ 4) := fun p ↦ by
        have hsq : 0 ≤ (γ * |δ p| - |δ p| ^ 2) ^ 2 / γ := div_nonneg (sq_nonneg _) hγ0.le
        have hid : (γ * |δ p| - |δ p| ^ 2) ^ 2 / γ =
            γ * δ p ^ 2 + γ⁻¹ * δ p ^ 4 - 2 * |δ p| ^ 3 := by
          have habs2 : |δ p| ^ 2 = δ p ^ 2 := sq_abs (δ p)
          have habs4 : |δ p| ^ 4 = δ p ^ 4 := (by decide : Even 4).pow_abs (δ p)
          rw [← habs2, ← habs4]
          field_simp [hγ0.ne']
          ring
        rw [hid] at hsq
        rw [abs_pow]
        linarith
      have hiL : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ δ p ^ 3) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ) (hδ_cont.pow 3)
      have hiR1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ γ * δ p ^ 2) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul (hδ_cont.pow 2))
      have hiR2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ γ⁻¹ * δ p ^ 4) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul (hδ_cont.pow 4))
      have hiR12 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          γ * δ p ^ 2 + γ⁻¹ * δ p ^ 4) ν := hiR1.add hiR2
      have hiR : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (1 / 2 : ℝ) * (γ * δ p ^ 2 + γ⁻¹ * δ p ^ 4)) ν := hiR12.const_mul (1 / 2 : ℝ)
      have hmono := hnorm.trans (integral_mono hiL.norm hiR hpt)
      rw [integral_const_mul, integral_add hiR1 hiR2, integral_const_mul, integral_const_mul]
        at hmono
      exact hmono
    have hsum : |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| ≤
        (1 / 2 : ℝ) * (γ * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν) +
          γ⁻¹ * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν)) := by
      calc |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν|
          = (N : ℝ)⁻¹ * |∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
        _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, (1 / 2 : ℝ) *
              (γ * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν +
                γ⁻¹ * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
              (inv_nonneg.mpr hN0.le)
        _ = _ := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hD2 := mul_le_mul_of_nonneg_left (hCD2 hN hγ0 hγ hh) hγ0.le
    have hD4 := mul_le_mul_of_nonneg_left (hCD4 hN hγ0 hγ hh) (inv_pos.mpr hγ0).le
    have hid2 : γ * (C_D2 * γ ^ 2) = C_D2 * γ ^ 3 := by ring
    have hid4 : γ⁻¹ * (C_D4 * γ ^ 4) = C_D4 * γ ^ 3 := by field_simp [hγ0.ne']
    have hγ3_rem : γ ^ 3 ≤ remScale γ N := by
      rw [remScale_def]
      linarith [show 0 ≤ γ ^ 2 / (N : ℝ) by positivity]
    have h3 : (1 / 2 : ℝ) * (C_D2 + C_D4) * γ ^ 3 ≤ (1 / 2 : ℝ) * (C_D2 + C_D4) * remScale γ N :=
      mul_le_mul_of_nonneg_left hγ3_rem (by positivity)
    linarith
  have hM3 := hC₃ hN hγ0 hγ
  have h2 := hCxδ hN hγ0 hγ hh
  rw [havg_eq]
  calc |stationaryMoment obj noise N H γ 3 +
          3 * ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν +
          3 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν) +
          (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν|
      ≤ |stationaryMoment obj noise N H γ 3| +
          3 * |∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν| +
          3 * |(N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν| +
          |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν| := by
        have hab1 := abs_add_le
          (stationaryMoment obj noise N H γ 3 +
            3 * ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν +
            3 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν))
          ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 3 ∂ν)
        have hab2 := abs_add_le
          (stationaryMoment obj noise N H γ 3 +
            3 * ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν)
          (3 * ((N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, p.1.1 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 2 ∂ν))
        have hab3 := abs_add_le (stationaryMoment obj noise N H γ 3)
          (3 * ∫ p, p.1.1 ^ 2 * avgLocalDiff obj γ p.1 p.2 h ∂ν)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hab2 hab3
        linarith
    _ ≤ _ := by linarith

/-- Uniform client-averaged local fourth-moment bound:
$\frac{1}{N}\sum_{c=1}^N \mathbb{E}[\theta_{c,h}^4] \le C_H v_{\gamma,N}$ for all
$h \le H$, $N \ge 2$, and $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem avg_local_fourth_moment_le_fourthScale (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      ∀ ⦃h : ℕ⦄, h ≤ H →
        (N : ℝ)⁻¹ * ∑ c : Fin N,
            ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂(stationaryRoundLaw obj noise N H γ) ≤
          C * fourthScale γ N := by
  obtain ⟨C₄, hC₄0, hC₄⟩ := stationaryMoment_four_le_fourthScale obj noise hH
  obtain ⟨C_D4, hCD40, hCD4⟩ := local_displacement_fourth_moment_le obj noise hH
  refine ⟨8 * C₄ + 8 * C_D4, by positivity, ?_⟩
  intro N hN γ hγ0 hγ h hh
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hγ1 : γ ≤ 1 := hγ.trans (gammaCoarse_le_one obj H)
  let ν := stationaryRoundLaw obj noise N H γ
  have hc_le : ∀ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂ν ≤
      8 * stationaryMoment obj noise N H γ 4 +
        8 * ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν := fun c ↦ by
    have h1 := integrable_stationaryRoundLaw_of_continuous obj noise
      (G := fun p : ZeroSumState N × NoiseArray N H ↦ (8 : ℝ) * p.1.1 ^ 4) (γ := γ)
      (continuous_const.mul ((continuous_fst.comp continuous_fst).pow 4))
    have h2 := integrable_stationaryRoundLaw_of_continuous obj noise
      (G := fun p : ZeroSumState N × NoiseArray N H ↦
        (8 : ℝ) * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4) (γ := γ)
      (continuous_const.mul (((continuous_localIter obj γ c h).sub
        (continuous_fst.comp continuous_fst)).pow 4))
    have hpt : ∀ p : ZeroSumState N × NoiseArray N H,
        (localIter obj γ p.1 p.2 c h) ^ 4 ≤
          8 * p.1.1 ^ 4 + 8 * (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 := fun p ↦ by
      have hd : localIter obj γ p.1 p.2 c h = p.1.1 + (localIter obj γ p.1 p.2 c h - p.1.1) := by
        ring
      rw [hd]
      set d := localIter obj γ p.1 p.2 c h - p.1.1
      nlinarith [sq_nonneg (p.1.1 ^ 2 - d ^ 2), sq_nonneg (p.1.1 - d), sq_nonneg (p.1.1 + d)]
    have h0 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        (localIter obj γ p.1 p.2 c h) ^ 4) ν :=
      integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
        ((continuous_localIter obj γ c h).pow 4)
    have hmono := (integral_mono h0 (h1.add h2) hpt).trans_eq (integral_add h1 h2)
    rw [integral_const_mul,
      integral_stationaryRoundLaw_fst obj noise (g := fun z : ZeroSumState N ↦ z.1 ^ 4)
        (continuous_fst.pow 4),
      ← stationaryMoment_def, integral_const_mul] at hmono
    exact hmono
  have hsum : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h) ^ 4 ∂ν ≤
      8 * stationaryMoment obj noise N H γ 4 +
        8 * ((N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h - p.1.1) ^ 4 ∂ν) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
      (inv_nonneg.mpr hN0.le)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp [hN0.ne']
  have hγ4_fv : γ ^ 4 ≤ fourthScale γ N := by
    rw [fourthScale_def]
    have h43 : γ ^ 4 ≤ γ ^ 3 := pow_le_pow_of_le_one hγ0.le hγ1 (by decide : 3 ≤ 4)
    linarith [show 0 ≤ γ ^ 2 / (N : ℝ) ^ 2 by positivity]
  have hM4 := hC₄ hN hγ0 hγ
  have hD4 := (hCD4 hN hγ0 hγ hh).trans (mul_le_mul_of_nonneg_left hγ4_fv hCD40)
  linarith

/-- Uniform $C^5$ gradient Taylor remainder control:
$\left|\sum_{h=0}^{H-1} \frac{1}{N}\sum_{c=1}^N
\mathbb{E}\bigl[f'(\theta_{c,h}) - a \theta_{c,h} - \frac{\tau}{2}\theta_{c,h}^2\bigr]\right|
\le C_H r_{\gamma,N}$ for all $N \ge 2$ and $0 < \gamma \le \gamma_{\mathrm{coarse}}(H)$. -/
theorem sum_avg_local_grad_taylor_rem_le (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {H : ℕ} (hH : 2 ≤ H) :
    ∃ C ≥ 0, ∀ ⦃N : ℕ⦄, 2 ≤ N → ∀ ⦃γ : ℝ⦄, 0 < γ → γ ≤ gammaCoarse obj H →
      |∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
              obj.a * localIter obj γ p.1 p.2 c h.1 -
              (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2)
            ∂(stationaryRoundLaw obj noise N H γ)| ≤
        C * remScale γ N := by
  obtain ⟨C₃, hC₃0, hC₃⟩ := avg_local_cube_moment_le_remScale obj noise hH
  obtain ⟨C₄, hC₄0, hC₄⟩ := avg_local_fourth_moment_le_fourthScale obj noise hH
  have hK₅0 : 0 ≤ obj.K₅ := obj.K₅_nonneg
  refine ⟨(H : ℝ) * ((|obj.κ| / 6) * C₃ + (obj.K₅ / 24) * C₄), by positivity, ?_⟩
  intro N hN γ hγ0 hγ
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ν := stationaryRoundLaw obj noise N H γ
  have hstep : ∀ h : Fin H,
      |(N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
              obj.a * localIter obj γ p.1 p.2 c h.1 -
              (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν| ≤
        ((|obj.κ| / 6) * C₃ + (obj.K₅ / 24) * C₄) * remScale γ N := fun h ↦ by
    have hsplit_c : ∀ c : Fin N,
        ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
            obj.a * localIter obj γ p.1 p.2 c h.1 -
            (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν =
          (obj.κ / 6) * ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 3 ∂ν +
            ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν := fun c ↦ by
      have hid : (fun p : ZeroSumState N × NoiseArray N H ↦
            deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
              obj.a * localIter obj γ p.1 p.2 c h.1 -
              (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) =
          fun p ↦ (obj.κ / 6) * (localIter obj γ p.1 p.2 c h.1) ^ 3 +
            obj.rho5 (localIter obj γ p.1 p.2 c h.1) := by
        ext p; rw [obj.deriv_eq_taylor_add_rho5]; ring
      have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          (obj.κ / 6) * (localIter obj γ p.1 p.2 c h.1) ^ 3) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (continuous_const.mul ((continuous_localIter obj γ c h.1).pow 3))
      have hi2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
          obj.rho5 (localIter obj γ p.1 p.2 c h.1)) ν :=
        integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
          (obj.continuous_rho5.comp (continuous_localIter obj γ c h.1))
      rw [hid, integral_add hi1 hi2, integral_const_mul]
    have hsum_eq :
        (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
            obj.a * localIter obj γ p.1 p.2 c h.1 -
            (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν =
          (obj.κ / 6) * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 3 ∂ν) +
            (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν := by
      simp_rw [hsplit_c, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hrho_le : |(N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| ≤
        (obj.K₅ / 24) * (C₄ * remScale γ N) := by
      have hc_le : ∀ c : Fin N, |∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| ≤
          (obj.K₅ / 24) * ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 4 ∂ν := fun c ↦ by
        have hnorm : |∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| ≤
            ∫ p, |obj.rho5 (localIter obj γ p.1 p.2 c h.1)| ∂ν := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun p : ZeroSumState N × NoiseArray N H ↦
              obj.rho5 (localIter obj γ p.1 p.2 c h.1))
        have hi1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
            obj.rho5 (localIter obj γ p.1 p.2 c h.1)) ν :=
          integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
            (obj.continuous_rho5.comp (continuous_localIter obj γ c h.1))
        have hi4 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
            (obj.K₅ / 24) * (localIter obj γ p.1 p.2 c h.1) ^ 4) ν :=
          integrable_stationaryRoundLaw_of_continuous obj noise (γ := γ)
            (continuous_const.mul ((continuous_localIter obj γ c h.1).pow 4))
        have hmono := hnorm.trans (integral_mono hi1.norm hi4 fun p ↦ obj.abs_rho5_le _)
        rw [integral_const_mul] at hmono
        exact hmono
      have hloc4 : (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 4 ∂ν ≤
          C₄ * remScale γ N :=
        (hC₄ hN hγ0 hγ h.2.le).trans
          (mul_le_mul_of_nonneg_left (fourthScale_le_remScale γ (by omega)) hC₄0)
      calc |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν|
          = (N : ℝ)⁻¹ * |∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hN0)]
        _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N, |∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN0.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ c : Fin N,
              ((obj.K₅ / 24) * ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 4 ∂ν) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hc_le c)
              (inv_nonneg.mpr hN0.le)
        _ = (obj.K₅ / 24) * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 4 ∂ν) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (obj.K₅ / 24) * (C₄ * remScale γ N) :=
            mul_le_mul_of_nonneg_left hloc4 (by positivity)
    have hcub := hC₃ hN hγ0 hγ h.2.le
    rw [hsum_eq]
    calc |(obj.κ / 6) * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 3 ∂ν) +
            (N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν|
        ≤ |(obj.κ / 6) * ((N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 3 ∂ν)| +
            |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| :=
          abs_add_le _ _
      _ = (|obj.κ| / 6) * |(N : ℝ)⁻¹ * ∑ c : Fin N,
              ∫ p, (localIter obj γ p.1 p.2 c h.1) ^ 3 ∂ν| +
            |(N : ℝ)⁻¹ * ∑ c : Fin N, ∫ p, obj.rho5 (localIter obj γ p.1 p.2 c h.1) ∂ν| := by
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      _ ≤ (|obj.κ| / 6) * (C₃ * remScale γ N) + (obj.K₅ / 24) * (C₄ * remScale γ N) := by
          gcongr
      _ = _ := by ring
  calc |∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
              obj.a * localIter obj γ p.1 p.2 c h.1 -
              (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν|
      ≤ ∑ h : Fin H, |(N : ℝ)⁻¹ * ∑ c : Fin N,
          ∫ p, (deriv obj.f (localIter obj γ p.1 p.2 c h.1) -
              obj.a * localIter obj γ p.1 p.2 c h.1 -
              (obj.τ / 2) * (localIter obj γ p.1 p.2 c h.1) ^ 2) ∂ν| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h : Fin H, (((|obj.κ| / 6) * C₃ + (obj.K₅ / 24) * C₄) * remScale γ N) :=
        Finset.sum_le_sum fun h _ ↦ hstep h
    _ = _ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end LocalHigherMoments

end Papers.arxiv_2608_26765
