module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nianli Peng, Geoffrey J. Gordon, Kianté
   Brantley, "Policy as Data: Replay-Based Policy Dual Averaging via Advantage Regression",
   arXiv:2610.04638 (v1), https://arxiv.org/abs/2610.04638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04638.ValueTransfer

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Replay Value Bounds and Unregularized / Annealed Rates

Formalizes Section 5, Appendix F.5, and Appendix F.6 of Peng, Gordon, and Brantley
(`arXiv:2610.04638v1`):

- Triangle inequality for the weighted replay norm `windowL2Norm` and harmonic sum bound
  $\sum_{t=2}^T (t - 1)^{-1} \le 1 + \ln T$.
- Averaged windowed score error (Lemma F.9).
- Fitted replay value bound (Theorem 5.1) and its balanced $\zeta = 2/3$ specialization.
- Unregularized value bound (Corollary 5.2), its $\lambda$-free $O(T^{-1/3})$ rate decomposition,
  and the annealed unregularized $O(T^{-1/3})$ rate (Corollary F.11).

## Main declarations

- `Papers.«arxiv-2610.04638».windowL2Norm_add_le`,
  `Papers.«arxiv-2610.04638».sum_inv_pred_le_one_add_log`,
  `Papers.«arxiv-2610.04638».averaged_windowed_score_error_le`.
- `Papers.«arxiv-2610.04638».fitted_replay_value_bound`,
  `Papers.«arxiv-2610.04638».fitted_replay_value_bound_two_thirds`.
- `Papers.«arxiv-2610.04638».unregularized_value_bound`,
  `Papers.«arxiv-2610.04638».unregularized_value_bound_two_thirds_rate`,
  `Papers.«arxiv-2610.04638».annealed_unregularized_rate`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2610.04638v1`):
- Lemma F.9 (Appendix F.5): `averaged_windowed_score_error_le`.
- Theorem 5.1 (Section 5 and Appendix F.6): `fitted_replay_value_bound`,
  `fitted_replay_value_bound_two_thirds`.
- Corollary 5.2 (Section 5 and Appendix F.6): `unregularized_value_bound`,
  `unregularized_value_bound_two_thirds_rate`.
- Corollary F.11 (Appendix F.6): `annealed_unregularized_rate`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open ProbabilityTheory

namespace Papers.arxiv_2610_04638

private lemma sum_Ico_succ_sub_real (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

section ScoreErrorAndHarmonic

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Minkowski / triangle inequality for `windowL2Norm` under nonnegative weights `μ`. -/
theorem windowL2Norm_add_le {μ : S × A → ℝ} (hμ : ∀ sa, 0 ≤ μ sa) (f g : S × A → ℝ) :
    windowL2Norm μ (f + g) ≤ windowL2Norm μ f + windowL2Norm μ g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × A))
    (fun sa ↦ Real.sqrt (μ sa) * f sa) (fun sa ↦ Real.sqrt (μ sa) * g sa)
  have h1 : ∑ sa : S × A, (Real.sqrt (μ sa) * f sa) * (Real.sqrt (μ sa) * g sa) =
      ∑ sa : S × A, μ sa * (f sa * g sa) := by
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    calc
      (Real.sqrt (μ sa) * f sa) * (Real.sqrt (μ sa) * g sa)
        = (Real.sqrt (μ sa) * Real.sqrt (μ sa)) * (f sa * g sa) := by ring
      _ = μ sa * (f sa * g sa) := by rw [Real.mul_self_sqrt (hμ sa)]
  have h2 : ∑ sa : S × A, (Real.sqrt (μ sa) * f sa) ^ 2 = ∑ sa : S × A, μ sa * f sa ^ 2 := by
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hμ sa)]
  have h3 : ∑ sa : S × A, (Real.sqrt (μ sa) * g sa) ^ 2 = ∑ sa : S × A, μ sa * g sa ^ 2 := by
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hμ sa)]
  rw [h1, h2, h3] at hcs
  have hprod : ∑ sa : S × A, μ sa * (f sa * g sa) ≤ windowL2Norm μ f * windowL2Norm μ g := by
    have hnn_f : 0 ≤ ∑ sa : S × A, μ sa * f sa ^ 2 :=
      Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hμ sa) (sq_nonneg _)
    have hsqrt := Real.le_sqrt_of_sq_le hcs
    rwa [Real.sqrt_mul hnn_f, ← windowL2Norm_def, ← windowL2Norm_def] at hsqrt
  have hexpand : ∑ sa : S × A, μ sa * (f sa + g sa) ^ 2 =
      (∑ sa : S × A, μ sa * f sa ^ 2) + 2 * (∑ sa : S × A, μ sa * (f sa * g sa)) +
        ∑ sa : S × A, μ sa * g sa ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sa _ ↦ by ring
  have hnn_f : 0 ≤ ∑ sa : S × A, μ sa * f sa ^ 2 :=
    Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hμ sa) (sq_nonneg _)
  have hnn_g : 0 ≤ ∑ sa : S × A, μ sa * g sa ^ 2 :=
    Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hμ sa) (sq_nonneg _)
  rw [windowL2Norm_def]
  refine (Real.sqrt_le_iff).mpr ⟨add_nonneg (windowL2Norm_nonneg μ f) (windowL2Norm_nonneg μ g), ?_⟩
  simp only [Pi.add_apply]
  rw [hexpand, add_sq, windowL2Norm_def, windowL2Norm_def, Real.sq_sqrt hnn_f, Real.sq_sqrt hnn_g]
  rw [windowL2Norm_def, windowL2Norm_def] at hprod
  linarith

/-- Harmonic sum bound: for every `2 ≤ T`,
$\sum_{t=2}^T \frac{1}{t - 1} \le 1 + \ln T$. -/
theorem sum_inv_pred_le_one_add_log {T : ℕ} (hT : 2 ≤ T) :
    ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ ≤ 1 + Real.log (T : ℝ) := by
  have hshift : ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ =
      ∑ k ∈ Finset.Ico 1 T, (k : ℝ)⁻¹ := by
    have hIco : Finset.Icc 2 T = (Finset.Ico 1 T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h2, hle⟩
        exact ⟨t - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨h1, hlt⟩, rfl⟩
        omega
    rw [hIco, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [hshift]
  have hsplit : ∑ k ∈ Finset.Ico 1 T, (k : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.Ico 2 T, (k : ℝ)⁻¹ := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < T)]
    simp
  rw [hsplit]
  have hstep : ∀ k ∈ Finset.Ico 2 T, (k : ℝ)⁻¹ ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hkm1_pos hk_pos)
    rw [Real.log_div hkm1_pos.ne' hk_pos.ne'] at hlog
    have hfrac : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -((k : ℝ)⁻¹) := by
      rw [hkm1_cast]
      field_simp [hk_pos.ne']
      ring
    rw [hfrac] at hlog
    linarith
  have hsum_log : ∑ k ∈ Finset.Ico 2 T, (k : ℝ)⁻¹ ≤ Real.log ((T - 1 : ℕ) : ℝ) := by
    calc
      ∑ k ∈ Finset.Ico 2 T, (k : ℝ)⁻¹
        ≤ ∑ k ∈ Finset.Ico 2 T, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = ∑ j ∈ Finset.Ico 1 (T - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
            have hmap : Finset.Ico 2 T =
                (Finset.Ico 1 (T - 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
              ext k
              simp only [Finset.mem_Ico, Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · intro ⟨h2, hlt⟩
                exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
              · rintro ⟨j, ⟨h1, hlt⟩, rfl⟩
                omega
            rw [hmap, Finset.sum_map]
            simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
      _ = Real.log ((T - 1 : ℕ) : ℝ) - Real.log (1 : ℝ) := by
            have h := sum_Ico_succ_sub_real (fun j : ℕ ↦ Real.log (j : ℝ)) (by omega : 1 ≤ T - 1)
            simpa only [Nat.cast_one] using h
      _ = Real.log ((T - 1 : ℕ) : ℝ) := by rw [Real.log_one, sub_zero]
  have hlog_mono : Real.log ((T - 1 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le T 1)
  linarith

/-- Lemma F.9: under `ReplayErrorBounds`, for every
`2 ≤ T`,
$\frac{1}{T - 1}\sum_{t=2}^T \|Z_{\theta_{t-1}} - Z_t^A\|_{2, \mu_t} \le
\bar\epsilon_{\mathrm{fit}} + \epsilon_0 + \frac{C_{\mathrm{var}}}{1 - \zeta/2}
\frac{T^{1 - \zeta/2}}{T - 1}$. -/
theorem averaged_windowed_score_error_le {ζ epsFitBar eps0 Cvar : ℝ} (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1)
    (hCvar : 0 ≤ Cvar) {Ztheta Ztilde Zcrit Ztrue : ℕ → S × A → ℝ} {μ : ℕ → S × A → ℝ}
    (hμ_nn : ∀ t sa, 0 ≤ μ t sa)
    (hrep : ReplayErrorBounds ζ epsFitBar eps0 Cvar Ztheta Ztilde Zcrit Ztrue μ)
    {T : ℕ} (hT : 2 ≤ T) :
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztheta (t - 1) - Ztrue t) ≤
      epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) := by
  obtain ⟨hfit, hvar, hcrit⟩ := (replayErrorBounds_iff _ _ _ _ _ _ _ _ _).mp hrep
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have htri : ∀ t ∈ Finset.Icc 2 T,
      windowL2Norm (μ t) (Ztheta (t - 1) - Ztrue t) ≤
        windowL2Norm (μ t) (Ztheta (t - 1) - Ztilde t) +
          windowL2Norm (μ t) (Ztilde t - Zcrit t) +
          windowL2Norm (μ t) (Zcrit t - Ztrue t) := by
    intro t _
    have hsplit : Ztheta (t - 1) - Ztrue t =
        ((Ztheta (t - 1) - Ztilde t) + (Ztilde t - Zcrit t)) + (Zcrit t - Ztrue t) := by
      ext sa
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsplit]
    exact (windowL2Norm_add_le (hμ_nn t) _ _).trans
      (add_le_add (windowL2Norm_add_le (hμ_nn t) _ _) le_rfl)
  have hvar_avg : ((T : ℝ) - 1)⁻¹ *
      ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztilde t - Zcrit t) ≤
      Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) := by
    have hsum_var : ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztilde t - Zcrit t) ≤
        Cvar * ((T : ℝ) ^ (1 - ζ / 2) / (1 - ζ / 2)) := by
      calc
        ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztilde t - Zcrit t)
          ≤ ∑ t ∈ Finset.Icc 2 T, Cvar * (t : ℝ) ^ (-(ζ / 2)) :=
              Finset.sum_le_sum fun t ht ↦ hvar t (Finset.mem_Icc.mp ht).1
        _ = Cvar * ∑ t ∈ Finset.Icc 2 T, (t : ℝ) ^ ((1 - ζ / 2) - 1) := by
              rw [← Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              congr 1
              ring
        _ ≤ Cvar * ((T : ℝ) ^ (1 - ζ / 2) / (1 - ζ / 2)) :=
              mul_le_mul_of_nonneg_left
                (sum_rpow_le_rpow_div (by linarith) (by linarith) hT) hCvar
    calc
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztilde t - Zcrit t)
        ≤ ((T : ℝ) - 1)⁻¹ * (Cvar * ((T : ℝ) ^ (1 - ζ / 2) / (1 - ζ / 2))) :=
            mul_le_mul_of_nonneg_left hsum_var (inv_nonneg.mpr hT1_pos.le)
      _ = Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) := by ring
  calc
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztheta (t - 1) - Ztrue t)
      ≤ ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
          (windowL2Norm (μ t) (Ztheta (t - 1) - Ztilde t) +
            windowL2Norm (μ t) (Ztilde t - Zcrit t) +
            windowL2Norm (μ t) (Zcrit t - Ztrue t)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum htri) (inv_nonneg.mpr hT1_pos.le)
    _ = ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztheta (t - 1) - Ztilde t) +
          ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Ztilde t - Zcrit t) +
          ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T, windowL2Norm (μ t) (Zcrit t - Ztrue t) := by
        simp_rw [Finset.sum_add_distrib, mul_add]
    _ ≤ epsFitBar + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) + eps0 :=
        add_le_add (add_le_add (hfit T hT) hvar_avg) (hcrit T hT)
    _ = epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1)) := by
        ring

end ScoreErrorAndHarmonic

section MainTheorems

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Theorem 5.1 (Fitted replay value bound): for every stationary
comparator policy `πStar` and horizon `2 ≤ T`,
$\mathcal{G}_T^{\mathrm{reg}}(\pi^\star) \le \mathcal{B}_T(\pi^\star)$. -/
theorem fitted_replay_value_bound (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi ζ lam beta Ccov epsFitBar eps0 Cvar : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) (hCcov : 0 ≤ Ccov) (hCvar : 0 ≤ Cvar)
    (Z : ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → S × A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t)
    (hstab : PathStability πs Cpi)
    (hrep : ReplayErrorBounds ζ epsFitBar eps0 Cvar (fun k sa ↦ Z k sa.1 sa.2) Ztilde Zcrit
      (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ) (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ))
    (πStar : S → PMF A) {T : ℕ} (hT : 2 ≤ T)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t) ≤ ENNReal.ofReal Ccov) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T ≤
      fittedReplayBound γ Rmax Cpi ζ beta (Fintype.card A) Ccov epsFitBar eps0 Cvar T := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  have htransfer := windowed_learned_readout_value_transfer_uniform P r hγ₀ hγ₁ ρ₀ hlam hbeta Z πs
    hread πStar hT hCcov hcov
  have hharm : (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
      ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹ ≤
      beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) := by
    calc
      (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) *
          ∑ t ∈ Finset.Icc 2 T, (((t - 1 : ℕ) : ℝ))⁻¹
        ≤ (beta * Real.log (Fintype.card A) / ((T : ℝ) - 1)) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pred_le_one_add_log hT)
              (div_nonneg (mul_nonneg hbeta hlogA_nn) hT1_pos.le)
      _ = beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) := by ring
  have hdrift := avg_norm_advantage_sub_replayBayesTarget_le P r hγ₀ hγ₁ ρ₀ hRmax hζ₀ hζ₁ hstab hT
  have hscore := averaged_windowed_score_error_le hζ₀ hζ₁ hCvar
    (replayMarginal_nonneg P hγ₀ hγ₁ ρ₀ πs ζ) hrep hT
  have hscore_mul : 2 * Real.sqrt Ccov * (((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
      windowL2Norm (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t)
        (fun sa : S × A ↦ Z (t - 1) sa.1 sa.2 -
          replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ t sa)) ≤
      2 * Real.sqrt Ccov *
        (epsFitBar + eps0 + Cvar / (1 - ζ / 2) * ((T : ℝ) ^ (1 - ζ / 2) / ((T : ℝ) - 1))) :=
    mul_le_mul_of_nonneg_left hscore (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [fittedReplayBound_def]
  exact htransfer.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hharm hdrift) hscore_mul) (inv_nonneg.mpr hpos.le))

/-- Balanced $\zeta = 2 / 3$ specialization of Theorem 5.1 (Appendix F.6). -/
theorem fitted_replay_value_bound_two_thirds (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi lam beta Ccov epsFitBar eps0 Cvar : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hlam : 0 < lam) (hbeta : 0 ≤ beta) (hCcov : 0 ≤ Ccov)
    (hCvar : 0 ≤ Cvar) (Z : ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → S × A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t)
    (hstab : PathStability πs Cpi)
    (hrep : ReplayErrorBounds (2 / 3 : ℝ) epsFitBar eps0 Cvar (fun k sa ↦ Z k sa.1 sa.2) Ztilde
      Zcrit (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal P hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)))
    (πStar : S → PMF A) {T : ℕ} (hT : 2 ≤ T)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) ≤ ENNReal.ofReal Ccov) :
    regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T ≤
      (1 - γ)⁻¹ *
        (beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) +
          (3 * (1 + γ) * Rmax * Cpi /
            ((1 - γ) ^ 2 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))))) *
            ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)) +
          2 * Real.sqrt Ccov *
            (epsFitBar + eps0 +
              (3 / 2 : ℝ) * Cvar * ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)))) := by
  have h := fitted_replay_value_bound P r hγ₀ hγ₁ ρ₀ hRmax (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) hlam hbeta hCcov hCvar Z Ztilde Zcrit πs hread hstab hrep
    πStar hT hcov
  refine h.trans_eq ?_
  rw [fittedReplayBound_def, locDriftConst_def, advDriftConst_def]
  have h1 : (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) := by norm_num
  have h2 : (1 : ℝ) - (2 / 3 : ℝ) / 2 = 2 / 3 := by norm_num
  rw [h1, h2]
  simp only [div_mul_eq_div_div]
  ring

/-- Corollary 5.2 (Unregularized value bound): moving the entropy correction
to the right-hand side yields an average regret bound against `πStar` with an explicit
$\frac{\lambda \ln |A|}{1 - \gamma}$ entropy bias term. -/
theorem unregularized_value_bound (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi ζ lam beta Ccov epsFitBar eps0 Cvar : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hζ₀ : 0 < ζ) (hζ₁ : ζ < 1) (hlam : 0 < lam)
    (hbeta : 0 ≤ beta) (hCcov : 0 ≤ Ccov) (hCvar : 0 ≤ Cvar)
    (Z : ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → S × A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t)
    (hstab : PathStability πs Cpi)
    (hrep : ReplayErrorBounds ζ epsFitBar eps0 Cvar (fun k sa ↦ Z k sa.1 sa.2) Ztilde Zcrit
      (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs ζ) (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ))
    (πStar : S → PMF A) {T : ℕ} (hT : 2 ≤ T)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs ζ t) ≤ ENNReal.ofReal Ccov) :
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        (policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) ≤
      lam * Real.log (Fintype.card A) / (1 - γ) +
        fittedReplayBound γ Rmax Cpi ζ beta (Fintype.card A) Ccov epsFitBar eps0 Cvar T := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hreg := fitted_replay_value_bound P r hγ₀ hγ₁ ρ₀ hRmax hζ₀ hζ₁ hlam hbeta hCcov hCvar Z
    Ztilde Zcrit πs hread hstab hrep πStar hT hcov
  have hent_avg : ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
      lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
        (negEntropy (πStar s) - negEntropy (πs t s)) ≤
      lam * Real.log (Fintype.card A) / (1 - γ) := by
    have hround : ∀ t ∈ Finset.Icc 2 T,
        lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (negEntropy (πStar s) - negEntropy (πs t s)) ≤
        lam * Real.log (Fintype.card A) / (1 - γ) := by
      intro t _
      calc
        lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            (negEntropy (πStar s) - negEntropy (πs t s))
          ≤ lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
              Real.log (Fintype.card A) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
                (div_nonneg hlam.le hpos.le)
              exact mul_le_mul_of_nonneg_left (negEntropy_sub_negEntropy_le (πStar s) (πs t s))
                (stateDist_nonneg P hγ₀ hγ₁ ρ₀ πStar s)
        _ = lam * Real.log (Fintype.card A) / (1 - γ) := by
              rw [← Finset.sum_mul, sum_stateDist_eq_one P hγ₀ hγ₁ ρ₀ πStar, one_mul]
              ring
    have hcard_Icc : ((Finset.Icc 2 T).card : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.card_Icc]
      have : T + 1 - 2 = T - 1 := by omega
      rw [this, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
    calc
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
          lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            (negEntropy (πStar s) - negEntropy (πs t s))
        ≤ ((T : ℝ) - 1)⁻¹ * ∑ _t ∈ Finset.Icc 2 T, (lam * Real.log (Fintype.card A) / (1 - γ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hround) (inv_nonneg.mpr hT1_pos.le)
      _ = lam * Real.log (Fintype.card A) / (1 - γ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc, ← mul_assoc,
              inv_mul_cancel₀ hT1_pos.ne', one_mul]
  have hsum_id : ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
      (policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) =
      regularizedValueGap P r hγ₀ hγ₁ ρ₀ lam πs πStar T +
        ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
          lam / (1 - γ) * ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
            (negEntropy (πStar s) - negEntropy (πs t s)) := by
    rw [regularizedValueGap_def, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcancel : ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (negEntropy (πs t s) - negEntropy (πStar s)) +
        ∑ s : S, stateDist P hγ₀ hγ₁ ρ₀ πStar s *
          (negEntropy (πStar s) - negEntropy (πs t s)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun s _ ↦ by ring
    linear_combination -lam / (1 - γ) * hcancel
  linarith

private lemma one_add_log_div_pred_le {T : ℕ} (hT : 2 ≤ T) :
    (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) ≤ 6 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hT_half : (T : ℝ) / 2 ≤ (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hx_pos : (0 : ℝ) < (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos _
  have hx_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ T)) (by norm_num)
  have hlog_le : 1 + Real.log (T : ℝ) ≤ 3 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hpow3 : ((T : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (T : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      norm_num
    have hlog3 : Real.log (T : ℝ) = 3 * Real.log ((T : ℝ) ^ (1 / 3 : ℝ)) := by
      nth_rw 1 [← hpow3]
      rw [Real.log_pow]
      norm_num
    have hsub := Real.log_le_sub_one_of_pos hx_pos
    linarith
  have hmul : (T : ℝ) ^ (1 / 3 : ℝ) / (T : ℝ) ≤ (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hdiv : (T : ℝ) ^ (1 / 3 : ℝ) / (T : ℝ) = (T : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos]
      congr 1
      norm_num
    rw [hdiv]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T)) (by norm_num)
  calc
    (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1)
      ≤ (3 * (T : ℝ) ^ (1 / 3 : ℝ)) / ((T : ℝ) / 2) := by
          refine div_le_div₀ (by positivity) hlog_le (by positivity) hT_half
    _ = 6 * ((T : ℝ) ^ (1 / 3 : ℝ) / (T : ℝ)) := by ring
    _ ≤ 6 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by linarith

private lemma rpow_two_thirds_div_pred_le {T : ℕ} (hT : 2 ≤ T) :
    (T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1) ≤ 2 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_half : (T : ℝ) / 2 ≤ (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hdiv : (T : ℝ) ^ (2 / 3 : ℝ) / (T : ℝ) = (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos]
    congr 1
    norm_num
  calc
    (T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)
      ≤ (T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hT_half
    _ = 2 * ((T : ℝ) ^ (2 / 3 : ℝ) / (T : ℝ)) := by ring
    _ = 2 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hdiv]

/-- Explicit $O(T^{-1/3})$ rate form of Corollary 5.2 at $\zeta = 2 / 3$,
separating the entropy bias floor, the persistent fitting/critic error floor, and a
$\lambda$-free $T^{-1/3}$ convergence term. -/
theorem unregularized_value_bound_two_thirds_rate (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax Cpi lam beta Ccov epsFitBar eps0 Cvar : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hlam : 0 < lam) (hbeta : 0 ≤ beta) (hCcov : 0 ≤ Ccov)
    (hCvar : 0 ≤ Cvar) (Z : ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → S × A → ℝ) (πs : ℕ → S → PMF A)
    (hread : ∀ t : ℕ, 2 ≤ t → πs t = learnedReadout lam beta Z t)
    (hstab : PathStability πs Cpi)
    (hrep : ReplayErrorBounds (2 / 3 : ℝ) epsFitBar eps0 Cvar (fun k sa ↦ Z k sa.1 sa.2) Ztilde
      Zcrit (replayBayesTarget P r hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ))
      (replayMarginal P hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ)))
    (πStar : S → PMF A) {T : ℕ} (hT : 2 ≤ T)
    (hcov : ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ πs (2 / 3 : ℝ) t) ≤ ENNReal.ofReal Ccov) :
    ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        (policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs t)) ≤
      lam * Real.log (Fintype.card A) / (1 - γ) +
        (2 * Real.sqrt Ccov / (1 - γ)) * (epsFitBar + eps0) +
        (1 - γ)⁻¹ *
          (6 * beta * Real.log (Fintype.card A) +
            6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) +
            6 * Real.sqrt Ccov * Cvar) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  have hCloc_nn : 0 ≤ locDriftConst γ Rmax Cpi (2 / 3 : ℝ) :=
    locDriftConst_nonneg_of_stability r hγ₀ (by norm_num) ρ₀ hRmax hstab
  have hmain := unregularized_value_bound P r hγ₀ hγ₁ ρ₀ hRmax (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 1) hlam hbeta hCcov hCvar Z Ztilde Zcrit πs hread hstab hrep
    πStar hT hcov
  rw [fittedReplayBound_def] at hmain
  have h1 : (1 : ℝ) - (2 / 3 : ℝ) / 2 = 2 / 3 := by norm_num
  rw [h1] at hmain
  have hlog_bd := one_add_log_div_pred_le hT
  have hrpow_bd := rpow_two_thirds_div_pred_le hT
  have ht1 : beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) ≤
      6 * beta * Real.log (Fintype.card A) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_bd (mul_nonneg hbeta hlogA_nn)
    linarith [show beta * Real.log (Fintype.card A) * ((1 + Real.log (T : ℝ)) / ((T : ℝ) - 1)) =
      beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) by ring]
  have ht2 : 2 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) / (2 / 3 : ℝ) *
      ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)) ≤
      6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_bd
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCloc_nn)
    linarith [show 2 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) / (2 / 3 : ℝ) =
      3 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) by ring]
  have ht3 : 2 * Real.sqrt Ccov * (Cvar / (2 / 3 : ℝ) * ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1))) ≤
      6 * Real.sqrt Ccov * Cvar * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow_bd
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.sqrt_nonneg Ccov)) hCvar)
    linarith [show 2 * Real.sqrt Ccov * (Cvar / (2 / 3 : ℝ) *
      ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1))) =
      3 * Real.sqrt Ccov * Cvar * ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)) by ring]
  have hinner : beta * Real.log (Fintype.card A) * (1 + Real.log (T : ℝ)) / ((T : ℝ) - 1) +
      2 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) / (2 / 3 : ℝ) *
        ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1)) +
      2 * Real.sqrt Ccov *
        (epsFitBar + eps0 + Cvar / (2 / 3 : ℝ) * ((T : ℝ) ^ (2 / 3 : ℝ) / ((T : ℝ) - 1))) ≤
      2 * Real.sqrt Ccov * (epsFitBar + eps0) +
        (6 * beta * Real.log (Fintype.card A) + 6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) +
          6 * Real.sqrt Ccov * Cvar) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hpos.le)
  have hrhs_eq : lam * Real.log (Fintype.card A) / (1 - γ) +
      (1 - γ)⁻¹ * (2 * Real.sqrt Ccov * (epsFitBar + eps0) +
        (6 * beta * Real.log (Fintype.card A) + 6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) +
          6 * Real.sqrt Ccov * Cvar) * (T : ℝ) ^ (-(1 / 3 : ℝ))) =
      lam * Real.log (Fintype.card A) / (1 - γ) +
        (2 * Real.sqrt Ccov / (1 - γ)) * (epsFitBar + eps0) +
        (1 - γ)⁻¹ *
          (6 * beta * Real.log (Fintype.card A) + 6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) +
            6 * Real.sqrt Ccov * Cvar) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  linarith

/-- Corollary F.11 (Annealed unregularized rate): when the fitting and critic
floors vanish ($\bar\epsilon_{\mathrm{fit}} = \epsilon_0 = 0$), the primitive constants
$C_\pi, C_{\mathrm{var}}, C_{\mathrm{cov}}$ remain uniformly bounded as $\lambda_T \to 0$, and
$\lambda_T \le c_\lambda T^{-1/3}$ with $\zeta = 2/3$, the unregularized average value gap is
$O(T^{-1/3})$. -/
theorem annealed_unregularized_rate (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (ρ₀ : PMF S) {Rmax beta cLam Cpi Cvar Ccov : ℝ}
    (hRmax : ∀ s a, |r s a| ≤ Rmax) (hbeta : 0 ≤ beta) (hcLam : 0 ≤ cLam) (hCvar : 0 ≤ Cvar)
    (hCcov : 0 ≤ Ccov) (lam : ℕ → ℝ) (hlam_pos : ∀ T : ℕ, 2 ≤ T → 0 < lam T)
    (hlam_rate : ∀ T : ℕ, 2 ≤ T → lam T ≤ cLam * (T : ℝ) ^ (-(1 / 3 : ℝ)))
    (Z : ℕ → ℕ → S → A → ℝ) (Ztilde Zcrit : ℕ → ℕ → S × A → ℝ) (πs : ℕ → ℕ → S → PMF A)
    (hread : ∀ T : ℕ, 2 ≤ T → ∀ t : ℕ, 2 ≤ t → πs T t = learnedReadout (lam T) beta (Z T) t)
    (hstab : ∀ T : ℕ, 2 ≤ T → PathStability (πs T) Cpi)
    (hrep : ∀ T : ℕ, 2 ≤ T →
      ReplayErrorBounds (2 / 3 : ℝ) 0 0 Cvar (fun k sa ↦ Z T k sa.1 sa.2) (Ztilde T) (Zcrit T)
        (replayBayesTarget P r hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ))
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ)))
    (πStar : S → PMF A)
    (hcov : ∀ T : ℕ, 2 ≤ T → ∀ t ∈ Finset.Icc 2 T,
      coverageCoeff (stateDist P hγ₀ hγ₁ ρ₀ πStar)
        (replayMarginal P hγ₀ hγ₁ ρ₀ (πs T) (2 / 3 : ℝ) t) ≤ ENNReal.ofReal Ccov) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℕ, 2 ≤ T →
      ((T : ℝ) - 1)⁻¹ * ∑ t ∈ Finset.Icc 2 T,
        (policyReturn P r hγ₀ hγ₁ ρ₀ πStar - policyReturn P r hγ₀ hγ₁ ρ₀ (πs T t)) ≤
        M * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hlogA_nn : 0 ≤ Real.log (Fintype.card A) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))
  have hCloc_nn : 0 ≤ locDriftConst γ Rmax Cpi (2 / 3 : ℝ) :=
    locDriftConst_nonneg_of_stability r hγ₀ (by norm_num) ρ₀ hRmax (hstab 2 le_rfl)
  refine ⟨cLam * Real.log (Fintype.card A) / (1 - γ) +
      (1 - γ)⁻¹ * (6 * beta * Real.log (Fintype.card A) +
        6 * locDriftConst γ Rmax Cpi (2 / 3 : ℝ) + 6 * Real.sqrt Ccov * Cvar),
      by positivity, fun T hT ↦ ?_⟩
  have hbd := unregularized_value_bound_two_thirds_rate P r hγ₀ hγ₁ ρ₀ hRmax
    (hlam_pos T hT) hbeta hCcov hCvar (Z T) (Ztilde T) (Zcrit T) (πs T) (hread T hT)
    (hstab T hT) (hrep T hT) πStar hT (hcov T hT)
  have hbias : lam T * Real.log (Fintype.card A) / (1 - γ) ≤
      (cLam * Real.log (Fintype.card A) / (1 - γ)) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (hlam_rate T hT)
      (div_nonneg hlogA_nn hpos.le)
    linarith [show lam T * (Real.log (Fintype.card A) / (1 - γ)) =
      lam T * Real.log (Fintype.card A) / (1 - γ) by ring,
      show cLam * (T : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log (Fintype.card A) / (1 - γ)) =
        (cLam * Real.log (Fintype.card A) / (1 - γ)) * (T : ℝ) ^ (-(1 / 3 : ℝ)) by ring]
  simp only [add_zero, mul_zero] at hbd
  linarith

end MainTheorems

end Papers.arxiv_2610_04638

end
end
