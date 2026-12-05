module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali, El Mahdi Chayti, Qiuyi Zhang,
Imane Rahali, and Omar Saadi, "Stochastic Zeroth-Order Optimization Under Heavy-Tailed Noise",
arXiv:2605.17394 (v1), https://arxiv.org/abs/2605.17394. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_17394.MomentumOneStep

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Hilbert-Space Vector Freedman, Stopped Fluctuations, and One-Step Clipping Bias

This module formalizes the Hilbert-space vector Freedman inequality (`lem:momentum-freedman`) with
explicit constant `C_F = 2` for `Real.log 2 ≤ η` and shifted quantile `η + Real.log 2` for
`0 < η`, together with the small-quantile sharpness counterexample
(`momentum_freedman_all_eta_pos_false`), the high-probability stopped weighted fluctuation bounds
(`lem:momentum-stopped-fluctuation`, `momU` with `C_U = 112`), and the localized one-step and
weighted clipping bias bounds (`lem:momentum-onestep-bias`, `momB` with
`C_B(p) = 2^(4 - p) / (p - 1)`).

## Main declarations

* **Vector Freedman inequality**: `Papers.«arxiv-2605.17394».momentum_freedman_ge`,
  `momentum_freedman_shifted`, `momentum_freedman_all_eta_pos_false`.
* **Fluctuation and bias scales**: `momU`, `momU_def`, `momB`, `momB_def`.
* **Stopped fluctuation and clipping bias**: `momentum_stopped_fluctuation_step_le`,
  `momentum_stopped_fluctuation_all_ge`, `momentum_onestep_bias_le`.

## Source correspondence

`main.tex` (`arXiv:2605.17394v1`):
* `\label{lem:momentum-freedman}` (`main.tex:3315-3335`): `momentum_freedman_ge`,
  `momentum_freedman_shifted`, `momentum_freedman_all_eta_pos_false` (see `README.md` Formalization
  Notes for the `Real.log 2 ≤ η` / shifted-quantile condition).
* `\label{app:momentum}` Setup (`main.tex:3123-3143`),
  `\label{lem:momentum-stopped-fluctuation}` (`main.tex:3337-3444`): `momU`,
  `momentum_stopped_fluctuation_step_le`, `momentum_stopped_fluctuation_all_ge`.
* `\label{lem:momentum-onestep-bias}` (`main.tex:3448-3475`): `momB`, `momentum_onestep_bias_le`
  (with `C_B(p) = 2^(4 - p) / (p - 1)`; see `README.md` Formalization Notes).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.Probability
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2605_17394

/-! ### 1. Vector Freedman Inequality (`lem:momentum-freedman`) and Sharpness -/

section VectorFreedman

/-- **Hilbert-space vector Freedman inequality (`lem:momentum-freedman`)** for `Real.log 2 ≤ η`
with explicit constant `C_F = 2`. -/
theorem momentum_freedman_ge {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R V η : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0) {n : ℕ}
    (hQV : MeasureTheory.pinelisQuadVar X ℱ P n ≤ᵐ[P] fun _ ↦ V) (hη : Real.log 2 ≤ η) :
    1 - Real.exp (-η) ≤ P.real {ω |
      ‖∑ j ∈ Finset.range n, X j ω‖ ≤ 2 * (Real.sqrt (V * η) + R * η)} :=
  MeasureTheory.measureReal_norm_sum_hilbert_le_two_mul_ge_one_sub_exp
    hX_meas hR hV hX_bdd hX_mean hQV hη

/-- **Shifted-quantile Hilbert-space vector Freedman inequality** valid for every `0 < η` with
quantile shift `η + Real.log 2`. -/
theorem momentum_freedman_shifted {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → H}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) {R V η : ℝ} (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hX_bdd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ R) (hX_mean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0) {n : ℕ}
    (hQV : MeasureTheory.pinelisQuadVar X ℱ P n ≤ᵐ[P] fun _ ↦ V) (hη : 0 < η) :
    P.real {ω | Real.sqrt (2 * V * (η + Real.log 2)) + 2 / 3 * R * (η + Real.log 2) <
      ‖∑ j ∈ Finset.range n, X j ω‖} ≤ Real.exp (-η) :=
  MeasureTheory.measureReal_norm_sum_hilbert_gt_quantile_le_exp_neg
    hX_meas hR hV hX_bdd hX_mean hQV hη

/-- **Small-quantile sharpness:** in any nontrivial Hilbert space, no absolute constant `C_F > 0`
makes `1 - exp(-η) ≤ P(‖∑ X_j‖ ≤ C_F (√(V η) + R η))` hold uniformly for all `η > 0`. -/
theorem momentum_freedman_all_eta_pos_false
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → H),
      IsProbabilityMeasure P ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (X k)) ∧
      (∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ 1) ∧ (∀ k, P[X k | ℱ k] =ᵐ[P] 0) ∧
      (MeasureTheory.pinelisQuadVar X ℱ P 1 ≤ᵐ[P] fun _ ↦ (1 : ℝ)) ∧
      ¬ ∃ C_F > (0 : ℝ), ∀ η > (0 : ℝ),
        1 - Real.exp (-η) ≤ P.real {ω |
          ‖∑ j ∈ Finset.range 1, X j ω‖ ≤ C_F * (Real.sqrt (1 * η) + 1 * η)} :=
  MeasureTheory.not_exists_const_hilbert_freedman_all_eta_pos H

end VectorFreedman

/-! ### 2. Stopped Weighted Fluctuation and One-Step Clipping Bias -/

section StoppedFluctuationAndBias

/-- High-probability fluctuation radius `U` (`C_U = 112`)
for the stopped momentum noise `z_t`. -/
def momU (d M : ℕ) (p L Δbar₀ σ μ β δ : ℝ) (T : ℕ) : ℝ :=
  112 * estScale d L Δbar₀ σ μ *
    (((1 - β) * Real.log (2 * (T : ℝ) / δ)) / (M : ℝ)) ^ ((p - 1) / p) *
    Real.sqrt (1 + Real.log ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))))

/-- Definitional formula for `momU`. -/
theorem momU_def (d M : ℕ) (p L Δbar₀ σ μ β δ : ℝ) (T : ℕ) :
    momU d M p L Δbar₀ σ μ β δ T =
      112 * estScale d L Δbar₀ σ μ *
        (((1 - β) * Real.log (2 * (T : ℝ) / δ)) / (M : ℝ)) ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ)))) := by
  rfl

/-- High-probability one-step and weighted clipping bias bound `B`
(`C_B(p) = 2^(4 - p) / (p - 1)`). -/
def momB (d M : ℕ) (p L Δbar₀ σ μ β δ : ℝ) (T : ℕ) : ℝ :=
  2 ^ (4 - p) / (p - 1) * estScale d L Δbar₀ σ μ *
    (((1 - β) * Real.log (2 * (T : ℝ) / δ)) / (M : ℝ)) ^ ((p - 1) / p)

/-- Definitional formula for `momB`. -/
theorem momB_def (d M : ℕ) (p L Δbar₀ σ μ β δ : ℝ) (T : ℕ) :
    momB d M p L Δbar₀ σ μ β δ T =
      2 ^ (4 - p) / (p - 1) * estScale d L Δbar₀ σ μ *
        (((1 - β) * Real.log (2 * (T : ℝ) / δ)) / (M : ℝ)) ^ ((p - 1) / p) := by
  rfl

private lemma lex_div_succ {M s : ℕ} (hM : 0 < M) (hs : 1 ≤ s) (ℓ : Fin M) :
    ((s - 1) * M + ℓ.1) / M + 1 = s := by
  have hd : ((s - 1) * M + ℓ.1) / M = s - 1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt ℓ.2, zero_add]
  omega

private lemma lex_mod_fin {M s : ℕ} (hM : 0 < M) (ℓ : Fin M) :
    (⟨((s - 1) * M + ℓ.1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ℓ := by
  ext; simp [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ℓ.2]

private lemma geom_sum_Icc_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) ≤ 1 := by
  have hsum : ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) = ∑ j ∈ Finset.range t, β ^ j :=
    Finset.sum_bij (fun s _ ↦ t - s)
      (fun s hs ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hs).1; have := (Finset.mem_Icc.mp hs).2; omega))
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).2; omega)
      (fun j hj ↦ ⟨t - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega,
        Nat.sub_le t j⟩, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, geom_sum_eq hβ1.ne]
  have hmul : (1 - β) * ((β ^ t - 1) / (β - 1)) = 1 - β ^ t := by
    field_simp [sub_ne_zero.mpr hβ1.ne]; ring
  rw [hmul]; linarith [pow_nonneg hβ0 t]

private lemma geom_sq_sum_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    (1 - β) ^ 2 * ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2 ≤ 1 - β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hle : ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) :=
    Finset.sum_le_sum fun s _ ↦
      pow_le_of_le_one (pow_nonneg hβ0 _) (pow_le_one₀ hβ0 hβ1.le) two_ne_zero
  calc (1 - β) ^ 2 * ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2
      = (1 - β) * ((1 - β) * ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2) := by ring
    _ ≤ (1 - β) * ((1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle h1β.le) h1β.le
    _ ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left (geom_sum_Icc_le_inv_one_sub hβ0 hβ1 t) h1β.le
    _ = 1 - β := mul_one _

private lemma sum_range_mul_eq_Icc_fin {G : Type*} [AddCommMonoid G] (M t : ℕ) (f : ℕ → G) :
    ∑ k ∈ Finset.range (t * M), f k =
      ∑ s ∈ Finset.Icc 1 t, ∑ ℓ : Fin M, f ((s - 1) * M + ℓ.1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by ext x; simp; omega
    rw [Nat.succ_mul, Finset.sum_range_add, ih, hIcc, Finset.sum_insert (by simp), add_comm,
      Nat.add_sub_cancel, Fin.sum_univ_eq_sum_range (fun ℓ ↦ f (n * M + ℓ))]

private lemma mom_freedman_thresh_le {d M T : ℕ} {p L Δbar₀ σ μ β δ : ℝ}
    (hp1 : 1 < p) (hS_pos : 0 < dirScale d L Δbar₀ σ μ)
    (h1β_pos : 0 < 1 - β) (hlam_pos : 0 < Real.log (2 * (T : ℝ) / δ))
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) :
    let S_μ := dirScale d L Δbar₀ σ μ
    let lam := Real.log (2 * (T : ℝ) / δ)
    let τ := 8 * S_μ * ((M : ℝ) / ((1 - β) * lam)) ^ (1 / p)
    let R := 2 * (d : ℝ) * τ * (1 - β) / (M : ℝ)
    let V := (1 - β) * (64 * (d : ℝ) ^ 2 / (M : ℝ) * S_μ ^ p * τ ^ (2 - p) *
      (1 + Real.log (τ / S_μ)))
    2 * (Real.sqrt (V * lam) + R * lam) ≤ momU d M p L Δbar₀ σ μ β δ T := by
  intro S_μ lam τ R V
  let q := ((1 - β) * lam) / (M : ℝ)
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hM_pos : 0 < (M : ℝ) := (mul_pos h1β_pos hlam_pos).trans_le hM_ge
  have hq_pos : 0 < q := by positivity
  have hinv_ge_one : 1 ≤ (M : ℝ) / ((1 - β) * lam) :=
    (one_le_div (mul_pos h1β_pos hlam_pos)).mpr hM_ge
  have hq_inv : (M : ℝ) / ((1 - β) * lam) = q⁻¹ := by dsimp [q]; field_simp
  have hτ_ge4 : 4 * S_μ ≤ τ := by
    have : 1 ≤ ((M : ℝ) / ((1 - β) * lam)) ^ (1 / p) := Real.one_le_rpow hinv_ge_one (by positivity)
    dsimp [τ]; nlinarith
  have hlog_inv_nonneg : 0 ≤ Real.log (q⁻¹) := Real.log_nonneg (hq_inv ▸ hinv_ge_one)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + Real.log (q⁻¹)) := Real.one_le_sqrt.mpr (by linarith)
  have hlog_tau_nonneg : 0 ≤ 1 + Real.log (τ / S_μ) := by
    have : 0 ≤ Real.log (τ / S_μ) := Real.log_nonneg ((one_le_div hS_pos).mpr (by linarith))
    linarith
  have hR_lam : R * lam = 16 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) := by
    have hexp : 1 + -(1 / p) = (p - 1) / p := by field_simp [hp_pos.ne']; ring
    calc R * lam = 16 * ((d : ℝ) * S_μ) * (q * (q⁻¹) ^ (1 / p)) := by
          dsimp [R, τ, q]; rw [hq_inv]; ring
      _ = 16 * estScale d L Δbar₀ σ μ * (q ^ (1 : ℝ) * q ^ (-(1 / p))) := by
          rw [estScale_def, Real.rpow_one, Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le]
      _ = 16 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) := by rw [← Real.rpow_add hq_pos, hexp]
  have hlog_tau : 1 + Real.log (τ / S_μ) ≤ (199 / 64) * (1 + Real.log (q⁻¹)) := by
    have hdiv_eq : τ / S_μ = 8 * (q⁻¹) ^ (1 / p) := by
      dsimp [τ]; rw [hq_inv]; field_simp [show S_μ ≠ 0 from hS_pos.ne']
    have hlog2 : Real.log 2 ≤ 45 / 64 := by
      calc Real.log 2 ≤ Real.log ((65 / 64 : ℝ) ^ (45 : ℕ)) :=
            Real.log_le_log zero_lt_two (by norm_num)
        _ = 45 * Real.log (65 / 64 : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 45 * ((65 / 64 : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        _ = 45 / 64 := by norm_num
    have hlog8 : Real.log 8 ≤ 3 * (45 / 64) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    have h1p_le1 : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
    rw [hdiv_eq, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr hq_pos) _).ne',
      Real.log_rpow (inv_pos.mpr hq_pos)]
    nlinarith
  have hest_nonneg : 0 ≤ estScale d L Δbar₀ σ μ := by rw [estScale_def]; positivity
  have hV_lam : Real.sqrt (V * lam) ≤
      40 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) * Real.sqrt (1 + Real.log (q⁻¹)) := by
    have hexp2 : 1 + -(2 - p) / p = 2 * ((p - 1) / p) := by field_simp [hp_pos.ne']; ring
    have h8_le : (8 : ℝ) ^ (2 - p) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 8)
    have hV_eq : V * lam =
        64 * (d : ℝ) ^ 2 * 8 ^ (2 - p) * (S_μ ^ p * S_μ ^ (2 - p)) *
          (q * ((q⁻¹) ^ (1 / p)) ^ (2 - p)) * (1 + Real.log (τ / S_μ)) := by
      dsimp [V, τ, q]; rw [hq_inv]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hq_pos.le) _),
        Real.mul_rpow (by positivity) hS_pos.le]; ring
    have hSp : S_μ ^ p * S_μ ^ (2 - p) = S_μ ^ 2 := by
      rw [← Real.rpow_add hS_pos, show p + (2 - p) = (2 : ℝ) by ring, Real.rpow_two]
    have hqp : q * ((q⁻¹) ^ (1 / p)) ^ (2 - p) = (q ^ ((p - 1) / p)) ^ 2 := by
      rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, ← Real.rpow_mul hq_pos.le,
        show -(1 / p) * (2 - p) = -(2 - p) / p by ring]
      nth_rw 1 [← Real.rpow_one q]
      rw [← Real.rpow_add hq_pos, hexp2, mul_comm, Real.rpow_mul hq_pos.le,
        Real.rpow_two (q ^ ((p - 1) / p))]
    have hV_le_sq : V * lam ≤ (40 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) *
        Real.sqrt (1 + Real.log (q⁻¹))) ^ 2 := by
      rw [hV_eq, hSp, hqp, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), estScale_def]
      have h1 : 64 * (d : ℝ) ^ 2 * 8 ^ (2 - p) * S_μ ^ 2 * (q ^ ((p - 1) / p)) ^ 2 ≤
          64 * (d : ℝ) ^ 2 * 8 * S_μ ^ 2 * (q ^ ((p - 1) / p)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h8_le
          (by positivity : 0 ≤ 64 * (d : ℝ) ^ 2 * S_μ ^ 2 * (q ^ ((p - 1) / p)) ^ 2); linarith
      calc 64 * (d : ℝ) ^ 2 * 8 ^ (2 - p) * S_μ ^ 2 * (q ^ ((p - 1) / p)) ^ 2 *
            (1 + Real.log (τ / S_μ))
          ≤ 64 * (d : ℝ) ^ 2 * 8 * S_μ ^ 2 * (q ^ ((p - 1) / p)) ^ 2 *
              ((199 / 64) * (1 + Real.log (q⁻¹))) :=
            mul_le_mul h1 hlog_tau hlog_tau_nonneg (by positivity)
        _ ≤ 40 ^ 2 * ((d : ℝ) * S_μ) ^ 2 * (q ^ ((p - 1) / p)) ^ 2 * (1 + Real.log (q⁻¹)) := by
            nlinarith [sq_nonneg ((d : ℝ) * S_μ * q ^ ((p - 1) / p))]
    exact (Real.sqrt_le_sqrt hV_le_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hR_le : R * lam ≤
      16 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) * Real.sqrt (1 + Real.log (q⁻¹)) := by
    have := mul_le_mul_of_nonneg_left hsqrt_ge1
      (by positivity : 0 ≤ 16 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p)); linarith
  rw [momU_def]
  calc 2 * (Real.sqrt (V * lam) + R * lam)
      ≤ 112 * estScale d L Δbar₀ σ μ * q ^ ((p - 1) / p) * Real.sqrt (1 + Real.log (q⁻¹)) := by
        linarith
    _ = 112 * estScale d L Δbar₀ σ μ *
          (((1 - β) * Real.log (2 * (T : ℝ) / δ)) / (M : ℝ)) ^ ((p - 1) / p) *
          Real.sqrt (1 + Real.log ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ)))) := by
        dsimp only [q, lam]; rw [hq_inv]

/-- **Single-step stopped weighted fluctuation tail bound (`lem:momentum-stopped-fluctuation`,
part 1):** for `1 ≤ t ≤ T - 1`, `P.real {ω | momU ... < ‖z_t ω‖} ≤ δ / (2 * T)`. -/
theorem momentum_stopped_fluctuation_step_le {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hM : 0 < M) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ)) (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ) (t : ℕ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let τ := 8 * dirScale d L Δbar₀ σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p)
    P.real {ω | momU d M p L Δbar₀ σ μ β δ T <
      ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖} ≤ δ / (2 * (T : ℝ)) := by
  intro Δbar₀ τ
  let ℱ := momFiltration b₀ b hb₀ hb
  let ℋ := momLexFiltration b₀ b hM hb₀ hb
  let S_μ := dirScale d L Δbar₀ σ μ
  let lam := Real.log (2 * (T : ℝ) / δ)
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hp_pos : 0 < p := zero_lt_one.trans hN.one_lt_p
  have hT_pos : 0 < (T : ℝ) := by positivity
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hlam_ge : Real.log 2 ≤ lam := Real.log_le_log zero_lt_two
    ((le_div_iff₀ hδ0).mpr (by linarith [hδ1, show (4 : ℝ) ≤ T by exact_mod_cast hT]))
  have hlam_pos : 0 < lam := (Real.log_pos one_lt_two).trans_le hlam_ge
  have hτ_ge4 : 4 * S_μ ≤ τ := by
    have hinv : 1 ≤ (M : ℝ) / ((1 - β) * lam) := (one_le_div (mul_pos h1β_pos hlam_pos)).mpr hM_ge
    have hrpow : 1 ≤ ((M : ℝ) / ((1 - β) * lam)) ^ (1 / p) := Real.one_le_rpow hinv (by positivity)
    dsimp [τ]; nlinarith
  have hτ0 : 0 ≤ τ := (mul_pos (by norm_num : (0 : ℝ) < 4) hS_pos).le.trans hτ_ge4
  let x : ℕ → Ω → MomVec d := fun s ω ↦
    momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s
  let Z : ℕ → Fin M → Ω → MomVec d := fun s ℓ ω ↦
    scalarClip τ (twoPointSample μ F (x s ω) (b s ω ℓ).1 (b s ω ℓ).2) • ((b s ω ℓ).1 : MomVec d)
  let W : ℕ → Fin M → Ω → MomVec d := fun s ℓ ω ↦
    ((d : ℝ) / (M : ℝ)) • (Z s ℓ ω - momZbar ℙ μ τ F (x s ω))
  let E_loc : ℕ → Set Ω := fun s ↦ {ω | momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω}
  let X : ℕ → Ω → MomVec d := fun k ω ↦
    if k < t * M then (β ^ (t - (k / M + 1)) * (1 - β)) •
      (E_loc (k / M + 1)).indicator (W (k / M + 1) ⟨k % M, Nat.mod_lt k hM⟩) ω else 0
  have hx_pred : ∀ s, 1 ≤ s → Measurable[ℱ (s - 1)] (x s) :=
    (momentumRscZoIter_measurable_pred hF α β μ τ₀ τ x₀ b₀ b hb₀ hb).2.2.2
  have hE_meas : ∀ s, 1 ≤ s → MeasurableSet[ℱ (s - 1)] (E_loc s) := fun s hs ↦
    measurableSet_momLocPred hF α β μ τ₀ τ Δbar₀ x₀ b₀ b hb₀ hb hs
  have hFs1_le_Hk : ∀ k, ℱ (k / M) ≤ ℋ k := fun k ↦ by
    rw [← momLexFiltration_mul_eq_momFiltration b₀ b hM hb₀ hb (k / M), mul_comm (k / M) M]
    exact ℋ.mono (Nat.mul_div_le k M)
  have hW_meas : ∀ s, 1 ≤ s → ∀ ℓ, Measurable[ℱ s] (W s ℓ) := fun s hs1 ℓ ↦ by
    have hxs_m : Measurable[ℱ s] (x s) := (hx_pred s hs1).mono (ℱ.mono (Nat.sub_le s 1)) le_rfl
    have hbs_m : Measurable[ℱ s] (fun ω ↦ b s ω ℓ) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs1)
      refine Measurable.of_comap_le ?_; rw [momFiltration_def]
      exact le_sup_of_le_right (le_iSup₂_of_le (r + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos r, le_rfl⟩)
        (le_iSup (f := fun ℓ' : Fin M ↦
          MeasurableSpace.comap (fun ω ↦ b (r + 1) ω ℓ') inferInstance) ℓ))
    exact (((stronglyMeasurable_clipSample_prod hF μ τ).comp_measurable
      (hxs_m.prodMk hbs_m)).measurable.sub
      ((stronglyMeasurable_momZbar hF μ τ).measurable.comp hxs_m)).const_smul ((d : ℝ) / (M : ℝ))
  have hX_meas : ∀ k, StronglyMeasurable[ℋ (k + 1)] (X k) := fun k ↦ by
    dsimp only [X]; split_ifs with hk
    · set s := k / M + 1
      have hFs1_le : ℱ (s - 1) ≤ ℋ (k + 1) := by
        rw [Nat.add_sub_cancel]; exact (hFs1_le_Hk k).trans (ℋ.mono (Nat.le_succ k))
      have hxs_m : Measurable[ℋ (k + 1)] (x s) := (hx_pred s (Nat.succ_pos _)).mono hFs1_le le_rfl
      have hbs_m : Measurable[ℋ (k + 1)] (fun ω ↦ b s ω ⟨k % M, Nat.mod_lt k hM⟩) := by
        refine Measurable.of_comap_le ?_; rw [momLexFiltration_def]
        exact le_sup_of_le_right (le_iSup (f := fun j : Fin (k + 1) ↦ MeasurableSpace.comap
          (fun ω ↦ b (j.1 / M + 1) ω ⟨j.1 % M, Nat.mod_lt j.1 hM⟩) inferInstance)
          ⟨k, Nat.lt_succ_self k⟩)
      have hW_sm : StronglyMeasurable[ℋ (k + 1)] (W s ⟨k % M, Nat.mod_lt k hM⟩) :=
        (((stronglyMeasurable_clipSample_prod hF μ τ).comp_measurable
          (hxs_m.prodMk hbs_m)).sub
          ((stronglyMeasurable_momZbar hF μ τ).comp_measurable hxs_m)).const_smul
          ((d : ℝ) / (M : ℝ))
      exact (hW_sm.indicator (hFs1_le _ (hE_meas s (Nat.succ_pos _)))).const_smul
        (β ^ (t - s) * (1 - β))
    · exact stronglyMeasurable_const
  let R : ℝ := 2 * (d : ℝ) * τ * (1 - β) / (M : ℝ)
  have hR : 0 ≤ R := by positivity
  have hW_bdd : ∀ s ℓ ω, ‖W s ℓ ω‖ ≤ 2 * (d : ℝ) * τ / (M : ℝ) := fun s ℓ ω ↦ by
    dsimp only [W]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hM_pos.le)]
    calc (d : ℝ) / (M : ℝ) * ‖Z s ℓ ω - momZbar ℙ μ τ F (x s ω)‖
        ≤ (d : ℝ) / (M : ℝ) * (2 * τ) := mul_le_mul_of_nonneg_left
          (by linarith [norm_sub_le (Z s ℓ ω) (momZbar ℙ μ τ F (x s ω)),
            norm_clipSample_le hτ0 μ F (x s ω) (b s ω ℓ), norm_momZbar_le ℙ hτ0 μ F (x s ω)])
          (div_nonneg (Nat.cast_nonneg d) hM_pos.le)
      _ = 2 * (d : ℝ) * τ / (M : ℝ) := by ring
  have hX_bdd : ∀ k, ∀ᵐ ω ∂P, ‖X k ω‖ ≤ R := fun k ↦ ae_of_all P fun ω ↦ by
    dsimp only [X]; split_ifs with hk
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hβ0 _) h1β_pos.le)]
      have hind_le : ‖(E_loc (k / M + 1)).indicator
          (W (k / M + 1) ⟨k % M, Nat.mod_lt k hM⟩) ω‖ ≤ 2 * (d : ℝ) * τ / (M : ℝ) := by
        by_cases hω : ω ∈ E_loc (k / M + 1)
        · rw [Set.indicator_of_mem hω]; exact hW_bdd _ _ ω
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity
      calc β ^ (t - (k / M + 1)) * (1 - β) *
            ‖(E_loc (k / M + 1)).indicator (W (k / M + 1) ⟨k % M, Nat.mod_lt k hM⟩) ω‖
          ≤ 1 * (1 - β) * (2 * (d : ℝ) * τ / (M : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hβ0 hβ1.le) h1β_pos.le) hind_le
              (norm_nonneg _) (mul_nonneg zero_le_one h1β_pos.le)
        _ = R := by dsimp [R]; ring
    · rw [norm_zero]; exact hR
  have hW_mean : ∀ k, P[W (k / M + 1) ⟨k % M, Nat.mod_lt k hM⟩ | ℋ k] =ᵐ[P] 0 := fun k ↦ by
    set s := k / M + 1
    have hxs_m : Measurable[ℋ k] (x s) := by
      have := hx_pred s (Nat.succ_pos _); rw [Nat.add_sub_cancel] at this
      exact this.mono (hFs1_le_Hk k) le_rfl
    have hZ_int : Integrable (Z s ⟨k % M, Nat.mod_lt k hM⟩) P :=
      Integrable.of_bound ((stronglyMeasurable_clipSample_prod hF μ τ).comp_measurable
        ((hxs_m.mono (ℋ.le k) le_rfl).prodMk (hb s _))).aestronglyMeasurable τ
        (ae_of_all P fun ω ↦ norm_clipSample_le hτ0 μ F (x s ω) (b s ω _))
    have hZb_int : Integrable (fun ω ↦ momZbar ℙ μ τ F (x s ω)) P :=
      Integrable.of_bound ((stronglyMeasurable_momZbar hF μ τ).comp_measurable
        (hxs_m.mono (ℋ.le k) le_rfl)).aestronglyMeasurable τ
        (ae_of_all P fun ω ↦ norm_momZbar_le ℙ hτ0 μ F (x s ω))
    change P[((d : ℝ) / (M : ℝ)) • (Z s ⟨k % M, Nat.mod_lt k hM⟩ -
      fun ω ↦ momZbar ℙ μ τ F (x s ω)) | ℋ k] =ᵐ[P] 0
    filter_upwards [condExp_smul ((d : ℝ) / (M : ℝ))
      (Z s ⟨k % M, Nat.mod_lt k hM⟩ - fun ω ↦ momZbar ℙ μ τ F (x s ω)) (ℋ k),
      condExp_sub hZ_int hZb_int (ℋ k),
      condExp_clipSample_ae_eq_momZbar (μ := μ) hF hτ0 (ℋ.le k) hxs_m
        (hb s ⟨k % M, Nat.mod_lt k hM⟩) (indep_comap_momLexFiltration b₀ b hM hb₀ hb hindep k)
        (hlaw s ⟨k % M, Nat.mod_lt k hM⟩),
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℋ.le k)
        ((stronglyMeasurable_momZbar hF μ τ).comp_measurable hxs_m) hZb_int)] with ω h1 h2 h3 h4
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 h4 ⊢
    dsimp only [Function.comp_def] at h4
    rw [h1, h2, h3, h4, sub_self, smul_zero]
  have hX_mean : ∀ k, P[X k | ℋ k] =ᵐ[P] 0 := fun k ↦ by
    dsimp only [X]; split_ifs with hk
    · set s := k / M + 1
      have hEs_m : MeasurableSet[ℋ k] (E_loc s) := by
        have := hE_meas s (Nat.succ_pos _); rw [Nat.add_sub_cancel] at this
        exact hFs1_le_Hk k _ this
      have hW_int : Integrable (W s ⟨k % M, Nat.mod_lt k hM⟩) P :=
        Integrable.of_bound
          ((hW_meas s (Nat.succ_pos _) _).mono (ℱ.le s) le_rfl).aestronglyMeasurable
          (2 * (d : ℝ) * τ / (M : ℝ)) (ae_of_all P (hW_bdd s _))
      filter_upwards [condExp_smul (β ^ (t - s) * (1 - β))
        ((E_loc s).indicator (W s ⟨k % M, Nat.mod_lt k hM⟩)) (ℋ k),
        condExp_indicator hW_int hEs_m, hW_mean k] with ω h1 h2 h3
      change P[(β ^ (t - s) * (1 - β)) •
        (E_loc s).indicator (W s ⟨k % M, Nat.mod_lt k hM⟩) | ℋ k] ω = 0
      rw [h1]; change (β ^ (t - s) * (1 - β)) •
        P[(E_loc s).indicator (W s ⟨k % M, Nat.mod_lt k hM⟩) | ℋ k] ω = 0; rw [h2]
      by_cases hω : ω ∈ E_loc s
      · rw [Set.indicator_of_mem hω]
        change (β ^ (t - s) * (1 - β)) •
          P[W (k / M + 1) ⟨k % M, Nat.mod_lt k hM⟩ | ℋ k] ω = 0
        rw [h3, Pi.zero_apply, smul_zero]
      · rw [Set.indicator_of_notMem hω, smul_zero]
    · rw [condExp_const (ℋ.le k)]; rfl
  let V_step : ℝ :=
    64 * (d : ℝ) ^ 2 / (M : ℝ) * S_μ ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S_μ))
  let V : ℝ := (1 - β) * V_step
  have hV_step : 0 ≤ V_step := by
    have : 0 ≤ Real.log (τ / S_μ) := Real.log_nonneg ((one_le_div hS_pos).mpr (by linarith))
    dsimp [V_step]; positivity
  have hV : 0 ≤ V := mul_nonneg h1β_pos.le hV_step
  have hQV : MeasureTheory.pinelisQuadVar X ℋ P (t * M) ≤ᵐ[P] fun _ ↦ V := by
    have heach_k : ∀ k ∈ Finset.range (t * M), ∀ᵐ ω ∂P,
        P[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℋ k] ω ≤
          (β ^ (t - (k / M + 1)) * (1 - β)) ^ 2 * (V_step / (M : ℝ)) := fun k hk ↦ by
      have hk_lt : k < t * M := Finset.mem_range.mp hk
      set s := k / M + 1
      have hEs_m : MeasurableSet[ℋ k] (E_loc s) := by
        have := hE_meas s (Nat.succ_pos _); rw [Nat.add_sub_cancel] at this
        exact hFs1_le_Hk k _ this
      have hxs_m : Measurable[ℋ k] (x s) := by
        have := hx_pred s (Nat.succ_pos _); rw [Nat.add_sub_cancel] at this
        exact this.mono (hFs1_le_Hk k) le_rfl
      have hX_sq : (fun ω' ↦ ‖X k ω'‖ ^ 2) =
          ((β ^ (t - s) * (1 - β)) ^ 2) •
            (E_loc s).indicator (fun ω' ↦ ‖W s ⟨k % M, Nat.mod_lt k hM⟩ ω'‖ ^ 2) :=
        funext fun ω' ↦ by
          dsimp only [X, s]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk_lt h)]
          dsimp only [Pi.smul_apply, smul_eq_mul]
          by_cases hω' : ω' ∈ E_loc (k / M + 1)
          · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω', norm_smul,
              Real.norm_of_nonneg (mul_nonneg (pow_nonneg hβ0 _) h1β_pos.le), mul_pow]
          · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω',
              smul_zero, norm_zero, mul_zero]; norm_num
      have hWsq_int : Integrable (fun ω' ↦ ‖W s ⟨k % M, Nat.mod_lt k hM⟩ ω'‖ ^ 2) P :=
        Integrable.of_bound (((hW_meas s (Nat.succ_pos _) _).mono
          (ℱ.le s) le_rfl).norm.pow_const 2).aestronglyMeasurable
          ((2 * (d : ℝ) * τ / (M : ℝ)) ^ 2) (ae_of_all P fun ω' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hW_bdd s _ ω') 2)
      have hWsq_eq : (fun ω' ↦ ‖W s ⟨k % M, Nat.mod_lt k hM⟩ ω'‖ ^ 2) =
          ((d : ℝ) / (M : ℝ)) ^ 2 •
            fun ω' ↦ ‖Z s ⟨k % M, Nat.mod_lt k hM⟩ ω' -
              momZbar ℙ μ τ F (x s ω')‖ ^ 2 := funext fun ω' ↦ by
        dsimp only [W, Pi.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg d) hM_pos.le), mul_pow,
          smul_eq_mul]
      rw [hX_sq]
      filter_upwards [condExp_smul ((β ^ (t - s) * (1 - β)) ^ 2)
        ((E_loc s).indicator (fun ω' ↦ ‖W s ⟨k % M, Nat.mod_lt k hM⟩ ω'‖ ^ 2)) (ℋ k),
        condExp_indicator hWsq_int hEs_m,
        condExp_congr_ae (EventuallyEq.of_eq hWsq_eq),
        condExp_smul (((d : ℝ) / (M : ℝ)) ^ 2)
          (fun ω' ↦ ‖Z s ⟨k % M, Nat.mod_lt k hM⟩ ω' - momZbar ℙ μ τ F (x s ω')‖ ^ 2) (ℋ k),
        condExp_norm_sub_momZbar_sq_ae_eq (μ := μ) hF hτ0 (ℋ.le k) hxs_m
          (hb s ⟨k % M, Nat.mod_lt k hM⟩) (indep_comap_momLexFiltration b₀ b hM hb₀ hb hindep k)
          (hlaw s ⟨k % M, Nat.mod_lt k hM⟩)] with ω h1 h2 h3 h4 h5
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hω : ω ∈ E_loc s
      · rw [Set.indicator_of_mem hω, h3, h4, h5]
        have hloc_s : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω := hω
        rw [momLocPred_def] at hloc_s
        have hint_le :=
          integral_norm_clipSample_sub_momZbar_sq_le hF hbdd hN hμ (hloc_s s le_rfl) hτ_ge4
        calc ((d : ℝ) / (M : ℝ)) ^ 2 * _
            ≤ ((d : ℝ) / (M : ℝ)) ^ 2 *
                (64 * S_μ ^ p * τ ^ (2 - p) * (1 + Real.log (τ / S_μ))) :=
              mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
          _ = V_step / (M : ℝ) := by dsimp [V_step]; field_simp [hM_pos.ne']
      · rw [Set.indicator_of_notMem hω]; exact div_nonneg hV_step hM_pos.le
    filter_upwards [(Finset.eventually_all (Finset.range (t * M))).mpr heach_k] with ω hω
    rw [MeasureTheory.pinelisQuadVar_def]
    calc ∑ k ∈ Finset.range (t * M), P[fun ω' ↦ ‖X k ω'‖ ^ 2 | ℋ k] ω
        ≤ ∑ k ∈ Finset.range (t * M),
            (β ^ (t - (k / M + 1)) * (1 - β)) ^ 2 * (V_step / (M : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ hω k hk
      _ = ∑ s ∈ Finset.Icc 1 t, ∑ ℓ : Fin M,
            (β ^ (t - (((s - 1) * M + ℓ.1) / M + 1)) * (1 - β)) ^ 2 * (V_step / (M : ℝ)) :=
          sum_range_mul_eq_Icc_fin M t _
      _ = ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) ^ 2 * V_step := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp_rw [lex_div_succ hM (Finset.mem_Icc.mp hs).1]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hM_pos.ne']
      _ = ((1 - β) ^ 2 * ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s)) ^ 2) * V_step := by
          rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 - β) * V_step :=
          mul_le_mul_of_nonneg_right (geom_sq_sum_le_inv_one_sub hβ0 hβ1 t) hV_step
  have hsum_X : ∀ ω, ∑ k ∈ Finset.range (t * M), X k ω =
      momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω := fun ω ↦ by
    rw [sum_range_mul_eq_Icc_fin M t (fun k ↦ X k ω), momStoppedFluct_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs1, hst⟩ := Finset.mem_Icc.mp hs
    have hlt : ∀ ℓ : Fin M, (s - 1) * M + ℓ.1 < t * M := fun ℓ ↦ by
      calc (s - 1) * M + ℓ.1 < (s - 1) * M + M := Nat.add_lt_add_left ℓ.2 _
        _ = s * M := by cases s with | zero => omega | succ r => simp [Nat.succ_mul]
        _ ≤ t * M := Nat.mul_le_mul_right M hst
    have hW_sum : ∑ ℓ : Fin M, W s ℓ ω =
        momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs1)
      rw [momNoiseErr_def, momentumRscZoGrad_succ, rscZoEstimator_def, momCondMean_def]
      dsimp only [W, Z, x]; rw [Finset.smul_sum]; simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ M, smul_smul, mul_div_cancel₀ _ hM_pos.ne']
    calc ∑ ℓ : Fin M, X ((s - 1) * M + ℓ.1) ω
        = (β ^ (t - s) * (1 - β)) • ∑ ℓ : Fin M, (E_loc s).indicator (W s ℓ) ω := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp only [X, hlt ℓ, ↓reduceIte, lex_div_succ hM hs1 ℓ, lex_mod_fin hM ℓ]
      _ = (β ^ (t - s) * (1 - β)) •
            @ite _ (momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω) (Classical.propDecidable _)
              (momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) 0 := by
          congr 1; by_cases hω : ω ∈ E_loc s
          · have hmem : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω := hω; simp [hω, hmem, hW_sum]
          · have hmem : ¬ momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω := hω; simp [hω, hmem]
  have hthresh : 2 * (Real.sqrt (V * lam) + R * lam) ≤ momU d M p L Δbar₀ σ μ β δ T :=
    mom_freedman_thresh_le hN.one_lt_p hS_pos h1β_pos hlam_pos hM_ge
  have hfr := momentum_freedman_ge hX_meas hR hV hX_bdd hX_mean hQV hlam_ge
  let E_good : Set Ω := {ω | ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖ ≤
    momU d M p L Δbar₀ σ μ β δ T}
  have hE_good_meas : MeasurableSet E_good := by
    have hsum_sm : StronglyMeasurable[ℋ (t * M)] (fun ω ↦ ∑ k ∈ Finset.range (t * M), X k ω) :=
      Finset.stronglyMeasurable_fun_sum (Finset.range (t * M)) fun k hk ↦
        (hX_meas k).mono (ℋ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
    have hnorm_m : Measurable (fun ω ↦ ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖) := by
      simp_rw [← hsum_X]; exact ((hsum_sm.mono (ℋ.le (t * M))).measurable).norm
    exact hnorm_m measurableSet_Iic
  have hgood_ge : 1 - Real.exp (-lam) ≤ P.real E_good :=
    hfr.trans (measureReal_mono fun ω hω ↦ by
      simp only [E_good, Set.mem_ofPred_eq] at hω ⊢; rw [← hsum_X ω]; exact hω.trans hthresh)
  have hcompl_eq : {ω | momU d M p L Δbar₀ σ μ β δ T <
      ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖} = E_goodᶜ := by
    ext ω; simp [E_good, not_le]
  have hexp_lam : Real.exp (-lam) = δ / (2 * (T : ℝ)) := by
    dsimp [lam]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hcompl_eq, probReal_compl_eq_one_sub hE_good_meas]; linarith

/-- **Union-bound stopped weighted fluctuation bound (`lem:momentum-stopped-fluctuation`,
part 2):** `1 - δ / 2 ≤ P.real {ω | ∀ t ∈ Finset.Icc 1 (T - 1), ‖z_t ω‖ ≤ momU ...}`. -/
theorem momentum_stopped_fluctuation_all_ge {d M₀ M T : ℕ} [NeZero d] {Ω Ξ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hM : 0 < M) (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (b₀ : Ω → Fin M₀ → MomSample d Ξ) (b : ℕ → Ω → Fin M → MomSample d Ξ)
    (hb₀ : ∀ ℓ, Measurable (fun ω ↦ b₀ ω ℓ)) (hb : ∀ s ℓ, Measurable (fun ω ↦ b s ω ℓ))
    (hindep : ProbabilityTheory.iIndepFun (momSampleCoord b₀ b) P)
    (hlaw : ∀ s ℓ, P.map (fun ω ↦ b s ω ℓ) = momLaw d ℙ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let τ := 8 * dirScale d L Δbar₀ σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p)
    1 - δ / 2 ≤ P.real {ω | ∀ t ∈ Finset.Icc 1 (T - 1),
      ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖ ≤
        momU d M p L Δbar₀ σ μ β δ T} := by
  intro Δbar₀ τ
  let ℱ := momFiltration b₀ b hb₀ hb
  let B : ℕ → Set Ω := fun t ↦ {ω | momU d M p L Δbar₀ σ μ β δ T <
    ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖}
  let E : Set Ω := {ω | ∀ t ∈ Finset.Icc 1 (T - 1),
    ‖momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω‖ ≤ momU d M p L Δbar₀ σ μ β δ T}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ t ∈ Finset.Icc 1 (T - 1), (B t)ᶜ by ext ω; simp [E, B, not_lt]]
    refine Finset.measurableSet_biInter (Finset.Icc 1 (T - 1)) fun t _ ↦ MeasurableSet.compl ?_
    have hz_m : Measurable (fun ω ↦ momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω) := by
      rw [show (fun ω ↦ momStoppedFluct ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b t ω) =
          fun ω ↦ ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
            ({ω' | momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω'}.indicator
              (fun ω' ↦ momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω') (fun r ↦ b r ω') s) ω) from
        funext fun ω ↦ by
          rw [momStoppedFluct_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hω : momLocPred ℙ α β μ τ₀ τ Δbar₀ F x₀ b₀ b s ω <;> simp [hω]]
      refine Finset.measurable_sum (Finset.Icc 1 t) fun s hs ↦ ?_
      have hloc_m := (ℱ.le (s - 1)) _
        (measurableSet_momLocPred hF α β μ τ₀ τ Δbar₀ x₀ b₀ b hb₀ hb (Finset.mem_Icc.mp hs).1)
      have ha_m : Measurable (fun ω ↦ momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) := by
        have hg_m :=
          ((momentumRscZoIter_measurable_pred hF α β μ τ₀ τ x₀ b₀ b hb₀ hb).2.2.1 s).mono
            (ℱ.le s) le_rfl
        have hx_m :
            Measurable (fun ω ↦ momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) := by
          cases s with
          | zero => simp only [momentumRscZoIter_zero]; exact measurable_const
          | succ r => exact
              ((momentumRscZoIter_measurable_pred hF α β μ τ₀ τ x₀ b₀ b hb₀ hb).2.2.2 (r + 1)
                (Nat.succ_pos r)).mono (ℱ.le r) le_rfl
        rw [show (fun ω ↦ momNoiseErr ℙ α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) =
            fun ω ↦ momentumRscZoGrad α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s -
              momCondMean ℙ μ τ F (momentumRscZoIter α β μ τ₀ τ F x₀ (b₀ ω) (fun r ↦ b r ω) s) from
          funext fun ω ↦ momNoiseErr_def _ _ _ _ _ _ _ _ _ _ s]
        exact hg_m.sub ((stronglyMeasurable_momCondMean hF μ τ).measurable.comp hx_m)
      exact (ha_m.indicator hloc_m).const_smul (β ^ (t - s) * (1 - β))
    exact hz_m.norm measurableSet_Ioi
  have hunion : P.real Eᶜ ≤ ∑ t ∈ Finset.Icc 1 (T - 1), P.real (B t) :=
    (measureReal_mono (fun ω hω ↦ by
      simp only [E, B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
        Set.mem_iUnion, exists_prop] at hω ⊢; exact hω) (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le (Finset.Icc 1 (T - 1)) B)
  have hsum_le : ∑ t ∈ Finset.Icc 1 (T - 1), P.real (B t) ≤ δ / 2 := by
    have hT_pos : (0 : ℝ) < T := by positivity
    calc ∑ t ∈ Finset.Icc 1 (T - 1), P.real (B t)
        ≤ ∑ _t ∈ Finset.Icc 1 (T - 1), δ / (2 * (T : ℝ)) :=
          Finset.sum_le_sum fun t _ ↦ momentum_stopped_fluctuation_step_le hF hbdd hN hμ hM hT
            hδ0 hδ1 hβ0 hβ1 hM_ge x₀ b₀ b hb₀ hb hindep hlaw t
      _ = ((T - 1 : ℕ) : ℝ) * (δ / (2 * (T : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (T : ℝ) * (δ / (2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T 1)) (by positivity)
      _ = δ / 2 := by field_simp [hT_pos.ne']
  rw [probReal_compl_eq_one_sub hE_meas] at hunion; linarith

/-- **One-step and exponentially weighted clipping bias bound (`lem:momentum-onestep-bias`):**
on the localized event `momLocPred ... t ω`, both `‖b_t ω‖ ≤ momB ...` and
`‖∑ s ∈ Finset.Icc 1 t, (β^(t - s) * (1 - β)) • b_s ω‖ ≤ momB ...`. -/
theorem momentum_onestep_bias_le {d M₀ M T : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {L p σ μ α β τ₀ δ : ℝ}
    {F : MomVec d → Ξ → ℝ} (hF : IsSampleSmooth ℙ L F)
    (hbdd : BddBelow (Set.range (popObj ℙ F))) (hN : HasWeakLpGradNoise ℙ F p σ) (hμ : 0 < μ)
    (hT : 4 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hM_ge : (1 - β) * Real.log (2 * (T : ℝ) / δ) ≤ (M : ℝ)) (x₀ : MomVec d)
    (b₀ : Fin M₀ → MomSample d Ξ) (b : ℕ → Fin M → MomSample d Ξ)
    (t : ℕ)
    (hloc : ∀ s ≤ t, popObj ℙ F (momentumRscZoIter α β μ τ₀
      (8 * dirScale d L (smoothedGap (popObj ℙ F) x₀ L μ) σ μ *
        ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p))
      F x₀ b₀ b s) - fStar (popObj ℙ F) ≤ 4 * smoothedGap (popObj ℙ F) x₀ L μ) :
    let Δbar₀ := smoothedGap (popObj ℙ F) x₀ L μ
    let τ := 8 * dirScale d L Δbar₀ σ μ *
      ((M : ℝ) / ((1 - β) * Real.log (2 * (T : ℝ) / δ))) ^ (1 / p)
    ‖momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b t‖ ≤ momB d M p L Δbar₀ σ μ β δ T ∧
    ‖∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
      momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s‖ ≤ momB d M p L Δbar₀ σ μ β δ T := by
  intro Δbar₀ τ
  let S_μ := dirScale d L Δbar₀ σ μ
  let lam := Real.log (2 * (T : ℝ) / δ)
  let q := ((1 - β) * lam) / (M : ℝ)
  have hS_pos : 0 < S_μ := dirScale_pos d _ hN.sigma_pos hF.nonneg hμ.le
  have hp_pos : 0 < p := zero_lt_one.trans hN.one_lt_p
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hlam_ge : Real.log 2 ≤ lam := Real.log_le_log zero_lt_two
    ((le_div_iff₀ hδ0).mpr (by linarith [hδ1, show (4 : ℝ) ≤ T by exact_mod_cast hT]))
  have hlam_pos : 0 < lam := (Real.log_pos one_lt_two).trans_le hlam_ge
  have hM_pos : 0 < (M : ℝ) := (mul_pos h1β_pos hlam_pos).trans_le hM_ge
  have hq_pos : 0 < q := by positivity
  have hinv_ge_one : 1 ≤ (M : ℝ) / ((1 - β) * lam) :=
    (one_le_div (mul_pos h1β_pos hlam_pos)).mpr hM_ge
  have hτ_ge4 : 4 * S_μ ≤ τ := by
    have : 1 ≤ ((M : ℝ) / ((1 - β) * lam)) ^ (1 / p) := Real.one_le_rpow hinv_ge_one (by positivity)
    dsimp [τ]; nlinarith
  have hbound_eq : 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S_μ ^ p * τ ^ (1 - p) =
      momB d M p L Δbar₀ σ μ β δ T := by
    have hq_inv : (M : ℝ) / ((1 - β) * lam) = q⁻¹ := by dsimp [q]; field_simp
    have hexp : -(1 / p) * (1 - p) = (p - 1) / p := by field_simp [hp_pos.ne']; ring
    have h2exp : 2 ^ (2 * p + 1) * (8 : ℝ) ^ (1 - p) = 2 ^ (4 - p) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hSexp : S_μ ^ p * S_μ ^ (1 - p) = S_μ := by
      rw [← Real.rpow_add hS_pos, show p + (1 - p) = (1 : ℝ) by ring, Real.rpow_one]
    have hqexp : ((q⁻¹) ^ (1 / p)) ^ (1 - p) = q ^ ((p - 1) / p) := by
      rw [Real.inv_rpow hq_pos.le, ← Real.rpow_neg hq_pos.le, ← Real.rpow_mul hq_pos.le, hexp]
    rw [momB_def, estScale_def]; dsimp [τ]; rw [hq_inv]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (inv_nonneg.mpr hq_pos.le) _),
      Real.mul_rpow (by positivity) hS_pos.le]
    calc 2 ^ (2 * p + 1) / (p - 1) * (d : ℝ) * S_μ ^ p *
          (8 ^ (1 - p) * S_μ ^ (1 - p) * ((q⁻¹) ^ (1 / p)) ^ (1 - p))
        = (2 ^ (2 * p + 1) * (8 : ℝ) ^ (1 - p)) / (p - 1) *
            ((d : ℝ) * (S_μ ^ p * S_μ ^ (1 - p))) * ((q⁻¹) ^ (1 / p)) ^ (1 - p) := by ring
      _ = 2 ^ (4 - p) / (p - 1) * ((d : ℝ) * S_μ) * q ^ ((p - 1) / p) := by rw [h2exp, hSexp, hqexp]
  have heach : ∀ s ≤ t, ‖momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s‖ ≤
      momB d M p L Δbar₀ σ μ β δ T := fun s hs ↦ by
    rw [momBiasErr_def, momCondMean_def, momZbar_def, ← hbound_eq]
    exact clipping_bias_le hF hbdd hN hμ (hloc s hs) hτ_ge4
  refine ⟨heach t le_rfl, ?_⟩
  have hB_nonneg : 0 ≤ momB d M p L Δbar₀ σ μ β δ T := by
    rw [← hbound_eq]; have : 0 < p - 1 := sub_pos.mpr hN.one_lt_p; positivity
  calc ‖∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) •
          momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s‖
      ≤ ∑ s ∈ Finset.Icc 1 t, ‖(β ^ (t - s) * (1 - β)) •
          momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s‖ := norm_sum_le _ _
    _ = ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) *
          ‖momBiasErr ℙ α β μ τ₀ τ F x₀ b₀ b s‖ := Finset.sum_congr rfl fun s _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hβ0 _) h1β_pos.le)]
    _ ≤ ∑ s ∈ Finset.Icc 1 t, (β ^ (t - s) * (1 - β)) * momB d M p L Δbar₀ σ μ β δ T :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (heach s (Finset.mem_Icc.mp hs).2)
          (mul_nonneg (pow_nonneg hβ0 _) h1β_pos.le)
    _ = ((1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s)) * momB d M p L Δbar₀ σ μ β δ T := by
        rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 1 * momB d M p L Δbar₀ σ μ β δ T :=
        mul_le_mul_of_nonneg_right (geom_sum_Icc_le_inv_one_sub hβ0 hβ1 t) hB_nonneg
    _ = momB d M p L Δbar₀ σ μ β δ T := one_mul _

end StoppedFluctuationAndBias

end Papers.arxiv_2605_17394
