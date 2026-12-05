module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14940.CausalGradient

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Backward Oscillation Decay and Causal Perturbation Bounds

Formalization of Section 3.2 (perturbation error of Generalized Treatment Effects) and the
oscillation-decay and mean-value perturbation arguments of Appendix D of Paschalidis, Daskalakis,
and Shah (`arXiv:2607.14940v1`): backward recursive single-site oscillation bounds for
`condFutureMean`, coordinate partial-derivative bounds for `meanOutcome`, and squared perturbation
bounds for `meanOutcome` and `gte` in terms of `starredNormSq`.

## Main declarations

- `Papers.«arxiv-2607.14940».finSiteOsc_siteMeanSpin_le`,
  `Papers.«arxiv-2607.14940».finSiteOsc_stepStatBeta_le`,
  `Papers.«arxiv-2607.14940».finSiteOsc_stepStatEta_le`,
  `Papers.«arxiv-2607.14940».finSiteOsc_stepStatAlpha_eq_zero_of_ne`,
  `Papers.«arxiv-2607.14940».finSiteOsc_stepStatAlpha_le`,
  `Papers.«arxiv-2607.14940».finSiteOsc_stepStatXi_le`,
  `Papers.«arxiv-2607.14940».finSiteOsc_condFutureMean_le`
- `Papers.«arxiv-2607.14940».causalLipConst`,
  `Papers.«arxiv-2607.14940».abs_deriv_meanOutcome_beta_le`,
  `Papers.«arxiv-2607.14940».abs_deriv_meanOutcome_xi_le`,
  `Papers.«arxiv-2607.14940».abs_deriv_meanOutcome_eta_le`,
  `Papers.«arxiv-2607.14940».abs_deriv_meanOutcome_latent_le`
- `Papers.«arxiv-2607.14940».meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq`,
  `Papers.«arxiv-2607.14940».meanOutcome_sub_sq_le_starredNormSq_of_margin`,
  `Papers.«arxiv-2607.14940».meanOutcome_sub_sq_le_starredNormSq`
- `Papers.«arxiv-2607.14940».gte_sub_sq_le_starredNormSq_of_margin`,
  `Papers.«arxiv-2607.14940».gte_sub_sq_le_starredNormSq`

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Section 3.2: `\label{thm:causal.est}` (`gte_sub_sq_le_starredNormSq`,
  `gte_sub_sq_le_starredNormSq_of_margin`).
- Appendix D.1: `\label{thm:av_caus_eff}` (`meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq`,
  `meanOutcome_sub_sq_le_starredNormSq_of_margin`, `meanOutcome_sub_sq_le_starredNormSq`).
- Appendix D.2: `\label{eq:delta_bound}` (`finSiteOsc_stepStatBeta_le`,
  `finSiteOsc_stepStatXi_le`, `finSiteOsc_stepStatEta_le`, `finSiteOsc_stepStatAlpha_le`),
  `\label{eq:delta_f_t_bound}` (`finSiteOsc_condFutureMean_le`, `abs_deriv_meanOutcome_beta_le`,
  `abs_deriv_meanOutcome_xi_le`, `abs_deriv_meanOutcome_eta_le`,
  `abs_deriv_meanOutcome_latent_le`).
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Backward recursive oscillation decay and partial-derivative bounds -/
section OscillationAndDerivativeBounds

private lemma abs_isingSpin_sub_le_two (b₁ b₂ : Bool) : |isingSpin b₁ - isingSpin b₂| ≤ 2 :=
  (abs_sub _ _).trans_eq (by rw [abs_isingSpin, abs_isingSpin]; norm_num)

private lemma sum_isingSpin_mul_sub_update {N : ℕ} (w : Fin N → ℝ) (y : Fin N → Bool)
    (i : Fin N) (u : Bool) :
    (∑ j : Fin N, isingSpin (y j) * w j) -
      (∑ j : Fin N, isingSpin (Function.update y i u j) * w j) =
      (isingSpin (y i) - isingSpin u) * w i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [hji])]
  simp

/-- Single-site oscillation of `siteMeanSpin` is at most `2 / N`. -/
theorem finSiteOsc_siteMeanSpin_le {N : ℕ} (i : Fin N) :
    finSiteOsc (siteMeanSpin (N := N)) i ≤ 2 / (N : ℝ) := by
  refine finSiteOsc_le_of_forall (by positivity) fun y u ↦ ?_
  simp only [siteMeanSpin_def, ← sub_div, abs_div, Nat.abs_cast]
  have h1 := sum_isingSpin_mul_sub_update (fun _ : Fin N ↦ (1 : ℝ)) y i u
  simp only [mul_one] at h1
  rw [h1]; exact div_le_div_of_nonneg_right (abs_isingSpin_sub_le_two _ _) (Nat.cast_nonneg N)

/-- Single-site oscillation of `stepStatBeta` is at most `2`. -/
theorem finSiteOsc_stepStatBeta_le {N T : ℕ} (z : Fin T → Fin N → Bool) (t : Fin T) (i : Fin N) :
    finSiteOsc (stepStatBeta z t) i ≤ 2 := by
  refine finSiteOsc_le_of_forall (by norm_num) fun y u ↦ ?_
  rw [stepStatBeta_def, stepStatBeta_def, sum_isingSpin_mul_sub_update, abs_mul, abs_isingSpin,
    mul_one]
  exact abs_isingSpin_sub_le_two _ _

/-- Single-site oscillation of `stepStatEta` is at most `2`. -/
theorem finSiteOsc_stepStatEta_le {N : ℕ} (xPrev : Fin N → Bool) (i : Fin N) :
    finSiteOsc (stepStatEta xPrev) i ≤ 2 := by
  refine finSiteOsc_le_of_forall (by norm_num) fun y u ↦ ?_
  rw [stepStatEta_def, stepStatEta_def, sum_isingSpin_mul_sub_update, abs_mul, abs_isingSpin,
    mul_one]
  exact abs_isingSpin_sub_le_two _ _

/-- Single-site oscillation of `stepStatAlpha i` vanishes at every site `k ≠ i`. -/
theorem finSiteOsc_stepStatAlpha_eq_zero_of_ne {N : ℕ} {i k : Fin N} (hki : k ≠ i) :
    finSiteOsc (stepStatAlpha i) k = 0 :=
  le_antisymm (finSiteOsc_le_of_forall le_rfl fun y u ↦ by simp [stepStatAlpha_def, hki.symm])
    (finSiteOsc_nonneg _ _)

/-- Single-site oscillation of `stepStatAlpha i` at site `i` is at most `2`. -/
theorem finSiteOsc_stepStatAlpha_le {N : ℕ} (i : Fin N) : finSiteOsc (stepStatAlpha i) i ≤ 2 :=
  finSiteOsc_le_of_forall (by norm_num) fun y u ↦ by
    simpa [stepStatAlpha_def] using abs_isingSpin_sub_le_two (y i) u

/-- Single-site oscillation of `stepStatXi Γ` is at most `2` when `Γ` is symmetric with zero
diagonal and `matrixInfNorm Γ = 1`. -/
theorem finSiteOsc_stepStatXi_le {N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0) (hΓ_inf : matrixInfNorm Γ = 1) (i : Fin N) :
    finSiteOsc (stepStatXi Γ) i ≤ 2 := by
  refine finSiteOsc_le_of_forall (by norm_num) fun y u ↦ ?_
  set y' := Function.update y i u
  have hrow (τ : Fin N → Bool) (hτ : ∀ j ≠ i, τ j = y j) :
      ∑ a : Fin N, ∑ b : Fin N, Γ a b * (isingSpin (y a) - isingSpin (y' a)) * isingSpin (τ b) =
        (isingSpin (y i) - isingSpin u) * ∑ b : Fin N, Γ i b * isingSpin (y b) := by
    rw [Fintype.sum_eq_single i (fun a ha ↦ by simp [y', ha])]
    simp only [y', Function.update_self, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      by_cases hb : b = i <;> [ (subst hb; simp [hΓ_diag]); (rw [hτ b hb]; ring) ]
  have hquad : stepStatXi Γ y - stepStatXi Γ y' =
      (isingSpin (y i) - isingSpin u) * ∑ b : Fin N, Γ i b * isingSpin (y b) := by
    rw [stepStatXi_def, stepStatXi_def, ← mul_sub, show
      (∑ a : Fin N, ∑ b : Fin N, Γ a b * isingSpin (y a) * isingSpin (y b)) -
        (∑ a : Fin N, ∑ b : Fin N, Γ a b * isingSpin (y' a) * isingSpin (y' b)) =
      (∑ a : Fin N, ∑ b : Fin N, Γ a b * (isingSpin (y a) - isingSpin (y' a)) * isingSpin (y b)) +
        ∑ a : Fin N, ∑ b : Fin N, Γ a b * (isingSpin (y a) - isingSpin (y' a)) * isingSpin (y' b)
      by
        rw [show (∑ a : Fin N, ∑ b : Fin N,
            Γ a b * (isingSpin (y a) - isingSpin (y' a)) * isingSpin (y' b)) =
          ∑ a : Fin N, ∑ b : Fin N,
            Γ a b * isingSpin (y' a) * (isingSpin (y b) - isingSpin (y' b)) by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun b _ ↦ by rw [hΓ_symm.apply b a]; ring]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      hrow y fun _ _ ↦ rfl, hrow y' fun _ hj ↦ Function.update_of_ne hj u y]; ring
  have hsum : |∑ b : Fin N, Γ i b * isingSpin (y b)| ≤ 1 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_congr rfl fun b _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]).trans_le <|
        hΓ_inf ▸ row_abs_sum_le_matrixInfNorm Γ i
  rw [hquad, abs_mul]
  calc |isingSpin (y i) - isingSpin u| * |∑ b : Fin N, Γ i b * isingSpin (y b)|
      ≤ 2 * 1 := mul_le_mul (abs_isingSpin_sub_le_two _ _) hsum (abs_nonneg _) (by norm_num)
    _ = 2 := mul_one 2

private lemma finSiteOsc_condFutureMean_aux {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (s : Fin T) :
    ∀ (d t : ℕ) (ht : t ≤ s.val), s.val - t = d → ∀ (i : Fin N),
      finSiteOsc (condFutureMean Γ θ z s t ht) i ≤
        (2 / (N : ℝ)) * (|θ.eta| / (1 - |θ.xi|)) ^ d
  | 0, t, ht, hd, i => by
    have hts : t = s.val := by omega
    subst hts
    simpa [pow_zero, mul_one, funext (condFutureMean_self Γ θ z s)] using
      finSiteOsc_siteMeanSpin_le i
  | d + 1, t, ht, hd, i => by
    have hlt : t < s.val := by omega
    set ρ := |θ.eta| / (1 - |θ.xi|)
    have h1ξ : 0 < 1 - |θ.xi| := sub_pos.mpr hξ
    have hρ_nn : 0 ≤ ρ := div_nonneg (abs_nonneg _) h1ξ.le
    set fNext := condFutureMean Γ θ z s (t + 1) hlt
    refine finSiteOsc_le_of_forall (by positivity) fun y u ↦ ?_
    set tNext : Fin T := ⟨t + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) s.isLt⟩
    set D := dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z tNext y))
    have hy : ∀ k ≠ i, y k = Function.update y i u k :=
      fun k hk ↦ (Function.update_of_ne hk u y).symm
    rw [condFutureMean_lt Γ θ z s hlt y, condFutureMean_lt Γ θ z s hlt (Function.update y i u)]
    refine (follmer_comparison_stepProb_parent hΓ_symm hΓ_diag hΓ_inf hξ z tNext hy fNext).trans ?_
    calc |θ.eta| * ∑ j : Fin N, D j i * finSiteOsc fNext j
        ≤ |θ.eta| * ∑ j : Fin N, D j i * ((2 / (N : ℝ)) * ρ ^ d) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (finSiteOsc_condFutureMean_aux hΓ_symm hΓ_diag hΓ_inf hξ z s d (t + 1) hlt
              (by omega) j)
            (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg _) j i)) (abs_nonneg _)
      _ = |θ.eta| * (∑ j : Fin N, D j i) * ((2 / (N : ℝ)) * ρ ^ d) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ |θ.eta| * (1 - |θ.xi|)⁻¹ * ((2 / (N : ℝ)) * ρ ^ d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (dobrushinResolvent_stepProb_col_sum_le hΓ_symm hΓ_diag hΓ_inf hξ z tNext y i)
            (abs_nonneg _)) (by positivity)
      _ = (2 / (N : ℝ)) * ρ ^ (d + 1) := by simp only [ρ, pow_succ, div_eq_mul_inv]; ring

/-- Backward recursive single-site oscillation decay of `condFutureMean`:
`δ_i(f_t) ≤ (2 / N) (|θ.eta| / (1 - |θ.xi|))^{s - t}` for all `t ≤ s`. -/
theorem finSiteOsc_condFutureMean_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) (s : Fin T) {t : ℕ} (ht : t ≤ s.val) (i : Fin N) :
    finSiteOsc (condFutureMean Γ θ z s t ht) i ≤
      (2 / (N : ℝ)) * (|θ.eta| / (1 - |θ.xi|)) ^ (s.val - t) :=
  finSiteOsc_condFutureMean_aux hΓ_symm hΓ_diag hΓ_inf hξ z s (s.val - t) t ht rfl i

private lemma abs_stepCondCov_uniform_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) {s t : Fin T} (hts : t.val ≤ s.val) (xPrev : Fin N → Bool)
    {g : (Fin N → Bool) → ℝ} (hg : ∀ k, finSiteOsc g k ≤ 2) :
    |stepCondCov Γ θ z t xPrev (condFutureMean Γ θ z s t.val hts) g| ≤
      (|θ.eta| / (1 - |θ.xi|)) ^ (s.val - t.val) / (1 - |θ.xi|) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr
    (Nat.zero_lt_of_lt (two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf))
  set ρ := |θ.eta| / (1 - |θ.xi|)
  have hρ_nn : 0 ≤ ρ := div_nonneg (abs_nonneg _) (sub_pos.mpr hξ).le
  set D := dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t xPrev))
  set f := condFutureMean Γ θ z s t.val hts
  rw [stepCondCov_def]
  refine (follmer_covariance_stepProb hΓ_symm hΓ_diag hΓ_inf hξ z t xPrev f g).trans ?_
  calc (1 / 4 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, finSiteOsc f j * D j k * finSiteOsc g k
      ≤ (1 / 4 : ℝ) * ∑ j : Fin N, ∑ k : Fin N,
          ((2 / (N : ℝ)) * ρ ^ (s.val - t.val)) * D j k * 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
        have hD := dobrushinResolvent_nonneg (dobrushinMatrix_nonneg (stepProb Γ θ z t xPrev)) j k
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (finSiteOsc_condFutureMean_le hΓ_symm hΓ_diag hΓ_inf hξ z s hts j) hD) (hg k)
          (finSiteOsc_nonneg g k) (by positivity)
    _ = (ρ ^ (s.val - t.val) / (N : ℝ)) * ∑ j : Fin N, ∑ k : Fin N, D j k := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (ρ ^ (s.val - t.val) / (N : ℝ)) * ∑ _j : Fin N, (1 - |θ.xi|)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          dobrushinResolvent_stepProb_row_sum_le hΓ_symm hΓ_diag hΓ_inf hξ z t xPrev j)
          (by positivity)
    _ = ρ ^ (s.val - t.val) / (1 - |θ.xi|) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN.ne']

private lemma abs_stepCondCov_alpha_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hξ : |θ.xi| < 1)
    (z : Fin T → Fin N → Bool) {s t : Fin T} (hts : t.val ≤ s.val) (xPrev : Fin N → Bool)
    (i : Fin N) :
    |stepCondCov Γ θ z t xPrev (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i)| ≤
      ((|θ.eta| / (1 - |θ.xi|)) ^ (s.val - t.val) / (1 - |θ.xi|)) / (N : ℝ) := by
  set ρ := |θ.eta| / (1 - |θ.xi|)
  have hρ_nn : 0 ≤ ρ := div_nonneg (abs_nonneg _) (sub_pos.mpr hξ).le
  set D := dobrushinResolvent (dobrushinMatrix (stepProb Γ θ z t xPrev))
  set f := condFutureMean Γ θ z s t.val hts
  rw [stepCondCov_def]
  refine (follmer_covariance_stepProb hΓ_symm hΓ_diag hΓ_inf hξ z t xPrev f
    (stepStatAlpha i)).trans ?_
  have hcol : ∀ j : Fin N, ∑ k : Fin N, finSiteOsc f j * D j k * finSiteOsc (stepStatAlpha i) k =
      finSiteOsc f j * D j i * finSiteOsc (stepStatAlpha i) i := fun j ↦
    Fintype.sum_eq_single i fun k hki ↦ by
      rw [finSiteOsc_stepStatAlpha_eq_zero_of_ne hki, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hcol j]
  calc (1 / 4 : ℝ) * ∑ j : Fin N, finSiteOsc f j * D j i * finSiteOsc (stepStatAlpha i) i
      ≤ (1 / 4 : ℝ) * ∑ j : Fin N, ((2 / (N : ℝ)) * ρ ^ (s.val - t.val)) * D j i * 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
        have hD := dobrushinResolvent_nonneg (dobrushinMatrix_nonneg (stepProb Γ θ z t xPrev)) j i
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (finSiteOsc_condFutureMean_le hΓ_symm hΓ_diag hΓ_inf hξ z s hts j) hD)
          (finSiteOsc_stepStatAlpha_le i) (finSiteOsc_nonneg _ _) (by positivity)
    _ = (ρ ^ (s.val - t.val) / (N : ℝ)) * ∑ j : Fin N, D j i := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (ρ ^ (s.val - t.val) / (N : ℝ)) * (1 - |θ.xi|)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (dobrushinResolvent_stepProb_col_sum_le hΓ_symm hΓ_diag hΓ_inf hξ z t xPrev i)
          (by positivity)
    _ = (ρ ^ (s.val - t.val) / (1 - |θ.xi|)) / (N : ℝ) := by ring

/-- Spatio-temporal Dobrushin sensitivity constant
`c_M(θ) = ((1 - |θ.eta| / (1 - |θ.xi|)) * (1 - |θ.xi|))⁻¹`. -/
noncomputable def causalLipConst {N T : ℕ} (θ : ModelParam N T) : ℝ :=
  ((1 - |θ.eta| / (1 - |θ.xi|)) * (1 - |θ.xi|))⁻¹

/-- Definitional unfolding of `causalLipConst`. -/
lemma causalLipConst_def {N T : ℕ} (θ : ModelParam N T) :
    causalLipConst θ = ((1 - |θ.eta| / (1 - |θ.xi|)) * (1 - |θ.xi|))⁻¹ := by rfl

/-- Simplification `causalLipConst θ = (1 - |θ.eta| - |θ.xi|)⁻¹` when `|θ.xi| < 1`. -/
lemma causalLipConst_eq_inv {N T : ℕ} {θ : ModelParam N T} (hξ : |θ.xi| < 1) :
    causalLipConst θ = (1 - |θ.eta| - |θ.xi|)⁻¹ := by
  have h1ξ : 1 - |θ.xi| ≠ 0 := (sub_pos.mpr hξ).ne'
  rw [causalLipConst_def]; congr 1; field_simp [h1ξ]; ring

private lemma sum_geom_range_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have hid : ∀ n : ℕ, (1 - ρ) * ∑ k ∈ Finset.range n, ρ ^ k = 1 - ρ ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [inv_eq_one_div, le_div_iff₀' (sub_pos.mpr hρ1)]
  linarith [pow_nonneg hρ0 m, hid m]

private lemma sum_pow_sub_le_of_fixed_s {T : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (s : Fin T) :
    ∑ t : Fin T, (if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) ≤ (1 - ρ)⁻¹ := by
  rw [← Finset.sum_filter]
  set S := Finset.univ.filter (fun t : Fin T ↦ t.val ≤ s.val)
  have hinj : Set.InjOn (fun t : Fin T ↦ s.val - t.val) S := fun t₁ h₁ t₂ h₂ heq ↦ by
    dsimp only at heq
    have h₁' : t₁.val ≤ s.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have h₂' : t₂.val ≤ s.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    exact Fin.ext (by omega)
  have hsub : S.image (fun t : Fin T ↦ s.val - t.val) ⊆ Finset.range (s.val + 1) := by
    intro k hk; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by omega)
  calc ∑ t ∈ S, ρ ^ (s.val - t.val)
      = ∑ k ∈ S.image (fun t : Fin T ↦ s.val - t.val), ρ ^ k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range (s.val + 1), ρ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _
    _ ≤ (1 - ρ)⁻¹ := sum_geom_range_le hρ0 hρ1 (s.val + 1)

private lemma sum_pow_sub_le_of_fixed_t {T : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : Fin T) :
    ∑ s : Fin T, (if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) ≤ (1 - ρ)⁻¹ := by
  rw [← Finset.sum_filter]
  set S := Finset.univ.filter (fun s : Fin T ↦ t.val ≤ s.val)
  have hinj : Set.InjOn (fun s : Fin T ↦ s.val - t.val) S := fun s₁ h₁ s₂ h₂ heq ↦ by
    dsimp only at heq
    have h₁' : t.val ≤ s₁.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have h₂' : t.val ≤ s₂.val := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    exact Fin.ext (by omega)
  have hsub : S.image (fun s : Fin T ↦ s.val - t.val) ⊆ Finset.range T := by
    intro k hk; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := s.isLt; omega)
  calc ∑ s ∈ S, ρ ^ (s.val - t.val)
      = ∑ k ∈ S.image (fun s : Fin T ↦ s.val - t.val), ρ ^ k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range T, ρ ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _
    _ ≤ (1 - ρ)⁻¹ := sum_geom_range_le hρ0 hρ1 T

private lemma abs_sum_stepCondCov_uniform_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθ : |θ.eta| + |θ.xi| < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool)
    (G : Fin T → (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hG : ∀ t xPrev k, finSiteOsc (G t xPrev) k ≤ 2) :
    |(∑ s : Fin T, ∑ t : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (G t (prevState x0 x t))
        else 0) / (T : ℝ)| ≤ causalLipConst θ := by
  have hξ : |θ.xi| < 1 := by linarith [abs_nonneg θ.eta]
  have h1ξ : 0 < 1 - |θ.xi| := sub_pos.mpr hξ
  set ρ := |θ.eta| / (1 - |θ.xi|)
  have hρ0 : 0 ≤ ρ := div_nonneg (abs_nonneg _) h1ξ.le
  have hρ1 : ρ < 1 := (div_lt_one h1ξ).mpr (by linarith)
  have hc_nn : 0 ≤ causalLipConst θ := by
    rw [causalLipConst_eq_inv hξ]; exact inv_nonneg.mpr (by linarith)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa using hc_nn
  · have hTR : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hTR]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fin T, |∑ t : Fin T, if hts : t.val ≤ s.val then
            ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
              stepCondCov Γ θ z t (prevState x0 x t)
                (condFutureMean Γ θ z s t.val hts) (G t (prevState x0 x t)) else 0|
        ≤ ∑ _s : Fin T, causalLipConst θ := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ t : Fin T, |if hts : t.val ≤ s.val then
                  ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
                    stepCondCov Γ θ z t (prevState x0 x t)
                      (condFutureMean Γ θ z s t.val hts) (G t (prevState x0 x t)) else 0|
              ≤ ∑ t : Fin T,
                  (if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) * (1 - |θ.xi|)⁻¹ := by
                refine Finset.sum_le_sum fun t _ ↦ ?_
                split_ifs with hts
                · calc |∑ x, trajProb Γ θ z x0 x * stepCondCov Γ θ z t (prevState x0 x t)
                          (condFutureMean Γ θ z s t.val hts) (G t (prevState x0 x t))|
                      ≤ ∑ x, trajProb Γ θ z x0 x * (ρ ^ (s.val - t.val) / (1 - |θ.xi|)) := by
                        refine (Finset.abs_sum_le_sum_abs _ _).trans
                          (Finset.sum_le_sum fun x _ ↦ ?_)
                        rw [abs_mul, abs_of_nonneg (trajProb_nonneg Γ θ z x0 x)]
                        exact mul_le_mul_of_nonneg_left
                          (abs_stepCondCov_uniform_le hΓ_symm hΓ_diag hΓ_inf hξ z hts _ (hG t _))
                          (trajProb_nonneg Γ θ z x0 x)
                    _ = ρ ^ (s.val - t.val) * (1 - |θ.xi|)⁻¹ := by
                        rw [← Finset.sum_mul, trajProb_sum_eq_one, one_mul, div_eq_mul_inv]
                · simp
            _ = (∑ t : Fin T, if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) *
                  (1 - |θ.xi|)⁻¹ := (Finset.sum_mul _ _ _).symm
            _ ≤ (1 - ρ)⁻¹ * (1 - |θ.xi|)⁻¹ :=
                mul_le_mul_of_nonneg_right (sum_pow_sub_le_of_fixed_s hρ0 hρ1 s)
                  (inv_nonneg.mpr h1ξ.le)
            _ = causalLipConst θ := by rw [causalLipConst_def, _root_.mul_inv_rev, mul_comm]
      _ = causalLipConst θ * (T : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform bound `|∂ M_z(θ) / ∂ β| ≤ causalLipConst θ` when `|θ.eta| + |θ.xi| < 1`. -/
theorem abs_deriv_meanOutcome_beta_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθ : |θ.eta| + |θ.xi| < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    |deriv (fun b : ℝ ↦ meanOutcome Γ { θ with beta := b } x0 z) θ.beta| ≤ causalLipConst θ := by
  rw [deriv_meanOutcome_beta]
  exact abs_sum_stepCondCov_uniform_le hΓ_symm hΓ_diag hΓ_inf hθ x0 z
    (fun t _ ↦ stepStatBeta z t) fun t _ k ↦ finSiteOsc_stepStatBeta_le z t k

/-- Uniform bound `|∂ M_z(θ) / ∂ ξ| ≤ causalLipConst θ` when `|θ.eta| + |θ.xi| < 1`. -/
theorem abs_deriv_meanOutcome_xi_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθ : |θ.eta| + |θ.xi| < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    |deriv (fun x : ℝ ↦ meanOutcome Γ { θ with xi := x } x0 z) θ.xi| ≤ causalLipConst θ := by
  rw [deriv_meanOutcome_xi]
  exact abs_sum_stepCondCov_uniform_le hΓ_symm hΓ_diag hΓ_inf hθ x0 z
    (fun _ _ ↦ stepStatXi Γ) fun _ _ k ↦ finSiteOsc_stepStatXi_le hΓ_symm hΓ_diag hΓ_inf k

/-- Uniform bound `|∂ M_z(θ) / ∂ η| ≤ causalLipConst θ` when `|θ.eta| + |θ.xi| < 1`. -/
theorem abs_deriv_meanOutcome_eta_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθ : |θ.eta| + |θ.xi| < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    |deriv (fun e : ℝ ↦ meanOutcome Γ { θ with eta := e } x0 z) θ.eta| ≤ causalLipConst θ := by
  rw [deriv_meanOutcome_eta]
  exact abs_sum_stepCondCov_uniform_le hΓ_symm hΓ_diag hΓ_inf hθ x0 z
    (fun _ xPrev ↦ stepStatEta xPrev) fun _ xPrev k ↦ finSiteOsc_stepStatEta_le xPrev k

/-- Latent partial-derivative bound `|∂ M_z(θ) / ∂ α_{i, t}| ≤ causalLipConst θ / (N * T)` when
`|θ.eta| + |θ.xi| < 1`. -/
theorem abs_deriv_meanOutcome_latent_le {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θ : ModelParam N T} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ j, Γ j j = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) (hθ : |θ.eta| + |θ.xi| < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) (i : Fin N) (t : Fin T) :
    |deriv (fun a : ℝ ↦ meanOutcome Γ
        { θ with latents := Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θ.latents i' t' }
        x0 z) (θ.latents i t)| ≤
      causalLipConst θ / ((N : ℝ) * (T : ℝ)) := by
  have hξ : |θ.xi| < 1 := by linarith [abs_nonneg θ.eta]
  have h1ξ : 0 < 1 - |θ.xi| := sub_pos.mpr hξ
  set ρ := |θ.eta| / (1 - |θ.xi|)
  have hρ0 : 0 ≤ ρ := div_nonneg (abs_nonneg _) h1ξ.le
  have hρ1 : ρ < 1 := (div_lt_one h1ξ).mpr (by linarith)
  have hTR : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact t.elim0))
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))
  rw [deriv_meanOutcome_latent, abs_div, Nat.abs_cast, div_le_div_iff₀ hTR (mul_pos hNR hTR)]
  have hsum_le : |∑ s : Fin T, if hts : t.val ≤ s.val then
        ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
          stepCondCov Γ θ z t (prevState x0 x t)
            (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i) else 0| ≤
      causalLipConst θ / (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s : Fin T, |if hts : t.val ≤ s.val then
            ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
              stepCondCov Γ θ z t (prevState x0 x t)
                (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i) else 0|
        ≤ ∑ s : Fin T,
            (if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) * ((1 - |θ.xi|)⁻¹ / (N : ℝ)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          split_ifs with hts
          · calc |∑ x, trajProb Γ θ z x0 x * stepCondCov Γ θ z t (prevState x0 x t)
                    (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i)|
                ≤ ∑ x, trajProb Γ θ z x0 x * ((ρ ^ (s.val - t.val) / (1 - |θ.xi|)) / (N : ℝ)) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
                  rw [abs_mul, abs_of_nonneg (trajProb_nonneg Γ θ z x0 x)]
                  exact mul_le_mul_of_nonneg_left
                    (abs_stepCondCov_alpha_le hΓ_symm hΓ_diag hΓ_inf hξ z hts _ i)
                    (trajProb_nonneg Γ θ z x0 x)
              _ = ρ ^ (s.val - t.val) * ((1 - |θ.xi|)⁻¹ / (N : ℝ)) := by
                  rw [← Finset.sum_mul, trajProb_sum_eq_one, one_mul]; ring
          · simp
      _ = (∑ s : Fin T, if t.val ≤ s.val then ρ ^ (s.val - t.val) else 0) *
            ((1 - |θ.xi|)⁻¹ / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - ρ)⁻¹ * ((1 - |θ.xi|)⁻¹ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_pow_sub_le_of_fixed_t hρ0 hρ1 t)
            (div_nonneg (inv_nonneg.mpr h1ξ.le) hNR.le)
      _ = causalLipConst θ / (N : ℝ) := by
          rw [causalLipConst_def, _root_.mul_inv_rev]; ring
  calc |∑ s : Fin T, if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x *
            stepCondCov Γ θ z t (prevState x0 x t)
              (condFutureMean Γ θ z s t.val hts) (stepStatAlpha i) else 0| *
        ((N : ℝ) * (T : ℝ))
      ≤ (causalLipConst θ / (N : ℝ)) * ((N : ℝ) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_le (mul_pos hNR hTR).le
    _ = causalLipConst θ * (T : ℝ) := by field_simp [hNR.ne']

end OscillationAndDerivativeBounds

/-! ### 2. Mean-value integration and causal perturbation theorems -/
section CausalPerturbationBounds

private lemma stepCondCov_stepDirStat_expand {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ δ : ModelParam N T) (z : Fin T → Fin N → Bool) (t : Fin T) (xPrev : Fin N → Bool)
    (f : (Fin N → Bool) → ℝ) :
    stepCondCov Γ θ z t xPrev f (stepDirStat Γ δ z t xPrev) =
      (∑ i : Fin N, δ.latents i t * stepCondCov Γ θ z t xPrev f (stepStatAlpha i)) +
        δ.beta * stepCondCov Γ θ z t xPrev f (stepStatBeta z t) +
        δ.xi * stepCondCov Γ θ z t xPrev f (stepStatXi Γ) +
        δ.eta * stepCondCov Γ θ z t xPrev f (stepStatEta xPrev) := by
  have hlin {g₁ g₂ : (Fin N → Bool) → ℝ} :
      stepCondCov Γ θ z t xPrev f (fun u ↦ g₁ u + g₂ u) =
        stepCondCov Γ θ z t xPrev f g₁ + stepCondCov Γ θ z t xPrev f g₂ := by
    simp only [stepCondCov_def, mul_add, Finset.sum_add_distrib]; ring
  have hsmul (c : ℝ) (g : (Fin N → Bool) → ℝ) :
      stepCondCov Γ θ z t xPrev f (fun u ↦ c * g u) = c * stepCondCov Γ θ z t xPrev f g := by
    simp only [stepCondCov_def, mul_sub, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum (s : Finset (Fin N)) :
      stepCondCov Γ θ z t xPrev f (fun u ↦ ∑ i ∈ s, δ.latents i t * stepStatAlpha i u) =
        ∑ i ∈ s, δ.latents i t * stepCondCov Γ θ z t xPrev f (stepStatAlpha i) := by
    induction s using Finset.induction_on with
    | empty => simp [stepCondCov_def]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]; rw [hlin, hsmul, ih]
  have hfun : stepDirStat Γ δ z t xPrev = fun u ↦
      ((∑ i : Fin N, δ.latents i t * stepStatAlpha i u) + δ.beta * stepStatBeta z t u) +
        (δ.xi * stepStatXi Γ u + δ.eta * stepStatEta xPrev u) := by
    ext u; simp only [stepDirStat_def]; ring
  rw [hfun, hlin, hlin, hlin, hsum, hsmul, hsmul, hsmul]; ring

private lemma deriv_meanOutcome_convexComb_eq_sum_partials {N T : ℕ}
    (Γ : Matrix (Fin N) (Fin N) ℝ) (θ' θ : ModelParam N T)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) (w : ℝ) :
    let θw := ModelParam.convexComb w θ' θ
    let δ := θ.sub θ'
    (∑ s : Fin T, ∑ t : Fin T,
        if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
            stepCondCov Γ θw z t (prevState x0 x t)
              (condFutureMean Γ θw z s t.val hts) (stepDirStat Γ δ z t (prevState x0 x t))
        else 0) / (T : ℝ) =
      (∑ i : Fin N, ∑ t : Fin T, δ.latents i t *
          deriv (fun a : ℝ ↦ meanOutcome Γ
            { θw with latents :=
                Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
            x0 z) (θw.latents i t)) +
        δ.beta * deriv (fun b : ℝ ↦ meanOutcome Γ { θw with beta := b } x0 z) θw.beta +
        δ.xi * deriv (fun x : ℝ ↦ meanOutcome Γ { θw with xi := x } x0 z) θw.xi +
        δ.eta * deriv (fun e : ℝ ↦ meanOutcome Γ { θw with eta := e } x0 z) θw.eta := by
  intro θw δ
  simp only [deriv_meanOutcome_latent, deriv_meanOutcome_beta, deriv_meanOutcome_xi,
    deriv_meanOutcome_eta, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
  congr 1
  have hterm (s t : Fin T) :
      (if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
            stepCondCov Γ θw z t (prevState x0 x t)
              (condFutureMean Γ θw z s t.val hts) (stepDirStat Γ δ z t (prevState x0 x t))
        else 0) =
      (∑ i : Fin N, δ.latents i t *
          (if hts : t.val ≤ s.val then
            ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
              stepCondCov Γ θw z t (prevState x0 x t)
                (condFutureMean Γ θw z s t.val hts) (stepStatAlpha i) else 0)) +
        δ.beta * (if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
            stepCondCov Γ θw z t (prevState x0 x t)
              (condFutureMean Γ θw z s t.val hts) (stepStatBeta z t) else 0) +
        δ.xi * (if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
            stepCondCov Γ θw z t (prevState x0 x t)
              (condFutureMean Γ θw z s t.val hts) (stepStatXi Γ) else 0) +
        δ.eta * (if hts : t.val ≤ s.val then
          ∑ x : Fin T → Fin N → Bool, trajProb Γ θw z x0 x *
            stepCondCov Γ θw z t (prevState x0 x t)
              (condFutureMean Γ θw z s t.val hts) (stepStatEta (prevState x0 x t)) else 0) := by
    split_ifs with hts
    · simp_rw [stepCondCov_stepDirStat_expand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]; simp only [mul_left_comm]
    · simp
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 3
  rw [Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm

private lemma matrixL1Norm_div_sq_le_matrixFrobSq_div {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (Δ : Matrix (Fin N) (Fin T) ℝ) :
    (matrixL1Norm Δ / ((N : ℝ) * (T : ℝ))) ^ 2 ≤ matrixFrobSq Δ / ((N : ℝ) * (T : ℝ)) := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTR : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hNT : 0 < (N : ℝ) * (T : ℝ) := mul_pos hNR hTR
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ ∑ t : Fin T, |Δ i t|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs1
  have hcs2 : ∀ i : Fin N, (∑ t : Fin T, |Δ i t|) ^ 2 ≤ (T : ℝ) * ∑ t : Fin T, (Δ i t) ^ 2 :=
    fun i ↦ by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin T ↦ (1 : ℝ)) (fun t : Fin T ↦ |Δ i t|)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] using h
  have hl1_sq : (matrixL1Norm Δ) ^ 2 ≤ ((N : ℝ) * (T : ℝ)) * matrixFrobSq Δ := by
    rw [matrixL1Norm_def, matrixFrobSq_def]
    calc (∑ i : Fin N, ∑ t : Fin T, |Δ i t|) ^ 2
        ≤ (N : ℝ) * ∑ i : Fin N, (∑ t : Fin T, |Δ i t|) ^ 2 := hcs1
      _ ≤ (N : ℝ) * ∑ i : Fin N, (T : ℝ) * ∑ t : Fin T, (Δ i t) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcs2 i) hNR.le
      _ = ((N : ℝ) * (T : ℝ)) * ∑ i : Fin N, ∑ t : Fin T, (Δ i t) ^ 2 := by
          rw [← Finset.mul_sum]; ring
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hNT) hNT]
  calc (matrixL1Norm Δ) ^ 2 * ((N : ℝ) * (T : ℝ))
      ≤ (((N : ℝ) * (T : ℝ)) * matrixFrobSq Δ) * ((N : ℝ) * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right hl1_sq hNT.le
    _ = matrixFrobSq Δ * ((N : ℝ) * (T : ℝ)) ^ 2 := by ring

/-- Sharp uniform-margin squared perturbation bound for `meanOutcome`: if `|θ.eta| + |θ.xi| ≤ α`
and `|θ'.eta| + |θ'.xi| ≤ α` with `α < 1`, then
`(meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2 ≤ (4 / (1 - α) ^ 2) * starredNormSq θ θ'`. -/
theorem meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θ' : ModelParam N T} {α : ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hθ : |θ.eta| + |θ.xi| ≤ α) (hθ' : |θ'.eta| + |θ'.xi| ≤ α) (hα : α < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2 ≤
      (4 / (1 - α) ^ 2) * starredNormSq θ θ' := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h0 : ∀ param : ModelParam N 0, meanOutcome Γ param x0 z = 0 := fun param ↦ by
      simp [meanOutcome_def]
    rw [h0 θ, h0 θ', sub_self, sq, mul_zero]
    exact mul_nonneg (by positivity) (starredNormSq_nonneg θ θ')
  · have hN : 0 < N := Nat.zero_lt_of_lt (two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf)
    have hNT : 0 < (N : ℝ) * (T : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
    let g : ℝ → ℝ := fun r ↦ meanOutcome Γ (ModelParam.convexComb r θ' θ) x0 z
    have hg := fun w : ℝ ↦ hasDerivAt_meanOutcome_convexComb Γ θ' θ x0 z w
    obtain ⟨w, hw, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
      (fun r _ ↦ (hg r).continuousAt.continuousWithinAt) fun r _ ↦ hg r
    have hg01 : g 1 - g 0 = meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z := by
      simp [g, ModelParam.convexComb_one, ModelParam.convexComb_zero]
    rw [sub_zero, div_one, hg01] at hslope
    set θw := ModelParam.convexComb w θ' θ
    set δ := θ.sub θ'
    have hw0 : 0 ≤ w := hw.1.le
    have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2.le
    have hθw_α : |θw.eta| + |θw.xi| ≤ α := by
      have he : |θw.eta| ≤ (1 - w) * |θ'.eta| + w * |θ.eta| := by
        simpa only [θw, ModelParam.convexComb_eta, abs_mul, abs_of_nonneg hw1,
          abs_of_nonneg hw0] using abs_add_le ((1 - w) * θ'.eta) (w * θ.eta)
      have hx : |θw.xi| ≤ (1 - w) * |θ'.xi| + w * |θ.xi| := by
        simpa only [θw, ModelParam.convexComb_xi, abs_mul, abs_of_nonneg hw1,
          abs_of_nonneg hw0] using abs_add_le ((1 - w) * θ'.xi) (w * θ.xi)
      have hcomb : (1 - w) * |θ'.eta| + w * |θ.eta| + ((1 - w) * |θ'.xi| + w * |θ.xi|) =
          (1 - w) * (|θ'.eta| + |θ'.xi|) + w * (|θ.eta| + |θ.xi|) := by ring
      have hα_id : (1 - w) * α + w * α = α := by ring
      linarith [mul_le_mul_of_nonneg_left hθ' hw1, mul_le_mul_of_nonneg_left hθ hw0]
    have hθw_lt : |θw.eta| + |θw.xi| < 1 := lt_of_le_of_lt hθw_α hα
    have hξw : |θw.xi| < 1 := by linarith [abs_nonneg θw.eta]
    have hc_le : causalLipConst θw ≤ (1 - α)⁻¹ := by
      rw [causalLipConst_eq_inv hξw]
      exact inv_anti₀ h1α (by linarith)
    have hdecomp := deriv_meanOutcome_convexComb_eq_sum_partials Γ θ' θ x0 z w
    have hlat_bd : |∑ i : Fin N, ∑ t : Fin T, δ.latents i t *
        deriv (fun a : ℝ ↦ meanOutcome Γ
          { θw with latents :=
              Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
          x0 z) (θw.latents i t)| ≤
        (1 - α)⁻¹ * (matrixL1Norm (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin N, |∑ t : Fin T, δ.latents i t * deriv (fun a : ℝ ↦ meanOutcome Γ
              { θw with latents :=
                  Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
              x0 z) (θw.latents i t)|
          ≤ ∑ i : Fin N, ∑ t : Fin T, |δ.latents i t| * ((1 - α)⁻¹ / ((N : ℝ) * (T : ℝ))) := by
            refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun t _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_deriv_meanOutcome_latent_le hΓ_symm hΓ_diag hΓ_inf hθw_lt x0 z i t).trans
                (div_le_div_of_nonneg_right hc_le hNT.le)) (abs_nonneg _)
        _ = (1 - α)⁻¹ * (matrixL1Norm (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ))) := by
            simp only [matrixL1Norm_def, δ, ModelParam.sub_latents, Finset.mul_sum,
              Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    set a := matrixL1Norm (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ))
    set b := |θ.beta - θ'.beta|; set c := |θ.xi - θ'.xi|; set d := |θ.eta - θ'.eta|
    have hb_bd : |δ.beta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with beta := u } x0 z) θw.beta| ≤
        (1 - α)⁻¹ * b := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
        ((abs_deriv_meanOutcome_beta_le hΓ_symm hΓ_diag hΓ_inf hθw_lt x0 z).trans hc_le)
        (abs_nonneg _)
    have hc_bd : |δ.xi * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with xi := u } x0 z) θw.xi| ≤
        (1 - α)⁻¹ * c := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
        ((abs_deriv_meanOutcome_xi_le hΓ_symm hΓ_diag hΓ_inf hθw_lt x0 z).trans hc_le)
        (abs_nonneg _)
    have hd_bd : |δ.eta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with eta := u } x0 z) θw.eta| ≤
        (1 - α)⁻¹ * d := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
        ((abs_deriv_meanOutcome_eta_le hΓ_symm hΓ_diag hΓ_inf hθw_lt x0 z).trans hc_le)
        (abs_nonneg _)
    have habs : |meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z| ≤
        (1 - α)⁻¹ * (a + b + c + d) := by
      rw [← hslope, hdecomp]
      have htri1 := abs_add_le
        ((∑ i : Fin N, ∑ t : Fin T, δ.latents i t * deriv (fun a : ℝ ↦ meanOutcome Γ
            { θw with latents :=
                Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
            x0 z) (θw.latents i t)) +
          δ.beta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with beta := u } x0 z) θw.beta +
          δ.xi * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with xi := u } x0 z) θw.xi)
        (δ.eta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with eta := u } x0 z) θw.eta)
      have htri2 := abs_add_le
        ((∑ i : Fin N, ∑ t : Fin T, δ.latents i t * deriv (fun a : ℝ ↦ meanOutcome Γ
            { θw with latents :=
                Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
            x0 z) (θw.latents i t)) +
          δ.beta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with beta := u } x0 z) θw.beta)
        (δ.xi * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with xi := u } x0 z) θw.xi)
      have htri3 := abs_add_le
        (∑ i : Fin N, ∑ t : Fin T, δ.latents i t * deriv (fun a : ℝ ↦ meanOutcome Γ
            { θw with latents :=
                Matrix.of fun i' t' ↦ if i' = i ∧ t' = t then a else θw.latents i' t' }
            x0 z) (θw.latents i t))
        (δ.beta * deriv (fun u : ℝ ↦ meanOutcome Γ { θw with beta := u } x0 z) θw.beta)
      linarith
    have hquad4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      have hid : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 =
          (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 +
            (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by ring
      linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ starredNormSq θ θ' := by
      have ha2 := matrixL1Norm_div_sq_le_matrixFrobSq_div hN hT (θ.latents - θ'.latents)
      rw [starredNormSq_def]
      dsimp only [a, b, c, d]
      rw [sq_abs, sq_abs, sq_abs]
      linarith
    have hsq_le : (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2 ≤
        ((1 - α)⁻¹ * (a + b + c + d)) ^ 2 := by
      rw [← sq_abs (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2
        ≤ ((1 - α)⁻¹) ^ 2 * (a + b + c + d) ^ 2 := by linarith [mul_pow (1 - α)⁻¹ (a + b + c + d)]
      _ ≤ ((1 - α)⁻¹) ^ 2 * (4 * starredNormSq θ θ') :=
          mul_le_mul_of_nonneg_left (hquad4.trans (by linarith)) (sq_nonneg _)
      _ = (4 / (1 - α) ^ 2) * starredNormSq θ θ' := by rw [inv_pow]; ring

/-- Uniform-margin squared perturbation bound for `meanOutcome` with prefactor
`16 / (1 - α) ^ 4`. -/
theorem meanOutcome_sub_sq_le_starredNormSq_of_margin {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θ' : ModelParam N T} {α : ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hθ : |θ.eta| + |θ.xi| ≤ α) (hθ' : |θ'.eta| + |θ'.xi| ≤ α) (hα : α < 1)
    (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2 ≤
      (16 / (1 - α) ^ 4) * starredNormSq θ θ' := by
  have hα0 : 0 ≤ α := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hθ
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have h1α_le : 1 - α ≤ 1 := by linarith
  have hpow : (1 - α) ^ 4 ≤ (1 - α) ^ 2 :=
    pow_le_pow_of_le_one h1α_pos.le h1α_le (by omega)
  have hconst : 4 / (1 - α) ^ 2 ≤ 16 / (1 - α) ^ 4 := by
    have h1 : 4 / (1 - α) ^ 2 ≤ 4 / (1 - α) ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    have h2 : 4 / (1 - α) ^ 4 ≤ 16 / (1 - α) ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans h2
  exact (meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq hΓ_symm hΓ_diag hΓ_inf
    hθ hθ' hα x0 z).trans (mul_le_mul_of_nonneg_right hconst (starredNormSq_nonneg θ θ'))

/-- Squared perturbation bound for `meanOutcome` in the Dobrushin spatiotemporal uniqueness regime
`|θ.eta| + |θ.xi| < 1` and `|θ'.eta| + |θ'.xi| < 1`. -/
theorem meanOutcome_sub_sq_le_starredNormSq {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θ' : ModelParam N T}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hθ : |θ.eta| + |θ.xi| < 1) (hθ' : |θ'.eta| + |θ'.xi| < 1) :
    ∃ c > 0, ∀ (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool),
      (meanOutcome Γ θ x0 z - meanOutcome Γ θ' x0 z) ^ 2 ≤ c * starredNormSq θ θ' := by
  set α := max (|θ.eta| + |θ.xi|) (|θ'.eta| + |θ'.xi|)
  have hα : α < 1 := max_lt hθ hθ'
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  exact ⟨16 / (1 - α) ^ 4, by positivity, fun x0 z ↦
    meanOutcome_sub_sq_le_starredNormSq_of_margin hΓ_symm hΓ_diag hΓ_inf
      (le_max_left _ _) (le_max_right _ _) hα x0 z⟩

/-- Uniform-margin squared perturbation bound for the Generalized Treatment Effect `gte`:
`(gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0) ^ 2 ≤ (16 / (1 - α) ^ 4) * starredNormSq θ θ'`. -/
theorem gte_sub_sq_le_starredNormSq_of_margin {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θ' : ModelParam N T} {α : ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hθ : |θ.eta| + |θ.xi| ≤ α) (hθ' : |θ'.eta| + |θ'.xi| ≤ α) (hα : α < 1)
    (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool) :
    (gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0) ^ 2 ≤
      (16 / (1 - α) ^ 4) * starredNormSq θ θ' := by
  have hα0 : 0 ≤ α := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hθ
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have hpow : (1 - α) ^ 4 ≤ (1 - α) ^ 2 :=
    pow_le_pow_of_le_one h1α_pos.le (by linarith) (by omega)
  have hz1 := meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq hΓ_symm hΓ_diag hΓ_inf
    hθ hθ' hα x0 z1
  have hz0 := meanOutcome_sub_sq_le_four_div_sq_mul_starredNormSq hΓ_symm hΓ_diag hΓ_inf
    hθ hθ' hα x0 z0
  set d1 := meanOutcome Γ θ x0 z1 - meanOutcome Γ θ' x0 z1
  set d0 := meanOutcome Γ θ x0 z0 - meanOutcome Γ θ' x0 z0
  have hsub : gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0 = d1 - d0 := by
    simp only [gte_def, d1, d0]; ring
  have h2 : (d1 - d0) ^ 2 ≤ 2 * d1 ^ 2 + 2 * d0 ^ 2 := by
    have hid : 2 * d1 ^ 2 + 2 * d0 ^ 2 - (d1 - d0) ^ 2 = (d1 + d0) ^ 2 := by ring
    linarith [sq_nonneg (d1 + d0)]
  have hconst : 16 / (1 - α) ^ 2 ≤ 16 / (1 - α) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  rw [hsub]
  calc (d1 - d0) ^ 2
      ≤ 2 * ((4 / (1 - α) ^ 2) * starredNormSq θ θ') +
          2 * ((4 / (1 - α) ^ 2) * starredNormSq θ θ') := by linarith
    _ = (16 / (1 - α) ^ 2) * starredNormSq θ θ' := by ring
    _ ≤ (16 / (1 - α) ^ 4) * starredNormSq θ θ' :=
        mul_le_mul_of_nonneg_right hconst (starredNormSq_nonneg θ θ')

/-- Squared perturbation bound for the Generalized Treatment Effect `gte` whenever
`|θ.eta| + |θ.xi| < 1` and `|θ'.eta| + |θ'.xi| < 1`. -/
theorem gte_sub_sq_le_starredNormSq {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θ' : ModelParam N T}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hθ : |θ.eta| + |θ.xi| < 1) (hθ' : |θ'.eta| + |θ'.xi| < 1) :
    ∃ c > 0, ∀ (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool),
      (gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0) ^ 2 ≤ c * starredNormSq θ θ' := by
  set α := max (|θ.eta| + |θ.xi|) (|θ'.eta| + |θ'.xi|)
  have hα : α < 1 := max_lt hθ hθ'
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  exact ⟨16 / (1 - α) ^ 4, by positivity, fun x0 z1 z0 ↦
    gte_sub_sq_le_starredNormSq_of_margin hΓ_symm hΓ_diag hΓ_inf
      (le_max_left _ _) (le_max_right _ _) hα x0 z1 z0⟩

end CausalPerturbationBounds

end Papers.arxiv_2607_14940
