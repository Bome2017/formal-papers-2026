module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import Papers.arxiv_2606_03018.ErdosRenyiConcentration
public import Papers.arxiv_2606_03018.GreedyAlgorithm
public import Papers.arxiv_2606_03018.GreedyLambdaBounds
public import Papers.arxiv_2606_03018.NoiseConcentration
public import Papers.arxiv_2606_03018.PhaseOneScreening

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Phase 2 Exact Subgraph Recovery and Joint Non-Vacuity for GIDS

Formalizes Section 5.2 and Section 6.11 of Park, Ye, and Chen (`arXiv:2606.03018v1`) in standard
Lean axioms: Phase 2 exact subgraph recovery, pointwise and uniform asymptotic
exponential-linear Phase 1 and Phase 2 bounds, the unified two-phase recovery theorem
(`TwoPhaseGreedyTrajectory`), and a genuinely non-degenerate joint non-vacuity witness instantiating
both `theorem_one_phase_one_sure_screening` and
`theorem_two_phase_two_exact_recovery`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 5.2 & Section 6.11: Phase 2 Exact Subgraph Recovery -/

private theorem nat_mul_lt_mul_of_le_of_add_lt {a b c d : ℕ}
    (hac : a ≤ c) (hbd : b ≤ d) (h_sum : a + b < c + d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * b < c * d := by nlinarith

private theorem subset_card_prod_lt_of_antitone {p q p₀ q₀ T : ℕ}
    {U : Fin (T + 1) → Finset (Fin p)} {V : Fin (T + 1) → Finset (Fin q)}
    {I_X : Finset (Fin p)} {I_Y : Finset (Fin q)} {t_star t : Fin (T + 1)}
    (hU_anti : Antitone U) (hV_anti : Antitone V)
    (h_card_at : ∀ s : Fin (T + 1), (U s).card + (V s).card + (s : ℕ) = p + q)
    (hU_pos : 1 ≤ (U t).card) (hV_pos : 1 ≤ (V t).card)
    (hp₀ : I_X.card = p₀) (hq₀ : I_Y.card = q₀)
    (ht_gt : t_star < t) (hU_star : U t_star = I_X) (hV_star : V t_star = I_Y) :
    U t ⊆ I_X ∧ V t ⊆ I_Y ∧ 1 ≤ (U t).card ∧ 1 ≤ (V t).card ∧
      (U t).card * (V t).card < p₀ * q₀ := by
  have ht_ge : t_star ≤ t := le_of_lt ht_gt
  have hJX : U t ⊆ I_X := hU_star ▸ hU_anti ht_ge
  have hJY : V t ⊆ I_Y := hV_star ▸ hV_anti ht_ge
  have hU_le : (U t).card ≤ p₀ := hp₀ ▸ Finset.card_le_card hJX
  have hV_le : (V t).card ≤ q₀ := hq₀ ▸ Finset.card_le_card hJY
  have hcard_t := h_card_at t
  have hcard_star := h_card_at t_star
  rw [hU_star, hV_star, hp₀, hq₀] at hcard_star
  have ht_val : (t_star : ℕ) < (t : ℕ) := ht_gt
  exact ⟨hJX, hJY, hU_pos, hV_pos,
    nat_mul_lt_mul_of_le_of_add_lt hU_le hV_le (by omega) hU_pos hV_pos⟩

private theorem subset_threshold_mono_ge {p₀ q₀ m' : ℕ} {η w_eff : ℝ}
    (hpq₀ : 1 < p₀ * q₀) (hm1 : 1 ≤ m') (hm2 : m' < p₀ * q₀) (hη : 3 < η) (hw_eff : 1 ≤ w_eff) :
    let R_min : ℝ := ((p₀ * q₀ : ℕ) : ℝ) / (((p₀ * q₀ - 1 : ℕ) : ℝ))
    Real.log ((w_eff + 1) / (η + w_eff) + (η - 1) / (η + w_eff) * R_min) / Real.log R_min ≤
      Real.log ((w_eff + 1) / (η + w_eff) +
          (η - 1) / (η + w_eff) * (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) /
        Real.log (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ)) := by
  intro R_min
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  have hM₀_pos : 0 < M₀ := Nat.cast_pos.mpr (by omega)
  have hR_min_gt : 1 < R_min :=
    (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
  have hr_gt : 1 < M₀ / (m' : ℝ) :=
    (one_lt_div (Nat.cast_pos.mpr hm1)).mpr (Nat.cast_lt.mpr hm2)
  have hr_ge : R_min ≤ M₀ / (m' : ℝ) :=
    div_le_div_of_nonneg_left hM₀_pos.le (Nat.cast_pos.mpr hm1) (Nat.cast_le.mpr (by omega))
  let β : ℝ := (η - 1) / (η + w_eff)
  have hβ₀ : 0 < β := div_pos (by linarith) (by linarith)
  have hβ₁ : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h_rew : ∀ a : ℝ, (w_eff + 1) / (η + w_eff) + (η - 1) / (η + w_eff) * a =
      1 + β * (a - 1) := by
    intro a; have hne : η + w_eff ≠ 0 := by linarith
    dsimp [β]; field_simp; ring
  rw [h_rew, h_rew]
  exact (lambdaThreshold_strictMonoOn hβ₀ hβ₁).monotoneOn hR_min_gt hr_gt hr_ge

private noncomputable def windowEta (p q p₀ q₀ : ℕ) (w : ℝ) : ℝ :=
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  let R_min : ℝ := M₀ / (((p₀ * q₀ - 1 : ℕ) : ℝ))
  let c_low : ℝ := Real.log (1 + (3 / (4 * (w + 1))) * (R_min - 1)) / Real.log R_min
  let R_max : ℝ := ((p * q : ℕ) : ℝ) / M₀
  let δ : ℝ := Real.exp (c_low * Real.log R_max) - 1
  max 4 (2 + (R_max - 1) / δ)

private theorem exists_eta_lambda_window {p q p₀ q₀ : ℕ} {w : ℝ}
    (hp₀ : 1 ≤ p₀) (_hp : p₀ ≤ p) (hq₀ : 1 ≤ q₀) (_hq : q₀ ≤ q) (hpq₀ : 1 < p₀ * q₀) (hw : 1 ≤ w) :
    ∃ η : ℝ, 3 < η ∧ (p₀ * q₀ < p * q → η = windowEta p q p₀ q₀ w) ∧
      ∃ lam_low lam_high : ℝ, 0 ≤ lam_low ∧ lam_low < lam_high ∧ lam_high < 1 ∧
        (∀ m_t : ℕ, p₀ * q₀ < m_t → m_t ≤ p * q →
          Real.log ((η - 2) / (η - 1) +
              1 / (η - 1) * ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ))) /
            Real.log ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ)) ≤ lam_low) ∧
        (∀ m' : ℕ, 1 ≤ m' → m' < p₀ * q₀ →
          lam_high ≤ Real.log (((1 + (w - 1) * η) + 1) / (η + (1 + (w - 1) * η)) +
              (η - 1) / (η + (1 + (w - 1) * η)) * (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) /
            Real.log (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) := by
  let M₀ : ℝ := ((p₀ * q₀ : ℕ) : ℝ)
  have hM₀_pos : 0 < M₀ := Nat.cast_pos.mpr (Nat.mul_pos hp₀ hq₀)
  let R_min : ℝ := M₀ / (((p₀ * q₀ - 1 : ℕ) : ℝ))
  have hR_min_gt : 1 < R_min :=
    (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
  let c_low : ℝ := Real.log (1 + (3 / (4 * (w + 1))) * (R_min - 1)) / Real.log R_min
  have h_arg_gt : 1 < 1 + (3 / (4 * (w + 1))) * (R_min - 1) := by
    have : 0 < (3 / (4 * (w + 1))) * (R_min - 1) :=
      mul_pos (div_pos (by norm_num) (by linarith)) (sub_pos.mpr hR_min_gt)
    linarith
  have hc_low_pos : 0 < c_low := div_pos (Real.log_pos h_arg_gt) (Real.log_pos hR_min_gt)
  have hc_low_lt1 : c_low < 1 := by
    rw [div_lt_one (Real.log_pos hR_min_gt)]
    refine Real.log_lt_log (by linarith) ?_
    have hcoeff : 3 / (4 * (w + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    nlinarith [sub_pos.mpr hR_min_gt]
  have h_sub_ge : ∀ η : ℝ, 4 ≤ η → ∀ m' : ℕ, 1 ≤ m' → m' < p₀ * q₀ →
      c_low ≤ Real.log (((1 + (w - 1) * η) + 1) / (η + (1 + (w - 1) * η)) +
          (η - 1) / (η + (1 + (w - 1) * η)) * (M₀ / (m' : ℝ))) /
        Real.log (M₀ / (m' : ℝ)) := by
    intro η hη m' hm1 hm2
    let w_eff : ℝ := 1 + (w - 1) * η
    have hw_eff : 1 ≤ w_eff := by nlinarith
    refine le_trans ?_ (subset_threshold_mono_ge hpq₀ hm1 hm2 (by linarith) hw_eff)
    let β : ℝ := (η - 1) / (η + w_eff)
    have h_rew :
        (w_eff + 1) / (η + w_eff) + (η - 1) / (η + w_eff) * R_min = 1 + β * (R_min - 1) := by
      have hne : η + w_eff ≠ 0 := by linarith
      dsimp [β]; field_simp; ring
    rw [h_rew]
    refine div_le_div_of_nonneg_right (Real.log_le_log (by linarith) ?_) (Real.log_pos hR_min_gt).le
    have hβ_low : 3 / (4 * (w + 1)) ≤ β := by
      dsimp [β, w_eff]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    nlinarith [sub_pos.mpr hR_min_gt]
  by_cases h_eq : p * q ≤ p₀ * q₀
  · exact ⟨4, by norm_num, fun hlt ↦ (by omega : False).elim, 0, c_low, le_rfl, hc_low_pos,
      hc_low_lt1, fun m_t h1 h2 ↦ (by omega : False).elim, h_sub_ge 4 le_rfl⟩
  · push Not at h_eq
    let R_max : ℝ := ((p * q : ℕ) : ℝ) / M₀
    have hR_max_gt : 1 < R_max := (one_lt_div hM₀_pos).mpr (Nat.cast_lt.mpr h_eq)
    have hlog_R_max : 0 < Real.log R_max := Real.log_pos hR_max_gt
    let δ : ℝ := Real.exp (c_low * Real.log R_max) - 1
    have hδ_pos : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc_low_pos hlog_R_max))
    let η : ℝ := windowEta p q p₀ q₀ w
    have hη_eq : η = max 4 (2 + (R_max - 1) / δ) := rfl
    have hη_ge4 : 4 ≤ η := hη_eq ▸ le_max_left _ _
    let γ : ℝ := 1 / (η - 1)
    have hγ₀ : 0 < γ := div_pos one_pos (by linarith)
    have hγ₁ : γ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let lam_low : ℝ := Real.log (1 + γ * (R_max - 1)) / Real.log R_max
    have hlam_low_nn : 0 ≤ lam_low :=
      (div_pos (Real.log_pos (by nlinarith [sub_pos.mpr hR_max_gt])) hlog_R_max).le
    have hlam_low_lt : lam_low < c_low := by
      rw [div_lt_iff₀ hlog_R_max]
      have hη_gt : (R_max - 1) / δ < η - 1 := by
        have := le_max_right (4 : ℝ) (2 + (R_max - 1) / δ); rw [hη_eq]; linarith
      have hmul_lt : R_max - 1 < δ * (η - 1) := by
        have := (div_lt_iff₀ hδ_pos).mp hη_gt; linarith [mul_comm (η - 1) δ]
      have h_div : (R_max - 1) / (η - 1) < δ := (div_lt_iff₀ (by linarith)).mpr hmul_lt
      have h_arg_lt : 1 + γ * (R_max - 1) < Real.exp (c_low * Real.log R_max) := by
        dsimp [γ, δ] at h_div ⊢
        linarith [show 1 / (η - 1) * (R_max - 1) = (R_max - 1) / (η - 1) by ring]
      exact (Real.log_lt_iff_lt_exp (by nlinarith [sub_pos.mpr hR_max_gt])).mpr h_arg_lt
    refine ⟨η, by linarith, fun _ ↦ rfl, lam_low, c_low, hlam_low_nn, hlam_low_lt, hc_low_lt1,
      fun m_t hm1 hm2 ↦ ?_, h_sub_ge η hη_ge4⟩
    have hr_gt : 1 < (m_t : ℝ) / M₀ := (one_lt_div hM₀_pos).mpr (Nat.cast_lt.mpr hm1)
    have hr_le : (m_t : ℝ) / M₀ ≤ R_max :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hm2) hM₀_pos.le
    have h_rew : (η - 2) / (η - 1) + 1 / (η - 1) * ((m_t : ℝ) / M₀) =
        1 + γ * ((m_t : ℝ) / M₀ - 1) := by
      have hne : η - 1 ≠ 0 := by linarith
      dsimp [γ]; field_simp; ring
    rw [h_rew]
    exact (lambdaThreshold_strictMonoOn hγ₀ hγ₁).monotoneOn hr_gt hR_max_gt hr_le

private theorem lambdaDensity_subset_of_good {p q p₀ q₀ : ℕ} {ρ₀ η w ε lam : ℝ}
    {R : Fin p → Fin q → ℝ} {ρ : Fin p → Fin q → ℝ}
    {I_X J_X : Finset (Fin p)} {I_Y J_Y : Finset (Fin q)}
    (hp₀ : I_X.card = p₀) (hq₀ : I_Y.card = q₀)
    (hJX : J_X ⊆ I_X) (hJY : J_Y ⊆ I_Y) (hJX_pos : 0 < J_X.card) (hJY_pos : 0 < J_Y.card)
    (h_prod_lt : J_X.card * J_Y.card < p₀ * q₀)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hw : 1 ≤ w) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (hconc : ∀ i j, |R i j - ρ i j| < ρ₀ / η)
    (hlam_lt : lam < Real.log (((1 + (w - 1) * η) + 1) / (η + (1 + (w - 1) * η)) +
        (η - 1) / (η + (1 + (w - 1) * η)) *
          (((p₀ * q₀ : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ))) /
      Real.log (((p₀ * q₀ : ℕ) : ℝ) / ((J_X.card * J_Y.card : ℕ) : ℝ))) :
    lambdaDensity (fun i j ↦ truncCorr ε (R i j)) lam J_X J_Y <
      lambdaDensity (fun i j ↦ truncCorr ε (R i j)) lam I_X I_Y := by
  let w_eff : ℝ := 1 + (w - 1) * η
  have hw_eff : 1 ≤ w_eff := by nlinarith
  have hη_pos : 0 < η := by linarith
  exact lambdaDensity_subset_lt_of_lambda_lt (fun i j ↦ truncCorr ε (R i j)) I_X J_X I_Y J_Y
    hp₀ hq₀ hJX hJY hJX_pos hJY_pos h_prod_lt hρ₀ hη hw_eff
    (fun i hi j hj ↦ le_of_lt (truncCorr_gt_of_signal hη_pos hε_hi
      (h_sig_low i hi j hj) (hconc i j)))
    (fun i hi j hj ↦ by
      have h_abs : |R i j| ≤ w * ρ₀ + ρ₀ / η := by
        linarith [abs_sub_abs_le_abs_sub (R i j) (ρ i j),
          h_sig_high i (hJX hi) j (hJY hj), hconc i j]
      have h_weff : w * ρ₀ + ρ₀ / η = (η + w_eff) / η * ρ₀ := by
        dsimp [w_eff]; have : η ≠ 0 := hη_pos.ne'; field_simp; ring
      exact (truncCorr_le_abs ε (R i j)).trans (h_weff ▸ h_abs))
    hlam_lt

private theorem calibrated_edge_set_eq_of_signal_sets {p q : ℕ} {ρ₀ η ε : ℝ}
    {R : Fin p → Fin q → ℝ} {ρ : Fin p → Fin q → ℝ}
    {I_X U_star : Finset (Fin p)} {I_Y V_star : Finset (Fin q)}
    (hU : U_star = I_X) (hV : V_star = I_Y)
    (hη : 0 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_conc : ∀ i j, |R i j - ρ i j| < ρ₀ / η) :
    (U_star ×ˢ V_star).filter (fun ij ↦ ε < |R ij.1 ij.2|) = I_X ×ˢ I_Y := by
  rw [hU, hV, Finset.filter_eq_self]
  intro ij hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  have h1 := truncCorr_gt_of_signal hη hε (h_sig ij.1 hi ij.2 hj) (h_conc ij.1 ij.2)
  have h2 := truncCorr_le_abs ε (R ij.1 ij.2)
  linarith

/-- Phase 2 exact subgraph recovery for GIDS under fixed $\eta > 3$ and
$\rho_0 / \eta \le \varepsilon \le \frac{\eta - 1}{\eta} \rho_0$, including exact calibrated
edge-set recovery $\widehat{\mathcal{M}}_\lambda = \mathcal{M}_\star$. -/
theorem theorem_two_phase_two_exact_recovery_of_eps_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ n : ℕ} {ρ₀ η w ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ 1 1 ((p - 1) + (q - 1)))
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hpq₀ : 1 < p₀ * q₀) (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hw : 1 ≤ w)
    (hε_low : ρ₀ / η ≤ ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    ∃ lam_high : ℝ, 0 < lam_high ∧ lam_high < 1 ∧
      ∀ lam : ℝ, 0 < lam → lam < lam_high →
        ∃ t_star : Fin (((p - 1) + (q - 1)) + 1),
          1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
            P.real {ω |
              (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
              ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
                (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
              ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                  ((traj ω).U t) ((traj ω).V t) <
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y} := by
  let w_eff : ℝ := 1 + (w - 1) * η
  have hw_eff : 1 ≤ w_eff := by nlinarith
  let R_min : ℝ := ((p₀ * q₀ : ℕ) : ℝ) / (((p₀ * q₀ - 1 : ℕ) : ℝ))
  have hR_min_gt : 1 < R_min :=
    (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr (by omega))
  let lam_high : ℝ := Real.log ((w_eff + 1) / (η + w_eff) +
    (η - 1) / (η + w_eff) * R_min) / Real.log R_min
  obtain ⟨hhigh_pos, hhigh_lt1⟩ := subset_threshold_mono_ge (hpq₀ := hpq₀) (m' := p₀ * q₀ - 1)
    (by omega) (by omega) hη hw_eff |> fun _ ↦
      subset_lambda_threshold_in_unit_interval hη hw_eff hR_min_gt
  refine ⟨lam_high, hhigh_pos, hhigh_lt1, fun lam hlam_pos hlam_lt ↦ ?_⟩
  let t_star : Fin (((p - 1) + (q - 1)) + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
  refine ⟨t_star, ?_⟩
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := by omega
  have hη_pos : 0 < η := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hρ₀ hη_pos) hε_low
  refine gids_joint_good_event_prob_gt P R ρ I_X I_Y traj ℱ_row ℱ_col hp_pos hq_pos hρ₀
    (by linarith) hε_pos hR_meas hU_meas hV_meas hSub hMGF
    (Finset.card_pos.mp (hp₀ ▸ hp₀_pos)) fun ω hωA hω_col hω_row ↦ ?_
  let Wω : Fin p → Fin q → ℝ := fun i j ↦ truncCorr ε (R i j ω)
  obtain ⟨h_sup, hU_star, hV_star⟩ := greedy_trajectory_reaches_exact_signal_sets
    (fun i j ↦ R i j ω) ρ I_X I_Y (traj ω) hp₀ hp₀_pos hp hq₀ hq₀_pos hq rfl hρ₀ hη hε_hi
    h_sig_low h_noise hωA hω_col hω_row
  have h_card_at : ∀ t : Fin (((p - 1) + (q - 1)) + 1),
      ((traj ω).U t).card + ((traj ω).V t).card + (t : ℕ) = p + q :=
    fun t ↦ by simpa using (traj ω).card_add_at t
  refine ⟨hU_star, hV_star, calibrated_edge_set_eq_of_signal_sets hU_star hV_star hη_pos hε_hi
    h_sig_low hωA, fun t ht_ne ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : (t : ℕ) = (t_star : ℕ) ↦ ht_ne (Fin.ext h)) with ht_lt | ht_gt
  · obtain ⟨hIX_t, hIY_t⟩ := h_sup t (le_of_lt ht_lt)
    have ht_card := h_card_at t
    have hU_ge : p₀ ≤ ((traj ω).U t).card := hp₀ ▸ Finset.card_le_card hIX_t
    have hV_ge : q₀ ≤ ((traj ω).V t).card := hq₀ ▸ Finset.card_le_card hIY_t
    have h_tstar_val : (t_star : ℕ) = (p - p₀) + (q - q₀) := rfl
    have h_prod_gt : p₀ * q₀ < ((traj ω).U t).card * ((traj ω).V t).card :=
      nat_mul_lt_mul_of_le_of_add_lt hU_ge hV_ge (by omega) hp₀_pos hq₀_pos
    have h_sig_pos : 0 < rectWeight Wω I_X I_Y := by
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (hp₀ ▸ hp₀_pos)
      obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (hq₀ ▸ hq₀_pos)
      have h_entry : 0 < Wω i₁ j₁ :=
        (mul_pos (div_pos (by linarith) hη_pos) hρ₀).trans
          (truncCorr_gt_of_signal hη_pos hε_hi (h_sig_low i₁ hi₁ j₁ hj₁) (hωA i₁ j₁))
      have h_row_pos : 0 < ∑ j ∈ I_Y, Wω i₁ j :=
        lt_of_lt_of_le h_entry (Finset.single_le_sum
          (fun j _ ↦ truncCorr_nonneg ε (R i₁ j ω)) hj₁)
      rw [rectWeight_def]
      exact lt_of_lt_of_le h_row_pos (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ truncCorr_nonneg ε (R i j ω)) hi₁)
    exact lambdaDensity_superset_lt_of_noise_zero Wω I_X ((traj ω).U t) I_Y ((traj ω).V t)
      hp₀ hp₀_pos hq₀ hq₀_pos hIX_t hIY_t h_prod_gt h_sig_pos
      (fun i j hij ↦ truncCorr_eq_zero_of_noise_le_eps (h_noise i j hij) (hωA i j) hε_low)
      hlam_pos
  · obtain ⟨hJX, hJY, hJX_pos, hJY_pos, h_prod_lt⟩ := subset_card_prod_lt_of_antitone
      (traj ω).antitone_U (traj ω).antitone_V h_card_at
      ((traj ω).card_U_ge (by rw [Finset.card_univ, Fintype.card_fin]; exact hp_pos) t)
      ((traj ω).card_V_ge (by rw [Finset.card_univ, Fintype.card_fin]; exact hq_pos) t)
      hp₀ hq₀ ht_gt hU_star hV_star
    exact lambdaDensity_subset_of_good hp₀ hq₀ hJX hJY hJX_pos hJY_pos h_prod_lt hρ₀ hη hw hε_hi
      h_sig_low h_sig_high hωA (lt_of_lt_of_le hlam_lt
        (subset_threshold_mono_ge hpq₀ (Nat.mul_pos hJX_pos hJY_pos) h_prod_lt hη hw_eff))

private theorem theorem_two_of_window
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ n : ℕ} {ρ₀ w ε s₁ s₂ η lam_low lam_high : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ 1 1 ((p - 1) + (q - 1)))
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hρ₀ : 0 < ρ₀) (hw : 1 ≤ w)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ (2 / 3 : ℝ) * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0)
    (hη : 3 < η)
    (h_sup_bd : ∀ m_t : ℕ, p₀ * q₀ < m_t → m_t ≤ p * q →
      Real.log ((η - 2) / (η - 1) +
          1 / (η - 1) * ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ))) /
        Real.log ((m_t : ℝ) / ((p₀ * q₀ : ℕ) : ℝ)) ≤ lam_low)
    (h_sub_bd : ∀ m' : ℕ, 1 ≤ m' → m' < p₀ * q₀ →
      lam_high ≤ Real.log (((1 + (w - 1) * η) + 1) / (η + (1 + (w - 1) * η)) +
          (η - 1) / (η + (1 + (w - 1) * η)) * (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) /
        Real.log (((p₀ * q₀ : ℕ) : ℝ) / (m' : ℝ))) :
    ∀ lam : ℝ, lam_low < lam → lam < lam_high →
      ∃ t_star : Fin (((p - 1) + (q - 1)) + 1),
        1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
          P.real {ω |
            (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
            ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
              (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
            ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
              lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                ((traj ω).U t) ((traj ω).V t) <
              lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y} := by
  have hη_pos : 0 < η := by linarith
  have hε_η : ε ≤ (η - 1) / η * ρ₀ :=
    hε_hi.trans (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hη_pos]; linarith) hρ₀.le)
  intro lam hlam_gt hlam_lt
  let t_star : Fin (((p - 1) + (q - 1)) + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
  refine ⟨t_star, gids_joint_good_event_prob_gt P R ρ I_X I_Y traj ℱ_row ℱ_col
    (by omega) (by omega) hρ₀ (by linarith) hε_pos hR_meas hU_meas hV_meas hSub hMGF
    (Finset.card_pos.mp (hp₀ ▸ hp₀_pos)) fun ω hωA hω_col hω_row ↦ ?_⟩
  let Wω : Fin p → Fin q → ℝ := fun i j ↦ truncCorr ε (R i j ω)
  obtain ⟨h_sup, hU_star, hV_star⟩ := greedy_trajectory_reaches_exact_signal_sets
    (fun i j ↦ R i j ω) ρ I_X I_Y (traj ω) hp₀ hp₀_pos hp hq₀ hq₀_pos hq rfl hρ₀ hη hε_η
    h_sig_low h_noise hωA hω_col hω_row
  have h_card_at : ∀ t : Fin (((p - 1) + (q - 1)) + 1),
      ((traj ω).U t).card + ((traj ω).V t).card + (t : ℕ) = p + q :=
    fun t ↦ by simpa using (traj ω).card_add_at t
  refine ⟨hU_star, hV_star, calibrated_edge_set_eq_of_signal_sets hU_star hV_star hη_pos hε_η
    h_sig_low hωA, fun t ht_ne ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : (t : ℕ) = (t_star : ℕ) ↦ ht_ne (Fin.ext h)) with ht_lt | ht_gt
  · obtain ⟨hIX_t, hIY_t⟩ := h_sup t (le_of_lt ht_lt)
    have ht_card := h_card_at t
    have hU_ge : p₀ ≤ ((traj ω).U t).card := hp₀ ▸ Finset.card_le_card hIX_t
    have hV_ge : q₀ ≤ ((traj ω).V t).card := hq₀ ▸ Finset.card_le_card hIY_t
    have hU_le_p : ((traj ω).U t).card ≤ p := by simpa using Finset.card_le_univ ((traj ω).U t)
    have hV_le_q : ((traj ω).V t).card ≤ q := by simpa using Finset.card_le_univ ((traj ω).V t)
    have h_tstar_val : (t_star : ℕ) = (p - p₀) + (q - q₀) := rfl
    have h_prod_gt : p₀ * q₀ < ((traj ω).U t).card * ((traj ω).V t).card :=
      nat_mul_lt_mul_of_le_of_add_lt hU_ge hV_ge (by omega) hp₀_pos hq₀_pos
    exact lambdaDensity_superset_lt_of_lambda_gt Wω I_X ((traj ω).U t) I_Y ((traj ω).V t)
      hp₀ hp₀_pos hq₀ hq₀_pos hIX_t hIY_t h_prod_gt hρ₀ hη
      (fun i hi j hj ↦ truncCorr_gt_of_signal hη_pos hε_η (h_sig_low i hi j hj) (hωA i j))
      (fun i j hij ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j hij) (hωA i j))
      (lt_of_le_of_lt (h_sup_bd _ h_prod_gt (Nat.mul_le_mul hU_le_p hV_le_q)) hlam_gt)
  · obtain ⟨hJX, hJY, hJX_pos, hJY_pos, h_prod_lt⟩ := subset_card_prod_lt_of_antitone
      (traj ω).antitone_U (traj ω).antitone_V h_card_at
      ((traj ω).card_U_ge (by rw [Finset.card_univ, Fintype.card_fin]; omega) t)
      ((traj ω).card_V_ge (by rw [Finset.card_univ, Fintype.card_fin]; omega) t)
      hp₀ hq₀ ht_gt hU_star hV_star
    exact lambdaDensity_subset_of_good hp₀ hq₀ hJX hJY hJX_pos hJY_pos h_prod_lt hρ₀ hη hw hε_η
      h_sig_low h_sig_high hωA (lt_of_lt_of_le hlam_lt
        (h_sub_bd _ (Nat.mul_pos hJX_pos hJY_pos) h_prod_lt))

/-- General Phase 2 exact subgraph recovery theorem for GIDS (`\label{thm:2}`, `main.tex:888-901`,
`1639-1691`) for any threshold $0 < \varepsilon \le \frac{2}{3}\rho_0$, including exact calibrated
edge-set recovery $\widehat{\mathcal{M}}_\lambda = \mathcal{M}_\star$. -/
theorem theorem_two_phase_two_exact_recovery
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ n : ℕ} {ρ₀ w ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ 1 1 ((p - 1) + (q - 1)))
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hpq₀ : 1 < p₀ * q₀) (hρ₀ : 0 < ρ₀) (hw : 1 ≤ w)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ (2 / 3 : ℝ) * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    ∃ η : ℝ, 3 < η ∧ ∃ lam_low lam_high : ℝ,
      0 ≤ lam_low ∧ lam_low < lam_high ∧ lam_high < 1 ∧
      ∀ lam : ℝ, lam_low < lam → lam < lam_high →
        ∃ t_star : Fin (((p - 1) + (q - 1)) + 1),
          1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
            P.real {ω |
              (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
              ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
                (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
              ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                  ((traj ω).U t) ((traj ω).V t) <
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y} := by
  obtain ⟨η, hη, _, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, h_sup_bd, h_sub_bd⟩ :=
    exists_eta_lambda_window (p := p) (q := q) hp₀_pos hp hq₀_pos hq hpq₀ hw
  exact ⟨η, hη, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1,
    theorem_two_of_window P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hp₀ hp₀_pos hq₀ hq₀_pos
      hρ₀ hw hε_pos hε_hi hR_meas hU_meas hV_meas hSub hMGF h_sig_low h_sig_high h_noise
      hη h_sup_bd h_sub_bd⟩

/-- Asymptotic exponential-linear Phase 1 sure screening bound (`\label{thm:1}`, `main.tex:882`):
for $p \ge 2$ and $q \ge 2$, there exist $c_1, c_2 > 0$ independent of $n$ (for fixed
$(p, q, p_0, q_0)$) such that
$\delta(p, p_0, q, q_0, n) \le \exp(-c_1 p_0 n + c_2 p) + \exp(-c_1 q_0 n + c_2 q)$ and the
Phase 1 screening event holds with probability strictly greater than
$1 - \exp(-c_1 p_0 n + c_2 p) - \exp(-c_1 q_0 n + c_2 q)$. See
`theorem_one_phase_one_sure_screening_uniform_asymptotic` for constants $c_1, c_2 > 0$ uniform in
$(p, q, p_0, q_0, n)$ under bounded signal sizes and logarithmic cross-dimension growth. -/
theorem theorem_one_phase_one_sure_screening_asymptotic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_phase1 q_phase1 T n : ℕ} {ρ₀ η ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_phase1 q_phase1 T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hp_phase1 : p₀ ≤ p_phase1) (hp_hi : p_phase1 ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀) (hq_phase1 : q₀ ≤ q_phase1) (hq_hi : q_phase1 ≤ q)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε_pos : 0 < ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ m : ℕ, gidsErrorBound p p₀ q q₀ m ρ₀ ε η s₁ s₂ ≤
        Real.exp (-c₁ * (p₀ : ℝ) * (m : ℝ) + c₂ * (p : ℝ)) +
          Real.exp (-c₁ * (q₀ : ℝ) * (m : ℝ) + c₂ * (q : ℝ))) ∧
      1 - (Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
          Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
        P.real {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T)} := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := gidsErrorBound_le_exp_linear (η := η) (s₂ := s₂)
    hp2 hq2 hp₀_pos hq₀_pos hρ₀ (by linarith) hε_pos hSub.s₁_pos
  have h_p1 := theorem_one_phase_one_sure_screening P R ρ I_X I_Y traj ℱ_row ℱ_col
    hp₀ hp₀_pos hp_phase1 hp_hi hq₀ hq₀_pos hq_phase1 hq_hi hρ₀ hη hε_pos hε_hi
    hR_meas hU_meas hV_meas hSub hMGF h_sig h_noise
  exact ⟨c₁, c₂, hc₁, hc₂, hbd, lt_of_le_of_lt (by linarith [hbd n]) h_p1⟩

/-- Asymptotic exponential-linear Phase 2 exact subgraph recovery bound (`\label{thm:2}`,
`main.tex:899`): for $p \ge 2$ and $q \ge 2$, there exist $\eta > 3$, a nonempty open interval
$(\lambda_{\mathrm{low}}, \lambda_{\mathrm{high}}) \subseteq (0, 1)$, and $c_1', c_2' > 0$
independent of $n$ (for fixed $(p, q, p_0, q_0)$) such that
$\delta(p, p_0, q, q_0, n) \le \exp(-c_1' p_0 n + c_2' p) + \exp(-c_1' q_0 n + c_2' q)$ and
exact recovery holds with probability strictly greater than
$1 - \exp(-c_1' p_0 n + c_2' p) - \exp(-c_1' q_0 n + c_2' q)$. See
`theorem_two_phase_two_exact_recovery_uniform_asymptotic` for constants $c_1', c_2' > 0$ uniform in
$(p, q, p_0, q_0, n)$ under fixed $\eta > 3$, bounded signal sizes, and logarithmic
cross-dimension growth. -/
theorem theorem_two_phase_two_exact_recovery_asymptotic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ n : ℕ} {ρ₀ w ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ 1 1 ((p - 1) + (q - 1)))
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : p₀ ≤ p) (hq : q₀ ≤ q)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hpq₀ : 1 < p₀ * q₀) (hρ₀ : 0 < ρ₀) (hw : 1 ≤ w)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ (2 / 3 : ℝ) * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    ∃ η : ℝ, 3 < η ∧ ∃ lam_low lam_high c₁ c₂ : ℝ,
      0 ≤ lam_low ∧ lam_low < lam_high ∧ lam_high < 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ m : ℕ, gidsErrorBound p p₀ q q₀ m ρ₀ ε η s₁ s₂ ≤
        Real.exp (-c₁ * (p₀ : ℝ) * (m : ℝ) + c₂ * (p : ℝ)) +
          Real.exp (-c₁ * (q₀ : ℝ) * (m : ℝ) + c₂ * (q : ℝ))) ∧
      ∀ lam : ℝ, lam_low < lam → lam < lam_high →
        ∃ t_star : Fin (((p - 1) + (q - 1)) + 1),
          1 - (Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
              Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
            P.real {ω |
              (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
              ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
                (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
              ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                  ((traj ω).U t) ((traj ω).V t) <
                lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y} := by
  obtain ⟨η, hη, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, h_p2⟩ :=
    theorem_two_phase_two_exact_recovery P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hp₀ hp₀_pos
      hq₀ hq₀_pos hpq₀ hρ₀ hw hε_pos hε_hi hR_meas hU_meas hV_meas hSub hMGF h_sig_low
      h_sig_high h_noise
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := gidsErrorBound_le_exp_linear (η := η) (s₂ := s₂)
    hp2 hq2 hp₀_pos hq₀_pos hρ₀ (by linarith) hε_pos hSub.s₁_pos
  refine ⟨η, hη, lam_low, lam_high, c₁, c₂, hlow_nn, hsep, hhigh_lt1, hc₁, hc₂, hbd,
    fun lam hlam_gt hlam_lt ↦ ?_⟩
  obtain ⟨t_star, hprob⟩ := h_p2 lam hlam_gt hlam_lt
  exact ⟨t_star, lt_of_le_of_lt (by linarith [hbd n]) hprob⟩

/-- Uniform asymptotic Phase 1 sure screening bound (`\label{thm:1}`, `main.tex:882`): for fixed
signal/noise parameters and bounds $p_0, q_0 \le M$, $\log q \le K p$, $\log p \le K q$, there
exist constants $c_1, c_2 > 0$ independent of $(p, q, p_0, q_0, n)$ and of the probability space
such that Phase 1 sure screening holds with probability strictly greater than
$1 - \exp(-c_1 p_0 n + c_2 p) - \exp(-c_1 q_0 n + c_2 q)$. -/
theorem theorem_one_phase_one_sure_screening_uniform_asymptotic.{u}
    {ρ₀ ε η s₁ s₂ : ℝ} {M : ℕ} {K : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε_pos : 0 < ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hs₁ : 0 < s₁) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        {p q p₀ q₀ p_phase1 q_phase1 T n : ℕ}
        (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
        (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
        (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
          Finset.univ Finset.univ p_phase1 q_phase1 T)
        (ℱ_row ℱ_col : Filtration ℕ mΩ),
        2 ≤ p → 2 ≤ q →
        I_X.card = p₀ → 0 < p₀ → p₀ ≤ M → p₀ ≤ p_phase1 → p_phase1 ≤ p →
        I_Y.card = q₀ → 0 < q₀ → q₀ ≤ M → q₀ ≤ q_phase1 → q_phase1 ≤ q →
        Real.log (q : ℝ) ≤ K * (p : ℝ) → Real.log (p : ℝ) ≤ K * (q : ℝ) →
        (∀ i j, Measurable (R i j)) →
        (∀ t S, MeasurableSet {ω | (traj ω).U t = S}) →
        (∀ t T', MeasurableSet {ω | (traj ω).V t = T'}) →
        HasSubgaussianCorrelationConcentration P R ρ n s₁ →
        HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col →
        (∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|) →
        (∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) →
        1 - (Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
            Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
          P.real {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T)} := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := gidsErrorBound_le_exp_linear_uniform
    (η := η) (s₂ := s₂) hρ₀ hε_pos (by linarith) hs₁ hM hK
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro Ω mΩ P _ p q p₀ q₀ p_phase1 q_phase1 T n R ρ I_X I_Y traj ℱ_row ℱ_col
    hp2 hq2 hp₀ hp₀_pos hp₀M hp_phase1 hp_hi hq₀ hq₀_pos hq₀M hq_phase1 hq_hi
    hlogq hlogp hR_meas hU_meas hV_meas hSub hMGF h_sig h_noise
  have h_p1 := theorem_one_phase_one_sure_screening P R ρ I_X I_Y traj ℱ_row ℱ_col
    hp₀ hp₀_pos hp_phase1 hp_hi hq₀ hq₀_pos hq_phase1 hq_hi hρ₀ hη hε_pos hε_hi
    hR_meas hU_meas hV_meas hSub hMGF h_sig h_noise
  exact lt_of_le_of_lt
    (by linarith [hbd p q p₀ q₀ n hp2 hq2 hp₀_pos hp₀M hq₀_pos hq₀M hlogq hlogp]) h_p1

/-- Uniform asymptotic Phase 2 exact subgraph recovery bound (`\label{thm:2}`, `main.tex:899`):
for fixed $\eta > 3$ (e.g., $\eta = 4$ for $\varepsilon = \rho_0 / 2$), $\rho_0 / \eta \le
\varepsilon \le \frac{\eta - 1}{\eta}\rho_0$, signal/noise parameters, and bounds $p_0, q_0 \le M$,
$\log q \le K p$, $\log p \le K q$, there exist $c_1', c_2' > 0$ independent of
$(p, q, p_0, q_0, n)$ and of the probability space such that Phase 2 exact recovery holds on a
nonempty open interval $(0, \lambda_{\mathrm{high}})$ with probability strictly greater than
$1 - \exp(-c_1' p_0 n + c_2' p) - \exp(-c_1' q_0 n + c_2' q)$. -/
theorem theorem_two_phase_two_exact_recovery_uniform_asymptotic.{u}
    {ρ₀ ε η w s₁ s₂ : ℝ} {M : ℕ} {K : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hw : 1 ≤ w)
    (hε_low : ρ₀ / η ≤ ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hs₁ : 0 < s₁) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
        {p q p₀ q₀ n : ℕ}
        (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
        (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
        (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
          Finset.univ Finset.univ 1 1 ((p - 1) + (q - 1)))
        (ℱ_row ℱ_col : Filtration ℕ mΩ),
        2 ≤ p → 2 ≤ q → p₀ ≤ p → q₀ ≤ q →
        I_X.card = p₀ → 1 ≤ p₀ → p₀ ≤ M →
        I_Y.card = q₀ → 1 ≤ q₀ → q₀ ≤ M →
        1 < p₀ * q₀ →
        Real.log (q : ℝ) ≤ K * (p : ℝ) → Real.log (p : ℝ) ≤ K * (q : ℝ) →
        (∀ i j, Measurable (R i j)) →
        (∀ t S, MeasurableSet {ω | (traj ω).U t = S}) →
        (∀ t T', MeasurableSet {ω | (traj ω).V t = T'}) →
        HasSubgaussianCorrelationConcentration P R ρ n s₁ →
        HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col →
        (∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|) →
        (∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀) →
        (∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) →
        ∃ lam_high : ℝ, 0 < lam_high ∧ lam_high < 1 ∧
          ∀ lam : ℝ, 0 < lam → lam < lam_high →
            ∃ t_star : Fin (((p - 1) + (q - 1)) + 1),
              1 - (Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
                  Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
                P.real {ω |
                  (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
                  ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
                    (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
                  ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
                    lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                      ((traj ω).U t) ((traj ω).V t) <
                    lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y} := by
  have hη_pos : 0 < η := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hρ₀ hη_pos) hε_low
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := gidsErrorBound_le_exp_linear_uniform
    (η := η) (s₂ := s₂) hρ₀ hε_pos (by linarith) hs₁ hM hK
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro Ω mΩ P _ p q p₀ q₀ n R ρ I_X I_Y traj ℱ_row ℱ_col
    hp2 hq2 hp hq hp₀ hp₀_pos hp₀M hq₀ hq₀_pos hq₀M hpq₀
    hlogq hlogp hR_meas hU_meas hV_meas hSub hMGF h_sig_low h_sig_high h_noise
  obtain ⟨lam_high, hhigh_pos, hhigh_lt1, h_p2⟩ :=
    theorem_two_phase_two_exact_recovery_of_eps_ge P R ρ I_X I_Y traj ℱ_row ℱ_col
      hp hq hp₀ hp₀_pos hq₀ hq₀_pos hpq₀ hρ₀ hη hw hε_low hε_hi
      hR_meas hU_meas hV_meas hSub hMGF h_sig_low h_sig_high h_noise
  refine ⟨lam_high, hhigh_pos, hhigh_lt1, fun lam hlam_pos hlam_lt ↦ ?_⟩
  obtain ⟨t_star, hprob⟩ := h_p2 lam hlam_pos hlam_lt
  exact ⟨t_star, lt_of_le_of_lt
    (by linarith [hbd p q p₀ q₀ n hp2 hq2 hp₀_pos hp₀M hq₀_pos hq₀M hlogq hlogp]) hprob⟩

private theorem twoPhase_card_add_at {p q p_phase1 q_phase1 T₁ T : ℕ}
    {W : Fin p → Fin q → ℝ} (traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ T)
    (t : Fin (T + 1)) : (traj.U t).card + (traj.V t).card + (t : ℕ) = p + q := by
  induction t using Fin.induction with
  | zero => simp [traj.init_U, traj.init_V]
  | succ k ih =>
    have hstep : (traj.U k.succ).card + (traj.V k.succ).card + 1 =
        (traj.U k.castSucc).card + (traj.V k.castSucc).card := by
      by_cases hk : (k : ℕ) < T₁
      · exact (traj.step_phase1 k hk).card_add_eq
      · exact (traj.step_phase2 k (Nat.le_of_not_lt hk)).card_add_eq
    rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega

private theorem twoPhase_antitone_U {p q p_phase1 q_phase1 T₁ T : ℕ}
    {W : Fin p → Fin q → ℝ} (traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ T) :
    Antitone traj.U := by
  refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
  induction b using Fin.induction with
  | zero => exact (Nat.not_lt_zero a.1 hab).elim
  | succ k ih =>
    have hsub : traj.U k.succ ⊆ traj.U k.castSucc := by
      by_cases hk : (k : ℕ) < T₁
      · exact (traj.step_phase1 k hk).subset_left
      · exact (traj.step_phase2 k (Nat.le_of_not_lt hk)).subset_left
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
    · exact hsub.trans (ih hlt)
    · have ha : a = k.castSucc := Fin.ext heq; rw [ha]; exact hsub

private theorem twoPhase_antitone_V {p q p_phase1 q_phase1 T₁ T : ℕ}
    {W : Fin p → Fin q → ℝ} (traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ T) :
    Antitone traj.V := by
  refine antitone_iff_forall_lt.mpr fun a b hab ↦ ?_
  induction b using Fin.induction with
  | zero => exact (Nat.not_lt_zero a.1 hab).elim
  | succ k ih =>
    have hsub : traj.V k.succ ⊆ traj.V k.castSucc := by
      by_cases hk : (k : ℕ) < T₁
      · exact (traj.step_phase1 k hk).subset_right
      · exact (traj.step_phase2 k (Nat.le_of_not_lt hk)).subset_right
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | heq
    · exact hsub.trans (ih hlt)
    · have ha : a = k.castSucc := Fin.ext heq; rw [ha]; exact hsub

private theorem twoPhase_card_U_ge_one {p q p_phase1 q_phase1 T₁ T : ℕ}
    {W : Fin p → Fin q → ℝ} (traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ T)
    (hp : 1 ≤ p) (hp₁ : 1 ≤ p_phase1) (t : Fin (T + 1)) : 1 ≤ (traj.U t).card := by
  induction t using Fin.induction with
  | zero => rw [traj.init_U]; simpa using hp
  | succ k ih =>
    by_cases hk : (k : ℕ) < T₁
    · have hst := traj.step_phase1 k hk; rw [isGreedyExclusionStep_iff] at hst
      rcases hst with ⟨hU_gt, u, hu_min, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩
      · rw [hU]; have := Finset.card_erase_add_one hu_min.mem; omega
      · rwa [hU]
    · have hst := traj.step_phase2 k (Nat.le_of_not_lt hk); rw [isGreedyExclusionStep_iff] at hst
      rcases hst with ⟨hU_gt, u, hu_min, _, hU, _⟩ | ⟨_, _, _, _, hU, _⟩
      · rw [hU]; have := Finset.card_erase_add_one hu_min.mem; omega
      · rwa [hU]

private theorem twoPhase_card_V_ge_one {p q p_phase1 q_phase1 T₁ T : ℕ}
    {W : Fin p → Fin q → ℝ} (traj : TwoPhaseGreedyTrajectory W p_phase1 q_phase1 T₁ T)
    (hq : 1 ≤ q) (hq₁ : 1 ≤ q_phase1) (t : Fin (T + 1)) : 1 ≤ (traj.V t).card := by
  induction t using Fin.induction with
  | zero => rw [traj.init_V]; simpa using hq
  | succ k ih =>
    by_cases hk : (k : ℕ) < T₁
    · have hst := traj.step_phase1 k hk; rw [isGreedyExclusionStep_iff] at hst
      rcases hst with ⟨_, _, _, _, _, hV⟩ | ⟨hV_gt, v, hv_min, _, _, hV⟩
      · rwa [hV]
      · rw [hV]; have := Finset.card_erase_add_one hv_min.mem; omega
    · have hst := traj.step_phase2 k (Nat.le_of_not_lt hk); rw [isGreedyExclusionStep_iff] at hst
      rcases hst with ⟨_, _, _, _, _, hV⟩ | ⟨hV_gt, v, hv_min, _, _, hV⟩
      · rwa [hV]
      · rw [hV]; have := Finset.card_erase_add_one hv_min.mem; omega

private theorem col_norm_lt_row_norm_when_U_eq_signal' {p q p₀ q₀ : ℕ} {ρ₀ η : ℝ}
    (W : Fin p → Fin q → ℝ) (I_X : Finset (Fin p)) (I_Y V_k : Finset (Fin q))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀)
    (hIY : I_Y ⊆ V_k) (hV_gt : q₀ < V_k.card) (hρ₀ : 0 < ρ₀) (hη : 3 < η)
    (h_sig_entry : ∀ i ∈ I_X, ∀ j ∈ I_Y, (η - 1) / η * ρ₀ < W i j)
    (h_noise_entry : ∀ i ∈ I_X, ∀ j ∉ I_Y, W i j < 1 / η * ρ₀)
    (h_row_diff : ∀ i₁ i₂ : Fin p, |∑ j ∈ V_k \ I_Y, (W i₁ j - W i₂ j)| ≤
      (q₀ : ℝ) * ((η - 2) / η * ρ₀))
    {u_t : Fin p} (hu_mem : u_t ∈ I_X) {v_t : Fin q} (hv_min : IsGreedyColMinimizer W I_X V_k v_t) :
    activeColSum W I_X v_t / (I_X.card : ℝ) < activeRowSum W V_k u_t / (V_k.card : ℝ) := by
  let d : ℕ := V_k.card - q₀
  have hd_pos : 0 < d := by omega
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hp₀_cast_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀_pos
  have hq₀_cast_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
  have hV_eq : (V_k.card : ℝ) = (q₀ : ℝ) + (d : ℝ) := by
    exact_mod_cast (by omega : V_k.card = q₀ + d)
  have hV_pos : (0 : ℝ) < (V_k.card : ℝ) := by linarith
  have hη_ne : η ≠ 0 := by linarith
  let S_noise : ℝ := ∑ i ∈ I_X, ∑ v ∈ V_k \ I_Y, W i v
  have h_sdiff_card : (V_k \ I_Y).card = d := by rw [Finset.card_sdiff_of_subset hIY, hq₀]
  have h_col_avg : (d : ℝ) * activeColSum W I_X v_t ≤ S_noise := by
    have h1 : (d : ℝ) * activeColSum W I_X v_t ≤ ∑ v ∈ V_k \ I_Y, activeColSum W I_X v := by
      rw [← h_sdiff_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v hv ↦ hv_min.le v (Finset.mem_sdiff.mp hv).1
    have h2 : ∑ v ∈ V_k \ I_Y, activeColSum W I_X v = S_noise := by
      simp only [activeColSum_def, S_noise]; exact Finset.sum_comm
    linarith
  have hS_noise_lt : S_noise < (p₀ : ℝ) * (d : ℝ) * (ρ₀ / η) := by
    refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hp₀ ▸ hp₀_pos))
      (g := fun _ ↦ (d : ℝ) * (ρ₀ / η)) fun i hi ↦ ?_).trans_eq ?_
    · refine (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (h_sdiff_card ▸ hd_pos))
        (g := fun _ ↦ ρ₀ / η) fun v hv ↦ ?_).trans_eq ?_
      · have := h_noise_entry i hi v (Finset.mem_sdiff.mp hv).2
        linarith [show 1 / η * ρ₀ = ρ₀ / η by ring]
      · rw [Finset.sum_const, h_sdiff_card, nsmul_eq_mul]
    · rw [Finset.sum_const, hp₀, nsmul_eq_mul]; ring
  let A : ℝ := ∑ v ∈ V_k \ I_Y, W u_t v
  have hS_noise_le_A : S_noise ≤ (p₀ : ℝ) * (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ A + (q₀ : ℝ) * ((η - 2) / η * ρ₀))
      fun i _ ↦ ?_).trans_eq ?_
    · have := (abs_le.mp (h_row_diff i u_t)).2; rw [Finset.sum_sub_distrib] at this; linarith
    · rw [Finset.sum_const, hp₀, nsmul_eq_mul]
  have h_row_gt : (q₀ : ℝ) * ((η - 1) / η * ρ₀) + A < activeRowSum W V_k u_t := by
    have hsplit : activeRowSum W V_k u_t = (∑ j ∈ I_Y, W u_t j) + A := by
      simp only [activeRowSum_def, A]; linarith [Finset.sum_sdiff hIY (f := fun j ↦ W u_t j)]
    have hsig_sum : (q₀ : ℝ) * ((η - 1) / η * ρ₀) < ∑ j ∈ I_Y, W u_t j := by
      refine (?_ : (q₀ : ℝ) * ((η - 1) / η * ρ₀) = ∑ _j ∈ I_Y, ((η - 1) / η * ρ₀)).trans_lt
        (Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hq₀ ▸ hq₀_pos))
          fun j hj ↦ h_sig_entry u_t hu_mem j hj)
      rw [Finset.sum_const, hq₀, nsmul_eq_mul]
    linarith
  rw [hp₀]
  by_cases hA_case : ((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η) ≤ A
  · have hcol_lt_rho : activeColSum W I_X v_t / (p₀ : ℝ) < ρ₀ / η := by
      rw [div_lt_iff₀ hp₀_cast_pos]; exact lt_of_mul_lt_mul_left (by linarith) hd_cast_pos.le
    have h_row_ge : ρ₀ / η < activeRowSum W V_k u_t / (V_k.card : ℝ) := by
      rw [lt_div_iff₀ hV_pos, hV_eq]
      have hid : (q₀ : ℝ) * ((η - 1) / η * ρ₀) + ((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η) =
          ρ₀ / η * ((q₀ : ℝ) + (d : ℝ)) := by field_simp; ring
      linarith
    exact hcol_lt_rho.trans h_row_ge
  · push Not at hA_case
    have hcol_le : activeColSum W I_X v_t / (p₀ : ℝ) ≤
        (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) / (d : ℝ) := by
      rw [div_le_div_iff₀ hp₀_cast_pos hd_cast_pos]; nlinarith
    have h_cross : (A + (q₀ : ℝ) * ((η - 2) / η * ρ₀)) / (d : ℝ) <
        ((q₀ : ℝ) * ((η - 1) / η * ρ₀) + A) / (V_k.card : ℝ) := by
      rw [div_lt_div_iff₀ hd_cast_pos hV_pos, hV_eq]
      have hmul := mul_lt_mul_of_pos_left hA_case hq₀_cast_pos
      have hid : (q₀ : ℝ) * (((d : ℝ) - (q₀ : ℝ) * (η - 2)) * (ρ₀ / η)) +
          (q₀ : ℝ) * ((η - 2) / η * ρ₀) * ((q₀ : ℝ) + (d : ℝ)) =
          (q₀ : ℝ) * ((η - 1) / η * ρ₀) * (d : ℝ) := by field_simp; ring
      nlinarith
    exact hcol_le.trans_lt (h_cross.trans ((div_lt_div_iff_of_pos_right hV_pos).mpr h_row_gt))

private theorem twoPhase_reaches_exact_signal_sets {p q p₀ q₀ p_phase1 q_phase1 T₁ : ℕ}
    {ρ₀ η ε : ℝ} (R ρ : Fin p → Fin q → ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : TwoPhaseGreedyTrajectory (fun i j ↦ truncCorr ε (R i j))
      p_phase1 q_phase1 T₁ ((p - 1) + (q - 1)))
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hp₁ : p₀ ≤ p_phase1) (hp : p_phase1 ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀) (hq₁ : q₀ ≤ q_phase1) (hq : q_phase1 ≤ q)
    (hT₁ : T₁ = (p - p_phase1) + (q - q_phase1))
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε : ε ≤ (η - 1) / η * ρ₀)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0)
    (h_conc : ∀ i j, |R i j - ρ i j| < ρ₀ / η)
    (h_col_diff : ∀ (t : Fin (((p - 1) + (q - 1)) + 1)) (j₁ j₂ : Fin q),
      |∑ i ∈ traj.U t \ I_X, (truncCorr ε (R i j₁) - truncCorr ε (R i j₂))| ≤
        (p₀ : ℝ) * ((η - 2) / η * ρ₀))
    (h_row_diff : ∀ (t : Fin (((p - 1) + (q - 1)) + 1)) (i₁ i₂ : Fin p),
      |∑ j ∈ traj.V t \ I_Y, (truncCorr ε (R i₁ j) - truncCorr ε (R i₂ j))| ≤
        (q₀ : ℝ) * ((η - 2) / η * ρ₀)) :
    (∀ t : Fin (((p - 1) + (q - 1)) + 1),
      (t : ℕ) ≤ (p - p₀) + (q - q₀) → I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t) ∧
    traj.U ⟨(p - p₀) + (q - q₀), by omega⟩ = I_X ∧
      traj.V ⟨(p - p₀) + (q - q₀), by omega⟩ = I_Y := by
  let W : Fin p → Fin q → ℝ := fun i j ↦ truncCorr ε (R i j)
  have hη_pos : 0 < η := by linarith
  have h_sup : ∀ t : Fin (((p - 1) + (q - 1)) + 1),
      (t : ℕ) ≤ (p - p₀) + (q - q₀) → I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro _; rw [traj.init_U, traj.init_V]
      exact ⟨Finset.subset_univ I_X, Finset.subset_univ I_Y⟩
    | succ k ih =>
      intro h_le
      have hk_lt : k.1 < (p - p₀) + (q - q₀) := Nat.lt_of_succ_le (by simpa using h_le)
      obtain ⟨hIX_k, hIY_k⟩ := ih (le_of_lt hk_lt)
      have hcard_k := twoPhase_card_add_at traj k.castSucc
      simp only [Fin.val_castSucc] at hcard_k
      have hU_ge : p₀ ≤ (traj.U k.castSucc).card := hp₀ ▸ Finset.card_le_card hIX_k
      have hV_ge : q₀ ≤ (traj.V k.castSucc).card := hq₀ ▸ Finset.card_le_card hIY_k
      suffices h_aux : ∀ (p_t q_t : ℕ),
          ((k : ℕ) < T₁ → p_t = p_phase1 ∧ q_t = q_phase1) →
          (T₁ ≤ (k : ℕ) → p_t = 1 ∧ q_t = 1) →
          IsGreedyExclusionStep W p_t q_t (traj.U k.castSucc) (traj.V k.castSucc)
            (traj.U k.succ) (traj.V k.succ) →
          I_X ⊆ traj.U k.succ ∧ I_Y ⊆ traj.V k.succ by
        by_cases hk : (k : ℕ) < T₁
        · exact h_aux p_phase1 q_phase1 (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by omega)
            (traj.step_phase1 k hk)
        · exact h_aux 1 1 (fun h ↦ by omega) (fun _ ↦ ⟨rfl, rfl⟩)
            (traj.step_phase2 k (Nat.le_of_not_lt hk))
      intro p_t q_t hlt_pt hge_pt hstep
      rw [isGreedyExclusionStep_iff] at hstep
      rcases hstep with ⟨_, u_t, hu_min_pair, h_cond, hU_next, hV_next⟩ |
        ⟨_, v_t, hv_min_pair, h_cond, hU_next, hV_next⟩
      · rw [hU_next, hV_next]
        have hU_gt : p₀ < (traj.U k.castSucc).card := by
          by_contra hU_not
          have hU_eq : traj.U k.castSucc = I_X :=
            (Finset.eq_of_subset_of_card_le hIX_k (by omega)).symm
          rcases h_cond with hV_le | ⟨v_t, hv_min, h_avg_le⟩
          · by_cases hk : (k : ℕ) < T₁
            · obtain ⟨_, hqt⟩ := hlt_pt hk; omega
            · obtain ⟨_, hqt⟩ := hge_pt (Nat.le_of_not_lt hk); omega
          · have hV_gt : q₀ < (traj.V k.castSucc).card := by omega
            have hlt := col_norm_lt_row_norm_when_U_eq_signal' W I_X I_Y (traj.V k.castSucc)
              hp₀ hp₀_pos hq₀ hq₀_pos hIY_k hV_gt hρ₀ hη
              (fun i hi j hj ↦ truncCorr_gt_of_signal hη_pos hε (h_sig i hi j hj) (h_conc i j))
              (fun i _ j hj ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j (Or.inr hj))
                (h_conc i j))
              (h_row_diff k.castSucc) (hU_eq ▸ hu_min_pair.mem) (by simpa [hU_eq] using hv_min)
            rw [hU_eq] at h_avg_le; linarith
        obtain ⟨i₂, hi₂⟩ :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIX_k, hp₀]; omega)
        rw [Finset.mem_sdiff] at hi₂
        have hu_not : u_t ∉ I_X := fun hu_in ↦ by
          have hlt := activeRowSum_noise_lt_signal W I_Y (traj.V k.castSucc) hIY_k
            (signal_row_sum_sub_gt hq₀ hq₀_pos hη_pos hε h_sig h_noise h_conc hu_in hi₂.2)
            (h_row_diff k.castSucc u_t i₂)
          linarith [hu_min_pair.le i₂ hi₂.1]
        exact ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hu_not (h ▸ hi), hIX_k hi⟩, hIY_k⟩
      · rw [hU_next, hV_next]
        have hV_gt : q₀ < (traj.V k.castSucc).card := by
          by_contra hV_not
          have hV_eq : traj.V k.castSucc = I_Y :=
            (Finset.eq_of_subset_of_card_le hIY_k (by omega)).symm
          rcases h_cond with hU_le | ⟨u_t, hu_min, h_avg_le⟩
          · by_cases hk : (k : ℕ) < T₁
            · obtain ⟨hpt, _⟩ := hlt_pt hk; omega
            · obtain ⟨hpt, _⟩ := hge_pt (Nat.le_of_not_lt hk); omega
          · have hU_gt : p₀ < (traj.U k.castSucc).card := by omega
            have hu_min' : IsGreedyColMinimizer (fun j i ↦ W i j) I_Y (traj.U k.castSucc) u_t := by
              simpa [isGreedyColMinimizer_iff, isGreedyRowMinimizer_iff, activeColSum_def,
                activeRowSum_def, hV_eq] using hu_min
            have hlt := col_norm_lt_row_norm_when_U_eq_signal' (fun j i ↦ W i j) I_Y I_X
              (traj.U k.castSucc) hq₀ hq₀_pos hp₀ hp₀_pos hIX_k hU_gt hρ₀ hη
              (fun j hj i hi ↦ truncCorr_gt_of_signal hη_pos hε (h_sig i hi j hj) (h_conc i j))
              (fun j _ i hi ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j (Or.inl hi))
                (h_conc i j))
              (h_col_diff k.castSucc) (hV_eq ▸ hv_min_pair.mem) hu_min'
            rw [hV_eq] at h_avg_le
            simp only [activeColSum_def, activeRowSum_def] at hlt h_avg_le
            linarith
        obtain ⟨j₂, hj₂⟩ :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIY_k, hq₀]; omega)
        rw [Finset.mem_sdiff] at hj₂
        have hv_not : v_t ∉ I_Y := fun hv_in ↦ by
          have hlt := activeColSum_noise_lt_signal W I_X (traj.U k.castSucc) hIX_k
            (signal_col_sum_sub_gt hp₀ hp₀_pos hη_pos hε h_sig h_noise h_conc hv_in hj₂.2)
            (h_col_diff k.castSucc v_t j₂)
          linarith [hv_min_pair.le j₂ hj₂.1]
        exact ⟨hIX_k, fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hj), hIY_k hj⟩⟩
  let t_star : Fin (((p - 1) + (q - 1)) + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
  obtain ⟨hIX_star, hIY_star⟩ := h_sup t_star le_rfl
  have hcard_star := twoPhase_card_add_at traj t_star
  have h_sum_eq : (traj.U t_star).card + (traj.V t_star).card = p₀ + q₀ := by
    change (traj.U t_star).card + (traj.V t_star).card + ((p - p₀) + (q - q₀)) =
      p + q at hcard_star; omega
  have hU_card_ge : p₀ ≤ (traj.U t_star).card := hp₀ ▸ Finset.card_le_card hIX_star
  have hV_card_ge : q₀ ≤ (traj.V t_star).card := hq₀ ▸ Finset.card_le_card hIY_star
  exact ⟨h_sup, (Finset.eq_of_subset_of_card_le hIX_star (by omega)).symm,
    (Finset.eq_of_subset_of_card_le hIY_star (by omega)).symm⟩

/-- Connection of Phase 1 sure screening and Phase 2 exact recovery via `TwoPhaseGreedyTrajectory`
and `exists_phase1_to_full_trajectory`, including exact calibrated edge-set recovery
$\widehat{\mathcal{M}}_\lambda = \mathcal{M}_\star$. -/
theorem theorem_two_twoPhase_exact_recovery
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_phase1 q_phase1 T₁ n : ℕ} {ρ₀ w ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj₁ : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_phase1 q_phase1 T₁)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 1 ≤ p₀) (hp₁ : p₀ ≤ p_phase1) (hp : p_phase1 ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 1 ≤ q₀) (hq₁ : q₀ ≤ q_phase1) (hq : q_phase1 ≤ q)
    (hpq₀ : 1 < p₀ * q₀) (hT₁ : T₁ = (p - p_phase1) + (q - q_phase1))
    (hρ₀ : 0 < ρ₀) (hw : 1 ≤ w) (hε_pos : 0 < ε) (hε_hi : ε ≤ (2 / 3 : ℝ) * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj₁ ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj₁ ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj₁ ℱ_row ℱ_col)
    (h_sig_low : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_sig_high : ∀ i ∈ I_X, ∀ j ∈ I_Y, |ρ i j| ≤ w * ρ₀)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    ∃ η : ℝ, 3 < η ∧ ∃ lam_low lam_high : ℝ,
      0 ≤ lam_low ∧ lam_low < lam_high ∧ lam_high < 1 ∧
      ∃ traj : ∀ ω, TwoPhaseGreedyTrajectory (fun i j ↦ truncCorr ε (R i j ω))
        p_phase1 q_phase1 T₁ ((p - 1) + (q - 1)),
        1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
          P.real {ω | I_X ×ˢ I_Y ⊆
            (traj ω).U ⟨T₁, Nat.lt_succ_of_le (by omega)⟩ ×ˢ
              (traj ω).V ⟨T₁, Nat.lt_succ_of_le (by omega)⟩} ∧
        ∀ ω,
          (∀ i j, |R i j ω - ρ i j| < ρ₀ / η) →
          (∀ (t : Fin (((p - 1) + (q - 1)) + 1)) (j₁ j₂ : Fin q),
            |∑ i ∈ (traj ω).U t \ I_X,
              (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
              (p₀ : ℝ) * ((η - 2) / η * ρ₀)) →
          (∀ (t : Fin (((p - 1) + (q - 1)) + 1)) (i₁ i₂ : Fin p),
            |∑ j ∈ (traj ω).V t \ I_Y,
              (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
              (q₀ : ℝ) * ((η - 2) / η * ρ₀)) →
          let t_star : Fin (((p - 1) + (q - 1)) + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
          (traj ω).U t_star = I_X ∧ (traj ω).V t_star = I_Y ∧
          ((traj ω).U t_star ×ˢ (traj ω).V t_star).filter
            (fun ij ↦ ε < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
          ∀ lam : ℝ, lam_low < lam → lam < lam_high →
            ∀ t : Fin (((p - 1) + (q - 1)) + 1), t ≠ t_star →
              lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam
                ((traj ω).U t) ((traj ω).V t) <
              lambdaDensity (fun i j ↦ truncCorr ε (R i j ω)) lam I_X I_Y := by
  obtain ⟨η, hη, _, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, h_sup_bd, h_sub_bd⟩ :=
    exists_eta_lambda_window (p := p) (q := q) hp₀_pos (hp₁.trans hp) hq₀_pos (hq₁.trans hq)
      hpq₀ hw
  have hη_pos : 0 < η := by linarith
  have hε_η : ε ≤ (η - 1) / η * ρ₀ :=
    hε_hi.trans (mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hη_pos]; linarith) hρ₀.le)
  have hex : ∀ ω, ∃ tr : TwoPhaseGreedyTrajectory (fun i j ↦ truncCorr ε (R i j ω))
        p_phase1 q_phase1 T₁ ((p - 1) + (q - 1)),
      ∀ (t : Fin (T₁ + 1)) (ht : (t : ℕ) ≤ (p - 1) + (q - 1)),
        tr.U ⟨t.1, Nat.lt_succ_of_le ht⟩ = (traj₁ ω).U t ∧
        tr.V ⟨t.1, Nat.lt_succ_of_le ht⟩ = (traj₁ ω).V t :=
    fun ω ↦ exists_phase1_to_full_trajectory (fun i j ↦ truncCorr ε (R i j ω))
      hp₀_pos hp₁ hp hq₀_pos hq₁ hq hT₁ (traj₁ ω)
  let traj : ∀ ω, TwoPhaseGreedyTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      p_phase1 q_phase1 T₁ ((p - 1) + (q - 1)) := fun ω ↦ Classical.choose (hex ω)
  have htraj_eq : ∀ ω (t : Fin (T₁ + 1)) (ht : (t : ℕ) ≤ (p - 1) + (q - 1)),
      (traj ω).U ⟨t.1, Nat.lt_succ_of_le ht⟩ = (traj₁ ω).U t ∧
      (traj ω).V ⟨t.1, Nat.lt_succ_of_le ht⟩ = (traj₁ ω).V t :=
    fun ω t ht ↦ Classical.choose_spec (hex ω) t ht
  refine ⟨η, hη, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, traj, ?_, ?_⟩
  · have h_p1 := theorem_one_phase_one_sure_screening P R ρ I_X I_Y traj₁ ℱ_row ℱ_col
      hp₀ hp₀_pos hp₁ hp hq₀ hq₀_pos hq₁ hq hρ₀ hη hε_pos hε_η hR_meas hU_meas hV_meas hSub hMGF
      h_sig_low h_noise
    have hset : {ω | I_X ×ˢ I_Y ⊆ (traj₁ ω).U (Fin.last T₁) ×ˢ (traj₁ ω).V (Fin.last T₁)} =
        {ω | I_X ×ˢ I_Y ⊆ (traj ω).U ⟨T₁, Nat.lt_succ_of_le (by omega)⟩ ×ˢ
          (traj ω).V ⟨T₁, Nat.lt_succ_of_le (by omega)⟩} := by
      ext ω; obtain ⟨h1, h2⟩ := htraj_eq ω (Fin.last T₁) (by simp only [Fin.val_last]; omega)
      simp only [Set.mem_ofPred_eq, Fin.val_last] at h1 h2 ⊢; rw [h1, h2]
    rwa [← hset]
  · intro ω hωA hω_col hω_row
    dsimp only
    let Wω : Fin p → Fin q → ℝ := fun i j ↦ truncCorr ε (R i j ω)
    obtain ⟨h_sup, hU_star, hV_star⟩ := twoPhase_reaches_exact_signal_sets
      (fun i j ↦ R i j ω) ρ I_X I_Y (traj ω) hp₀ hp₀_pos hp₁ hp hq₀ hq₀_pos hq₁ hq hT₁
      hρ₀ hη hε_η h_sig_low h_noise hωA hω_col hω_row
    let t_star : Fin (((p - 1) + (q - 1)) + 1) := ⟨(p - p₀) + (q - q₀), by omega⟩
    refine ⟨hU_star, hV_star,
      calibrated_edge_set_eq_of_signal_sets hU_star hV_star hη_pos hε_η h_sig_low hωA,
      fun lam hlam_gt hlam_lt t ht_ne ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun h : (t : ℕ) = (t_star : ℕ) ↦ ht_ne (Fin.ext h)) with ht_lt | ht_gt
    · obtain ⟨hIX_t, hIY_t⟩ := h_sup t (le_of_lt ht_lt)
      have ht_card := twoPhase_card_add_at (traj ω) t
      have hU_ge : p₀ ≤ ((traj ω).U t).card := hp₀ ▸ Finset.card_le_card hIX_t
      have hV_ge : q₀ ≤ ((traj ω).V t).card := hq₀ ▸ Finset.card_le_card hIY_t
      have hU_le_p : ((traj ω).U t).card ≤ p := by simpa using Finset.card_le_univ ((traj ω).U t)
      have hV_le_q : ((traj ω).V t).card ≤ q := by simpa using Finset.card_le_univ ((traj ω).V t)
      have h_tstar_val : (t_star : ℕ) = (p - p₀) + (q - q₀) := rfl
      have h_prod_gt : p₀ * q₀ < ((traj ω).U t).card * ((traj ω).V t).card :=
        nat_mul_lt_mul_of_le_of_add_lt hU_ge hV_ge (by omega) hp₀_pos hq₀_pos
      exact lambdaDensity_superset_lt_of_lambda_gt Wω I_X ((traj ω).U t) I_Y ((traj ω).V t)
        hp₀ hp₀_pos hq₀ hq₀_pos hIX_t hIY_t h_prod_gt hρ₀ hη
        (fun i hi j hj ↦ truncCorr_gt_of_signal hη_pos hε_η (h_sig_low i hi j hj) (hωA i j))
        (fun i j hij ↦ truncCorr_lt_of_noise hρ₀ hη_pos (h_noise i j hij) (hωA i j))
        (lt_of_le_of_lt (h_sup_bd _ h_prod_gt (Nat.mul_le_mul hU_le_p hV_le_q)) hlam_gt)
    · obtain ⟨hJX, hJY, hJX_pos, hJY_pos, h_prod_lt⟩ := subset_card_prod_lt_of_antitone
        (twoPhase_antitone_U (traj ω)) (twoPhase_antitone_V (traj ω))
        (twoPhase_card_add_at (traj ω))
        (twoPhase_card_U_ge_one (traj ω) (hp₀_pos.trans (hp₁.trans hp)) (hp₀_pos.trans hp₁) t)
        (twoPhase_card_V_ge_one (traj ω) (hq₀_pos.trans (hq₁.trans hq)) (hq₀_pos.trans hq₁) t)
        hp₀ hq₀ ht_gt hU_star hV_star
      exact lambdaDensity_subset_of_good hp₀ hq₀ hJX hJY hJX_pos hJY_pos h_prod_lt hρ₀ hη hw hε_η
        h_sig_low h_sig_high hωA (lt_of_lt_of_le hlam_lt
          (h_sub_bd _ (Nat.mul_pos hJX_pos hJY_pos) h_prod_lt))

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

private lemma windowEta_four_bounds :
    4 ≤ windowEta 4 4 2 2 1 ∧ windowEta 4 4 2 2 1 < 11 := by
  refine ⟨le_max_left _ _, ?_⟩
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog43_lt : Real.log (4 / 3) < 1 / 3 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      (by norm_num : (4 / 3 : ℝ) ≠ 1)]
  have hlog98_ge : 1 / 9 ≤ Real.log (9 / 8) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  have hc_low_gt : 1 / 3 < Real.log (9 / 8) / Real.log (4 / 3) := by
    rw [lt_div_iff₀ hlog43_pos]; nlinarith
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hprod_gt : 1 / 3 < (Real.log (9 / 8) / Real.log (4 / 3)) * Real.log 4 := by nlinarith
  have hδ_gt : 1 / 3 < Real.exp ((Real.log (9 / 8) / Real.log (4 / 3)) * Real.log 4) - 1 := by
    linarith [Real.add_one_le_exp (1 / 3 : ℝ), Real.exp_lt_exp.mpr hprod_gt]
  have hdiv_lt : (4 - 1 : ℝ) /
      (Real.exp ((Real.log (9 / 8) / Real.log (4 / 3)) * Real.log 4) - 1) < 9 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h_arg : (1 : ℝ) + 3 / (4 * (1 + 1)) * (((2 * 2 : ℕ) : ℝ) /
      (((2 * 2 - 1 : ℕ) : ℝ)) - 1) = 9 / 8 := by norm_num
  have h_rmin : (((2 * 2 : ℕ) : ℝ) / (((2 * 2 - 1 : ℕ) : ℝ))) = 4 / 3 := by norm_num
  have h_rmax : (((4 * 4 : ℕ) : ℝ) / ((2 * 2 : ℕ) : ℝ)) = 4 := by norm_num
  dsimp only [windowEta]
  rw [h_arg, h_rmin, h_rmax]
  exact max_lt (by norm_num) (by linarith)

private lemma gidsErrorBound_witness_lt_half {η : ℝ} (hη4 : 4 ≤ η) (hη11 : η < 11) :
    gidsErrorBound 4 2 4 2 10000 (1 / 2) (1 / 4) η (1 / 5) (1 / 5) < 1 / 2 := by
  have hexp10 : Real.exp (-10 : ℝ) ≤ 1 / 1024 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h10 : (1024 : ℝ) ≤ Real.exp 10 := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h10
  have h_e1 : -(10000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * η ^ 2 * (1 / 5 : ℝ) ^ 2) ≤ -10 := by
    have hη_sq : η ^ 2 < 121 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ht1 : 2 * (4 : ℝ) * (4 : ℝ) *
      Real.exp (-(10000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * η ^ 2 * (1 / 5 : ℝ) ^ 2)) ≤ 1 / 32 := by
    calc 2 * (4 : ℝ) * (4 : ℝ) *
          Real.exp (-(10000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * η ^ 2 * (1 / 5 : ℝ) ^ 2))
        = 32 * Real.exp (-(10000 : ℝ) * (1 / 2 : ℝ) ^ 2 / (2 * η ^ 2 * (1 / 5 : ℝ) ^ 2)) := by ring
      _ ≤ 32 * Real.exp (-10 : ℝ) := by gcongr
      _ ≤ 32 * (1 / 1024) := by gcongr
      _ = 1 / 32 := by norm_num
  have hη_frac : 1 / 4 ≤ (η - 2) / (2 * η) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h_e2 : -(2 : ℝ) * (η - 2) * (1 / 2 : ℝ) / (2 * η) *
      ((10000 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2))) +
      (4 : ℝ) * Real.log 5 + 2 * Real.log 4 ≤ -10 := by
    have hlog5 : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hprod : 1 / 4 * (15625 / 4 : ℝ) ≤ (η - 2) / (2 * η) * (15625 / 4) := by gcongr
    have hrew : -(2 : ℝ) * (η - 2) * (1 / 2 : ℝ) / (2 * η) *
        ((10000 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2))) =
        -((η - 2) / (2 * η) * (15625 / 4)) := by ring
    linarith
  have ht2 : Real.exp (-(2 : ℝ) * (η - 2) * (1 / 2 : ℝ) / (2 * η) *
      ((10000 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2))) +
      (4 : ℝ) * Real.log 5 + 2 * Real.log 4) ≤ 1 / 1024 :=
    (Real.exp_le_exp.mpr h_e2).trans hexp10
  rw [gidsErrorBound_def]
  norm_num only
  linarith

/-- Genuinely non-degenerate joint intended-domain non-vacuity witness on a product Bernoulli
probability space (`p = q = 4`, `p₀ = q₀ = 2`, `I_X = I_Y = {0, 1}`, `ρ₀ = 1/2`, `w = 1`,
`ε = 1/4`, `n = 10000`, `s₁ = s₂ = 1/5`): every sample correlation `R i j` is non-constant,
Assumption 1 (`HasSubgaussianCorrelationConcentration`), Assumption 2 (`HasGreedyNoiseCondMGF`),
Phase 1 sure screening (`theorem_one_phase_one_sure_screening`), and Phase 2 exact subgraph
recovery (`theorem_two_phase_two_exact_recovery`) hold simultaneously with strictly positive
probability lower bounds `> 1 / 2`. -/
theorem joint_intended_domain_nonvacuity :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (R : Fin 4 → Fin 4 → Ω → ℝ) (ρ : Fin 4 → Fin 4 → ℝ)
      (I_X : Finset (Fin 4)) (I_Y : Finset (Fin 4))
      (traj₁ : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
        Finset.univ Finset.univ 3 3 2)
      (traj₂ : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
        Finset.univ Finset.univ 1 1 6)
      (ℱ_row ℱ_col : Filtration ℕ mΩ),
      I_X.card = 2 ∧ I_X ⊂ Finset.univ ∧
      I_Y.card = 2 ∧ I_Y ⊂ Finset.univ ∧
      (∀ i j, ∃ ω₁ ω₂, R i j ω₁ ≠ R i j ω₂) ∧
      (∀ i ∈ I_X, ∀ j ∈ I_Y, (1 / 2 : ℝ) ≤ |ρ i j| ∧ |ρ i j| ≤ (1 : ℝ) * (1 / 2 : ℝ)) ∧
      (∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) ∧
      HasSubgaussianCorrelationConcentration P R ρ 10000 (1 / 5) ∧
      HasGreedyNoiseCondMGF P R 10000 (1 / 4) (1 / 5) (1 / 5) I_X I_Y traj₁ ℱ_row ℱ_col ∧
      HasGreedyNoiseCondMGF P R 10000 (1 / 4) (1 / 5) (1 / 5) I_X I_Y traj₂ ℱ_row ℱ_col ∧
      (1 / 2 : ℝ) < 1 - gidsErrorBound 4 2 4 2 10000 (1 / 2) (1 / 4) 4 (1 / 5) (1 / 5) ∧
      (1 / 2 : ℝ) <
        P.real {ω | I_X ×ˢ I_Y ⊆ (traj₁ ω).U (Fin.last 2) ×ˢ (traj₁ ω).V (Fin.last 2)} ∧
      ∃ η : ℝ, 3 < η ∧ ∃ lam_low lam_high : ℝ,
        0 ≤ lam_low ∧ lam_low < lam_high ∧ lam_high < 1 ∧
        (1 / 2 : ℝ) < 1 - gidsErrorBound 4 2 4 2 10000 (1 / 2) (1 / 4) η (1 / 5) (1 / 5) ∧
        ∀ lam : ℝ, lam_low < lam → lam < lam_high →
          ∃ t_star : Fin 7,
            (1 / 2 : ℝ) < P.real {ω |
              (traj₂ ω).U t_star = I_X ∧ (traj₂ ω).V t_star = I_Y ∧
              ((traj₂ ω).U t_star ×ˢ (traj₂ ω).V t_star).filter
                (fun ij ↦ (1 / 4 : ℝ) < |R ij.1 ij.2 ω|) = I_X ×ˢ I_Y ∧
              ∀ t : Fin 7, t ≠ t_star →
                lambdaDensity (fun i j ↦ truncCorr (1 / 4) (R i j ω)) lam
                  ((traj₂ ω).U t) ((traj₂ ω).V t) <
                lambdaDensity (fun i j ↦ truncCorr (1 / 4) (R i j ω)) lam I_X I_Y} := by
  let Ω := Fin 4 × Fin 4 → Bool
  let μ : Fin 4 × Fin 4 → Measure Bool := fun _ ↦
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hprob_μ : ∀ ij, IsProbabilityMeasure (μ ij) := fun _ ↦ ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let P : Measure Ω := Measure.pi μ
  have hP : IsProbabilityMeasure P := @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ hprob_μ
  let I_X : Finset (Fin 4) := {0, 1}
  let I_Y : Finset (Fin 4) := {0, 1}
  let ρ : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i ∈ I_X ∧ j ∈ I_Y then (1 / 2 : ℝ) else 0
  let R : Fin 4 → Fin 4 → Ω → ℝ :=
    fun i j ω ↦ ρ i j + (if ω (i, j) then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))
  have hR_meas : ∀ i j, Measurable (R i j) := fun i j ↦
    measurable_const.add
      ((Measurable.ite (measurableSet_singleton true) measurable_const measurable_const).comp
        (measurable_pi_apply (i, j)))
  have hW_meas : ∀ i j, Measurable (fun ω ↦ truncCorr (1 / 4) (R i j ω)) :=
    fun i j ↦ measurable_truncCorr (1 / 4) (hR_meas i j)
  let traj₁ : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
      Finset.univ Finset.univ 3 3 2 :=
    fun ω ↦ canonicalGreedyTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
      Finset.univ Finset.univ 3 3 2 (by decide) (by decide) (by decide)
  let traj₂ : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
      Finset.univ Finset.univ 1 1 6 :=
    fun ω ↦ canonicalGreedyTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
      Finset.univ Finset.univ 1 1 6 (by decide) (by decide) (by decide)
  let ℱ_bot : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  have hIX_card : I_X.card = 2 := by decide
  have hIY_card : I_Y.card = 2 := by decide
  have hIX_ssub : I_X ⊂ Finset.univ := by decide
  have hIY_ssub : I_Y ⊂ Finset.univ := by decide
  have h_nontriv_R : ∀ i j, ∃ ω₁ ω₂, R i j ω₁ ≠ R i j ω₂ := fun i j ↦
    ⟨fun _ ↦ true, fun _ ↦ false, by dsimp [R]; norm_num⟩
  have h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, (1 / 2 : ℝ) ≤ |ρ i j| ∧ |ρ i j| ≤ (1 : ℝ) * (1 / 2 : ℝ) :=
    fun i hi j hj ↦ by
      dsimp [ρ]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hi, hj⟩).elim), abs_of_pos (by norm_num)]
      constructor <;> norm_num
  have h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0 := fun i j hij ↦ by
    dsimp [ρ]; split_ifs with h
    · exfalso; exact hij.elim (fun hi' ↦ hi' h.1) (fun hj' ↦ hj' h.2)
    · rfl
  have hSub : HasSubgaussianCorrelationConcentration P R ρ 10000 (1 / 5) :=
    { three_lt_n := by omega
      s₁_pos := by norm_num
      rho_abs_lt_one := fun i j ↦ by dsimp [ρ]; split_ifs <;> norm_num
      tail_bound := fun i j a ha ↦ by
        have habs : ∀ ω, |R i j ω - ρ i j| = (1 / 1000 : ℝ) := fun ω ↦ by
          dsimp [R]; split_ifs <;> norm_num
        by_cases ha_le : (1 / 1000 : ℝ) ≤ a
        · have hempty : {ω : Ω | a < |R i j ω - ρ i j|} = ∅ := by
            ext ω; rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, habs ω]; linarith
          rw [hempty, measureReal_empty]; positivity
        · push Not at ha_le
          have hexp_ge : (-1 / 8 : ℝ) ≤ -(10000 : ℝ) * a ^ 2 / (2 * (1 / 5 : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(10000 : ℝ) * a ^ 2 / (2 * (1 / 5 : ℝ) ^ 2)) := by
            linarith [Real.add_one_le_exp (-1 / 8 : ℝ), Real.exp_le_exp.mpr hexp_ge]
          exact MeasureTheory.measureReal_le_one.trans (by linarith) }
  have h_noise_trunc_zero : ∀ i j ω, (i ∉ I_X ∨ j ∉ I_Y) → truncCorr (1 / 4) (R i j ω) = 0 :=
    fun i j ω hij ↦ by
      rw [truncCorr_of_le]; dsimp [R]; rw [h_noise i j hij, zero_add]; split_ifs <;> norm_num
  have h_mkMGF : ∀ {p_t q_t T : ℕ}
      (tr : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr (1 / 4) (R i j ω))
        Finset.univ Finset.univ p_t q_t T),
      HasGreedyNoiseCondMGF P R 10000 (1 / 4) (1 / 5) (1 / 5) I_X I_Y tr ℱ_bot ℱ_bot := by
    intro p_t q_t T tr
    have hrow0 : ∀ j₁ j₂ r ω,
        rowNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_X j₁ j₂ r ω = 0 := by
      intro j₁ j₂ r ω; rw [rowNoiseDiff_def]
      cases h : (excludedNoiseRows (tr ω) I_X)[r]? with
      | none => rfl
      | some i =>
        have hi : i ∉ I_X :=
          (excludedNoiseRows_mem_iff (tr ω) I_X i).mp (List.mem_of_getElem? h)
        dsimp only
        rw [h_noise_trunc_zero i j₁ ω (Or.inl hi), h_noise_trunc_zero i j₂ ω (Or.inl hi), sub_zero]
    have hcol0 : ∀ i₁ i₂ r ω,
        colNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_Y i₁ i₂ r ω = 0 := by
      intro i₁ i₂ r ω; rw [colNoiseDiff_def]
      cases h : (excludedNoiseCols (tr ω) I_Y)[r]? with
      | none => rfl
      | some j =>
        have hj : j ∉ I_Y :=
          (excludedNoiseCols_mem_iff (tr ω) I_Y j).mp (List.mem_of_getElem? h)
        dsimp only
        rw [h_noise_trunc_zero i₁ j ω (Or.inr hj), h_noise_trunc_zero i₂ j ω (Or.inr hj), sub_zero]
    refine
      { s₂_nonneg := by norm_num
        row_adapted := fun j₁ j₂ r ↦ by
          have hfun : rowNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_X j₁ j₂ r =
              fun _ ↦ (0 : ℝ) := funext (hrow0 j₁ j₂ r)
          rw [hfun]; exact stronglyMeasurable_const
        row_cond_mgf := fun j₁ j₂ r a _ ↦ by
          have hfun : (fun ω ↦ Real.exp (a *
              rowNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_X j₁ j₂ r ω)) =
              fun _ ↦ (1 : ℝ) := funext fun ω ↦ by rw [hrow0, mul_zero, Real.exp_zero]
          rw [hfun, MeasureTheory.condExp_const (μ := P) (m := ⊥) bot_le (1 : ℝ)]
          refine Filter.Eventually.of_forall fun _ ↦ ?_
          dsimp only
          have hexp_pos := Real.exp_pos
            (-(10000 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2)) + |a|)
          linarith
        col_adapted := fun i₁ i₂ r ↦ by
          have hfun : colNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_Y i₁ i₂ r =
              fun _ ↦ (0 : ℝ) := funext (hcol0 i₁ i₂ r)
          rw [hfun]; exact stronglyMeasurable_const
        col_cond_mgf := fun i₁ i₂ r a _ ↦ by
          have hfun : (fun ω ↦ Real.exp (a *
              colNoiseDiff (fun ω i j ↦ truncCorr (1 / 4) (R i j ω)) tr I_Y i₁ i₂ r ω)) =
              fun _ ↦ (1 : ℝ) := funext fun ω ↦ by rw [hcol0, mul_zero, Real.exp_zero]
          rw [hfun, MeasureTheory.condExp_const (μ := P) (m := ⊥) bot_le (1 : ℝ)]
          refine Filter.Eventually.of_forall fun _ ↦ ?_
          dsimp only
          have hexp_pos := Real.exp_pos
            (-(10000 : ℝ) * (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 5 : ℝ) ^ 2 + (1 / 5 : ℝ) ^ 2)) + |a|)
          linarith }
  have hMGF₁ := h_mkMGF traj₁
  have hMGF₂ := h_mkMGF traj₂
  have hU₁_meas : ∀ t S, MeasurableSet {ω | (traj₁ ω).U t = S} := fun t S ↦
    measurableSet_canonicalGreedyTrajectory_U_eq (fun ω i j ↦ truncCorr (1 / 4) (R i j ω))
      hW_meas Finset.univ Finset.univ 3 3 2 (by decide) (by decide) (by decide) t S
  have hV₁_meas : ∀ t T', MeasurableSet {ω | (traj₁ ω).V t = T'} := fun t T' ↦
    measurableSet_canonicalGreedyTrajectory_V_eq (fun ω i j ↦ truncCorr (1 / 4) (R i j ω))
      hW_meas Finset.univ Finset.univ 3 3 2 (by decide) (by decide) (by decide) t T'
  have hU₂_meas : ∀ t S, MeasurableSet {ω | (traj₂ ω).U t = S} := fun t S ↦
    measurableSet_canonicalGreedyTrajectory_U_eq (fun ω i j ↦ truncCorr (1 / 4) (R i j ω))
      hW_meas Finset.univ Finset.univ 1 1 6 (by decide) (by decide) (by decide) t S
  have hV₂_meas : ∀ t T', MeasurableSet {ω | (traj₂ ω).V t = T'} := fun t T' ↦
    measurableSet_canonicalGreedyTrajectory_V_eq (fun ω i j ↦ truncCorr (1 / 4) (R i j ω))
      hW_meas Finset.univ Finset.univ 1 1 6 (by decide) (by decide) (by decide) t T'
  have h_eb4 : (1 / 2 : ℝ) < 1 -
    gidsErrorBound 4 2 4 2 10000 (1 / 2) (1 / 4) 4 (1 / 5) (1 / 5) := by
    linarith [gidsErrorBound_witness_lt_half le_rfl (by norm_num)]
  have h_p1 := theorem_one_phase_one_sure_screening (η := 4) P R ρ I_X I_Y traj₁ ℱ_bot ℱ_bot
    hIX_card (by omega) (by omega) (by omega) hIY_card (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hR_meas hU₁_meas hV₁_meas hSub hMGF₁ (fun i hi j hj ↦ (h_sig i hi j hj).1) h_noise
  obtain ⟨η, hη, hη_win, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, h_sup_bd, h_sub_bd⟩ :=
    exists_eta_lambda_window (p := 4) (q := 4) (p₀ := 2) (q₀ := 2) (w := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl
  have hη_eq : η = windowEta 4 4 2 2 1 := hη_win (by omega)
  have h_eb_η :
      (1 / 2 : ℝ) < 1 - gidsErrorBound 4 2 4 2 10000 (1 / 2) (1 / 4) η (1 / 5) (1 / 5) := by
    rw [hη_eq]
    linarith [gidsErrorBound_witness_lt_half windowEta_four_bounds.1 windowEta_four_bounds.2]
  have h_p2 := theorem_two_of_window P R ρ I_X I_Y traj₂ ℱ_bot ℱ_bot
    (by omega) (by omega) hIX_card (by omega) hIY_card (by omega)
    (by norm_num) le_rfl (by norm_num) (by norm_num)
    hR_meas hU₂_meas hV₂_meas hSub hMGF₂
    (fun i hi j hj ↦ (h_sig i hi j hj).1) (fun i hi j hj ↦ (h_sig i hi j hj).2) h_noise
    hη h_sup_bd h_sub_bd
  refine ⟨Ω, inferInstance, P, hP, R, ρ, I_X, I_Y, traj₁, traj₂, ℱ_bot, ℱ_bot,
    hIX_card, hIX_ssub, hIY_card, hIY_ssub, h_nontriv_R, h_sig, h_noise, hSub, hMGF₁, hMGF₂,
    h_eb4, h_eb4.trans h_p1, η, hη, lam_low, lam_high, hlow_nn, hsep, hhigh_lt1, h_eb_η,
    fun lam hlam_gt hlam_lt ↦ ?_⟩
  obtain ⟨t_star, hprob⟩ := h_p2 lam hlam_gt hlam_lt
  exact ⟨t_star, h_eb_η.trans hprob⟩

end
end Papers.arxiv_2606_03018
