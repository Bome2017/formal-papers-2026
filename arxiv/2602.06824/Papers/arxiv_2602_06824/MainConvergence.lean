/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06824.PointwiseErrorRecursion
public import Papers.arxiv_2602_06824.TuningAndRestarts
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2602_06824.PointwiseConvergence

/-!
# Main-Text Unconstrained Convergence, Oracle Complexity, and Doubling Restarts for RanSOM-E

Formalizes the main-text unconstrained **RanSOM-E** convergence theorems, uniform random-output
expectation identity, end-to-end oracle complexity corollary, and unknown-horizon doubling restart
guarantee under standard Lean axioms (`arXiv:2602.06824v3`).

## Main declarations

- **Main-text RanSOM-E**: `ransome_main_convergence_fixed`,
  `ransome_main_convergence_sharp`, `ransome_main_convergence`,
  `ransome_main_convergence_zero_grad_noise`, `uniformFinPMF`, `uniformFinPMF_apply`,
  `ransome_main_random_output_eq`, `ransome_oracle_complexity`.
- **Unknown-horizon doubling restarts**:
  `ransome_restart_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

/-! ### Main-text RanSOM-E convergence, random output, and oracle complexity -/

section RansomeMainConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Main-Text Unconstrained Fixed-Parameter Bound**:
for `HasGlobalHessianBound N L₀ f`, `αg = αh = 0`, `B = 1`, ANY `η > 0` (NO upper cap on `η`),
and `β ∈ (0, 1 / 2]`, bounds `(1 / T) ∑_{t < T} E‖∇f(x_t)‖_*` with sharp prefactors
`(1, 2, 2, 2, 1)` (also dominating `(2, 4, 4, 4, 4)`). -/
theorem ransome_main_convergence_fixed
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ η β p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hη : 0 < η) (hT : 1 ≤ T) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    let Δ₀ := ∫ ω, f (traj.x 0 ω) ∂P - fStar
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    let sigG := convESigmaG p σg 1; let sigH := convESigmaH κ ρ L₀ σh q 0 5 1
    let G_avg := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P
    G_avg ≤ Δ₀ / (ρ * η * (T : ℝ)) + 2 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) +
      2 * κ * sigG * β ^ ((p - 1) / p) + 2 * κ * sigH * η * β ^ (-(1 / q)) + ρ * L₀ * η := by
  intro Δ₀ e₀ sigG sigH G_avg
  have hp1 := hnoise.p_gt_one; have hq1 := hnoise.q_gt_one; have hp0 : 0 < p :=
    zero_lt_one.trans hp1
  have hκ0 : 0 ≤ κ := zero_le_one.trans hN.one_le
  have hf_pw := (hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf
  have hall := ransome_pointwise_integrable hN_zero hN hp1 hq1 (fun _ ↦ hη)
    (fun _ ↦ by simp only [zero_mul, mul_zero]; norm_num) traj hf_pw hint (Or.inl rfl)
  set e_avg : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P
  have hden1 : 0 < ρ * η := mul_pos hρ hη
  have hG_desc : G_avg ≤ Δ₀ / (ρ * η * (T : ℝ)) + 2 * κ * e_avg + ρ * L₀ * η := by
    have htel := telescope_descent_avg_le (cG := ρ * η) (cE := 2 * ρ * κ * η)
      (cQ := (2 * ρ ^ 2 * L₀ / 2) * η ^ 2)
      (g := fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P)
      (e := fun t ↦ ∫ ω, ‖traj.m t ω - gradient f (traj.x t ω)‖ ∂P)
      hden1 hT hf_obj (hall T).1 fun t _ ↦
        ransome_main_descent_expectation hN_zero hN traj hf t hη
          (hall t).1 (hall t).2.1 (hall t).2.2.2.1
    refine htel.trans_eq ?_
    dsimp only [Δ₀, e_avg]
    rw [show (2 * ρ * κ * η) / (ρ * η) = 2 * κ by rw [div_eq_iff hden1.ne']; ring,
      show (2 * ρ ^ 2 * L₀ / 2) * η ^ 2 / (ρ * η) = ρ * L₀ * η by
        rw [div_eq_iff hden1.ne']; ring]
  have herr := ransome_main_error_bound hN_zero hN hβ0 hβ12 hη hT traj hf hnoise hint
  rw [show 1 - 1 / p = (p - 1) / p by field_simp [hp0.ne']] at herr
  have h2κ := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * κ)
  dsimp only [G_avg, Δ₀, e₀, sigG, sigH] at hG_desc h2κ ⊢; linarith

private lemma ransome_main_fixed_effectiveH
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ η β p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hβ0 : 0 < β) (hβ12 : β ≤ 1 / 2)
    (hη : 0 < η) (hT : 1 ≤ T) (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar)
    (hnoise : HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
      traj.s traj.x traj.d traj.gBar traj.hBar)
    (hint : RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q) :
    let h := effectiveHessH κ L₀ σh; let Δ₀ := ∫ ω, f (traj.x 0 ω) ∂P - fStar
    let e₀ := ∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
      Δ₀ / (ρ * η * (T : ℝ)) + 2 * κ * e₀ * min 1 (1 / (β * (T : ℝ))) +
        16 * κ * σg * β ^ ((p - 1) / p) + 80 * κ * ρ * h * η * β ^ (-(1 / q)) + ρ * L₀ * η := by
  intro h Δ₀ e₀
  have hbase := ransome_main_convergence_fixed hN_zero hN hρ hβ0 hβ12 hη hT traj hf hf_obj
    hnoise hint
  have hp1 := hnoise.p_gt_one; have hq1 := hnoise.q_gt_one; have hκ0 : 0 ≤ κ :=
    zero_le_one.trans hN.one_le
  have hg_le : convESigmaG p σg 1 ≤ 8 * σg := by
    rw [convESigmaG_def, Nat.cast_one, Real.one_rpow, mul_one]
    exact div_le_self (mul_nonneg (by norm_num) hnoise.σg_nonneg)
      (Real.one_le_rpow hp1.le (by positivity))
  have hh_le : convESigmaH κ ρ L₀ σh q 0 5 1 ≤ 40 * ρ * h := by
    have hh_nn : 0 ≤ h := by
      dsimp [h]; rw [effectiveHessH_def]; have := hnoise.σh_nonneg; have := hf.1; positivity
    exact (convESigmaH_zero_five_one_le hκ0 hρ.le hf.1 hnoise.σh_nonneg hq1).trans
      (by rw [show 40 * ρ * h = 40 * (ρ * h) by ring, mul_assoc (40 / q ^ (1 / q))]
          exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num)
            (Real.one_le_rpow hq1.le (by positivity))) (mul_nonneg hρ.le hh_nn))
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ0)) (Real.rpow_nonneg hβ0.le ((p - 1) / p))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ0)) hη.le)
    (Real.rpow_nonneg hβ0.le (-(1 / q)))
  dsimp only [Δ₀, e₀] at hbase h1 h2 ⊢; linarith

private lemma ransome_Q_env_pc {κ L₀ ρ Δ₀ q σh : ℝ} {T : ℕ}
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hΔ₀ : 0 ≤ Δ₀) (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh)
    (hq1 : 1 < q) (hT : 1 ≤ T) :
    let h := effectiveHessH κ L₀ σh; let K := 1 / q
    let a := Δ₀ / ρ; let c := 80 * κ * ρ * h; let d := ρ * L₀
    2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) ≤
      26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) := by
  intro h K a c d
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hh_nn : 0 ≤ h := by dsimp [h]; rw [effectiveHessH_def]; positivity
  have h2K : (2 : ℝ) ^ K ≤ 2 := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
      (show K ≤ 1 by dsimp [K]; rw [div_le_one (zero_lt_one.trans hq1)]; exact hq1.le)
  have hMR : a * ((2 : ℝ) ^ K * c + d) / (T : ℝ) ≤ 160 * (Δ₀ * (L₀ + κ * h) / (T : ℝ)) := by
    rw [show a * ((2 : ℝ) ^ K * c + d) = Δ₀ * ((2 : ℝ) ^ K * (80 * κ * h) + L₀) by
      dsimp [a, c, d]; field_simp [hρ.ne']]
    have h1 : (2 : ℝ) ^ K * (80 * κ * h) + L₀ ≤ 160 * (L₀ + κ * h) := by
      nlinarith [mul_nonneg hκ0.le hh_nn]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hΔ₀) hTpos.le).trans_eq
      (by ring)
  exact (tuning_Q_scale_le (S := 13) (by norm_num) (by norm_num) hMR (by norm_num)).trans_eq
    (by ring)

/-- **Main-Text Unconstrained Convergence (`\label{thm:expsom_convergence}`, sharp `κ` exponent)**:
unifying both `0 < σg` and `σg = 0`, proves the 3-term rate with exact `κ ^ ((A + K) / (2 * A + K))`
exponent needed for `oracle_complexity_bound`. -/
theorem ransome_main_convergence_sharp
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσg : 0 ≤ σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hp1 : 1 < p) (hq1 : 1 < q) (hT : 1 ≤ T)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀ / ρ; let b := 16 * κ * σg
    let c := 80 * κ * ρ * h; let d := ρ * L₀
    let β := if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η := if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        240 * κ ^ ((A + K) / D₀) * (Δ₀ * h) ^ r * σg ^ (K / D₀) * (T : ℝ) ^ (-r) +
          26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) +
          2 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro h A K D₀ r a b c d β η traj hnoise hΔ_le hint
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have hK : 0 < K := one_div_pos.2 hq0
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hh_pos : 0 < h := by
    dsimp [h]; rw [effectiveHessH_def]
    rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hf.1]]
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; have := hf.1; positivity
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  have hQ_env := ransome_Q_env_pc hκ0 hρ hΔ₀.le hf.1 hσh hq1 hT (T := T)
  rcases eq_or_lt_of_le hσg with rfl | hσg_pos
  · have hβ_eq : β = 1 / 2 := by
      dsimp only [β]; split_ifs with h0 <;> [exact absurd h0 (lt_irrefl 0); rfl]
    have hη_eq : η = Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))) := by
      dsimp only [η]; split_ifs with h0 <;> [exact absurd h0 (lt_irrefl 0); rfl]
    obtain ⟨hη0', heval_eq⟩ := tuning_zero_grad_unbounded_eval ha hcd hTpos
    have hη_pos : 0 < η := hη_eq ▸ hη0'
    have hbase := ransome_main_fixed_effectiveH hN_zero hN hρ
      (by rw [hβ_eq]; norm_num) (by rw [hβ_eq]) hη_pos hT traj hf hf_obj hnoise hint
    have hΔ_le' : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) ≤ a / (η * (T : ℝ)) := by
      rw [show (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) =
        ((∫ ω, f (traj.x 0 ω) ∂P - fStar) / ρ) / (η * (T : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hΔ_le hρ.le)
        (mul_nonneg hη_pos.le hTpos.le)
    rw [Real.zero_rpow (div_pos hK hD₀).ne', mul_zero, zero_mul, zero_add]
    have heval' : a / (η * (T : ℝ)) + c * η * β ^ (-K) + d * η =
        2 * Real.sqrt (a * ((2 : ℝ) ^ K * c + d) / (T : ℝ)) := by rw [hβ_eq, hη_eq]; exact heval_eq
    dsimp only [A, K, c, d] at hbase heval' hQ_env ⊢
    simp only [mul_zero, zero_mul, add_zero] at hbase; linarith [hbase, hΔ_le', heval', hQ_env]
  · have hβ_eq : β = tuningBeta A K a b c (T : ℝ) := by
      dsimp only [β]; split_ifs with h0 <;> [rfl; exact absurd hσg_pos h0]
    have hη_eq : η = tuningEtaUnbounded A K a b c d (T : ℝ) := by
      dsimp only [η]; split_ifs with h0 <;> [rfl; exact absurd hσg_pos h0]
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    obtain ⟨hβ_pos, hβ_le, hη_pos, heval⟩ :=
      tuning_unbounded_eval hA hK ha hb_pos hc hd hTpos
    rw [← hβ_eq] at hβ_pos hβ_le heval; rw [← hη_eq] at hη_pos heval
    have hbase := ransome_main_fixed_effectiveH hN_zero hN hρ hβ_pos hβ_le hη_pos hT
      traj hf hf_obj hnoise hint
    have hΔ_le' : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) ≤ a / (η * (T : ℝ)) := by
      rw [show (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) =
        ((∫ ω, f (traj.x 0 ω) ∂P - fStar) / ρ) / (η * (T : ℝ)) by ring]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hΔ_le hρ.le)
        (mul_nonneg hη_pos.le hTpos.le)
    have hS_env := tuning_S_scale_le (c₁ := 16) (c₂ := 80) hA hK hκ0 ha.le hσg_pos.le
      (mul_nonneg hρ.le hh_pos.le) (by norm_num) (by norm_num) (by norm_num)
    have hS_id : a ^ (A / D₀) * (ρ * h) ^ (A / D₀) = (Δ₀ * h) ^ r := by
      rw [← Real.mul_rpow ha.le (mul_nonneg hρ.le hh_pos.le)]
      congr 1; dsimp [a]; field_simp [hρ.ne']
    have hS_T : 3 * ((a ^ A * b ^ K * c ^ A) ^ (1 / D₀) * (T : ℝ) ^ (-r)) ≤
        240 * κ ^ ((A + K) / D₀) * (Δ₀ * h) ^ r * σg ^ (K / D₀) * (T : ℝ) ^ (-r) := by
      dsimp only [D₀, r, b, c] at hS_env hS_id ⊢
      have h1 : (a ^ A * (16 * κ * σg) ^ K * (80 * κ * (ρ * h)) ^ A) ^ (1 / (2 * A + K)) ≤
          80 * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ (A / (2 * A + K)) *
            σg ^ (K / (2 * A + K)) :=
        calc (a ^ A * (16 * κ * σg) ^ K * (80 * κ * (ρ * h)) ^ A) ^ (1 / (2 * A + K))
            ≤ 80 * κ ^ ((A + K) / (2 * A + K)) * a ^ (A / (2 * A + K)) *
                σg ^ (K / (2 * A + K)) * (ρ * h) ^ (A / (2 * A + K)) := hS_env
          _ = 80 * κ ^ ((A + K) / (2 * A + K)) *
                (a ^ (A / (2 * A + K)) * (ρ * h) ^ (A / (2 * A + K))) *
                σg ^ (K / (2 * A + K)) := by ring
          _ = 80 * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ (A / (2 * A + K)) *
                σg ^ (K / (2 * A + K)) := by rw [hS_id]
      rw [show 80 * κ * ρ * h = 80 * κ * (ρ * h) by ring]
      have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTpos.le (-(A / (2 * A + K))))
      linarith
    dsimp only [A, K, D₀, r, b, c, d] at hbase heval hQ_env hS_T ⊢
    linarith [hbase, hΔ_le', heval, hQ_env, hS_T]

/-- **Main-Text Unconstrained Convergence**:
unifying `0 < σg` and `σg = 0`, establishes the 3-term finite-horizon rate with outer factor `κ`
and effective Hessian scale `h = effectiveHessH κ L₀ σh`. -/
theorem ransome_main_convergence
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σg σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσg : 0 ≤ σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hp1 : 1 < p) (hq1 : 1 < q) (hT : 1 ≤ T)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀ / ρ; let b := 16 * κ * σg
    let c := 80 * κ * ρ * h; let d := ρ * L₀
    let β := if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η := if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) β),
      HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) β traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        240 * κ * (Δ₀ * h) ^ r * σg ^ (K / D₀) * (T : ℝ) ^ (-r) +
          26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) +
          2 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) *
            min 1 (1 / (β * (T : ℝ))) := by
  intro h A K D₀ r a b c d β η traj hnoise hΔ_le hint
  have hsharp := ransome_main_convergence_sharp hN_zero hN hρ hΔ₀ hσg hσh hLh hp1 hq1 hT
    hf hf_obj traj hnoise hΔ_le hint
  have hA : 0 < A := div_pos (sub_pos.2 hp1) (zero_lt_one.trans hp1)
  have hK : 0 < K := one_div_pos.2 (zero_lt_one.trans hq1)
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hh0 : 0 ≤ h := by
    dsimp [h]; rw [effectiveHessH_def]; have := zero_le_one.trans hN.one_le; have :=
      hf.1; positivity
  have hκ_exp : κ ^ ((A + K) / D₀) ≤ κ := by
    conv_rhs => rw [← Real.rpow_one κ]
    exact Real.rpow_le_rpow_of_exponent_le hN.one_le ((div_le_one hD₀).2 (by dsimp [D₀]; linarith))
  have hrhs : 0 ≤ (Δ₀ * h) ^ r * σg ^ (K / D₀) * (T : ℝ) ^ (-r) := by have := hΔ₀.le; positivity
  nlinarith [mul_le_mul_of_nonneg_left hκ_exp (by norm_num : (0 : ℝ) ≤ 240)]

/-- **Main-Text Unconstrained Convergence (Zero Gradient Noise `σg = 0`)**:
when `σg = 0`, setting `β = 1 / 2` and `η = √(a / ((2^K c + d) T))` yields the `O(T^{-1/2})` rate
plus `2 κ e₀ min(1, 2 / T)`. -/
theorem ransome_main_convergence_zero_grad_noise
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σh : ℝ} {T : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh) (hq1 : 1 < q) (hT : 1 ≤ T)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let K := 1 / q
    let a := Δ₀ / ρ; let c := 80 * κ * ρ * h; let d := ρ * L₀
    let η := Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∀ (traj : RanSomeTrajectory P ℱ N ρ (fun _ ↦ η) (1 / 2)),
      HasAffineHeavyTailedNoise P ℱ N f p q 0 0 σh 0 1
        traj.s traj.x traj.d traj.gBar traj.hBar →
      ∫ ω, f (traj.x 0 ω) ∂P - fStar ≤ Δ₀ →
      RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η) (1 / 2) traj f p q →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P ≤
        26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) +
          2 * κ * (∫ ω, ‖traj.m 0 ω - gradient f (traj.x 0 ω)‖ ∂P) * min 1 (2 / (T : ℝ)) := by
  intro h K a c d η traj hnoise hΔ_le hint
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hh_pos : 0 < h := by
    dsimp [h]; rw [effectiveHessH_def]
    rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hf.1]]
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; have := hf.1; positivity
  have hcd : 0 < (2 : ℝ) ^ K * c + d :=
    add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd
  obtain ⟨hη_pos, heval⟩ := tuning_zero_grad_unbounded_eval ha hcd hTpos
  have hbase := ransome_main_fixed_effectiveH hN_zero hN hρ (by norm_num) le_rfl hη_pos hT
    traj hf hf_obj hnoise hint
  have hΔ_le' : (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) ≤ a / (η * (T : ℝ)) := by
    rw [show (∫ ω, f (traj.x 0 ω) ∂P - fStar) / (ρ * η * (T : ℝ)) =
      ((∫ ω, f (traj.x 0 ω) ∂P - fStar) / ρ) / (η * (T : ℝ)) by ring]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hΔ_le hρ.le)
      (mul_nonneg hη_pos.le hTpos.le)
  have hQ_env := ransome_Q_env_pc hκ0 hρ hΔ₀.le hf.1 hσh hq1 hT (T := T)
  dsimp only [h, K, a, c, d, η] at hbase heval hQ_env ⊢
  rw [mul_zero, zero_mul, add_zero, show 1 / ((1 / 2 : ℝ) * (T : ℝ)) = 2 / (T : ℝ) by ring] at hbase
  linarith [hbase, hΔ_le', heval, hQ_env]

/-- Uniform probability mass function on `Fin T` for `1 ≤ T`. -/
def uniformFinPMF (T : ℕ) (hT : 1 ≤ T) : PMF (Fin T) :=
  PMF.ofFintype (fun _ : Fin T ↦ ((T : ENNReal)⁻¹)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top T)])

/-- Evaluation of the uniform probability mass function on `Fin T`. -/
@[simp] theorem uniformFinPMF_apply (T : ℕ) (hT : 1 ≤ T) (i : Fin T) :
    uniformFinPMF T hT i = (T : ENNReal)⁻¹ :=
  PMF.ofFintype_apply _ i

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Random-Output Expectation Identity**:
for `x_R` sampled uniformly from `{0, ..., T - 1}` independently of `P`, the product expectation
`E_{ω, R} ‖∇f(x_R(ω))‖_*` equals the uniform horizon average `(1 / T) ∑_{t < T} E ‖∇f(x_t)‖_*`. -/
theorem ransome_main_random_output_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    {ρ β : ℝ} {η : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (traj : RanSomeTrajectory P ℱ N ρ η β) (f : E → ℝ)
    (hInt : ∀ t < T, Integrable (fun ω ↦ dualNorm N (gradient f (traj.x t ω))) P) :
    ∫ rω : Ω × Fin T, dualNorm N (gradient f (traj.x rω.2.1 rω.1))
        ∂(P.prod (uniformFinPMF T hT).toMeasure) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P := by
  let ν : Measure (Fin T) := (uniformFinPMF T hT).toMeasure
  let φ : Ω × Fin T → ℝ := fun rω ↦ dualNorm N (gradient f (traj.x rω.2.1 rω.1))
  have hφ_eq : φ = ∑ i : Fin T, Set.indicator {rω : Ω × Fin T | rω.2 = i}
      (fun rω ↦ dualNorm N (gradient f (traj.x i.1 rω.1))) := by
    ext ⟨ω, j⟩; simp only [φ, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij)
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp only [↓reduceIte]
  have hφ_asm : AEStronglyMeasurable φ (P.prod ν) := by
    rw [hφ_eq]; refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    exact ((hInt i.1 i.2).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).indicator (measurable_snd (measurableSet_singleton i))
  have hφ_int : Integrable φ (P.prod ν) := by
    rw [integrable_prod_iff hφ_asm]
    refine ⟨Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
    have hnorm : (fun ω ↦ ∫ j : Fin T, ‖φ (ω, j)‖ ∂ν) =
        fun ω ↦ ∑ j : Fin T, (T : ℝ)⁻¹ * ‖dualNorm N (gradient f (traj.x j.1 ω))‖ := by
      ext ω; rw [PMF.integral_eq_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have hsum_int : Integrable (∑ j : Fin T, fun ω ↦
        (T : ℝ)⁻¹ * ‖dualNorm N (gradient f (traj.x j.1 ω))‖) P :=
      Finset.sum_induction (s := Finset.univ)
        (fun (j : Fin T) ω ↦ (T : ℝ)⁻¹ * ‖dualNorm N (gradient f (traj.x j.1 ω))‖)
        (fun g ↦ Integrable g P) (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _)
        fun j _ ↦ (hInt j.1 j.2).norm.const_mul _
    rw [hnorm]
    exact hsum_int.congr (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω Finset.univ _)
  rw [MeasureTheory.integral_prod_symm φ hφ_int, PMF.integral_eq_sum]
  calc ∑ j : Fin T, (uniformFinPMF T hT j).toReal • ∫ ω, dualNorm N (gradient f (traj.x j.1 ω)) ∂P
      = ∑ j : Fin T, (1 / (T : ℝ)) * ∫ ω, dualNorm N (gradient f (traj.x j.1 ω)) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div]
    _ = (1 / (T : ℝ)) * ∑ j : Fin T, ∫ ω, dualNorm N (gradient f (traj.x j.1 ω)) ∂P := by
          rw [← Finset.mul_sum]
    _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P := by
          rw [Fin.sum_univ_eq_sum_range (fun t ↦ ∫ ω, dualNorm N (gradient f (traj.x t ω)) ∂P)]

private lemma ransome_main_schedule_pos_pc
    {κ L₀ ρ Δ₀ p q σg σh : ℝ} {T : ℕ}
    (hκ1 : 1 ≤ κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀) (hL₀ : 0 ≤ L₀) (hσh : 0 ≤ σh)
    (hLh : 0 < L₀ ∨ 0 < σh) (hp1 : 1 < p) (hq1 : 1 < q) (hT : 1 ≤ T) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let a := Δ₀ / ρ; let b := 16 * κ * σg; let c := 80 * κ * ρ * h; let d := ρ * L₀
    0 < if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ))) := by
  intro h A K a b c d
  have hA : 0 < A := div_pos (sub_pos.2 hp1) (zero_lt_one.trans hp1)
  have hK : 0 < K := one_div_pos.2 (zero_lt_one.trans hq1)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have hh_pos : 0 < h := by
    dsimp [h]; rw [effectiveHessH_def]
    rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hL₀]]
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  split_ifs with hσg_pos
  · exact (tuning_unbounded_eval hA hK ha (by dsimp [b]; positivity) hc hd hTpos).2.2.1
  · exact Real.sqrt_pos.2 (div_pos ha (mul_pos (add_pos_of_pos_of_nonneg
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two K) hc) hd) hTpos))

/-- **Sample / Oracle Complexity of RanSOM-E (`\label{cor:oracle_complexity}`,
`eq:sample-complexity`)**:
with batched initial momentum of size `B_init` (`batched_init_momentum_error_le`) and tuned step
parameters `(η T, β T)`, there exist `B_init ≥ 1` and `T ≥ 1` achieving
`E_{ω, R} ‖∇f(x_R(ω))‖_* ≤ ε` within total complexity `B_init + 2 * T = O(...)`. -/
theorem ransome_oracle_complexity
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σg σh ε : ℝ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσg : 0 ≤ σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq1 : 1 < q) (hε : 0 < ε)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let K := 1 / q
    let D₀ := 2 * A + K; let r := A / D₀; let a := Δ₀ / ρ; let b := 16 * κ * σg
    let c := 80 * κ * ρ * h; let d := ρ * L₀
    let β : ℕ → ℝ := fun T ↦ if 0 < σg then tuningBeta A K a b c (T : ℝ) else (1 / 2 : ℝ)
    let η : ℕ → ℝ := fun T ↦ if 0 < σg then tuningEtaUnbounded A K a b c d (T : ℝ) else
      Real.sqrt (a / (((2 : ℝ) ^ K * c + d) * (T : ℝ)))
    ∀ (traj : ∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
        RanSomeTrajectory P ℱ N ρ (fun _ ↦ η T) (β T)),
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
          (traj B_init T hB hT).s (traj B_init T hB hT).x (traj B_init T hB hT).d
          (traj B_init T hB hT).gBar (traj B_init T hB hT).hBar) →
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        ∫ ω, f ((traj B_init T hB hT).x 0 ω) ∂P - fStar ≤ Δ₀) →
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η T) (β T) (traj B_init T hB hT) f p q) →
      (∀ B_init T (hB : 1 ≤ B_init) (hT : 1 ≤ T), ∃ (𝒢 : Filtration ℕ mΩ) (ζ : ℕ → Ω → E),
        (∀ ω, (traj B_init T hB hT).m 0 ω - gradient f ((traj B_init T hB hT).x 0 ω) =
          (1 / (B_init : ℝ)) • ∑ i ∈ Finset.range B_init, ζ i ω) ∧
        IsMartingaleDifference
          (fun i ω ↦ if i < B_init then (1 / (B_init : ℝ)) • ζ i ω else 0) 𝒢 P ∧
        (∀ i < B_init, Integrable (fun ω ↦ ‖ζ i ω‖ ^ p) P) ∧
        (∀ i < B_init, ∫ ω, ‖ζ i ω‖ ^ p ∂P ≤ σg ^ p)) →
      ∃ B_init T : ℕ, ∃ (hB : 1 ≤ B_init) (hT : 1 ≤ T),
        ∫ rω : Ω × Fin T, dualNorm N (gradient f ((traj B_init T hB hT).x rω.2.1 rω.1))
            ∂(P.prod (uniformFinPMF T hT).toMeasure) ≤ ε ∧
          (B_init : ℝ) + (T : ℝ) ≤
            (2 + (3 * 2 * 2 ^ (1 / p)) ^ (1 / A) + (3 * 26) ^ 2 + (3 * 240) ^ (1 / r)) *
              (1 + (κ * σg / ε) ^ (p / (p - 1)) +
                Δ₀ * (L₀ + κ * h) / ε ^ 2 * (1 + (κ * σg / ε) ^ (p / (q * (p - 1))))) := by
  intro h A K D₀ r a b c d β η traj hnoise hΔ_le hint hbatch
  set e₀ : ℕ → ℕ → ℝ := fun B_init T ↦ if hBT : 1 ≤ B_init ∧ 1 ≤ T then
    ∫ ω, ‖(traj B_init T hBT.1 hBT.2).m 0 ω -
      gradient f ((traj B_init T hBT.1 hBT.2).x 0 ω)‖ ∂P else 0
  set G : ℕ → ℕ → ℝ := fun B_init T ↦ if hBT : 1 ≤ B_init ∧ 1 ≤ T then
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f ((traj B_init T hBT.1 hBT.2).x t ω)) ∂P else 0
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hh0 : 0 ≤ h := by
    dsimp [h]; rw [effectiveHessH_def]; have := hN.one_le; have := hf.1; positivity
  have hLh_pos : 0 < L₀ + κ * h := by
    rcases hLh with h1 | h2
    · linarith [mul_nonneg hκ0.le hh0]
    · have : 0 < h := by dsimp [h]; rw [effectiveHessH_def]; linarith [mul_nonneg hκ0.le hf.1]
      linarith [mul_pos hκ0 this, hf.1]
  have he₀_bd : ∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
      e₀ B_init T ≤ 2 ^ (1 / p) * σg * (B_init : ℝ) ^ (-A) := by
    intro B_init T hB hT
    rcases hbatch B_init T hB hT with ⟨𝒢, ζ, hm0, hmd, hζ_int, hζ_mom⟩
    have hbat := batched_init_momentum_error_le hp1 hp2 hσg le_rfl le_rfl hB hm0 hmd hζ_int
      (fun i hi ↦ (hζ_mom i hi).trans_eq (by rw [Real.zero_rpow hp0.ne', zero_mul, add_zero]))
    rw [zero_mul, add_zero] at hbat
    have h2p : (2 : ℝ) ^ (2 / p - 1) ≤ 2 ^ (1 / p) := Real.rpow_le_rpow_of_exponent_le one_le_two
      (by rw [show (2 : ℝ) / p = 2 * (1 / p) by ring]; linarith [(div_le_one hp0).2 hp1.le])
    have hBpos : (0 : ℝ) < (B_init : ℝ) := Nat.cast_pos.2 (by omega)
    have hBexp : (B_init : ℝ) ^ (-A) = ((B_init : ℝ) ^ (1 - 1 / p))⁻¹ := by
      rw [Real.rpow_neg hBpos.le, show A = 1 - 1 / p by dsimp [A]; field_simp [hp0.ne']]
    rw [show e₀ B_init T = ∫ ω, ‖(traj B_init T hB hT).m 0 ω -
        gradient f ((traj B_init T hB hT).x 0 ω)‖ ∂P by
        dsimp only [e₀]; split_ifs with hBT <;> [rfl; exact absurd ⟨hB, hT⟩ hBT]]
    refine hbat.trans ?_; rw [div_eq_mul_inv, hBexp, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2p hσg)
      (inv_nonneg.2 (Real.rpow_nonneg hBpos.le _))
  have hG_bd : ∀ B_init T : ℕ, 1 ≤ B_init → 1 ≤ T →
      G B_init T ≤ 240 * κ ^ ((A + K) / (2 * A + K)) * (Δ₀ * h) ^ r * σg ^ (K / (2 * A + K)) *
        (T : ℝ) ^ (-r) + 26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (T : ℝ)) + 2 * κ * e₀ B_init T := by
    intro B_init T hB hT
    have hsharp := ransome_main_convergence_sharp hN_zero hN hρ hΔ₀ hσg hσh hLh hp1 hq1 hT
      hf hf_obj (traj B_init T hB hT) (hnoise B_init T hB hT) (hΔ_le B_init T hB hT)
      (hint B_init T hB hT)
    have he0_eq : e₀ B_init T = ∫ ω, ‖(traj B_init T hB hT).m 0 ω -
        gradient f ((traj B_init T hB hT).x 0 ω)‖ ∂P := by
      dsimp only [e₀]; split_ifs with hBT <;> [rfl; exact absurd ⟨hB, hT⟩ hBT]
    have h3 : 2 * κ * (∫ ω, ‖(traj B_init T hB hT).m 0 ω -
        gradient f ((traj B_init T hB hT).x 0 ω)‖ ∂P) * min 1 (1 / (β T * (T : ℝ))) ≤
        2 * κ * e₀ B_init T := by
      rw [he0_eq]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ norm_nonneg _)) (min_le_left _ _)
    rw [show G B_init T = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, dualNorm N (gradient f ((traj B_init T hB hT).x t ω)) ∂P by
        dsimp only [G]; split_ifs with hBT <;> [rfl; exact absurd ⟨hB, hT⟩ hBT]]
    dsimp only [D₀, r, h] at h3 ⊢; exact hsharp.trans (add_le_add le_rfl h3)
  obtain ⟨B_init, T, hB, hT, hG_le, hcomp⟩ := oracle_complexity_bound hp1 hq1 hε hN.one_le hΔ₀
    hf.1 hσg hh0 hLh_pos (by norm_num) (by norm_num) (by norm_num) he₀_bd hG_bd
  have hη_pos := ransome_main_schedule_pos_pc hN.one_le hρ hΔ₀ hf.1 hσh hLh hp1 hq1 hT (σg := σg)
  have hInt : ∀ t < T,
      Integrable (fun ω ↦ dualNorm N (gradient f ((traj B_init T hB hT).x t ω))) P :=
    fun t _ ↦ (ransome_pointwise_integrable hN_zero hN hp1 hq1 (fun _ ↦ hη_pos)
      (fun _ ↦ by simp only [zero_mul, mul_zero]; norm_num)
      (traj B_init T hB hT) ((hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf)
      (hint B_init T hB hT) (Or.inl rfl) t).2.1
  refine ⟨B_init, T, hB, hT, ?_, hcomp⟩
  rw [ransome_main_random_output_eq hT (traj B_init T hB hT) f hInt,
    ← show G B_init T = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, dualNorm N (gradient f ((traj B_init T hB hT).x t ω)) ∂P by
      dsimp only [G]; split_ifs with hBT <;> [rfl; exact absurd ⟨hB, hT⟩ hBT]]
  exact hG_le

end RansomeMainConvergence

/-! ### Unknown-horizon doubling restarts -/

section RansomeRestartConvergence

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Unknown-Horizon Doubling Restarts**:
running RanSOM-E across exponentially growing epochs `T_k = 2^k T₀` from `x₀` with fresh initial
momentum batches of size `B_init` and returning the uniform random iterate `x_R^(K)` of the last
completed epoch `K` within budget `T ≥ T₀` satisfies `T_K > T / 4`,
`E‖∇f(x_R^(K))‖_* ≤ restartPhi ... T_K ≤ 4 * restartPhi ... T`, and at most
`(K + 2) * B_init ≤ (logb 2 (T / T₀) + 2) * B_init` initial gradient queries. -/
theorem ransome_restart_convergence
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    (hN_zero : ∀ z : E, N z = 0 → z = 0) {κ fStar L₀ ρ Δ₀ p q σg σh e₀ : ℝ} {T₀ T B_init : ℕ}
    (hN : HasNormCompatibility N κ) (hρ : 0 < ρ) (hΔ₀ : 0 < Δ₀)
    (hσg : 0 ≤ σg) (hσh : 0 ≤ σh) (hLh : 0 < L₀ ∨ 0 < σh) (he₀ : 0 ≤ e₀)
    (hp1 : 1 < p) (hq1 : 1 < q) (hT₀ : 1 ≤ T₀) (hT : T₀ ≤ T)
    {f : E → ℝ} (hf : HasGlobalHessianBound N L₀ f) (hf_obj : IsWellDefinedObjective f fStar) :
    let h := effectiveHessH κ L₀ σh; let A := (p - 1) / p; let Kexp := 1 / q
    let D₀ := 2 * A + Kexp; let r := A / D₀; let θ := 1 - 1 / D₀
    let a := Δ₀ / ρ; let b := 16 * κ * σg; let c := 80 * κ * ρ * h; let d := ρ * L₀
    let cβ := if 0 < σg then (a * c / b ^ 2) ^ (1 / D₀) else 1
    let C₁ := 240 * κ * (Δ₀ * h) ^ r * σg ^ (Kexp / D₀)
    let C₂ := 26 * Real.sqrt (Δ₀ * (L₀ + κ * h))
    let C₄ := 2 * κ * e₀
    let β : ℕ → ℝ := fun k ↦
      if 0 < σg then tuningBeta A Kexp a b c (restartEpochLen T₀ k : ℝ) else (1 / 2 : ℝ)
    let η : ℕ → ℝ := fun k ↦
      if 0 < σg then tuningEtaUnbounded A Kexp a b c d (restartEpochLen T₀ k : ℝ) else
        Real.sqrt (a / (((2 : ℝ) ^ Kexp * c + d) * (restartEpochLen T₀ k : ℝ)))
    ∀ (traj : ∀ k : ℕ, RanSomeTrajectory P ℱ N ρ (fun _ ↦ η k) (β k)),
      (∀ k, HasAffineHeavyTailedNoise P ℱ N f p q σg 0 σh 0 1
        (traj k).s (traj k).x (traj k).d (traj k).gBar (traj k).hBar) →
      (∀ k, ∫ ω, f ((traj k).x 0 ω) ∂P - fStar ≤ Δ₀) →
      (∀ k, ∫ ω, ‖(traj k).m 0 ω - gradient f ((traj k).x 0 ω)‖ ∂P ≤ e₀) →
      (∀ k, RanSomeOracleIntegrable P ℱ N ρ (fun _ ↦ η k) (β k) (traj k) f p q) →
      ∃ K : ℕ, ∃ (hTK : 1 ≤ restartEpochLen T₀ K),
        restartCumSteps T₀ K ≤ T ∧ T < restartCumSteps T₀ (K + 1) ∧
        (T : ℝ) / 4 < (restartEpochLen T₀ K : ℝ) ∧
        ∫ rω : Ω × Fin (restartEpochLen T₀ K),
            dualNorm N (gradient f ((traj K).x rω.2.1 rω.1))
            ∂(P.prod (uniformFinPMF (restartEpochLen T₀ K) hTK).toMeasure) ≤
          restartPhi C₁ C₂ 0 C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ∧
        restartPhi C₁ C₂ 0 C₄ r θ cβ σg (restartEpochLen T₀ K : ℝ) ≤
          4 * restartPhi C₁ C₂ 0 C₄ r θ cβ σg (T : ℝ) ∧
        ((K + 2) * B_init : ℝ) ≤ (Real.logb 2 ((T : ℝ) / (T₀ : ℝ)) + 2) * (B_init : ℝ) := by
  intro h A Kexp D₀ r θ a b c d cβ C₁ C₂ C₄ β η traj hnoise hΔ_le he₀_bd hint
  obtain ⟨K, ⟨hK_le, hK_lt⟩, _⟩ := exists_last_completed_epoch hT₀ hT
  have hTK : 1 ≤ restartEpochLen T₀ K := by
    rw [restartEpochLen_def]; exact Nat.mul_pos (pow_pos zero_lt_two K) hT₀
  have hTK_pos : (0 : ℝ) < (restartEpochLen T₀ K : ℝ) := Nat.cast_pos.2 (by omega)
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := zero_lt_one.trans hq1
  have hA : 0 < A := div_pos (sub_pos.2 hp1) hp0; have hKexp : 0 < Kexp := one_div_pos.2 hq0
  have hD₀ : 0 < D₀ := by dsimp [D₀]; linarith
  have hκ0 : 0 < κ := zero_lt_one.trans_le hN.one_le
  have hh0 : 0 ≤ h := by
    dsimp [h]; rw [effectiveHessH_def]; have := hN.one_le; have := hf.1; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp [C₄]; positivity
  have hr0 : 0 ≤ r := div_nonneg hA.le hD₀.le
  have hr1 : r ≤ 1 := (div_le_one hD₀).2 (by dsimp [D₀]; linarith)
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith [one_div_nonneg.2 hD₀.le]
  have hcβ_pos : 0 < cβ := by
    dsimp [cβ]; split_ifs with hσg_pos
    · have ha : 0 < a := by dsimp [a]; positivity
      have hb : 0 < b := by dsimp [b]; positivity
      have hh_pos : 0 < h := by
        dsimp [h]; rw [effectiveHessH_def]
        rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hf.1]]
      have hc : 0 < c := by dsimp [c]; positivity
      exact Real.rpow_pos_of_pos (by positivity) _
    · exact zero_lt_one
  obtain ⟨h_gt, h_double, _, h_queries⟩ := restart_proposition (B_init := B_init) hT₀ hT
    hK_le hK_lt hC₁ hC₂ le_rfl hC₄ hr0 hr1 hθ1 hcβ_pos
  have hη_pos := ransome_main_schedule_pos_pc hN.one_le hρ hΔ₀ hf.1 hσh hLh hp1 hq1 hTK (σg := σg)
  have hInt : ∀ t < restartEpochLen T₀ K,
      Integrable (fun ω ↦ dualNorm N (gradient f ((traj K).x t ω))) P :=
    fun t _ ↦ (ransome_pointwise_integrable hN_zero hN hp1 hq1 (fun _ ↦ hη_pos)
      (fun _ ↦ by simp only [zero_mul, mul_zero]; norm_num)
      (traj K) ((hasGlobalHessianBound_iff_pointwise N L₀ f).1 hf) (hint K) (Or.inl rfl) t).2.1
  have hmain := ransome_main_convergence hN_zero hN hρ hΔ₀ hσg hσh hLh hp1 hq1 hTK
    hf hf_obj (traj K) (hnoise K) (hΔ_le K) (hint K)
  have hsqrt_eq : C₂ * (restartEpochLen T₀ K : ℝ) ^ (-(1 / 2 : ℝ)) =
      26 * Real.sqrt (Δ₀ * (L₀ + κ * h) / (restartEpochLen T₀ K : ℝ)) := by
    dsimp [C₂]; rw [Real.rpow_neg hTK_pos.le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (mul_nonneg hΔ₀.le (by have := hf.1; positivity)), div_eq_mul_inv, mul_assoc]
  have hpsi : min 1 (1 / (β K * (restartEpochLen T₀ K : ℝ))) ≤
      restartPsi θ cβ σg (restartEpochLen T₀ K : ℝ) := by
    rw [restartPsi_def]; dsimp only [β, cβ, θ]
    split_ifs with hσg_pos hθ_pos
    · have ha : 0 < a := by dsimp [a]; positivity
      have hb : 0 < b := by dsimp [b]; positivity
      have hh_pos : 0 < h := by
        dsimp [h]; rw [effectiveHessH_def]
        rcases hLh with h1 | h2 <;> [linarith [mul_pos hκ0 h1]; linarith [mul_nonneg hκ0.le hf.1]]
      have hc : 0 < c := by dsimp [c]; positivity
      rw [one_div_tuningBeta_mul_T_eq hA hKexp ha hb hc hTK_pos]
    · exact min_le_left _ _
    · rw [show 1 / ((1 / 2 : ℝ) * (restartEpochLen T₀ K : ℝ)) =
        2 * (restartEpochLen T₀ K : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; ring]
  have he_term : 2 * κ * (∫ ω, ‖(traj K).m 0 ω - gradient f ((traj K).x 0 ω)‖ ∂P) *
      min 1 (1 / (β K * (restartEpochLen T₀ K : ℝ))) ≤
      C₄ * restartPsi θ cβ σg (restartEpochLen T₀ K : ℝ) := by
    have hpsi_nn : 0 ≤ restartPsi θ cβ σg (restartEpochLen T₀ K : ℝ) := by
      exact le_trans (le_min zero_le_one (one_div_nonneg.2 (mul_nonneg (by
        dsimp [β]; split_ifs with hσg_pos
        · rw [tuningBeta_def, tuningZ_def]; exact le_min (by norm_num) (Real.rpow_nonneg (by
            have := hΔ₀.le; have := hf.1; positivity) _)
        · norm_num) hTK_pos.le))) hpsi
    have h1 := mul_le_mul_of_nonneg_left hpsi (mul_nonneg (by positivity : 0 ≤ 2 * κ)
      (integral_nonneg (μ := P) fun ω ↦
        norm_nonneg ((traj K).m 0 ω - gradient f ((traj K).x 0 ω))))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (he₀_bd K)
      (by positivity : 0 ≤ 2 * κ)) hpsi_nn
    dsimp only [C₄]; exact h1.trans h2
  refine ⟨K, hTK, hK_le, hK_lt, h_gt, ?_, h_double, h_queries⟩
  rw [ransome_main_random_output_eq hTK (traj K) f hInt, restartPhi_def, zero_mul, add_zero,
    hsqrt_eq]
  dsimp only [h, A, Kexp, D₀, r, C₁] at hmain he_term ⊢
  linarith [hmain, he_term]

end RansomeRestartConvergence

end Papers.arxiv_2602_06824
