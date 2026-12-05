module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.ConditionalMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stopped-Event Trajectory Telescoping and Anytime Noise Bounds

This module establishes the stopped-event trajectory telescoping inequality and the anytime
stochastic-noise and budget bounds for `arXiv:2604.06525` (`\label{eqn:intermedia-noise-e_k}`,
`\label{eqn:intermedia-noise-e_k-n}`, Section 4.2.2–4.3):

1. **Anytime algebraic helpers**: `zetaSeq_mul_one_add_inv_ge_one`,
   `stepsizeAnytime_le_nine_eighths`, `three_halves_rpow_le`, `anytime_rpow_le_div_gammaProd`,
   `inv_gammaProd_inv_nat_le`, `inv_gammaProd_mul_one_add_le`, and `sum_Icc_succ_rpow_sub_one_le`.
2. **Stopped-event trajectory telescoping**: `prop_main_trajectory_stopped`, evaluating
   `prop_main_trajectory_unrelaxed` at the stopping index `max { j ∈ Icc 1 K | ω ∈ A_full j }`.
3. **Repaired anytime stopped noise bound**: `anytime_noise_sum_bound_stopped_aux` and
   `anytime_noise_sum_bound_stopped`.
4. **Initial step and master budget bounds**: `initial_z1_U0_bound` and `anytime_budget_le_half`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Real Topology
open Set (indicator indicator_of_mem indicator_of_notMem)
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Anytime algebraic helpers -/

section AnytimeAlgebra

/-- For `β ≤ 1 / 8` and `2 ≤ k`, `1 ≤ ζ_k (1 + 1 / k)` under `γ_j = 1 / j`. -/
theorem zetaSeq_mul_one_add_inv_ge_one {β : ℝ} (hβ : β ≤ 1 / 8) {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ zetaSeq β (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [zetaSeq_def, show m + 2 - 1 = m + 1 from rfl]
  have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hm2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hd1 : (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
  rw [show (1 + ((m + 2 : ℕ) : ℝ)⁻¹ * (1 - β)) / (1 + ((m + 1 : ℕ) : ℝ)⁻¹) *
        (1 + ((m + 2 : ℕ) : ℝ)⁻¹) =
      (((m + 1 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) + 1 - β)) /
        (((m + 2 : ℕ) : ℝ) ^ 3) by field_simp [hm1.ne', hm2.ne', hd1.ne']; push_cast; ring,
    one_le_div (by positivity)]
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]

/-- For `0 < β < 1`, `0 < η₁`, and `2 ≤ k`, `η_k ≤ (9 / 8) * η_{k-1}` under `stepsizeAnytime`. -/
theorem stepsizeAnytime_le_nine_eighths {β η₁ : ℝ} {barL : ℕ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη₁ : 0 < η₁) {k : ℕ} (hk : 2 ≤ k) :
    stepsizeAnytime β η₁ barL k ≤ (9 / 8 : ℝ) * stepsizeAnytime β η₁ barL (k - 1) := by
  match k with
  | 2 =>
    rw [stepsizeAnytime_two, show (2 : ℕ) - 1 = 1 from rfl, stepsizeAnytime_one]
    exact (guardedMin_le_growth _ _ _).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith)) hη₁.le)
  | m + 3 =>
    rw [stepsizeAnytime_succ_succ_succ, show m + 3 - 1 = m + 2 from rfl]
    refine (guardedMin_le_growth _ _ _).trans (mul_le_mul_of_nonneg_right ?_
      (stepsizeAnytime_pos (barL := barL) hβ1 hη₁ (m + 2)).le)
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [sq_nonneg ((m : ℝ) - 1)]

/-- Numerical upper bound `(3 / 2 : ℝ) ^ β ≤ 106 / 100` for `β ≤ 1 / 8`. -/
theorem three_halves_rpow_le {β : ℝ} (hβ : β ≤ 1 / 8) : (3 / 2 : ℝ) ^ β ≤ 106 / 100 := by
  have h1 := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2) hβ
  have h2 := rpow_le_rpow (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ (106 / 100 : ℝ) ^ (8 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← rpow_mul (by norm_num)] at h2; norm_num at h2; exact h1.trans (h2.trans (by norm_num))

/-- Upper bound `((N + 2) / 2) ^ β ≤ (106 / 100) / Γ_{N+1}` for `0 < β ≤ 1 / 8` and `1 ≤ N`. -/
theorem anytime_rpow_le_div_gammaProd {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) {N : ℕ}
    (hN : 1 ≤ N) :
    (((N : ℝ) + 2) / 2) ^ β ≤
      (106 / 100 : ℝ) / gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (N + 1) := by
  have hβ1 : β < 1 := by linarith
  rw [le_div_iff₀ (gammaProd_pos (β := fun _ ↦ β) (γ := fun j ↦ (j : ℝ)⁻¹)
    (fun _ ↦ hβ1) (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (N + 1))]
  have hr := rpow_mul_gammaProd_inv_nat_le hβ0 hβ1 (k := N + 1) (by omega)
  rw [show (((N + 1 : ℕ) : ℝ) + 1) / 2 = ((N : ℝ) + 2) / 2 by push_cast; ring] at hr
  exact hr.trans (three_halves_rpow_le hβ)

/-- Upper bound `1 / Γ_k ≤ ((k + 1) / 2) ^ β` under `γ_j = 1 / j` for `0 < β < 1` and `1 ≤ k`. -/
theorem inv_gammaProd_inv_nat_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 / gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k ≤ (((k : ℝ) + 1) / 2) ^ β := by
  have hGk := gammaProd_pos (β := fun _ ↦ β) (γ := fun j ↦ (j : ℝ)⁻¹)
    (fun _ ↦ hβ1) (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) k
  have hlow := gammaProd_inv_nat_lower hβ0 hβ1 hk
  rw [show (2 / ((k : ℝ) + 1)) ^ β = ((((k : ℝ) + 1) / 2) ^ β)⁻¹ by
    rw [← inv_rpow (by positivity), inv_div]] at hlow
  have hp : 0 < (((k : ℝ) + 1) / 2) ^ β := by positivity
  rw [div_le_iff₀ hGk]
  exact (mul_inv_cancel₀ hp.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlow hp.le)

/-- Upper bound `1 / (Γ_k (1 + 1 / k)) ≤ (k + 1) ^ β / 2 ^ β` for `0 < β < 1` and `1 ≤ k`. -/
theorem inv_gammaProd_mul_one_add_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 / (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹)) ≤
      ((k : ℝ) + 1) ^ β / (2 : ℝ) ^ β := by
  have hGk := gammaProd_pos (β := fun _ ↦ β) (γ := fun j ↦ (j : ℝ)⁻¹)
    (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
  have h1le : (1 : ℝ) ≤ 1 + (k : ℝ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) k)]
  have hinv := inv_gammaProd_inv_nat_le hβ0 hβ1 hk
  rw [div_rpow (by positivity) (by norm_num)] at hinv
  exact (div_le_div_of_nonneg_left zero_le_one hGk (le_mul_of_one_le_right hGk.le h1le)).trans hinv

/-- Shifted series bound `∑_{k=2}^{K+1} (k + 1) ^ (β - 1) ≤ (K + 2) ^ β / β`. -/
theorem sum_Icc_succ_rpow_sub_one_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (K : ℕ) :
    ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) ≤ ((K + 2 : ℕ) : ℝ) ^ β / β := by
  rw [show ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) = ∑ j ∈ Icc 3 (K + 2), (j : ℝ) ^ (β - 1) by
    exact sum_nbij (· + 1) (fun _ hk ↦ by simp only [mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.succ_injective h)
      (fun j hj ↦ ⟨j - 1, mem_Icc.mpr ⟨by simp only [mem_coe, mem_Icc] at hj; omega,
        by simp only [mem_coe, mem_Icc] at hj; omega⟩,
        by dsimp; simp only [mem_coe, mem_Icc] at hj; omega⟩) (fun _ _ ↦ by push_cast; rfl)]
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega))
    fun _ _ _ ↦ by positivity).trans (sum_Icc_rpow_sub_one_le hβ0 hβ1 (K + 2))

end AnytimeAlgebra

/-! ### 2. Stopped-event trajectory telescoping -/

section StoppedTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Stopped-event trajectory telescoping inequality** (unified engine for Theorems 2 and 3):
evaluating `prop_main_trajectory_unrelaxed` at the stopping index
`max { j ∈ Icc 1 K | ω ∈ A_full j }` telescopes all nonnegative potentials onto `A_full K`. -/
theorem prop_main_trajectory_stopped [CompleteSpace E] {Ω : Type*} {X : Set E} {f h : E → ℝ}
    {gradF : E → E} (hX_conv : Convex ℝ X) (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h)
    (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x) {A_full : ℕ → Set Ω}
    (hA_dec : ∀ k, A_full (k + 1) ⊆ A_full k) {x y z g gBarPrev gBarCurr : ℕ → Ω → E}
    {tRem Ltilde Lpop η a : ℕ → Ω → ℝ} {n : ℕ → Ω → ℕ} {τ γ : ℕ → ℝ} {β lam : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hγ : ∀ j, 0 ≤ γ j)
    (hτ : ∀ k ∈ Icc 1 K, 0 < τ k) (ω : Ω) (hη_pos : ∀ k ∈ Icc 1 (K + 1), 0 < η k ω)
    (ha_pos : 0 < a 0 ω) (ha_mono : Monotone (fun k ↦ a k ω)) (hn_pos : ∀ k ∈ Icc 1 K, 1 ≤ n k ω)
    (hx0 : x 0 ω ∈ X) (hy0 : y 0 ω = x 0 ω) (hy1 : y 1 ω = y 0 ω)
    (hz_mem : ∀ k ∈ Icc 1 (K + 1), z k ω ∈ X)
    (hx_rec : ∀ k ∈ Icc 1 K, x k ω = (τ k / (1 + τ k)) • x (k - 1) ω + (1 / (1 + τ k)) • z k ω)
    (hy_rec : ∀ k ∈ Icc 2 (K + 1), y k ω = (1 - β) • y (k - 1) ω + β • z k ω)
    (hz_opt : ∀ k ∈ Icc 1 (K + 1), ∀ w ∈ X, h (z k ω) - h w ≤
      ⟪g k ω + (η k ω)⁻¹ • (z k ω - y (k - 1) ω) + (γ k / η k ω) • (z k ω - y 0 ω), w - z k ω⟫)
    (ht_nn : ∀ k ∈ Icc 1 K, 0 ≤ tRem k ω)
    (ht_zero : ∀ k ∈ Icc 1 K, tRem k ω = 0 → gBarCurr k ω - gBarPrev k ω = 0)
    (hLtilde : ∀ k ∈ Icc 1 K, Ltilde k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 = 2 * tRem k ω)
    (hLpop : ∀ k ∈ Icc 1 K, Lpop k ω * ‖x k ω - x (k - 1) ω‖ ^ 2 =
      2 * (f (x (k - 1) ω) - f (x k ω) - ⟪gradF (x k ω), x (k - 1) ω - x k ω⟫))
    (hη_smooth : ∀ k ∈ Icc 2 (K + 1),
      η k ω * empLocalSmooth (gBarCurr (k - 1) ω - gBarPrev (k - 1) ω) (tRem (k - 1) ω) ≤
        zetaSeq β γ k * τ (k - 1) / 8)
    (hη_tel : ∀ k ∈ Icc 2 K,
      η (k + 1) ω * τ k / (gammaProd (fun _ ↦ β) γ (k + 1) * (1 + γ (k + 1))) ≤
        η k ω * (τ (k - 1) + 1) / (gammaProd (fun _ ↦ β) γ k * (1 + γ k)))
    (hη_2 : η 2 ω ≤ 2 * (1 - β) * η 1 ω)
    (hη_growth : ∀ k ∈ Icc 3 (K + 1), η k ω ≤ 2 * (1 - β) ^ 2 * η (k - 1) ω)
    (hη_γ : ∀ k ∈ Icc 2 (K + 1), η k ω * γ (k - 1) ≤ 2 * γ k * η (k - 1) ω)
    {xStar s₀ : E} (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) (x 0 ω)) :
    let Γ := gammaProd (fun _ ↦ β) γ; let Ψ := compositeObj f h
    let Δ := fun k ω' ↦ gradNoiseSq (g k ω' - gradF (x (k - 1) ω'))
      (g (k - 1) ω' - gradF (x (k - 2) ω')) (gBarCurr (k - 1) ω' - gradF (x (k - 1) ω'))
      (gBarPrev (k - 1) ω' - gradF (x (k - 2) ω'))
    (A_full K).indicator (fun ω' ↦ η (K + 1) ω' * β * (τ K + 1) * (Ψ (x K ω') - Ψ xStar) /
        (a (K + 1) ω' * (1 + γ (K + 1)) * Γ (K + 1)) +
      ‖y (K + 1) ω' - xStar‖ ^ 2 / (2 * a K ω' * Γ (K + 1))) ω ≤
    (A_full 0).indicator (fun ω' ↦ β * η 2 ω' * τ 1 * (Ψ (x 0 ω') - Ψ xStar) /
        (a 0 ω' * (1 + γ 2) * Γ 2) + ‖xStar - y 0 ω'‖ ^ 2 / a 0 ω' +
      η 1 ω' ^ 2 * ‖g 1 ω' + s₀‖ ^ 2 / (a 0 ω' * (1 + γ 1) ^ 3) +
      η 1 ω' * (⟪g 1 ω', xStar - x 0 ω'⟫ + h xStar - h (x 0 ω')) / (a 0 ω' * (1 + γ 1) ^ 2)) ω +
    ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (fun ω' ↦
      β * γ k * ‖y 0 ω' - xStar‖ ^ 2 / (2 * a (k - 1) ω' * Γ k * (1 + γ k)) +
      β * η k ω' * ⟪g k ω' - gradF (x (k - 1) ω'), xStar - z (k - 1) ω'⟫ /
        (a (k - 1) ω' * Γ k * (1 + γ k)) +
      16 * β * η k ω' ^ 2 * Δ k ω' / (a (k - 1) ω' * zetaSeq β γ k * Γ k * (1 + γ k)) +
      (1 / (Γ k * (1 + γ k))) *
        (9 * (n (k - 1) ω' : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) ω' - Lpop (k - 1) ω') ^ 2 /
          (a (k - 1) ω' * τ (k - 1) ^ 2) +
          η k ω' ^ 2 * a (k - 2) ω' / (36 * lam * (n (k - 1) ω' : ℝ))) *
        (‖z (k - 1) ω' - xStar‖ ^ 2 / a (k - 2) ω' +
          ‖xStar - x (k - 2) ω'‖ ^ 2 / a (k - 3) ω')) ω := by
  intro Γ Ψ Δ; have hA_anti : Antitone A_full := antitone_nat_of_succ_le hA_dec
  by_cases h0 : ω ∉ A_full 0
  · have hn : ∀ j, ω ∉ A_full j := fun j hm ↦ h0 (hA_anti (Nat.zero_le j) hm)
    simp [indicator_of_notMem (hn _)]
  push Not at h0
  by_cases h1 : ω ∉ A_full 1
  · have hn : ∀ j, 1 ≤ j → ω ∉ A_full j := fun j hj hm ↦ h1 (hA_anti hj hm)
    rw [indicator_of_notMem (hn K hK), indicator_of_mem h0, sum_eq_zero fun k hk ↦
      indicator_of_notMem (hn (k - 1) (by have := (mem_Icc.mp hk).1; omega)) _, add_zero]
    have hopt1 := hz_opt 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩) xStar hxStar.1
    rw [Nat.sub_self, hy0] at hopt1
    have hpr1 := initial_prox_step_bound (hη_pos 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (hγ 1) ha_pos hx0 (hz_mem 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) hs₀ hopt1
    have hG2 := gammaProd_pos (fun _ ↦ hβ1) hγ 2
    have h1γ1 : 0 < 1 + γ 1 := by linarith [hγ 1]
    have h1γ2 : 0 < 1 + γ 2 := by linarith [hγ 2]
    have hΨ0 : 0 ≤ β * η 2 ω * τ 1 * (Ψ (x 0 ω) - Ψ xStar) / (a 0 ω * (1 + γ 2) * Γ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le
        (hη_pos 2 (mem_Icc.mpr ⟨by omega, by omega⟩)).le) (hτ 1 (mem_Icc.mpr ⟨le_rfl, hK⟩)).le)
        (sub_nonneg.mpr (hxStar.2 (x 0 ω) hx0))) (by positivity)
    have hx0_le : ‖x 0 ω - xStar‖ ^ 2 / (2 * a 0 ω * (1 + γ 1)) ≤ ‖xStar - y 0 ω‖ ^ 2 / a 0 ω := by
      rw [← hy0, norm_sub_rev (y 0 ω) xStar]
      exact div_le_div_of_nonneg_left (sq_nonneg _) ha_pos (by nlinarith [hγ 1])
    linarith [show 0 ≤ ‖z 1 ω - x 0 ω‖ ^ 2 / (4 * a 0 ω * (1 + γ 1)) by positivity]
  push Not at h1; classical
  let S := (Icc 1 K).filter (fun j ↦ ω ∈ A_full j)
  have hS : S.Nonempty := ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hK⟩, h1⟩⟩
  let M := S.max' hS; have hMm := max'_mem S hS
  have hM1 : 1 ≤ M := (mem_Icc.mp (mem_filter.mp hMm).1).1
  have hMK : M ≤ K := (mem_Icc.mp (mem_filter.mp hMm).1).2
  have hmem : ∀ j ∈ Icc 1 K, ω ∈ A_full j ↔ j ≤ M := fun j hj ↦
    ⟨fun hA ↦ le_max' S j (mem_filter.mpr ⟨hj, hA⟩), fun hle ↦ hA_anti hle (mem_filter.mp hMm).2⟩
  have hs := Icc_subset_Icc_right (a := 1) hMK
  have hs1 := Icc_subset_Icc_right (a := 1) (by omega : M + 1 ≤ K + 1)
  have hs2 := Icc_subset_Icc_right (a := 2) (by omega : M + 1 ≤ K + 1)
  have htr := prop_main_trajectory_unrelaxed hX_conv hf_conv hh_conv hgradF
    (x := fun k ↦ x k ω) (y := fun k ↦ y k ω) (z := fun k ↦ z k ω) (g := fun k ↦ g k ω)
    (gBarPrev := fun k ↦ gBarPrev k ω) (gBarCurr := fun k ↦ gBarCurr k ω)
    (tRem := fun k ↦ tRem k ω) (Ltilde := fun k ↦ Ltilde k ω) (Lpop := fun k ↦ Lpop k ω)
    (η := fun k ↦ η k ω) (τ := τ) (γ := γ) (a := fun k ↦ a k ω) (n := fun k ↦ n k ω)
    (β := β) (lam := lam) hM1 hβ0 hβ1 hlam hγ
    (fun k hk ↦ hτ k (hs hk)) (fun k hk ↦ hη_pos k (hs1 hk)) ha_pos ha_mono
    (fun k hk ↦ hn_pos k (hs hk)) hx0 hy0 hy1 (fun k hk ↦ hz_mem k (hs1 hk))
    (fun k hk ↦ hx_rec k (hs hk)) (fun k hk ↦ hy_rec k (hs2 hk)) (fun k hk ↦ hz_opt k (hs1 hk))
    (fun k hk ↦ ht_nn k (hs hk)) (fun k hk ↦ ht_zero k (hs hk)) (fun k hk ↦ hLtilde k (hs hk))
    (fun k hk ↦ hLpop k (hs hk)) (fun k hk ↦ hη_smooth k (hs2 hk))
    (fun k hk ↦ hη_tel k (Icc_subset_Icc_right hMK hk)) hη_2
    (fun k hk ↦ hη_growth k (Icc_subset_Icc_right (by omega) hk))
    (fun k hk ↦ hη_γ k (hs2 hk)) hxStar hs₀
  dsimp only at htr
  have ha_p : ∀ k, 0 < a k ω := fun k ↦ lt_of_lt_of_le ha_pos (ha_mono (Nat.zero_le k))
  have hxm := iterate_x_mem hX_conv hτ hx0
    (fun k hk ↦ hz_mem k (Icc_subset_Icc_right (Nat.le_succ K) hk)) hx_rec
  have hsum_eq : ∀ (R : ℕ → Ω → ℝ),
      ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (R k) ω = ∑ k ∈ Icc 2 (M + 1), R k ω :=
    fun R ↦ by
      rw [← sum_subset hs2]
      · exact sum_congr rfl fun k hk ↦ indicator_of_mem ((hmem (k - 1) (mem_Icc.mpr
          ⟨by have := (mem_Icc.mp hk).1; omega, by have := (mem_Icc.mp hk).2; omega⟩)).mpr
          (by have := (mem_Icc.mp hk).2; omega)) _
      · intro k hk hnot; rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
        exact indicator_of_notMem (mt (hmem (k - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)).mp
          fun hle ↦ hnot (mem_Icc.mpr ⟨hk1, by omega⟩)) _
  have hanc : ‖xStar - y 0 ω‖ ^ 2 / 2 *
      (2 / a 0 ω + ∑ k ∈ Icc 2 (M + 1), β * γ k / (a (k - 1) ω * Γ k * (1 + γ k))) =
      ‖xStar - y 0 ω‖ ^ 2 / a 0 ω + ∑ k ∈ Icc 2 (M + 1),
        β * γ k * ‖y 0 ω - xStar‖ ^ 2 / (2 * a (k - 1) ω * Γ k * (1 + γ k)) := by
    rw [mul_add, mul_sum]; congr 1
    · field_simp [ha_pos.ne']
    · refine sum_congr rfl fun k _ ↦ ?_; rw [norm_sub_rev (y 0 ω) xStar]
      have h1 : a (k - 1) ω ≠ 0 := (ha_p _).ne'
      have h2 : Γ k ≠ 0 := (gammaProd_pos (fun _ ↦ hβ1) hγ k).ne'
      have h3 : 1 + γ k ≠ 0 := by linarith [hγ k]
      field_simp [h1, h2, h3]
  have hz_nn : 0 ≤ ∑ k ∈ Icc 3 (M + 1),
      β ^ 2 * (2 - β) * ‖z k ω - y (k - 1) ω‖ ^ 2 / (4 * a (k - 1) ω * Γ k * (1 + γ k)) :=
    sum_nonneg fun k _ ↦ by
      have := ha_p (k - 1); have := gammaProd_pos (fun _ ↦ hβ1) hγ k
      have : 0 < 1 + γ k := by linarith [hγ k]
      have : 0 ≤ 2 - β := by linarith
      positivity
  have hlhs : (A_full K).indicator (fun ω' ↦ η (K + 1) ω' * β * (τ K + 1) * (Ψ (x K ω') - Ψ xStar) /
        (a (K + 1) ω' * (1 + γ (K + 1)) * Γ (K + 1)) +
      ‖y (K + 1) ω' - xStar‖ ^ 2 / (2 * a K ω' * Γ (K + 1))) ω ≤
      η (M + 1) ω * β * (τ M + 1) * (Ψ (x M ω) - Ψ xStar) /
        (a (M + 1) ω * (1 + γ (M + 1)) * Γ (M + 1)) +
      ‖y (M + 1) ω - xStar‖ ^ 2 / (2 * a M ω * Γ (M + 1)) := by
    by_cases hKA : ω ∈ A_full K
    · rw [indicator_of_mem hKA, le_antisymm ((hmem K (mem_Icc.mpr ⟨hK, le_rfl⟩)).mp hKA) hMK]
    · rw [indicator_of_notMem hKA]
      have := gammaProd_pos (fun _ ↦ hβ1) hγ (M + 1)
      have : 0 < 1 + γ (M + 1) := by linarith [hγ (M + 1)]
      have := ha_p (M + 1); have := ha_p M
      have hηM := hη_pos (M + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hτM := hτ M (mem_Icc.mpr ⟨hM1, hMK⟩)
      have hΨM : 0 ≤ Ψ (x M ω) - Ψ xStar := sub_nonneg.mpr (hxStar.2 (x M ω) (hxm M hMK))
      exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hηM.le hβ0.le)
        (by linarith)) hΨM) (by positivity)) (by positivity)
  rw [indicator_of_mem h0, hsum_eq]; simp only [sum_add_distrib]; rw [hanc] at htr; linarith

end StoppedTrajectory

/-! ### 3. Repaired anytime noise bound -/

section AnytimeNoise

variable {E Ω : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {A_full A_step1 : ℕ → Set Ω} {gradF : E → E}
  {x g gBarCurr gBarPrev : ℕ → Ω → E} {barL v σ δ σHat δHat : ℕ → Ω → ℝ} {m n : ℕ → Ω → ℕ}
  {β η₁ v₀ tildeD : ℝ} {K : ℕ} (hK : 1 ≤ K) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁)
  (hv₀ : 0 < v₀) (htildeD : 0 < tildeD)
  (hA_full_meas : ∀ k ≤ K, MeasurableSet[fFull ℱ k] (A_full k))
  (hA_step1_meas : ∀ k ∈ Icc 1 K, MeasurableSet[fStep1 ℱ k] (A_step1 k))
  (hA_fs : ∀ k ∈ Icc 1 K, A_full k ⊆ A_step1 k) (hA_sf : ∀ k ∈ Icc 1 K, A_step1 k ⊆ A_full (k - 1))
  (hσ_le : ∀ k ≤ K, ∀ ω ∈ A_full k, σ k ω ^ 2 ≤ σHat k ω ^ 2)
  (hδ_le : ∀ k ∈ Icc 1 K, ∀ ω ∈ A_step1 k, δ k ω ^ 2 ≤ δHat k ω ^ 2) (hv0 : ∀ ω, v 0 ω = v₀)
  (hv_meas : ∀ k ∈ Icc 1 K, StronglyMeasurable[fStep1 ℱ k] (v k))
  (hσ_meas : ∀ k ≤ K, StronglyMeasurable[fFull ℱ k] (σ k))
  (hδ_meas : ∀ k ∈ Icc 1 K, StronglyMeasurable[fStep1 ℱ k] (δ k))
  (hbarL_meas : ∀ k ∈ Icc 1 K, StronglyMeasurable[fFull ℱ k] (barL k))
  (hm_meas : ∀ k ∈ Icc 1 (K + 1), Measurable[fFull ℱ (k - 1)] (m k))
  (hn_meas : ∀ k ∈ Icc 1 K, Measurable[fStep1 ℱ k] (n k))
  (hm_pos : ∀ k ∈ Icc 1 (K + 1), ∀ ω, 1 ≤ m k ω) (hn_pos : ∀ k ∈ Icc 1 K, ∀ ω, 1 ≤ n k ω)
  (hm_ge : ∀ k ∈ Icc 1 (K + 1), ∀ ω,
    ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
      cAnytime * σHat (k - 1) ω ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (m k ω : ℝ))
  (hn_ge : ∀ k ∈ Icc 1 K, ∀ ω,
    ((k : ℝ) + 2) * stepsizeAnytime β η₁ (fun j ↦ barL j ω) k ^ 2 *
      cAnytime * (σHat (k - 1) ω ^ 2 + δHat k ω ^ 2) / (β ^ 2 * tildeD ^ 2) ≤ (n k ω : ℝ))
  (hg_sq_int : ∀ k ∈ Icc 1 (K + 1), Integrable (fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
  (hgBarCurr_sq_int : ∀ k ∈ Icc 1 K, Integrable (fun ω ↦ ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2) μ)
  (hgBarPrev_sq_int : ∀ k ∈ Icc 1 K,
    Integrable (fun ω ↦ ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2) μ)
  (hg_var : ∀ k ∈ Icc 1 (K + 1),
    μ[fun ω ↦ ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 | fFull ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
  (hgBarCurr_var : ∀ k ∈ Icc 1 K,
    μ[fun ω ↦ ‖gBarCurr k ω - gradF (x k ω)‖ ^ 2 | fStep1 ℱ k] ≤ᵐ[μ]
      fun ω ↦ δ k ω ^ 2 / (n k ω : ℝ))
  (hgBarPrev_var : ∀ k ∈ Icc 1 K,
    μ[fun ω ↦ ‖gBarPrev k ω - gradF (x (k - 1) ω)‖ ^ 2 | fStep1 ℱ k] ≤ᵐ[μ]
      fun ω ↦ σ (k - 1) ω ^ 2 / (n k ω : ℝ))

include hK hβ0 hβ hη₁ hv₀ htildeD hA_full_meas hA_step1_meas hA_fs hA_sf hσ_le hδ_le hv0 hv_meas
  hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos hm_ge hn_ge hg_sq_int hgBarCurr_sq_int
  hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var

/-- Auxiliary bundle returning both step-level `m_k` noise integrability/bounds and the full stopped
anytime noise sum bound. -/
theorem anytime_noise_sum_bound_stopped_aux :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ := gammaProd (fun _ ↦ β) γ
    let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
    let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
    let a₀ : ℝ := ctildeAnytime / β * v₀
    let Δ : ℕ → Ω → ℝ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
      (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
      (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
    (∀ k ∈ Icc 1 (K + 1), IntegrableOn (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2)
        (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤
        β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 2) * cAnytime)) ∧
    (∀ k ∈ Icc 2 (K + 1), IntegrableOn (fun ω ↦ 16 * β * η k ω ^ 2 * Δ k ω /
        (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k))) (A_full (k - 1)) μ) ∧
    ∫ ω, ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (fun ω' ↦ 16 * β * η k ω' ^ 2 * Δ k ω' /
        (a (k - 1) ω' * zetaSeq β γ k * Γ k * (1 + γ k))) ω ∂μ ≤
      (113 / 2) * β ^ 2 * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cAnytime * a₀) := by
  intro γ Γ η a a₀ Δ
  let Nt : ℕ → Ω → ℝ := fun k ω ↦
    16 * β * η k ω ^ 2 * Δ k ω / (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k))
  have hβ1 : β < 1 := by linarith
  have hcA : (0 : ℝ) < cAnytime := by rw [cAnytime_def]; norm_num
  have hctA : (0 : ℝ) < ctildeAnytime := by rw [ctildeAnytime_def]; norm_num
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; positivity
  have hη_m := stronglyMeasurable_stepsizeAnytime (β := β) (η₁ := η₁) hbarL_meas
  have ha_m : ∀ k ∈ Icc 1 K, StronglyMeasurable[fStep1 ℱ k] (a k) := fun k hk ↦
    stronglyMeasurable_aSeq_from_one hv0 (N := K - 1) (fun j hj ↦ hv_meas j (mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩))
      k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩)
  have hd1_all : ∀ k ∈ Icc 1 (K + 1),
      IntegrableOn (fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2 ∂μ ≤
        β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 2) * cAnytime) := fun k hk ↦ by
    rcases mem_Icc.mp hk with ⟨hk1, hkK⟩
    exact setIntegral_const_bound_of_condExp (w := fun ω ↦ η k ω ^ 2)
      (b := fun ω ↦ σ (k - 1) ω ^ 2 / (m k ω : ℝ))
      (C := β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 2) * cAnytime)) (fFull_le ℱ (k - 1))
      (hA_full_meas (k - 1) (by omega)) (by positivity) ((hη_m k hk).pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) (hg_sq_int k hk) (((hσ_meas (k - 1) (by omega)).pow 2).div
        (measurable_from_top.comp (hm_meas k hk)).stronglyMeasurable)
      (fun _ _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (fun ω hω ↦ by
        have hm1 : (0 : ℝ) < (m k ω : ℝ) := Nat.cast_pos.mpr (hm_pos k hk ω)
        have h1 := (div_le_iff₀ (by positivity)).mp (hm_ge k hk ω)
        have hσ' := hσ_le (k - 1) (by omega) ω hω
        have hnn : 0 ≤ ((k : ℝ) + 2) * cAnytime * η k ω ^ 2 := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hm1 (by positivity)]; nlinarith) (hg_var k hk)
  have hstep : ∀ k ∈ Icc 2 (K + 1), IntegrableOn (Nt k) (A_full (k - 1)) μ ∧
      ∫ ω in A_full (k - 1), Nt k ω ∂μ ≤
        ((113 / 2) * β ^ 3 * tildeD ^ 2 / (2 ^ β * cAnytime * a₀)) * ((k : ℝ) + 1) ^ (β - 1) := by
    intro k hk; rcases mem_Icc.mp hk with ⟨hk2, hkK⟩
    have hk_in : k ∈ Icc 1 (K + 1) := mem_Icc.mpr ⟨by omega, hkK⟩
    have hk1_in : k - 1 ∈ Icc 1 K := mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1_in' : k - 1 ∈ Icc 1 (K + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hA1 := hA_fs (k - 1) hk1_in
    have hA2 : A_step1 (k - 1) ⊆ A_full (k - 2) := by
      simpa [show k - 1 - 1 = k - 2 by omega] using hA_sf (k - 1) hk1_in
    have hA_sub := hA1.trans hA2
    have hA1_Ω := fFull_le ℱ (k - 1) _ (hA_full_meas (k - 1) (by omega))
    have hck : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    obtain ⟨hd1_i, hd1_le⟩ := hd1_all k hk_in; obtain ⟨hd2_i0, hd2_le0⟩ := hd1_all (k - 1) hk1_in'
    rw [show k - 1 - 1 = k - 2 by omega] at hd2_i0 hd2_le0
    have hd2_i := hd2_i0.mono_set hA_sub
    have hd2_le := (setIntegral_mono_set hd2_i0 (Eventually.of_forall fun _ ↦ by positivity)
      hA_sub.eventuallySubset).trans (hck ▸ hd2_le0)
    have hce34 : μ[fun ω ↦ ‖gBarCurr (k - 1) ω - gradF (x (k - 1) ω)‖ ^ 2 +
          ‖gBarPrev (k - 1) ω - gradF (x (k - 2) ω)‖ ^ 2 | fStep1 ℱ (k - 1)] ≤ᵐ[μ]
        fun ω ↦ (δ (k - 1) ω ^ 2 + σ (k - 2) ω ^ 2) / (n (k - 1) ω : ℝ) := by
      have ha := condExp_add (hgBarCurr_sq_int (k - 1) hk1_in)
        (by simpa [show k - 1 - 1 = k - 2 by omega] using hgBarPrev_sq_int (k - 1) hk1_in)
        (fStep1 ℱ (k - 1))
      have hv4 := hgBarPrev_var (k - 1) hk1_in; rw [show k - 1 - 1 = k - 2 by omega] at hv4
      filter_upwards [ha, hgBarCurr_var (k - 1) hk1_in, hv4] with ω hadd h3 h4
      change (μ[fun ω' ↦ _ | _]) ω ≤ _
      rw [show (μ[fun ω' ↦ _ | _]) ω = _ + _ from hadd, add_div]; linarith
    have hσ_s1 : StronglyMeasurable[fStep1 ℱ (k - 1)] (σ (k - 2)) := by
      simpa only [show k - 1 - 1 = k - 2 by omega] using
        (hσ_meas (k - 2) (by omega)).mono (fFull_pred_le_fStep1 ℱ (by omega : 1 ≤ k - 1))
    obtain ⟨hd34_i0, hd34_le0⟩ := setIntegral_const_bound_of_condExp (w := fun ω ↦ η (k - 1) ω ^ 2)
      (b := fun ω ↦ (δ (k - 1) ω ^ 2 + σ (k - 2) ω ^ 2) / (n (k - 1) ω : ℝ))
      (C := β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 1) * cAnytime)) (fStep1_le ℱ (k - 1))
      (hA_step1_meas (k - 1) hk1_in) (by positivity)
      (((hη_m (k - 1) hk1_in').mono (fFull_pred_le_fStep1 ℱ (by omega : 1 ≤ k - 1))).pow 2)
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      ((hgBarCurr_sq_int (k - 1) hk1_in).add
        (by simpa [show k - 1 - 1 = k - 2 by omega] using hgBarPrev_sq_int (k - 1) hk1_in))
      ((((hδ_meas (k - 1) hk1_in).pow 2).add (hσ_s1.pow 2)).div
        (measurable_from_top.comp (hn_meas (k - 1) hk1_in)).stronglyMeasurable)
      (fun _ _ ↦ div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _))
      (fun ω hω ↦ by
        have hn1 : (0 : ℝ) < (n (k - 1) ω : ℝ) := Nat.cast_pos.mpr (hn_pos (k - 1) hk1_in ω)
        have hge := hn_ge (k - 1) hk1_in ω; rw [show k - 1 - 1 = k - 2 by omega, hck] at hge
        have h1 := (div_le_iff₀ (by positivity)).mp hge
        have hδ' := hδ_le (k - 1) hk1_in ω hω; have hσ' := hσ_le (k - 2) (by omega) ω (hA2 hω)
        have hnn : 0 ≤ ((k : ℝ) + 1) * cAnytime * η (k - 1) ω ^ 2 := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ hn1 (by positivity)]; nlinarith) hce34
    have hd34_i := hd34_i0.mono_set hA1
    have hd34_le := (setIntegral_mono_set hd34_i0 (Eventually.of_forall fun _ ↦ by positivity)
      hA1.eventuallySubset).trans hd34_le0
    have hζ1 := zetaSeq_mul_one_add_inv_ge_one hβ hk2
    have hGk : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    set Ck : ℝ := (16 * β / a₀) * (((k : ℝ) + 1) / 2) ^ β
    let f1 : Ω → ℝ := fun ω ↦ η k ω ^ 2 * ‖g k ω - gradF (x (k - 1) ω)‖ ^ 2
    let f2 : Ω → ℝ := fun ω ↦ η (k - 1) ω ^ 2 * ‖g (k - 1) ω - gradF (x (k - 2) ω)‖ ^ 2
    let f34 : Ω → ℝ := fun ω ↦ η (k - 1) ω ^ 2 *
      (‖gBarCurr (k - 1) ω - gradF (x (k - 1) ω)‖ ^ 2 +
        ‖gBarPrev (k - 1) ω - gradF (x (k - 2) ω)‖ ^ 2)
    let rhs : Ω → ℝ := fun ω ↦ Ck * (f1 ω + (81 / 64 : ℝ) * f2 ω + (81 / 64 : ℝ) * f34 ω)
    have hf12 : IntegrableOn (fun ω ↦ f1 ω + (81 / 64 : ℝ) * f2 ω) (A_full (k - 1)) μ :=
      hd1_i.add (hd2_i.const_mul _)
    have hrhs_i : IntegrableOn rhs (A_full (k - 1)) μ :=
      (hf12.add (hd34_i.const_mul _)).const_mul Ck
    have hpw : ∀ ω, Nt k ω ≤ rhs ω := fun ω ↦ by
      have ha_le : a₀ ≤ a (k - 1) ω := mul_le_mul_of_nonneg_left
        (by rw [← hv0 ω]; exact le_vMax (v := fun i ↦ v i ω) (Nat.zero_le _)) (by positivity)
      have hη_sq : η k ω ^ 2 ≤ (81 / 64 : ℝ) * η (k - 1) ω ^ 2 := by
        nlinarith [stepsizeAnytime_pos (barL := fun j ↦ barL j ω) hβ1 hη₁ k,
          stepsizeAnytime_le_nine_eighths (barL := fun j ↦ barL j ω) hβ0 hβ1 hη₁ hk2]
      have hden : a₀ * Γ k ≤ a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k) := by
        nlinarith [mul_le_mul_of_nonneg_left hζ1 (mul_nonneg (lt_of_lt_of_le ha₀ ha_le).le hGk.le),
          mul_le_mul_of_nonneg_right ha_le hGk.le]
      have hcoef : 16 * β / (a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) ≤ Ck :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
          ((mul_le_mul_of_nonneg_left (inv_gammaProd_inv_nat_le hβ0 hβ1 (by omega))
            (by positivity)).trans_eq' (by ring))
      have hΔ : η k ω ^ 2 * Δ k ω ≤ f1 ω + (81 / 64 : ℝ) * f2 ω + (81 / 64 : ℝ) * f34 ω := by
        dsimp only [Δ, f1, f2, f34]; rw [gradNoiseSq_def]
        nlinarith [mul_le_mul_of_nonneg_right hη_sq (sq_nonneg ‖g (k - 1) ω - gradF (x (k - 2) ω)‖),
          mul_le_mul_of_nonneg_right hη_sq (add_nonneg
            (sq_nonneg ‖gBarCurr (k - 1) ω - gradF (x (k - 1) ω)‖)
            (sq_nonneg ‖gBarPrev (k - 1) ω - gradF (x (k - 2) ω)‖))]
      exact ((mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg _)
        (gradNoiseSq_nonneg _ _ _ _))).trans
          (mul_le_mul_of_nonneg_left hΔ (by positivity))).trans_eq'
        (by dsimp only [Nt]; ring)
    have hlhs_i : IntegrableOn (Nt k) (A_full (k - 1)) μ := by
      have hΔ_m : AEStronglyMeasurable (Δ k) μ :=
        (((hg_sq_int k hk_in).aestronglyMeasurable.add (by simpa [show k - 1 - 1 = k - 2 by omega]
          using (hg_sq_int (k - 1) hk1_in').aestronglyMeasurable)).add
          (hgBarCurr_sq_int (k - 1) hk1_in).aestronglyMeasurable).add
          (by simpa [show k - 1 - 1 = k - 2 by omega] using
            (hgBarPrev_sq_int (k - 1) hk1_in).aestronglyMeasurable)
      have hnum : AEStronglyMeasurable (fun ω ↦ 16 * β * η k ω ^ 2 * Δ k ω) μ :=
        (((((hη_m k hk_in).mono (fFull_le ℱ (k - 1))).pow 2).const_mul
          (16 * β)).aestronglyMeasurable (μ := μ)).mul hΔ_m
      have hden : AEStronglyMeasurable
          (fun ω ↦ a (k - 1) ω * zetaSeq β γ k * Γ k * (1 + γ k)) μ :=
        (((((ha_m (k - 1) hk1_in).mono (fStep1_le ℱ (k - 1))).mul_const
          (zetaSeq β γ k)).mul_const (Γ k)).mul_const (1 + γ k)).aestronglyMeasurable (μ := μ)
      exact hrhs_i.mono' (hnum.aemeasurable.div hden.aemeasurable).aestronglyMeasurable.restrict
        (Eventually.of_forall fun ω ↦ by
          have := aSeq_pos hctA hβ0 (v := fun i ↦ v i ω) (by rw [hv0]; exact hv₀) (k - 1)
          have : 0 < zetaSeq β γ k := zetaSeq_pos hβ1 (fun j ↦ by dsimp only [γ]; positivity) k
          have : 0 < 1 + γ k := by dsimp only [γ]; positivity
          rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by positivity)
            (gradNoiseSq_nonneg _ _ _ _)) (by positivity))]; exact hpw ω)
    refine ⟨hlhs_i, (setIntegral_mono_on hlhs_i hrhs_i hA1_Ω fun ω _ ↦ hpw ω).trans ?_⟩
    have hrhs_eq : ∫ ω in A_full (k - 1), rhs ω ∂μ = Ck * ((∫ ω in A_full (k - 1), f1 ω ∂μ) +
        (81 / 64 : ℝ) * (∫ ω in A_full (k - 1), f2 ω ∂μ) +
        (81 / 64 : ℝ) * (∫ ω in A_full (k - 1), f34 ω ∂μ)) := by
      dsimp only [rhs]; rw [integral_const_mul, integral_add hf12 (hd34_i.const_mul _),
        integral_add hd1_i (hd2_i.const_mul _), integral_const_mul, integral_const_mul]
    have hd1' : ∫ ω in A_full (k - 1), f1 ω ∂μ ≤ β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 1) * cAnytime) :=
      hd1_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    have hfin : Ck * ((113 / 32 : ℝ) * (β ^ 2 * tildeD ^ 2 / (((k : ℝ) + 1) * cAnytime))) =
        ((113 / 2) * β ^ 3 * tildeD ^ 2 / (2 ^ β * cAnytime * a₀)) * ((k : ℝ) + 1) ^ (β - 1) := by
      dsimp only [Ck]
      rw [div_rpow (by positivity) (by norm_num), rpow_sub (by positivity), rpow_one]
      have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos two_pos β).ne'
      field_simp [ha₀.ne', hcA.ne', h1, h2]; ring
    exact hrhs_eq ▸ (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq hfin
  refine ⟨hd1_all, fun k hk ↦ (hstep k hk).1, ?_⟩
  rw [integral_finsetSum _ fun k hk ↦ (hstep k hk).1.integrable_indicator
    (fFull_le ℱ (k - 1) _ (hA_full_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega)))]
  calc ∑ k ∈ Icc 2 (K + 1), ∫ ω, (A_full (k - 1)).indicator (Nt k) ω ∂μ
      = ∑ k ∈ Icc 2 (K + 1), ∫ ω in A_full (k - 1), Nt k ω ∂μ := sum_congr rfl fun k hk ↦
        integral_indicator (fFull_le ℱ (k - 1) _
          (hA_full_meas (k - 1) (by have := (mem_Icc.mp hk).2; omega)))
    _ ≤ _ * ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 1) ^ (β - 1) := by
        rw [mul_sum]; exact sum_le_sum fun k hk ↦ (hstep k hk).2
    _ ≤ _ * (((K + 2 : ℕ) : ℝ) ^ β / β) :=
        mul_le_mul_of_nonneg_left (sum_Icc_succ_rpow_sub_one_le hβ0 hβ1.le K) (by positivity)
    _ = _ := by
        rw [div_rpow (by positivity) (by norm_num),
          show ((K + 2 : ℕ) : ℝ) = (K : ℝ) + 2 by push_cast; rfl]
        have h2 : (2 : ℝ) ^ β ≠ 0 := (rpow_pos_of_pos two_pos β).ne'
        field_simp [hβ0.ne', h2, hcA.ne', ha₀.ne']

/-- **Repaired anytime stopped noise bound** (`\label{eqn:intermedia-noise-e_k}` and
`\label{eqn:intermedia-noise-e_k-n}`): under adaptive batch sizes `m_k, n_{k-1}` and decreasing
events `A_full k ⊆ A_step1 k ⊆ A_full (k - 1)`, the unrelaxed noise sum is bounded in expectation
by `(113 / 2) * β ^ 2 * ((K + 2) / 2) ^ β * tildeD ^ 2 / (cAnytime * a₀)`. -/
theorem anytime_noise_sum_bound_stopped :
    let γ : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹; let Γ := gammaProd (fun _ ↦ β) γ
    let η : ℕ → Ω → ℝ := fun k ω ↦ stepsizeAnytime β η₁ (fun j ↦ barL j ω) k
    let a : ℕ → Ω → ℝ := fun k ω ↦ aSeq ctildeAnytime β (fun i ↦ v i ω) k
    let a₀ : ℝ := ctildeAnytime / β * v₀
    let Δ : ℕ → Ω → ℝ := fun k ω ↦ gradNoiseSq (g k ω - gradF (x (k - 1) ω))
      (g (k - 1) ω - gradF (x (k - 2) ω)) (gBarCurr (k - 1) ω - gradF (x (k - 1) ω))
      (gBarPrev (k - 1) ω - gradF (x (k - 2) ω))
    ∫ ω, ∑ k ∈ Icc 2 (K + 1), (A_full (k - 1)).indicator (fun ω' ↦ 16 * β * η k ω' ^ 2 * Δ k ω' /
        (a (k - 1) ω' * zetaSeq β γ k * Γ k * (1 + γ k))) ω ∂μ ≤
      (113 / 2) * β ^ 2 * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cAnytime * a₀) :=
  (anytime_noise_sum_bound_stopped_aux hK hβ0 hβ hη₁ hv₀ htildeD hA_full_meas hA_step1_meas
    hA_fs hA_sf hσ_le hδ_le hv0 hv_meas hσ_meas hδ_meas hbarL_meas hm_meas hn_meas hm_pos hn_pos
    hm_ge hn_ge hg_sq_int hgBarCurr_sq_int hgBarPrev_sq_int hg_var hgBarCurr_var hgBarPrev_var).2.2

end AnytimeNoise

/-! ### 4. Initial step and master budget bounds -/

section AnytimeBudgetHelpers

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Initial `k = 1` iterate bound and initial-term `U_0` bound on `A_0`. -/
theorem initial_z1_U0_bound {m0 : MeasurableSpace Ω} (hm0 : m0 ≤ mΩ) {X : Set E}
    {f h : E → ℝ} {gradF : E → E} {x₀ xStar s₀ : E} {A0 : Set Ω} {z1 g1 : Ω → E} {η2 : Ω → ℝ}
    {β η₁ a₀ tildeD : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (hη₁ : 0 < η₁) (ha₀ : 0 < a₀)
    (hf_conv : ConvexOn ℝ X f) (hgradF : HasGradientAt f (gradF x₀) x₀) (hx0_mem : x₀ ∈ X)
    (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀) (hA0 : MeasurableSet[m0] A0)
    (hz1_mem : ∀ ω, z1 ω ∈ X) (hz1_sm : StronglyMeasurable[mΩ] z1)
    (hz1_opt : ∀ ω, ∀ w ∈ X, h (z1 ω) - h w ≤
      ⟪g1 ω + η₁⁻¹ • (z1 ω - x₀) + (1 / η₁) • (z1 ω - x₀), w - z1 ω⟫)
    (hη2 : ∀ ω, η2 ω ≤ 2 * (1 - β) / (3 - β) * η₁)
    (hg1_int : Integrable (fun ω ↦ g1 ω - gradF x₀) μ)
    (hg1_unb : μ[fun ω ↦ g1 ω - gradF x₀ | m0] =ᵐ[μ] 0)
    (hd1_int : IntegrableOn (fun ω ↦ η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2) A0 μ)
    (hd1_le : ∫ ω in A0, η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2 ∂μ ≤ β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) :
    let D0Sq := D0SqAnytime η₁ (‖gradF x₀ + s₀‖ ^ 2) (‖xStar - x₀‖ ^ 2) tildeD
    let U0 : Ω → ℝ := fun ω ↦ (‖xStar - x₀‖ ^ 2 / a₀ + η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / (4 * a₀)) +
      η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2 / (4 * a₀) + (η₁ / (4 * a₀)) * ⟪g1 ω - gradF x₀, xStar - x₀⟫
    IntegrableOn (fun ω ↦ ‖z1 ω - xStar‖ ^ 2 / a₀) A0 μ ∧
    ∫ ω in A0, ‖z1 ω - xStar‖ ^ 2 / a₀ ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) ∧
    (∀ ω, β * η2 ω * ((((1 : ℕ) : ℝ) + 2 - β) / 2) *
        (compositeObj f h x₀ - compositeObj f h xStar) /
          (a₀ * (1 + ((2 : ℕ) : ℝ)⁻¹) * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2) +
        ‖xStar - x₀‖ ^ 2 / a₀ + η₁ ^ 2 * ‖g1 ω + s₀‖ ^ 2 / (a₀ * (1 + ((1 : ℕ) : ℝ)⁻¹) ^ 3) +
        η₁ * (⟪g1 ω, xStar - x₀⟫ + h xStar - h x₀) / (a₀ * (1 + ((1 : ℕ) : ℝ)⁻¹) ^ 2) ≤ U0 ω) ∧
    IntegrableOn U0 A0 μ ∧
    ∫ ω in A0, U0 ω ∂μ ≤ ‖xStar - x₀‖ ^ 2 / a₀ + η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / (4 * a₀) +
      β ^ 2 * tildeD ^ 2 / (12 * cAnytime * a₀) := by
  intro D0Sq U0; have hA0_Ω := hm0 _ hA0; have hμ0 := probReal_le_one (μ := μ) A0
  have hg1_in : Integrable (fun ω ↦ ⟪g1 ω - gradF x₀, xStar - x₀⟫) μ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ (xStar - x₀)).integrable_comp hg1_int
  have hzero : ∫ ω in A0, ⟪g1 ω - gradF x₀, xStar - x₀⟫ ∂μ = 0 :=
    integral_indicator_inner_eq_zero_of_condExp_eq_zero hm0 hA0 stronglyMeasurable_const
      hg1_int hg1_unb hg1_in.integrableOn
  have hconv := convexOn_add_inner_le hf_conv hx0_mem hxStar.1 hgradF
  have hΨ0 : 0 ≤ compositeObj f h x₀ - compositeObj f h xStar :=
    sub_nonneg.mpr (hxStar.2 x₀ hx0_mem)
  have hsp : ∀ ω, ‖g1 ω + s₀‖ ^ 2 ≤ 2 * ‖g1 ω - gradF x₀‖ ^ 2 + 2 * ‖gradF x₀ + s₀‖ ^ 2 :=
    fun ω ↦ by rw [show g1 ω + s₀ = (g1 ω - gradF x₀) + (gradF x₀ + s₀) by abel]
               exact norm_add_sq_le_two_mul _ _
  have hlin : ∀ ω, ⟪g1 ω, xStar - x₀⟫ + h xStar - h x₀ ≤
      ⟪g1 ω - gradF x₀, xStar - x₀⟫ - (compositeObj f h x₀ - compositeObj f h xStar) := fun ω ↦ by
    rw [inner_sub_left, compositeObj_def, compositeObj_def]; linarith
  let c1 : ℝ := 4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀ + 6 * ‖x₀ - xStar‖ ^ 2 / a₀
  let U1 : Ω → ℝ := fun ω ↦ c1 + (4 / a₀) * (η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2) +
    (4 * η₁ / a₀) * ⟪g1 ω - gradF x₀, xStar - x₀⟫
  have hpw1 : ∀ ω, ‖z1 ω - xStar‖ ^ 2 / a₀ ≤ U1 ω := fun ω ↦ by
    have hpr := initial_prox_step_bound hη₁ zero_le_one ha₀ hx0_mem (hz1_mem ω) hs₀
      (hz1_opt ω xStar hxStar.1)
    have htri : ‖z1 ω - xStar‖ ^ 2 ≤ 2 * ‖z1 ω - x₀‖ ^ 2 + 2 * ‖x₀ - xStar‖ ^ 2 := by
      rw [show z1 ω - xStar = (z1 ω - x₀) + (x₀ - xStar) by abel]; exact norm_add_sq_le_two_mul _ _
    have h1 : ‖z1 ω - x₀‖ ^ 2 ≤ η₁ ^ 2 * ‖g1 ω + s₀‖ ^ 2 +
        2 * η₁ * (⟪g1 ω, xStar - x₀⟫ + h xStar - h x₀) + 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h8 := mul_le_mul_of_nonneg_left hpr (by positivity : 0 ≤ 8 * a₀)
      field_simp [ha₀.ne'] at h8; linarith
    have hnum : ‖z1 ω - xStar‖ ^ 2 ≤ 4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 6 * ‖x₀ - xStar‖ ^ 2 +
        4 * (η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2) + 4 * η₁ * ⟪g1 ω - gradF x₀, xStar - x₀⟫ := by
      nlinarith [hsp ω, hlin ω, sq_nonneg η₁]
    exact (div_le_div_of_nonneg_right hnum ha₀.le).trans_eq (by dsimp only [U1, c1]; ring)
  have hu1_12 : IntegrableOn (fun ω ↦ c1 + (4 / a₀) * (η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2)) A0 μ :=
    (integrableOn_const (hs := measure_ne_top μ _)).add (hd1_int.const_mul _)
  have hu1_3 : IntegrableOn (fun ω ↦ (4 * η₁ / a₀) * ⟪g1 ω - gradF x₀, xStar - x₀⟫) A0 μ :=
    hg1_in.integrableOn.const_mul _
  have hU1_i : IntegrableOn U1 A0 μ := hu1_12.add hu1_3
  have hz1_i : IntegrableOn (fun ω ↦ ‖z1 ω - xStar‖ ^ 2 / a₀) A0 μ :=
    hU1_i.norm.mono' (((hz1_sm.sub stronglyMeasurable_const).norm.pow 2).div
      stronglyMeasurable_const).aestronglyMeasurable.restrict (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) ha₀.le)]
        exact (hpw1 ω).trans (le_abs_self _))
  have hz1_le : ∫ ω in A0, ‖z1 ω - xStar‖ ^ 2 / a₀ ∂μ ≤ 4 * D0Sq / (β ^ 2 * a₀) := by
    refine (setIntegral_mono_on hz1_i hU1_i hA0_Ω fun ω _ ↦ hpw1 ω).trans ?_
    dsimp only [U1]
    rw [integral_add hu1_12 hu1_3, integral_add (integrableOn_const (hs := measure_ne_top μ _))
      (hd1_int.const_mul _), setIntegral_const, smul_eq_mul, integral_const_mul,
      integral_const_mul (4 * η₁ / a₀), hzero, mul_zero, add_zero]
    have hc1 : c1 = 4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀ + 6 * ‖xStar - x₀‖ ^ 2 / a₀ := by
      dsimp only [c1]; rw [norm_sub_rev x₀ xStar]
    have hc1_le := hc1 ▸ mul_le_of_le_one_left (by rw [hc1]; positivity : 0 ≤ c1) hμ0
    have h4 := mul_le_mul_of_nonneg_left hd1_le (by positivity : 0 ≤ 4 / a₀)
    have hnum : (4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 6 * ‖xStar - x₀‖ ^ 2 +
        4 * β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) * β ^ 2 ≤ 4 * D0Sq := by
      dsimp only [D0Sq]; rw [D0SqAnytime_def, cAnytime_def]
      have hβ2 : β ^ 2 ≤ 1 / 64 := by nlinarith
      have hle := mul_le_mul_of_nonneg_left hβ2 (show 0 ≤ 4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 +
        6 * ‖xStar - x₀‖ ^ 2 + 4 * β ^ 2 * tildeD ^ 2 / (3 * 8) by positivity)
      nlinarith [sq_nonneg tildeD, sq_nonneg (η₁ * ‖gradF x₀ + s₀‖), sq_nonneg ‖xStar - x₀‖]
    have hdiv : (4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 6 * ‖xStar - x₀‖ ^ 2 +
        4 * β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) / a₀ ≤ 4 * D0Sq / (β ^ 2 * a₀) :=
      (le_of_eq (by field_simp [hβ0.ne', ha₀.ne'])).trans
        (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ β ^ 2 * a₀))
    have h4_eq : (4 / a₀) * (β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) =
        (4 * β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) / a₀ := by ring
    rw [hc1]
    linarith [show 4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / a₀ + 6 * ‖xStar - x₀‖ ^ 2 / a₀ +
        (4 * β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) / a₀ =
        (4 * η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 + 6 * ‖xStar - x₀‖ ^ 2 +
          4 * β ^ 2 * tildeD ^ 2 / (3 * cAnytime)) / a₀ by ring]
  let c0 : ℝ := ‖xStar - x₀‖ ^ 2 / a₀ + η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / (4 * a₀)
  have hu0_12 : IntegrableOn (fun ω ↦ c0 + η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2 / (4 * a₀)) A0 μ :=
    (integrableOn_const (hs := measure_ne_top μ _)).add (hd1_int.div_const (4 * a₀))
  have hu0_3 : IntegrableOn (fun ω ↦ (η₁ / (4 * a₀)) * ⟪g1 ω - gradF x₀, xStar - x₀⟫) A0 μ :=
    hg1_in.integrableOn.const_mul _
  refine ⟨hz1_i, hz1_le, fun ω ↦ ?_, hu0_12.add hu0_3, ?_⟩
  · have hG2 : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2 = (3 - β) / 3 := by
      rw [gammaProd_succ_succ, gammaProd_one]; norm_num; ring
    have hcoef : β * η2 ω * ((((1 : ℕ) : ℝ) + 2 - β) / 2) /
        (a₀ * (1 + ((2 : ℕ) : ℝ)⁻¹) * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2) ≤
        η₁ / (4 * a₀) := by
      rw [hG2]; push_cast; have h3β : (0 : ℝ) < 3 - β := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : 0 ≤ 4 * β * ((1 + 2 - β) / 2) * a₀ := by
        have : (0 : ℝ) < 1 + 2 - β := by linarith
        positivity
      have := mul_le_mul_of_nonneg_left (hη2 ω) hnn
      have heq : 4 * β * ((1 + 2 - β) / 2) * a₀ * (2 * (1 - β) / (3 - β) * η₁) =
          4 * β * (1 - β) * a₀ * η₁ := by field_simp [h3β.ne']; ring
      nlinarith [mul_pos ha₀ hη₁]
    have ht1 : β * η2 ω * ((((1 : ℕ) : ℝ) + 2 - β) / 2) *
        (compositeObj f h x₀ - compositeObj f h xStar) /
          (a₀ * (1 + ((2 : ℕ) : ℝ)⁻¹) * gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) 2) ≤
        (η₁ / (4 * a₀)) * (compositeObj f h x₀ - compositeObj f h xStar) :=
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hcoef hΨ0)
    have ht4 := mul_le_mul_of_nonneg_left (hlin ω) (by positivity : 0 ≤ η₁ / (4 * a₀))
    have ht3 := mul_le_mul_of_nonneg_left (hsp ω) (by positivity : 0 ≤ η₁ ^ 2 / (8 * a₀))
    dsimp only [U0]
    linarith [show η₁ * (⟪g1 ω, xStar - x₀⟫ + h xStar - h x₀) / (a₀ * (1 + ((1 : ℕ) : ℝ)⁻¹) ^ 2) =
        (η₁ / (4 * a₀)) * (⟪g1 ω, xStar - x₀⟫ + h xStar - h x₀) by norm_num; ring,
      show η₁ ^ 2 * ‖g1 ω + s₀‖ ^ 2 / (a₀ * (1 + ((1 : ℕ) : ℝ)⁻¹) ^ 3) =
        η₁ ^ 2 / (8 * a₀) * ‖g1 ω + s₀‖ ^ 2 by norm_num; ring,
      show η₁ ^ 2 / (8 * a₀) * (2 * ‖g1 ω - gradF x₀‖ ^ 2 + 2 * ‖gradF x₀ + s₀‖ ^ 2) =
        η₁ ^ 2 * ‖gradF x₀ + s₀‖ ^ 2 / (4 * a₀) + η₁ ^ 2 * ‖g1 ω - gradF x₀‖ ^ 2 / (4 * a₀) by
          ring]
  · dsimp only [U0]
    rw [integral_add hu0_12 hu0_3, integral_add (integrableOn_const (hs := measure_ne_top μ _))
      (hd1_int.div_const _), setIntegral_const, smul_eq_mul, integral_div,
      integral_const_mul (η₁ / (4 * a₀)), hzero, mul_zero, add_zero]
    have h1 := mul_le_of_le_one_left (show 0 ≤ c0 by positivity) hμ0
    have h3 := (div_le_div_of_nonneg_right hd1_le (by positivity : 0 ≤ 4 * a₀)).trans_eq
      (by ring : β ^ 2 * tildeD ^ 2 / (3 * cAnytime) / (4 * a₀) =
        β ^ 2 * tildeD ^ 2 / (12 * cAnytime * a₀))
    dsimp only [c0] at h1; linarith

/-- Numerical budget combination closing the anytime inductive step at
`1 / (2 Γ_{K+1}) * D₀² / a₀`. -/
theorem anytime_budget_le_half {β η₁ a₀ s₀n d₀n tildeD I_U0 I_N I_E1 I_E2 : ℝ} {K : ℕ}
    (hK1 : 1 ≤ K) (hβ0 : 0 < β) (hβ : β ≤ 1 / 8) (ha₀ : 0 < a₀) (hs₀n : 0 ≤ s₀n) (hd₀n : 0 ≤ d₀n)
    (htildeD : 0 < tildeD)
    (hU0 : I_U0 ≤ d₀n / a₀ + η₁ ^ 2 * s₀n / (4 * a₀) + β ^ 2 * tildeD ^ 2 / (12 * cAnytime * a₀))
    (hN : I_N ≤ (113 / 2) * β ^ 2 * (((K : ℝ) + 2) / 2) ^ β * tildeD ^ 2 / (cAnytime * a₀))
    (hE1 : I_E1 ≤ (1152 * β / (2 ^ β * ctildeAnytime)) *
      (D0SqAnytime η₁ s₀n d₀n tildeD / a₀) * ((3 / 2 : ℝ) ^ β / (1 - β)))
    (hE2 : I_E2 ≤ (9 / 128 : ℝ) * (((K : ℝ) + 2) / 2) ^ β * (D0SqAnytime η₁ s₀n d₀n tildeD / a₀)) :
    let ΓK1 := gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) (K + 1)
    let D0Sq := D0SqAnytime η₁ s₀n d₀n tildeD
    I_U0 + d₀n / (2 * a₀) * (ΓK1⁻¹ - 1) + I_N + I_E1 + I_E2 ≤ (1 / (2 * ΓK1)) * (D0Sq / a₀) := by
  intro ΓK1 D0Sq; have hβ1 : β < 1 := by linarith
  have hctA : (0 : ℝ) < ctildeAnytime := by rw [ctildeAnytime_def]; norm_num
  have hD0_eq : D0Sq = 9 / 2 * η₁ ^ 2 * s₀n + 30 * (d₀n + tildeD ^ 2) := D0SqAnytime_def _ _ _ _
  have hD0 : 0 < D0Sq := by rw [hD0_eq]; positivity
  have hGK1 : 0 < ΓK1 := gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) (K + 1)
  have hG1 : ΓK1 ≤ 1 :=
    gammaProd_le_one (fun _ ↦ hβ0.le) (fun _ ↦ hβ1) (fun _ ↦ by positivity) (K + 1)
  set X : ℝ := D0Sq / (a₀ * ΓK1)
  have hX_nn : 0 ≤ X := by positivity
  have hdivG : ∀ x : ℝ, 0 ≤ x → x / a₀ ≤ x / (a₀ * ΓK1) := fun x hx ↦ by
    rw [show x / (a₀ * ΓK1) = (x / a₀) / ΓK1 by ring, le_div_iff₀ hGK1]
    exact mul_le_of_le_one_right (by positivity) hG1
  have hr := anytime_rpow_le_div_gammaProd hβ0 hβ hK1; have hβ2 : β ^ 2 ≤ 1 / 64 := by nlinarith
  have htD : tildeD ^ 2 ≤ D0Sq / 30 := by rw [hD0_eq]; nlinarith [mul_nonneg (sq_nonneg η₁) hs₀n]
  have hd0 : d₀n ≤ D0Sq / 30 := by
    rw [hD0_eq]; nlinarith [mul_nonneg (sq_nonneg η₁) hs₀n, sq_nonneg tildeD]
  have h1 : d₀n / a₀ + d₀n / (2 * a₀) * (ΓK1⁻¹ - 1) ≤ (1 / 30 : ℝ) * X := by
    rw [show d₀n / a₀ + d₀n / (2 * a₀) * (ΓK1⁻¹ - 1) = d₀n / (2 * a₀) * (1 + ΓK1⁻¹) by ring]
    exact (mul_le_mul (div_le_div_of_nonneg_right hd0 (by positivity))
      (show 1 + ΓK1⁻¹ ≤ 2 * ΓK1⁻¹ by linarith [(one_le_inv₀ hGK1).mpr hG1])
      (by positivity) (by positivity)).trans_eq (by dsimp only [X]; field_simp [ha₀.ne', hGK1.ne'])
  have h2 : η₁ ^ 2 * s₀n / (4 * a₀) ≤ (1 / 18 : ℝ) * X :=
    (((div_le_div_of_nonneg_right (by rw [hD0_eq]; nlinarith [sq_nonneg tildeD] :
      η₁ ^ 2 * s₀n / 4 ≤ (1 / 18 : ℝ) * D0Sq) ha₀.le).trans_eq' (by ring)).trans
      (hdivG _ (by positivity))).trans_eq (by dsimp only [X]; ring)
  have h3 : β ^ 2 * tildeD ^ 2 / (12 * cAnytime * a₀) ≤ (1 / 184320 : ℝ) * X := by
    have hc1 : β ^ 2 * tildeD ^ 2 / (12 * cAnytime * a₀) ≤ (1 / 184320 : ℝ) * D0Sq / a₀ := by
      rw [cAnytime_def]
      exact (div_le_div_of_nonneg_right (mul_le_mul hβ2 htD (sq_nonneg _) (by norm_num))
        (by positivity)).trans_eq (by ring)
    exact (hc1.trans (hdivG _ (by positivity))).trans_eq (by dsimp only [X]; ring)
  have hN' : I_N ≤ (113 * 106 / 3072000 : ℝ) * X := hN.trans (by
    rw [cAnytime_def]; dsimp only [X]
    exact (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hβ2
      (by norm_num)) hr (by positivity) (by positivity)) htD (sq_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring))
  have hE1' : I_E1 ≤ (1152 / 5215 : ℝ) * X := by
    have h34 : (3 / 2 : ℝ) ^ β / (2 : ℝ) ^ β ≤ 1 := by
      rw [← div_rpow (by norm_num) (by norm_num)]
      exact rpow_le_one (by norm_num) (by norm_num) hβ0.le
    have hβ7 : β / (1 - β) ≤ 1 / 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hc : (1152 / ctildeAnytime) * (β / (1 - β)) * ((3 / 2 : ℝ) ^ β / 2 ^ β) ≤ 1152 / 5215 := by
      have : (1152 / ctildeAnytime) * (β / (1 - β)) ≤ 1152 / 5215 := by
        rw [ctildeAnytime_def]; linarith
      have : 0 ≤ (1152 / ctildeAnytime) * (β / (1 - β)) := by positivity
      nlinarith
    have hrew : (1152 * β / (2 ^ β * ctildeAnytime)) * (D0Sq / a₀) * ((3 / 2 : ℝ) ^ β / (1 - β)) =
        ((1152 / ctildeAnytime) * (β / (1 - β)) * ((3 / 2 : ℝ) ^ β / 2 ^ β)) * (D0Sq / a₀) := by
      ring
    have hub : (1152 * β / (2 ^ β * ctildeAnytime)) * (D0Sq / a₀) * ((3 / 2 : ℝ) ^ β / (1 - β)) ≤
        (1152 / 5215 : ℝ) * X := by
      rw [hrew]
      exact mul_le_mul hc (hdivG D0Sq hD0.le) (by positivity) (by norm_num)
    exact hE1.trans hub
  have hE2' : I_E2 ≤ (9 * 106 / 12800 : ℝ) * X :=
    hE2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
      (by positivity)).trans_eq (by dsimp only [X]; ring))
  linarith [show (1 / 2 : ℝ) * X = (1 / (2 * ΓK1)) * (D0Sq / a₀) by dsimp only [X]; ring]

end AnytimeBudgetHelpers

end Papers.arxiv_2604_06525
