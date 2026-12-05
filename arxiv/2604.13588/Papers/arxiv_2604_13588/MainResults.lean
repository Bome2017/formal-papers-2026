module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai-Chun Chen, I-Hsiang Wang, "On the
   Information Velocity over a Tandem of Erasure Channels", arXiv:2604.13588 (v1),
   https://arxiv.org/abs/2604.13588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13588.AchievabilityGSI
public import Papers.arxiv_2604_13588.Converse
public import Papers.arxiv_2604_13588.HeterogeneousLocal
public import Papers.arxiv_2604_13588.HomogeneousLocal

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Information Velocity Theorems and Joint Non-Vacuity Witnesses

This module assembles the main theorems of `arXiv:2604.13588v1` from the achievability and
converse components, together with concrete intended-domain joint non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-2604.13588».main_local_iv_const`, `Papers.«arxiv-2604.13588».main_local_iv_poly`,
  `Papers.«arxiv-2604.13588».main_local_iv`: characterization of the local-information velocity
  `v_m = v_{\poly{ρ}} = 1 / ζ` over heterogeneous BEC tandems for constant (`1 ≤ m`) and
  sub-square-root polynomial (`0 < ρ < 1/2`) message-length scaling regimes.
- `Papers.«arxiv-2604.13588».gsi_iv_const_and_poly`, `Papers.«arxiv-2604.13588».gsi_iv_linear`,
  `Papers.«arxiv-2604.13588».gsi_iv`: characterization of the GSI information velocity
  `v^{\gsi}_m = v^{\gsi}_{\poly{ρ}} = 1 - ε` across constant (`1 ≤ m`) and polynomial
  (`0 < ρ < 1`) regimes, and the LPP lower bound
  `(1 - ε) / (1 + 2 √(α ε) + α) ≤ v^{\gsi}_{\linear{α}}` for linear scaling (`α > 0`).
- `Papers.«arxiv-2604.13588».gsi_no_gain_sub_sqrt`: equivalence `v_m = v^{\gsi}_m` and
  `v_{\poly{ρ}} = v^{\gsi}_{\poly{ρ}}` for `0 < ρ < 1 / 2` over homogeneous BEC tandems.
- `Papers.«arxiv-2604.13588».converse_hetero_gsi`: full chain of converse bounds across local and
  GSI policies and all message-length scaling regimes.
- `Papers.«arxiv-2604.13588».exists_intendedDomain_main_local_iv`,
  `Papers.«arxiv-2604.13588».exists_intendedDomain_gsi_iv`,
  `Papers.«arxiv-2604.13588».exists_intendedDomain_converse_hetero_gsi`: concrete non-degenerate
  intended-domain joint non-vacuity witnesses.

## Source correspondence

Corresponds to `arXiv_v1/sec_results.tex` (`\label{thm:main}`,
`\label{thm: gsi}`, `\label{thm: conv_hetero_fb}`) and the sub-square-root GSI comparison in
`arXiv:2604.13588v1`.

## Formalization notes

No discrepancies occur in `sec_results.tex`. See `README.md#formalization-notes` for statement
discrepancies in supporting sections (`HomogeneousLocal`, `HeterogeneousLocal`,
`AchievabilityGSI`).
-/

public section

namespace Papers.arxiv_2604_13588

open Filter Topology

private theorem tendsto_one_div_mul_log_zero_of_rpow {ξ : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * ρ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ρ)).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun k : ℕ ↦
      (k : ℝ) ^ (-(2 * ρ)) * ((1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.mul hξ_log
  refine hmul.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [Real.rpow_neg hk_pos.le]
  have hkr : (k : ℝ) ^ (2 * ρ) * (k : ℝ) ^ (1 - 2 * ρ) = (k : ℝ) := by
    rw [← Real.rpow_add hk_pos, show 2 * ρ + (1 - 2 * ρ) = (1 : ℝ) by ring, Real.rpow_one]
  rw [show ((k : ℝ) ^ (2 * ρ))⁻¹ *
        ((1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k)) =
      (1 / ((k : ℝ) ^ (2 * ρ) * (k : ℝ) ^ (1 - 2 * ρ))) * Real.log (1 / ξ k) by ring, hkr]

/-! ### Information Velocity without GSI -/

/-- Exact local-information velocity in the constant message-size regime: under
`AssumptionErasureProb ε ζ`, for every `m ≥ 1` and sub-exponential error criterion
`(1 / k) * log (1 / ξ k) → 0`, `infoVelocity false (fun _ ↦ m) ε ξ = 1 / ζ`. -/
theorem main_local_iv_const {m : ℕ} (hm : 1 ≤ m) {ε ξ : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    infoVelocity false (fun _ ↦ m) ε ξ = 1 / ζ := by
  have hε_lt : ∀ i, ε i < 1 := fun i ↦ (hε.pos_and_lt_one i).2
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine le_antisymm ?_ (le_infoVelocity_local_het_const hm hε hξ_pos hξ_lim hξ_log)
  calc infoVelocity false (fun _ ↦ m) ε ξ
      ≤ infoVelocity true (fun _ ↦ m) ε ξ := infoVelocity_local_le_gsi hε_lt hξ_pos
    _ ≤ infoVelocity true (fun _ ↦ 1) ε ξ :=
        infoVelocity_mono_msg_eventually true (Eventually.of_forall fun _ ↦ le_rfl)
          (Eventually.of_forall fun _ ↦ hm) hε_lt hξ_pos hξ_half
    _ ≤ 1 / ζ := infoVelocity_gsi_one_le_inv_zeta hε hξ_pos hξ_lim

/-- Exact local-information velocity in the sub-square-root polynomial message-size regime: under
`AssumptionErasureProb ε ζ`, for every `ρ ∈ (0, 1 / 2)`, `IsPolyMsgScaling m ρ`, and
`(1 / k ^ (1 - 2 * ρ)) * log (1 / ξ k) → 0`, `infoVelocity false m ε ξ = 1 / ζ`. -/
theorem main_local_iv_poly {m : ℕ → ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hm : IsPolyMsgScaling m ρ) {ε ξ : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    infoVelocity false m ε ξ = 1 / ζ := by
  have hε_lt : ∀ i, ε i < 1 := fun i ↦ (hε.pos_and_lt_one i).2
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine le_antisymm ?_ (le_infoVelocity_local_het_poly hm hρ0.le hρ_half hε hξ_pos hξ_lim hξ_log)
  calc infoVelocity false m ε ξ
      ≤ infoVelocity true m ε ξ := infoVelocity_local_le_gsi hε_lt hξ_pos
    _ ≤ infoVelocity true (fun _ ↦ 1) ε ξ :=
        infoVelocity_mono_msg_eventually true (Eventually.of_forall fun _ ↦ le_rfl)
          (Eventually.of_forall hm.one_le) hε_lt hξ_pos hξ_half
    _ ≤ 1 / ζ := infoVelocity_gsi_one_le_inv_zeta hε hξ_pos hξ_lim

/-- Combined characterization of local-information velocity without GSI over heterogeneous BEC
tandems in both the constant (`1 ≤ m`) and sub-square-root polynomial (`0 < ρ < 1 / 2`) regimes. -/
theorem main_local_iv {ε ξ : ℕ → ℝ} {ζ : ℝ}
    (hε : AssumptionErasureProb ε ζ)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0)) :
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0) →
      infoVelocity false (fun _ ↦ m) ε ξ = 1 / ζ) ∧
    (∀ (m : ℕ → ℕ) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → IsPolyMsgScaling m ρ →
      Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k)) atTop (𝓝 0) →
      infoVelocity false m ε ξ = 1 / ζ) :=
  ⟨fun _ hm hlog ↦ main_local_iv_const hm hε hξ_pos hξ_lim hlog,
   fun _ _ hρ0 hρ_half hm hlog ↦ main_local_iv_poly hρ0 hρ_half hm hε hξ_pos hξ_lim hlog⟩

/-! ### Information Velocity with GSI -/

/-- Exact GSI information velocity in the constant and sub-linear polynomial regimes: over a
homogeneous `BEC(ε)` tandem (`0 < ε < 1`), for every `m ≥ 1`, `ρ ∈ (0, 1)`,
`IsPolyMsgScaling m_poly ρ`, and `(1 / k) * log (1 / ξ k) → 0`, both `v^{\gsi}_m` and
`v^{\gsi}_{\poly{ρ}}` equal `1 - ε`. -/
theorem gsi_iv_const_and_poly {m : ℕ} {m_poly : ℕ → ℕ} {ρ ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hm : 1 ≤ m)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hm_poly : IsPolyMsgScaling m_poly ρ)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    infoVelocity true (fun _ ↦ m) (fun _ ↦ ε) ξ = 1 - ε ∧
      infoVelocity true m_poly (fun _ ↦ ε) ξ = 1 - ε := by
  have hAssump := assumptionErasureProb_const hε0 hε1
  have hinv : 1 / (1 / (1 - ε)) = 1 - ε := one_div_one_div (1 - ε)
  have hξ_half : ∀ᶠ k : ℕ in atTop, ξ k ≤ 1 / 2 :=
    (hξ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  refine ⟨le_antisymm ?_ (le_infoVelocity_gsi_hom_const hm hε0.le hε1 hξ_pos hξ_lim hξ_log),
    le_antisymm ?_ (le_infoVelocity_gsi_hom_poly hm_poly hρ0.le hρ1 hε0.le hε1 hξ_pos hξ_lim
      hξ_log)⟩
  · calc infoVelocity true (fun _ ↦ m) (fun _ ↦ ε) ξ
        ≤ infoVelocity true (fun _ ↦ 1) (fun _ ↦ ε) ξ :=
          infoVelocity_mono_msg_eventually true (Eventually.of_forall fun _ ↦ le_rfl)
            (Eventually.of_forall fun _ ↦ hm) (fun _ ↦ hε1) hξ_pos hξ_half
      _ ≤ 1 / (1 / (1 - ε)) := infoVelocity_gsi_one_le_inv_zeta hAssump hξ_pos hξ_lim
      _ = 1 - ε := hinv
  · calc infoVelocity true m_poly (fun _ ↦ ε) ξ
        ≤ infoVelocity true (fun _ ↦ 1) (fun _ ↦ ε) ξ :=
          infoVelocity_mono_msg_eventually true (Eventually.of_forall fun _ ↦ le_rfl)
            (Eventually.of_forall hm_poly.one_le) (fun _ ↦ hε1) hξ_pos hξ_half
      _ ≤ 1 / (1 / (1 - ε)) := infoVelocity_gsi_one_le_inv_zeta hAssump hξ_pos hξ_lim
      _ = 1 - ε := hinv

/-- GSI information velocity lower bound in the linear message-size regime: over a homogeneous
`BEC(ε)` tandem (`0 < ε < 1`), for every `α > 0`, `IsLinearMsgScaling m_lin α`, and
`(1 / k) * log (1 / ξ k) → 0`, `(1 - ε) / (1 + 2 √(α ε) + α) ≤ v^{\gsi}_{\linear{α}}`. -/
theorem gsi_iv_linear {m_lin : ℕ → ℕ} {α ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 < α)
    (hm_lin : IsLinearMsgScaling m_lin α)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    (1 - ε) / (1 + 2 * Real.sqrt (α * ε) + α) ≤ infoVelocity true m_lin (fun _ ↦ ε) ξ :=
  le_infoVelocity_gsi_hom_linear hm_lin hα hε0.le hε1 hξ_pos hξ_lim hξ_log

/-- Combined characterization and linear-regime lower bound for GSI information velocity over a
homogeneous `BEC(ε)` tandem (`0 < ε < 1`) across constant (`1 ≤ m`), polynomial (`0 < ρ < 1`),
and linear (`α > 0`) message-length scaling regimes. -/
theorem gsi_iv {ε : ℝ} {ξ : ℕ → ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0)) :
    (∀ (m : ℕ) (m_poly : ℕ → ℕ) (ρ : ℝ), 1 ≤ m → 0 < ρ → ρ < 1 → IsPolyMsgScaling m_poly ρ →
      infoVelocity true (fun _ ↦ m) (fun _ ↦ ε) ξ = 1 - ε ∧
        infoVelocity true m_poly (fun _ ↦ ε) ξ = 1 - ε) ∧
    (∀ (m_lin : ℕ → ℕ) (α : ℝ), 0 < α → IsLinearMsgScaling m_lin α →
      (1 - ε) / (1 + 2 * Real.sqrt (α * ε) + α) ≤ infoVelocity true m_lin (fun _ ↦ ε) ξ) :=
  ⟨fun _ _ _ hm hρ0 hρ1 hm_poly ↦
      gsi_iv_const_and_poly hε0 hε1 hm hρ0 hρ1 hm_poly hξ_pos hξ_lim hξ_log,
   fun _ _ hα hm_lin ↦ gsi_iv_linear hε0 hε1 hα hm_lin hξ_pos hξ_lim hξ_log⟩

/-! ### No GSI Velocity Gain Below Square-Root Message Scaling -/

/-- No GSI gain in the constant and sub-square-root polynomial regimes (`0 < ρ < 1 / 2`) over a
homogeneous `BEC(ε)` tandem: `v_m = v^{\gsi}_m` and `v_{\poly{ρ}} = v^{\gsi}_{\poly{ρ}}`. -/
theorem gsi_no_gain_sub_sqrt {m₀ : ℕ} {m : ℕ → ℕ} {ρ ε : ℝ} {ξ : ℕ → ℝ}
    (hm₀ : 1 ≤ m₀) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ0 : 0 < ρ) (hρ_half : ρ < 1 / 2) (hm : IsPolyMsgScaling m ρ)
    (hξ_pos : ∀ᶠ k : ℕ in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0))
    (hξ_log : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k))
      atTop (𝓝 0)) :
    infoVelocity false (fun _ ↦ m₀) (fun _ ↦ ε) ξ =
        infoVelocity true (fun _ ↦ m₀) (fun _ ↦ ε) ξ ∧
      infoVelocity false m (fun _ ↦ ε) ξ = infoVelocity true m (fun _ ↦ ε) ξ := by
  have hAssump := assumptionErasureProb_const hε0 hε1
  have hlog_const := tendsto_one_div_mul_log_zero_of_rpow hρ0 hξ_log
  have hloc_c := main_local_iv_const hm₀ hAssump hξ_pos hξ_lim hlog_const
  have hloc_p := main_local_iv_poly hρ0 hρ_half hm hAssump hξ_pos hξ_lim hξ_log
  obtain ⟨hgsi_c, hgsi_p⟩ := gsi_iv_const_and_poly hε0 hε1 hm₀ hρ0 (by linarith) hm
    hξ_pos hξ_lim hlog_const
  have hinv : 1 / (1 / (1 - ε)) = 1 - ε := one_div_one_div (1 - ε)
  exact ⟨by rw [hloc_c, hgsi_c, hinv], by rw [hloc_p, hgsi_p, hinv]⟩

/-! ### Heterogeneous Converse Chain -/

/-- Complete converse inequality chain across local and GSI policies and across constant (`1`,
`m`), polynomial (`ρ ∈ (0, 1)`), and linear (`α > 0`) message-length scaling regimes under
`AssumptionErasureProb ε ζ`. -/
theorem converse_hetero_gsi {ε ξ : ℕ → ℝ} {ζ α ρ : ℝ} {m : ℕ}
    {m_poly m_lin : ℕ → ℕ}
    (hε : AssumptionErasureProb ε ζ)
    (hα : 0 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hm : 1 ≤ m)
    (hm_poly : IsPolyMsgScaling m_poly ρ)
    (hm_lin : IsLinearMsgScaling m_lin α)
    (hξ_pos : ∀ᶠ (k : ℕ) in atTop, 0 < ξ k)
    (hξ_lim : Tendsto ξ atTop (𝓝 0)) :
    (infoVelocity false (fun _ ↦ 1) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
      infoVelocity false (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
      infoVelocity false m_poly ε ξ ≤ infoVelocity true m_poly ε ξ ∧
      infoVelocity false m_lin ε ξ ≤ infoVelocity true m_lin ε ξ) ∧
    (infoVelocity true m_lin ε ξ ≤ infoVelocity true m_poly ε ξ ∧
      infoVelocity true m_poly ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
      infoVelocity true (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
      infoVelocity true (fun _ ↦ 1) ε ξ ≤ 1 / ζ) :=
  infoVelocity_converse_hetero_gsi hε hα hρ0 hρ1 hm hm_poly hm_lin hξ_pos hξ_lim

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

private theorem two_step_nat_rec {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ k, P k → P (k + 2)) : ∀ k, P k := by
  intro k
  have hpair : P k ∧ P (k + 1) := by
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, hstep k ih.1⟩
  exact hpair.1

private theorem alternating_erasure_assumption :
    AssumptionErasureProb (fun i : ℕ ↦ if Even i then (1 / 3 : ℝ) else 1 / 2) (7 / 4) := by
  let ε : ℕ → ℝ := fun i ↦ if Even i then 1 / 3 else 1 / 2
  change AssumptionErasureProb ε (7 / 4)
  rw [assumptionErasureProb_iff]
  refine ⟨fun i ↦ ?_, ?_, 1 / 2, by norm_num, fun i ↦ ?_⟩
  · dsimp [ε]; split_ifs <;> norm_num
  · have hbound : ∀ k : ℕ,
        |∑ i ∈ Finset.range k, 1 / (1 - ε i) - (7 / 4 : ℝ) * (k : ℝ)| ≤ 1 / 4 := by
      refine two_step_nat_rec (by norm_num) (by dsimp [ε]; norm_num) fun k hk ↦ ?_
      have hpair : 1 / (1 - ε k) + 1 / (1 - ε (k + 1)) = 7 / 2 := by
        dsimp [ε]
        rcases Nat.even_or_odd k with he | ho
        · have hne : ¬ Even (k + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr he
          simp [he, hne]; norm_num
        · have he1 : Even (k + 1) := by
            rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.mpr ho
          have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
          simp [hne, he1]; norm_num
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_ofNat]
      have heq : (∑ i ∈ Finset.range k, 1 / (1 - ε i) + 1 / (1 - ε k) + 1 / (1 - ε (k + 1))) -
          (7 / 4 : ℝ) * ((k : ℝ) + 2) =
          (∑ i ∈ Finset.range k, 1 / (1 - ε i)) - (7 / 4 : ℝ) * (k : ℝ) := by
        linarith
      rwa [heq]
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Real.dist_eq]
    have hdiff : (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, 1 / (1 - ε i) - 7 / 4 =
        (∑ i ∈ Finset.range k, 1 / (1 - ε i) - (7 / 4 : ℝ) * (k : ℝ)) / (k : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hk_pos]
    have hinv : (1 / 4 : ℝ) / (k : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      have hk1 : ((K : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 / 4 : ℝ) / (k : ℝ)
          ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hk_pos.le
        _ ≤ 1 / ((K : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hk1
    exact ((div_le_div_of_nonneg_right (hbound k) hk_pos.le).trans hinv).trans_lt hK
  · dsimp [ε]; split_ifs <;> norm_num

private theorem inv_add_two_pos : ∀ᶠ k : ℕ in atTop, 0 < (1 / ((k : ℝ) + 2) : ℝ) :=
  Eventually.of_forall fun k ↦ by positivity

private theorem inv_add_two_tendsto_zero :
    Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem inv_add_two_log_rpow_half_tendsto_zero :
    Tendsto (fun k : ℕ ↦
        (1 / (k : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) * Real.log (1 / (1 / ((k : ℝ) + 2))))
      atTop (𝓝 0) := by
  have htend : Tendsto (fun k : ℕ ↦ (8 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    rw [one_div_one_div]
    exact mul_nonneg (by positivity) hlog_nn
  · refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    set y : ℝ := ((k : ℝ) + 2) ^ (1 / 4 : ℝ)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hk2_pos (1 / 4)
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ 4 * y := by
      have hlr : Real.log y = (1 / 4 : ℝ) * Real.log ((k : ℝ) + 2) :=
        Real.log_rpow hk2_pos (1 / 4)
      have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
      linarith
    have hy_le : y ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) := by
      have hk2_le : (k : ℝ) + 2 ≤ 4 * (k : ℝ) := by linarith
      have hrp : ((4 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) =
          (4 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) hk_pos.le
      have h4_le : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h4_le_16 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have hmono := Real.rpow_le_rpow hk2_pos.le hk2_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hrp_nn : 0 ≤ (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hk_pos.le _
      exact hmono.trans (hrp ▸ mul_le_mul_of_nonneg_right h4_le hrp_nn)
    rw [one_div_one_div, show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, one_div_mul_eq_div]
    have hnum : Real.log ((k : ℝ) + 2) ≤ 8 * (k : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hk_pos (1 / 2)).le
    have hrp_eq : (8 * (k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) ^ (1 / 2 : ℝ) =
        8 * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le,
        show (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) by
          rw [← Real.rpow_add hk_pos]; norm_num]
      field_simp [(Real.rpow_pos_of_pos hk_pos (1 / 4)).ne']
    rwa [hrp_eq] at hdiv

/-- Joint intended-domain non-vacuity witness for `main_local_iv` on the heterogeneous
alternating channel `ε_i ∈ {1/3, 1/2}` (`ζ = 7 / 4`), message lengths `m₀ = 2` and
`polyMsgSeq (1 / 4)`, and error sequence `ξ_k = 1 / (k + 2)`. -/
theorem exists_intendedDomain_main_local_iv :
    ∃ (ε ξ : ℕ → ℝ) (ζ ρ : ℝ) (m₀ : ℕ) (m : ℕ → ℕ),
      AssumptionErasureProb ε ζ ∧ 1 ≤ m₀ ∧ 0 < ρ ∧ ρ < 1 / 2 ∧ IsPolyMsgScaling m ρ ∧
      (∀ᶠ k : ℕ in atTop, 0 < ξ k) ∧ Tendsto ξ atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (1 / (k : ℝ) ^ (1 - 2 * ρ)) * Real.log (1 / ξ k)) atTop (𝓝 0) ∧
      infoVelocity false (fun _ ↦ m₀) ε ξ = 1 / ζ ∧ infoVelocity false m ε ξ = 1 / ζ := by
  let ε : ℕ → ℝ := fun i ↦ if Even i then 1 / 3 else 1 / 2
  let ξ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε := alternating_erasure_assumption
  have hlog_poly := inv_add_two_log_rpow_half_tendsto_zero
  have hlog_const := tendsto_one_div_mul_log_zero_of_rpow (by norm_num : (0 : ℝ) < 1 / 4) hlog_poly
  have hm := isPolyMsgScaling_polyMsgSeq (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨ε, ξ, 7 / 4, 1 / 4, 2, polyMsgSeq (1 / 4), hε, by omega, by norm_num, by norm_num,
    hm, inv_add_two_pos, inv_add_two_tendsto_zero, hlog_const, hlog_poly, ?_, ?_⟩
  · exact main_local_iv_const (by omega) hε inv_add_two_pos inv_add_two_tendsto_zero hlog_const
  · exact main_local_iv_poly (by norm_num) (by norm_num) hm hε inv_add_two_pos
      inv_add_two_tendsto_zero hlog_poly

/-- Joint intended-domain non-vacuity witness for `gsi_iv` on the homogeneous channel `ε = 1 / 2`,
message lengths `m₀ = 2`, `polyMsgSeq (3 / 4)`, and `linearMsgSeq 2`, and error sequence
`ξ_k = 1 / (k + 2)`. -/
theorem exists_intendedDomain_gsi_iv :
    ∃ (ε ρ α : ℝ) (m₀ : ℕ) (m_poly m_lin : ℕ → ℕ) (ξ : ℕ → ℝ),
      0 < ε ∧ ε < 1 ∧ 1 ≤ m₀ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < α ∧
      IsPolyMsgScaling m_poly ρ ∧ IsLinearMsgScaling m_lin α ∧
      (∀ᶠ k : ℕ in atTop, 0 < ξ k) ∧ Tendsto ξ atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / ξ k)) atTop (𝓝 0) ∧
      infoVelocity true (fun _ ↦ m₀) (fun _ ↦ ε) ξ = 1 - ε ∧
      infoVelocity true m_poly (fun _ ↦ ε) ξ = 1 - ε ∧
      (1 - ε) / (1 + 2 * Real.sqrt (α * ε) + α) ≤ infoVelocity true m_lin (fun _ ↦ ε) ξ := by
  let ξ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hlog := tendsto_one_div_mul_log_zero_of_rpow (by norm_num : (0 : ℝ) < 1 / 4)
    inv_add_two_log_rpow_half_tendsto_zero
  have hm_poly := isPolyMsgScaling_polyMsgSeq (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hm_lin := isLinearMsgScaling_linearMsgSeq (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨hc, hp⟩ := gsi_iv_const_and_poly (m := 2) (m_poly := polyMsgSeq (3 / 4))
    (ρ := 3 / 4) (ε := 1 / 2) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
    hm_poly inv_add_two_pos inv_add_two_tendsto_zero hlog
  have hl := gsi_iv_linear (m_lin := linearMsgSeq 2) (α := 2) (ε := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) hm_lin inv_add_two_pos inv_add_two_tendsto_zero hlog
  exact ⟨1 / 2, 3 / 4, 2, 2, polyMsgSeq (3 / 4), linearMsgSeq 2, ξ, by norm_num, by norm_num,
    by omega, by norm_num, by norm_num, by norm_num, hm_poly, hm_lin, inv_add_two_pos,
    inv_add_two_tendsto_zero, hlog, hc, hp, hl⟩

/-- Joint intended-domain non-vacuity witness for `converse_hetero_gsi` on the heterogeneous
alternating channel `ε_i ∈ {1/3, 1/2}` (`ζ = 7 / 4`), message lengths `m = 2`,
`polyMsgSeq (3 / 4)`, and `linearMsgSeq 2`, and error sequence `ξ_k = 1 / (k + 2)`. -/
theorem exists_intendedDomain_converse_hetero_gsi :
    ∃ (ε ξ : ℕ → ℝ) (ζ α ρ : ℝ) (m : ℕ) (m_poly m_lin : ℕ → ℕ),
      AssumptionErasureProb ε ζ ∧ 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧ 1 ≤ m ∧
      IsPolyMsgScaling m_poly ρ ∧ IsLinearMsgScaling m_lin α ∧
      (∀ᶠ k : ℕ in atTop, 0 < ξ k) ∧ Tendsto ξ atTop (𝓝 0) ∧
      (infoVelocity false (fun _ ↦ 1) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
        infoVelocity false (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
        infoVelocity false m_poly ε ξ ≤ infoVelocity true m_poly ε ξ ∧
        infoVelocity false m_lin ε ξ ≤ infoVelocity true m_lin ε ξ) ∧
      (infoVelocity true m_lin ε ξ ≤ infoVelocity true m_poly ε ξ ∧
        infoVelocity true m_poly ε ξ ≤ infoVelocity true (fun _ ↦ m) ε ξ ∧
        infoVelocity true (fun _ ↦ m) ε ξ ≤ infoVelocity true (fun _ ↦ 1) ε ξ ∧
        infoVelocity true (fun _ ↦ 1) ε ξ ≤ 1 / ζ) := by
  let ε : ℕ → ℝ := fun i ↦ if Even i then 1 / 3 else 1 / 2
  let ξ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε := alternating_erasure_assumption
  have hm_poly := isPolyMsgScaling_polyMsgSeq (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hm_lin := isLinearMsgScaling_linearMsgSeq (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨hloc, hgsi⟩ := converse_hetero_gsi hε (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) (by omega : 1 ≤ 2)
    hm_poly hm_lin inv_add_two_pos inv_add_two_tendsto_zero
  exact ⟨ε, ξ, 7 / 4, 2, 3 / 4, 2, polyMsgSeq (3 / 4), linearMsgSeq 2, hε, by norm_num,
    by norm_num, by norm_num, by omega, hm_poly, hm_lin, inv_add_two_pos,
    inv_add_two_tendsto_zero, hloc, hgsi⟩

end Papers.arxiv_2604_13588
