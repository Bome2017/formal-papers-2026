module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.UniformThreshold

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Uniform Splitting Limit and Concrete Parameter Validations

Formalization of the `M → ∞` asymptotic splitting threshold analysis and concrete parameter
checks in `GPI_Scheme.tex`: scaling `R = γ * M`, limits leading to
`l ^ l * γ ^ l = exp (l + 1 / γ)`, existence and uniqueness of the universal constant
`w_* ∈ (3.5911, 3.5912)` with `w_* = exp (1 + 1 / w_*)`, strict monotonicity of `γ_*(l)`,
convergence `uniformRCrit l M / M → γ_*(l)`, and concrete interval-splitting checks matching the
numerical tables and figures.

## Main declarations

  - `abs_uniformMacroAmp_critRho_scaled_eq_one_iff`, `tendsto_uniformScaledLHS`,
    `tendsto_uniformScaledRHS`, `transcendental_limit_iff`: `M → ∞` asymptotic limit equations.
  - `existsUnique_uniformBaseSplittingConst`, `uniformBaseSplittingConst`,
    `uniformBaseSplittingConst_tight_bounds`, `uniformSplittingGamma`,
    `uniformSplittingGamma_spec`, `uniformSplittingGamma_unique`,
    `uniformSplittingGamma_strictAnti`, `uniformSplittingGamma_mul_bracket`,
    `tendsto_uniformRCrit_div`: asymptotic splitting constant `γ_*(l)` and convergence of
    `uniformRCrit l M / M`.
  - `uniformSplittingGamma_table_brackets`, `uniformRCrit_M20_brackets`,
    `uniform_l4_M8_fig_cases`: finite-`M` splitting thresholds and `l = 4, M = 8` checks.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:M_gamma_k}`--`\label{eqn:M_Critical_Transidental}`,
    `\label{fig:Stability_lm4_Mn8_Uniform_R}`.

## Formalization Notes

None in the asymptotic limit analysis and numerical validations below.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2608_02419

/-! ### Asymptotic `M → ∞` Transcendental Limit -/

section AsymptoticSplittingLimit

/-- Scaled critical-peak equation under `R = γ * M`:
`(1 + 1 / (γ * M)) ^ M = l ^ l * γ ^ l * (M / (M + l)) ^ (l + M)`. -/
theorem abs_uniformMacroAmp_critRho_scaled_eq_one_iff (l : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {γ : ℝ} (hγ : 0 < γ) :
    |uniformMacroAmp l M (γ * M) (uniformCritRho l M (γ * M))| = 1 ↔
      (1 + 1 / (γ * M)) ^ M =
        (l : ℝ) ^ l * γ ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ (l + M) := by
  have hR : 0 < γ * M := mul_pos hγ (Nat.cast_pos.mpr hM)
  rw [abs_uniformMacroAmp_critRho_eq_one_iff l M hR,
    show (l : ℝ) ^ l * (γ * M / ((M : ℝ) + l)) ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ M =
      (l : ℝ) ^ l * γ ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ (l + M) by
      rw [mul_div_assoc, mul_pow, pow_add]; ring]

/-- Limit of the scaled LHS `(1 + 1 / (γ * M)) ^ M → exp (1 / γ)` as `M → ∞`. -/
theorem tendsto_uniformScaledLHS {γ : ℝ} :
    Filter.Tendsto (fun M : ℕ ↦ (1 + 1 / (γ * (M : ℝ))) ^ M)
      Filter.atTop (𝓝 (Real.exp (1 / γ))) := by
  have heq : (fun M : ℕ ↦ (1 + 1 / (γ * (M : ℝ))) ^ M) =
      fun M : ℕ ↦ (1 + (1 / γ) / (M : ℝ)) ^ M := funext fun M ↦ by ring_nf
  rw [heq]
  exact Real.tendsto_one_add_div_pow_exp (1 / γ)

/-- Limit of the scaled RHS `l ^ l * γ ^ l * (M / (M + l)) ^ (l + M) → l ^ l * γ ^ l * exp (-l)`
as `M → ∞`. -/
theorem tendsto_uniformScaledRHS (l : ℕ) (γ : ℝ) :
    Filter.Tendsto
      (fun M : ℕ ↦ (l : ℝ) ^ l * γ ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ (l + M))
      Filter.atTop (𝓝 ((l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ)))) := by
  have h1 : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) / ((M : ℝ) + l)) ^ l) Filter.atTop (𝓝 1) := by
    have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 + (l : ℝ) / (M : ℝ))⁻¹) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop)).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        ((M : ℝ) / ((M : ℝ) + l)) ^ l = ((1 + (l : ℝ) / (M : ℝ))⁻¹) ^ l :=
      Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
        congr 1; field_simp [hM_ne]⟩
    have hp := hinv.pow l
    rw [one_pow] at hp
    exact hp.congr' (hev.mono fun _ h ↦ h.symm)
  have h2 : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) / ((M : ℝ) + l)) ^ M)
      Filter.atTop (𝓝 (Real.exp (-(l : ℝ)))) := by
    have hexp := (Real.tendsto_one_add_div_pow_exp (l : ℝ)).inv₀ (Real.exp_ne_zero _)
    rw [← Real.exp_neg] at hexp
    have hev : ∀ᶠ M : ℕ in Filter.atTop,
        ((M : ℝ) / ((M : ℝ) + l)) ^ M = ((1 + (l : ℝ) / (M : ℝ)) ^ M)⁻¹ :=
      Filter.eventually_atTop.mpr ⟨1, fun M hM ↦ by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
        rw [← inv_pow]; congr 1; field_simp [hM_ne]⟩
    exact hexp.congr' (hev.mono fun _ h ↦ h.symm)
  simpa [pow_add] using tendsto_const_nhds.mul (h1.mul h2)

/-- Equivalence of the asymptotic limit equality with `(l * γ) ^ l = exp (l + 1 / γ)`. -/
theorem transcendental_limit_iff (l : ℕ) (γ : ℝ) :
    Real.exp (1 / γ) = (l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ)) ↔
      ((l : ℝ) * γ) ^ l = Real.exp ((l : ℝ) + 1 / γ) := by
  have hexp_pos : 0 < Real.exp (l : ℝ) := Real.exp_pos _
  rw [← mul_pow, Real.exp_add]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc ((l : ℝ) * γ) ^ l = ((l : ℝ) * γ) ^ l * Real.exp (-(l : ℝ)) * Real.exp (l : ℝ) := by
          rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne', mul_one]
      _ = Real.exp (l : ℝ) * Real.exp (1 / γ) := by rw [← h, mul_comm]
  · calc Real.exp (1 / γ) = Real.exp (l : ℝ) * Real.exp (1 / γ) * Real.exp (-(l : ℝ)) := by
          rw [mul_comm (Real.exp (l : ℝ)), mul_assoc, Real.exp_neg,
            mul_inv_cancel₀ hexp_pos.ne', mul_one]
      _ = ((l : ℝ) * γ) ^ l * Real.exp (-(l : ℝ)) := by rw [← h]

private lemma strictMonoOn_log_sub_inv :
    StrictMonoOn (fun w : ℝ ↦ Real.log w - 1 - 1 / w) (Set.Ioi 0) := fun _ hw₁ _ _ hlt ↦ by
  linarith [Real.log_lt_log hw₁ hlt, one_div_lt_one_div_of_lt hw₁ hlt]

private lemma exp_bounds_359_360 :
    (359 / 100 : ℝ) < Real.exp (1 + 100 / 359) ∧ Real.exp (1 + 5 / 18) < (360 / 100 : ℝ) := by
  have h1l : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1u : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2l : (1 + (100 / 359 : ℝ) + (100 / 359) ^ 2 / 2 + (100 / 359) ^ 3 / 6) ≤
      Real.exp (100 / 359) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg (by norm_num) 4
  have h2u : Real.exp (5 / 18) ≤
      (1 + (5 / 18 : ℝ) + (5 / 18) ^ 2 / 2 + (5 / 18) ^ 3 / 6) +
        (5 / 18) ^ 4 * (4 + 1) / (24 * 4) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.exp_bound' (x := (5 / 18 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by decide)
  rw [Real.exp_add, Real.exp_add]
  exact ⟨by nlinarith, by nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (5 / 18 : ℝ)]⟩

/-- Existence and uniqueness of the base splitting constant `w_* ∈ (3.59, 3.60)` solving
`w = exp (1 + 1 / w)`. -/
theorem existsUnique_uniformBaseSplittingConst :
    ∃! w : ℝ, 0 < w ∧ w = Real.exp (1 + 1 / w) ∧ 3.59 < w ∧ w < 3.60 := by
  let f : ℝ → ℝ := fun w ↦ Real.log w - 1 - 1 / w
  have hf_cont : ContinuousOn f (Set.Icc (359 / 100) (360 / 100)) :=
    ((Real.continuousOn_log.mono fun _ hw ↦ ne_of_gt (by linarith [hw.1])).sub
      continuousOn_const).sub
      (continuousOn_const.div continuousOn_id fun _ hw ↦ ne_of_gt (by linarith [hw.1]))
  have hf_lo : f (359 / 100) < 0 := by
    have hlog : Real.log (359 / 100) < 1 + 100 / 359 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact exp_bounds_359_360.1
    dsimp [f]; rw [show 1 / (359 / 100 : ℝ) = 100 / 359 by norm_num]; linarith
  have hf_hi : 0 < f (360 / 100) := by
    have hlog : 1 + 5 / 18 < Real.log (360 / 100) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact exp_bounds_359_360.2
    dsimp [f]; rw [show 1 / (360 / 100 : ℝ) = 5 / 18 by norm_num]; linarith
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (by norm_num : (359 / 100 : ℝ) ≤ 360 / 100)
    hf_cont (⟨hf_lo.le, hf_hi.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
  have hw_gt : 3.59 < w := lt_of_le_of_ne (by linarith [hw_mem.1]) fun h ↦ by
    rw [show (359 / 100 : ℝ) = 3.59 by norm_num, h] at hf_lo; linarith
  have hw_lt : w < 3.60 := lt_of_le_of_ne (by linarith [hw_mem.2]) fun h ↦ by
    rw [show (360 / 100 : ℝ) = 3.60 by norm_num, ← h] at hf_hi; linarith
  have hw_pos : 0 < w := by linarith
  have hw_exp : w = Real.exp (1 + 1 / w) := by
    have : Real.log w = 1 + 1 / w := by dsimp [f] at hw_eq; linarith
    rw [← this, Real.exp_log hw_pos]
  refine ⟨w, ⟨hw_pos, hw_exp, hw_gt, hw_lt⟩, fun w' ⟨hw'_pos, hw'_exp, _, _⟩ ↦ ?_⟩
  have hw'_f : f w' = 0 := by dsimp [f]; nth_rw 1 [hw'_exp]; rw [Real.log_exp]; ring
  exact strictMonoOn_log_sub_inv.injOn hw'_pos hw_pos (hw'_f.trans hw_eq.symm)

/-- Canonical base splitting constant `w_* ∈ (3.59, 3.60)` solving `w_* = exp (1 + 1 / w_*)`. -/
noncomputable def uniformBaseSplittingConst : ℝ :=
  Classical.choose existsUnique_uniformBaseSplittingConst.exists

/-- Defining properties of `uniformBaseSplittingConst`: positivity, fixed-point equation, and
`3.59 < w_* < 3.60`. -/
theorem uniformBaseSplittingConst_spec :
    0 < uniformBaseSplittingConst ∧
      uniformBaseSplittingConst = Real.exp (1 + 1 / uniformBaseSplittingConst) ∧
      3.59 < uniformBaseSplittingConst ∧ uniformBaseSplittingConst < 3.60 :=
  Classical.choose_spec existsUnique_uniformBaseSplittingConst.exists

private lemma uniformBaseSplittingConst_unique {w : ℝ} (hw : 0 < w)
    (heq : w = Real.exp (1 + 1 / w)) : w = uniformBaseSplittingConst := by
  have hlog : Real.log w - 1 - 1 / w = 0 := by nth_rw 1 [heq]; rw [Real.log_exp]; ring
  have hb := uniformBaseSplittingConst_spec
  have hlog_b : Real.log uniformBaseSplittingConst - 1 - 1 / uniformBaseSplittingConst = 0 := by
    nth_rw 1 [hb.2.1]; rw [Real.log_exp]; ring
  exact strictMonoOn_log_sub_inv.injOn hw hb.1 (hlog.trans hlog_b.symm)

/-- Tight bracket `3.5911 < uniformBaseSplittingConst < 3.5912` via degree-6 Taylor bounds. -/
theorem uniformBaseSplittingConst_tight_bounds :
    3.5911 < uniformBaseSplittingConst ∧ uniformBaseSplittingConst < 3.5912 := by
  have h1l : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1u : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlo_exp : (35911 / 10000 : ℝ) < Real.exp (1 + 10000 / 35911) := by
    have ht : (∑ k ∈ Finset.range 6, (10000 / 35911 : ℝ) ^ k / (Nat.factorial k)) ≤
        Real.exp (10000 / 35911) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 6
    have hnum : (35911 / 10000 : ℝ) <
        (2.7182818283 : ℝ) * ∑ k ∈ Finset.range 6, (10000 / 35911 : ℝ) ^ k / (Nat.factorial k) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    rw [Real.exp_add]
    exact lt_of_lt_of_le hnum (mul_le_mul h1l.le ht (by norm_num) (Real.exp_pos 1).le)
  have hhi_exp : Real.exp (1 + 1250 / 4489) < (35912 / 10000 : ℝ) := by
    have ht : Real.exp (1250 / 4489) ≤
        (∑ k ∈ Finset.range 6, (1250 / 4489 : ℝ) ^ k / (Nat.factorial k)) +
          (1250 / 4489 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6) * 6) :=
      Real.exp_bound' (x := (1250 / 4489 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
    have hnum : (2.7182818286 : ℝ) *
        ((∑ k ∈ Finset.range 6, (1250 / 4489 : ℝ) ^ k / (Nat.factorial k)) +
          (1250 / 4489 : ℝ) ^ 6 * (6 + 1) / ((Nat.factorial 6) * 6)) <
        (35912 / 10000 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    rw [Real.exp_add]
    exact lt_of_le_of_lt
      (mul_le_mul h1u.le ht (Real.exp_pos _).le (by norm_num)) hnum
  have hb := uniformBaseSplittingConst_spec
  have hfb : Real.log uniformBaseSplittingConst - 1 - 1 / uniformBaseSplittingConst = 0 := by
    nth_rw 1 [hb.2.1]; rw [Real.log_exp]; ring
  have hlo : 3.5911 < uniformBaseSplittingConst := by
    have hlt_f : Real.log (35911 / 10000) - 1 - 1 / (35911 / 10000) <
        Real.log uniformBaseSplittingConst - 1 - 1 / uniformBaseSplittingConst := by
      have hlog : Real.log (35911 / 10000) < 1 + 10000 / 35911 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hlo_exp
      rw [hfb, show 1 / (35911 / 10000 : ℝ) = 10000 / 35911 by norm_num]; linarith
    by_contra hle; rw [not_lt] at hle
    exact (strictMonoOn_log_sub_inv.monotoneOn hb.1 (by norm_num)
      (by norm_num at hle ⊢; exact hle)).not_gt hlt_f
  have hhi : uniformBaseSplittingConst < 3.5912 := by
    have hlt_f : Real.log uniformBaseSplittingConst - 1 - 1 / uniformBaseSplittingConst <
        Real.log (35912 / 10000) - 1 - 1 / (35912 / 10000) := by
      have hlog : 1 + 1250 / 4489 < Real.log (35912 / 10000) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hhi_exp
      rw [hfb, show 1 / (35912 / 10000 : ℝ) = 1250 / 4489 by norm_num]; linarith
    by_contra hge; rw [not_lt] at hge
    exact (strictMonoOn_log_sub_inv.monotoneOn (by norm_num) hb.1
      (by norm_num at hge ⊢; exact hge)).not_gt hlt_f
  exact ⟨hlo, hhi⟩

/-- Unique positive asymptotic splitting parameter `γ_*(l)` solving `(l * γ) ^ l = exp (l + 1 / γ)`
for `1 ≤ l` (and `0` when `l = 0`). -/
noncomputable def uniformSplittingGamma (l : ℕ) : ℝ :=
  if l = 0 then 0 else uniformBaseSplittingConst / (l : ℝ)

lemma uniformSplittingGamma_of_pos {l : ℕ} (hl : 1 ≤ l) :
    uniformSplittingGamma l = uniformBaseSplittingConst / (l : ℝ) := by
  rw [uniformSplittingGamma]; split_ifs with h
  · omega
  · rfl

/-- Positivity `0 < uniformSplittingGamma l` for `1 ≤ l`. -/
theorem uniformSplittingGamma_pos {l : ℕ} (hl : 1 ≤ l) : 0 < uniformSplittingGamma l := by
  rw [uniformSplittingGamma_of_pos hl]
  exact div_pos uniformBaseSplittingConst_spec.1 (Nat.cast_pos.mpr hl)

/-- Transcendental equation `(l * γ_*(l)) ^ l = exp (l + 1 / γ_*(l))` for `1 ≤ l`. -/
theorem uniformSplittingGamma_spec {l : ℕ} (hl : 1 ≤ l) :
    ((l : ℝ) * uniformSplittingGamma l) ^ l =
      Real.exp ((l : ℝ) + 1 / uniformSplittingGamma l) := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)
  have hmul : (l : ℝ) * uniformSplittingGamma l = uniformBaseSplittingConst := by
    rw [uniformSplittingGamma_of_pos hl, mul_div_cancel₀ _ hl_ne]
  have hinv : 1 / uniformSplittingGamma l = (l : ℝ) * (1 / uniformBaseSplittingConst) := by
    rw [← hmul]; field_simp [hl_ne, uniformBaseSplittingConst_spec.1.ne']
  rw [hmul, hinv, show (l : ℝ) + (l : ℝ) * (1 / uniformBaseSplittingConst) =
      (l : ℝ) * (1 + 1 / uniformBaseSplittingConst) by ring, Real.exp_nat_mul]
  congr 1; exact uniformBaseSplittingConst_spec.2.1

/-- Uniqueness of the positive solution `γ_*(l)` to `(l * γ) ^ l = exp (l + 1 / γ)`. -/
theorem uniformSplittingGamma_unique {l : ℕ} (hl : 1 ≤ l) {γ : ℝ} (hγ : 0 < γ)
    (heq : ((l : ℝ) * γ) ^ l = Real.exp ((l : ℝ) + 1 / γ)) :
    γ = uniformSplittingGamma l := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hw_pos : 0 < (l : ℝ) * γ := mul_pos hl_pos hγ
  have hlog := congrArg Real.log heq
  rw [Real.log_pow, Real.log_exp] at hlog
  have hlog' : Real.log ((l : ℝ) * γ) = 1 + 1 / ((l : ℝ) * γ) := by
    exact mul_left_cancel₀ hl_pos.ne' (by rw [hlog]; field_simp [hl_pos.ne', hγ.ne'])
  have hw_eq : (l : ℝ) * γ = Real.exp (1 + 1 / ((l : ℝ) * γ)) := by
    rw [← hlog', Real.exp_log hw_pos]
  rw [uniformSplittingGamma_of_pos hl]
  exact (eq_div_iff hl_pos.ne').mpr (by
    rw [mul_comm]; exact uniformBaseSplittingConst_unique hw_pos hw_eq)

/-- Monotonicity: `1 ≤ l₁ < l₂ → γ_*(l₂) < γ_*(l₁)`. -/
theorem uniformSplittingGamma_strictAnti {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hlt : l₁ < l₂) :
    uniformSplittingGamma l₂ < uniformSplittingGamma l₁ := by
  rw [uniformSplittingGamma_of_pos (hl₁.trans hlt.le), uniformSplittingGamma_of_pos hl₁]
  exact div_lt_div_of_pos_left uniformBaseSplittingConst_spec.1 (Nat.cast_pos.mpr hl₁)
    (Nat.cast_lt.mpr hlt)

/-- Rigorous bracket `3.59 < l * γ_*(l) < 3.60`. -/
theorem uniformSplittingGamma_mul_bracket {l : ℕ} (hl : 1 ≤ l) :
    3.59 < (l : ℝ) * uniformSplittingGamma l ∧ (l : ℝ) * uniformSplittingGamma l < 3.60 := by
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)
  rw [uniformSplittingGamma_of_pos hl, mul_div_cancel₀ _ hl_ne]
  exact ⟨uniformBaseSplittingConst_spec.2.2.1, uniformBaseSplittingConst_spec.2.2.2⟩

/-- Asymptotic convergence `uniformRCrit l M / M → uniformSplittingGamma l` as `M → ∞`. -/
theorem tendsto_uniformRCrit_div {l : ℕ} (hl : 1 ≤ l) :
    Filter.Tendsto (fun M : ℕ ↦ uniformRCrit l M / (M : ℝ))
      Filter.atTop (𝓝 (uniformSplittingGamma l)) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hγ_pos : 0 < uniformSplittingGamma l := uniformSplittingGamma_pos hl
  have hwb_eq : (l : ℝ) * uniformSplittingGamma l = uniformBaseSplittingConst := by
    rw [uniformSplittingGamma_of_pos hl, mul_div_cancel₀ _ hl_pos.ne']
  have hwb_log : Real.log uniformBaseSplittingConst - 1 - 1 / uniformBaseSplittingConst = 0 := by
    nth_rw 1 [uniformBaseSplittingConst_spec.2.1]; rw [Real.log_exp]; ring
  have hcmp : ∀ γ : ℝ, 0 < γ →
      ((γ < uniformSplittingGamma l →
        (l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ)) < Real.exp (1 / γ)) ∧
       (uniformSplittingGamma l < γ →
        Real.exp (1 / γ) < (l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ)))) := fun γ hγ ↦ by
    have hw_pos : 0 < (l : ℝ) * γ := mul_pos hl_pos hγ
    have hwb_pos : 0 < uniformBaseSplittingConst := uniformBaseSplittingConst_spec.1
    have hexp_l : 0 < Real.exp (l : ℝ) := Real.exp_pos _
    constructor
    · intro hlt
      have hm := strictMonoOn_log_sub_inv hw_pos hwb_pos (by
        rw [← hwb_eq]; exact mul_lt_mul_of_pos_left hlt hl_pos)
      have hlog : (l : ℝ) * Real.log ((l : ℝ) * γ) < (l : ℝ) + 1 / γ := by
        have h1 : Real.log ((l : ℝ) * γ) < 1 + 1 / ((l : ℝ) * γ) := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hl_pos
        rwa [show (l : ℝ) * (1 + 1 / ((l : ℝ) * γ)) = (l : ℝ) + 1 / γ by
          field_simp [hl_pos.ne', hγ.ne']] at h2
      have hexp := Real.exp_lt_exp.mpr hlog
      rw [← Real.log_pow, Real.exp_log (pow_pos hw_pos l), Real.exp_add, mul_pow] at hexp
      calc (l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ))
          < Real.exp (l : ℝ) * Real.exp (1 / γ) * Real.exp (-(l : ℝ)) :=
            mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
        _ = Real.exp (1 / γ) := by
            rw [mul_comm (Real.exp (l : ℝ)), mul_assoc, Real.exp_neg,
              mul_inv_cancel₀ hexp_l.ne', mul_one]
    · intro hgt
      have hm := strictMonoOn_log_sub_inv hwb_pos hw_pos (by
        rw [← hwb_eq]; exact mul_lt_mul_of_pos_left hgt hl_pos)
      have hlog : (l : ℝ) + 1 / γ < (l : ℝ) * Real.log ((l : ℝ) * γ) := by
        have h1 : 1 + 1 / ((l : ℝ) * γ) < Real.log ((l : ℝ) * γ) := by linarith
        have h2 := mul_lt_mul_of_pos_left h1 hl_pos
        rwa [show (l : ℝ) * (1 + 1 / ((l : ℝ) * γ)) = (l : ℝ) + 1 / γ by
          field_simp [hl_pos.ne', hγ.ne']] at h2
      have hexp := Real.exp_lt_exp.mpr hlog
      rw [← Real.log_pow, Real.exp_log (pow_pos hw_pos l), Real.exp_add, mul_pow] at hexp
      calc Real.exp (1 / γ)
          = Real.exp (l : ℝ) * Real.exp (1 / γ) * Real.exp (-(l : ℝ)) := by
            rw [mul_comm (Real.exp (l : ℝ)), mul_assoc, Real.exp_neg,
              mul_inv_cancel₀ hexp_l.ne', mul_one]
        _ < (l : ℝ) ^ l * γ ^ l * Real.exp (-(l : ℝ)) :=
            mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := min (ε / 2) (uniformSplittingGamma l / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hγ_pos)
  let γ₁ := uniformSplittingGamma l - δ
  let γ₂ := uniformSplittingGamma l + δ
  have hγ₁_pos : 0 < γ₁ := by have := min_le_right (ε / 2) (uniformSplittingGamma l / 2); linarith
  have hγ₂_pos : 0 < γ₂ := by linarith
  have hev1 := (tendsto_uniformScaledRHS l γ₁).eventually_lt tendsto_uniformScaledLHS
    ((hcmp γ₁ hγ₁_pos).1 (by linarith))
  have hev2 := (tendsto_uniformScaledLHS (γ := γ₂)).eventually_lt (tendsto_uniformScaledRHS l γ₂)
    ((hcmp γ₂ hγ₂_pos).2 (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hev1.and (hev2.and (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)))
  refine ⟨N, fun M hM_ge ↦ ?_⟩
  obtain ⟨h1, h2, hM1⟩ := hN M hM_ge
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hfac : ∀ γ : ℝ,
      (l : ℝ) ^ l * (γ * M / ((M : ℝ) + l)) ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ M =
      (l : ℝ) ^ l * γ ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ (l + M) := fun γ ↦ by
    rw [mul_div_assoc, mul_pow, pow_add]; ring
  have hr1 : γ₁ * M < uniformRCrit l M := by
    rw [(uniformRCrit_cmp_iff hl hM1 (mul_pos hγ₁_pos hM_pos)).1,
      ← mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (1 + 1 / (γ₁ * (M : ℝ))) ^ M),
      abs_uniformMacroAmp_critRho_mul_pow l M (mul_pos hγ₁_pos hM_pos), hfac γ₁, one_mul]
    exact h1
  have hr2 : uniformRCrit l M < γ₂ * M := by
    rw [(uniformRCrit_cmp_iff hl hM1 (mul_pos hγ₂_pos hM_pos)).2.2,
      ← mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < (1 + 1 / (γ₂ * (M : ℝ))) ^ M),
      abs_uniformMacroAmp_critRho_mul_pow l M (mul_pos hγ₂_pos hM_pos), hfac γ₂, one_mul]
    exact h2
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(lt_div_iff₀ hM_pos).mpr hr1], by linarith [(div_lt_iff₀ hM_pos).mpr hr2]⟩

end AsymptoticSplittingLimit

/-! ### Concrete Parameter Brackets and Finite-`M` Splitting Validations -/

section ConcreteUniformValidations

/-- Tight brackets for `uniformSplittingGamma l` at `l = 1, 2, 3, 4` matching 4-decimal
tabulations (`3.5911`, `1.7956`, `1.1970`, `0.8978`). -/
theorem uniformSplittingGamma_table_brackets :
    (3.5911 < uniformSplittingGamma 1 ∧ uniformSplittingGamma 1 < 3.5912) ∧
    (1.79555 < uniformSplittingGamma 2 ∧ uniformSplittingGamma 2 < 1.7956) ∧
    (1.1970 < uniformSplittingGamma 3 ∧ uniformSplittingGamma 3 < 1.1971) ∧
    (0.897775 < uniformSplittingGamma 4 ∧ uniformSplittingGamma 4 < 0.8978) := by
  have ⟨hlo, hhi⟩ := uniformBaseSplittingConst_tight_bounds
  rw [uniformSplittingGamma_of_pos (by decide : 1 ≤ 1),
    uniformSplittingGamma_of_pos (by decide : 1 ≤ 2),
    uniformSplittingGamma_of_pos (by decide : 1 ≤ 3),
    uniformSplittingGamma_of_pos (by decide : 1 ≤ 4)]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Finite-`M = 20` transition brackets for `l = 1, 2, 3`: single connected interval at `R_s`
and disconnected two-interval splitting at `R_d`. -/
theorem uniformRCrit_M20_brackets :
    (73.1 < uniformRCrit 1 20 ∧ uniformRCrit 1 20 < 73.2 ∧
      IsConnected (uniformRealStabilityRegion 1 20 73.1) ∧
      ¬ IsPreconnected (uniformRealStabilityRegion 1 20 73.2)) ∧
    (37.19 < uniformRCrit 2 20 ∧ uniformRCrit 2 20 < 37.20 ∧
      IsConnected (uniformRealStabilityRegion 2 20 37.19) ∧
      ¬ IsPreconnected (uniformRealStabilityRegion 2 20 37.20)) ∧
    (25.22 < uniformRCrit 3 20 ∧ uniformRCrit 3 20 < 25.23 ∧
      IsConnected (uniformRealStabilityRegion 3 20 25.22) ∧
      ¬ IsPreconnected (uniformRealStabilityRegion 3 20 25.23)) := by
  have chk_lt : ∀ {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R),
      |uniformMacroAmp l M R (uniformCritRho l M R)| < 1 →
        R < uniformRCrit l M ∧ IsConnected (uniformRealStabilityRegion l M R) :=
    fun {_ _} hl hM {_} hR hp ↦
      let hlt := (uniformRCrit_cmp_iff hl hM hR).1.mpr hp
      ⟨hlt, isConnected_uniformRealStabilityRegion_of_le hl hM hR hlt.le⟩
  have chk_gt : ∀ {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R),
      1 < |uniformMacroAmp l M R (uniformCritRho l M R)| →
        uniformRCrit l M < R ∧ ¬ IsPreconnected (uniformRealStabilityRegion l M R) :=
    fun {_ _} hl hM {_} hR hp ↦
      let hgt := (uniformRCrit_cmp_iff hl hM hR).2.2.mpr hp
      ⟨hgt, not_isPreconnected_uniformRealStabilityRegion_of_gt hl hM hgt⟩
  have h1a := chk_lt (l := 1) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 73.1)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  have h1b := chk_gt (l := 1) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 73.2)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  have h2a := chk_lt (l := 2) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 37.19)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  have h2b := chk_gt (l := 2) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 37.20)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  have h3a := chk_lt (l := 3) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 25.22)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  have h3b := chk_gt (l := 3) (M := 20) (by decide) (by decide) (by norm_num : (0 : ℝ) < 25.23)
    (by rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num)
  exact ⟨⟨h1a.1, h1b.1, h1a.2, h1b.2⟩, ⟨h2a.1, h2b.1, h2a.2, h2b.2⟩, ⟨h3a.1, h3b.1, h3a.2, h3b.2⟩⟩

/-- Concrete splitting transition for `l = 4, M = 8`: `R = 6` and `R = 8` lie below
`R_critical` (connected), whereas `R = 10` exceeds `R_critical` (two disconnected intervals). -/
theorem uniform_l4_M8_fig_cases :
    (6 < uniformRCrit 4 8 ∧ IsConnected (uniformRealStabilityRegion 4 8 6)) ∧
    (8 < uniformRCrit 4 8 ∧ IsConnected (uniformRealStabilityRegion 4 8 8)) ∧
    (uniformRCrit 4 8 < 10 ∧ ¬ IsPreconnected (uniformRealStabilityRegion 4 8 10)) := by
  have h6p : |uniformMacroAmp 4 8 6 (uniformCritRho 4 8 6)| < 1 := by
    rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num
  have h8p : |uniformMacroAmp 4 8 8 (uniformCritRho 4 8 8)| < 1 := by
    rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num
  have h10p : 1 < |uniformMacroAmp 4 8 10 (uniformCritRho 4 8 10)| := by
    rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num
  have h6 := (uniformRCrit_cmp_iff (l := 4) (M := 8) (by decide) (by decide)
    (R := 6) (by norm_num)).1.mpr h6p
  have h8 := (uniformRCrit_cmp_iff (l := 4) (M := 8) (by decide) (by decide)
    (R := 8) (by norm_num)).1.mpr h8p
  have h10 := (uniformRCrit_cmp_iff (l := 4) (M := 8) (by decide) (by decide)
    (R := 10) (by norm_num)).2.2.mpr h10p
  exact ⟨⟨h6, isConnected_uniformRealStabilityRegion_of_le (by decide) (by decide) (by norm_num)
      h6.le⟩,
    ⟨h8, isConnected_uniformRealStabilityRegion_of_le (by decide) (by decide) (by norm_num)
      h8.le⟩,
    ⟨h10, not_isPreconnected_uniformRealStabilityRegion_of_gt (by decide) (by decide) h10⟩⟩

end ConcreteUniformValidations

end Papers.arxiv_2608_02419
