module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28814.GeneralBound

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Main Disk Wiman-Valiron Inequalities and Extensions

This module formalizes Sections 1, 4, and 5.2 of Víctor J. Maciá's paper
*"Wiman-Valiron inequalities in the unit disk outside sets of finite logarithmic measure"*
(`arXiv:2609.28814v3`):

1. **Main iterated-logarithm Wiman-Valiron inequality** (`thm:disk_wiman_valiron`,
   `eq:disk_iterated`, L101–111, L546–560): `disk_wiman_valiron` and
   `disk_wiman_valiron_exists_const` with absolute constant `C = 64 * Real.sqrt 3`.
2. **Power estimate** (`cor:power`, `eq:disk_power`, L113–119, L562–569):
   `disk_wiman_valiron_power`.
3. **Common exceptional set remark** (`L571–598`):
   `disk_wiman_valiron_common_exceptional_set`, producing a single exceptional set `E` with
   `diskLogMeasure E ≤ 1 / 2` independent of `n ≥ 2` and `δ > 0`.
4. **Two-auxiliary-function composition estimate** (`cor:two_auxiliary`,
   `eq:two_auxiliary_majorant`, `eq:two_auxiliary`, L601–649):
   `disk_two_auxiliary_functions` with absolute constant `C = 32 / 3`.
5. **General radius `0 < R` and bounded nonzero analytic functions** (Section 5.2, L815–827):
   `general_L_bound_radius`, `disk_wiman_valiron_radius`, `disk_wiman_valiron_power_radius`,
   `disk_two_auxiliary_functions_radius`, `disk_wiman_valiron_common_exceptional_set_radius`,
   and `general_L_bound_of_bdd_ne_zero`, `disk_wiman_valiron_of_bdd_ne_zero`,
   `disk_wiman_valiron_power_of_bdd_ne_zero`, `disk_two_auxiliary_of_bdd_ne_zero`.

## Main declarations

- `Papers.arxiv_2609_28814.disk_wiman_valiron`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_exists_const`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_power`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_common_exceptional_set`
- `Papers.arxiv_2609_28814.disk_two_auxiliary_functions`
- `Papers.arxiv_2609_28814.general_L_bound_radius`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_radius`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_power_radius`
- `Papers.arxiv_2609_28814.disk_two_auxiliary_functions_radius`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_common_exceptional_set_radius`
- `Papers.arxiv_2609_28814.general_L_bound_of_bdd_ne_zero`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_of_bdd_ne_zero`
- `Papers.arxiv_2609_28814.disk_wiman_valiron_power_of_bdd_ne_zero`
- `Papers.arxiv_2609_28814.disk_two_auxiliary_of_bdd_ne_zero`

## Source correspondence

- Theorem `thm:disk_wiman_valiron` (`eq:disk_iterated`, L101–111, L546–560):
  `disk_wiman_valiron`, `disk_wiman_valiron_exists_const`.
- Corollary `cor:power` (`eq:disk_power`, L113–119, L562–569):
  `disk_wiman_valiron_power`.
- Remark on a common exceptional set (L571–598):
  `disk_wiman_valiron_common_exceptional_set`.
- Corollary `cor:two_auxiliary` (`eq:two_auxiliary_majorant`, `eq:two_auxiliary`, L601–649):
  `disk_two_auxiliary_functions`.
- Section 5.2 (L815–827): `general_L_bound_radius`, `disk_wiman_valiron_radius`,
  `disk_wiman_valiron_power_radius`, `disk_two_auxiliary_functions_radius`,
  `disk_wiman_valiron_common_exceptional_set_radius`, `general_L_bound_of_bdd_ne_zero`,
  `disk_wiman_valiron_of_bdd_ne_zero`, `disk_wiman_valiron_power_of_bdd_ne_zero`,
  `disk_two_auxiliary_of_bdd_ne_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. Main Wiman-Valiron theorem (`thm:disk_wiman_valiron`) & power estimate (`cor:power`) -/

section MainUnitDisk

private lemma normGrowthCoeff_nonneg {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ normGrowthCoeff f t := by
  rw [normGrowthCoeff_def]
  exact div_nonneg (maxTerm_nonneg hf ht0 ht1) (sub_pos.mpr ht1).le

private lemma iteratedExp_le_of_iteratedExp_pred_le_log {n : ℕ} (hn : 2 ≤ n) {A : ℝ}
    (hA_nn : 0 ≤ A) (hlog : Real.iteratedExp (n - 1) 1 ≤ Real.log A) :
    Real.iteratedExp n 1 ≤ A := by
  have h1 : (1 : ℝ) ≤ Real.iteratedExp (n - 1) 1 := Real.one_le_iteratedExp_one (n - 1)
  have hlog_pos : 0 < Real.log A := zero_lt_one.trans_le (h1.trans hlog)
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le hA_nn with rfl | hpos
    · simp at hlog_pos
    · exact hpos
  have hexp : Real.exp (Real.iteratedExp (n - 1) 1) ≤ Real.exp (Real.log A) :=
    Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hA_pos, ← Real.iteratedExp_succ, show n - 1 + 1 = n by omega] at hexp
  exact hexp

private lemma exists_ne_zero_taylorCoeff_of_not_bddAbove {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0 := by
  obtain ⟨j, _, _, hj, _⟩ := exists_two_ne_zero_taylorCoeffAtZero hf hub
  exact ⟨j, hj⟩

private lemma exists_ne_zero_taylorCoeff_of_exists_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    ∃ k : ℕ, taylorCoeffAtZero f k ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨z, hz, hfz⟩ := hnz
  exact hfz (eqOn_zero_of_taylorCoeffAtZero_eq_zero hf hzero hz)

private lemma disk_wiman_valiron_const_eq :
    (Real.sqrt 3 * (2 : ℝ) ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * 2)))) =
      64 * Real.sqrt 3 := by
  have hsqrt4 : Real.sqrt (2 * 2) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  ring

/-- **Theorem `thm:disk_wiman_valiron` (`eq:disk_iterated`)**: for every unbounded holomorphic
function `f` on the open unit disk `D`, `n ≥ 2`, and `δ > 0`, with absolute constant
`C = 64 * √3`, there exists a measurable set `E ⊆ [0, 1)` of finite logarithmic measure containing
a nondegenerate initial interval `[0, t₀]` (`t₀ ∈ (0, 1)`) such that on its complement `(t₀, 1)`,
all iterated logarithms `log_j (A(t))` (`1 ≤ j ≤ n`) are positive and `exp_n 0 < A(t)`, and for
all `t ∈ (0, 1) \ E`,
`M(f, t) ≤ (64 * √3) * A(t) * (log (A(t)))^{1/2} * (∏_{j=2}^{n-1} log_j (A(t))) *`
`(log_n (A(t)))^{1 + δ}`. -/
theorem disk_wiman_valiron {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          (∀ j ∈ Finset.Icc 1 n, 0 < Real.iteratedLog j (normGrowthCoeff f t)) ∧
          Real.iteratedExp n 0 < normGrowthCoeff f t) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeff f t *
              (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
              iteratedLogFactorProd n (normGrowthCoeff f t) *
              (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by
  obtain ⟨y₀, hy₀_ge, hL⟩ :=
    exists_isAdmissibleAux_iteratedLogAux_ge hn hδ (Real.iteratedExp (n - 1) 1)
  obtain ⟨E, hE_fin, t₀, ht₀, hsub, hdom, hE_bd⟩ := general_L_bound hf hub hL
  refine ⟨E, hE_fin, t₀, ht₀, hsub, ?_, ?_⟩
  · intro t ht
    obtain ⟨hA_pos, hy₀_log⟩ := hdom t ht
    have hA_exp : Real.iteratedExp n 1 ≤ normGrowthCoeff f t :=
      iteratedExp_le_of_iteratedExp_pred_le_log hn hA_pos.le (hy₀_ge.trans hy₀_log)
    exact ⟨fun j hj ↦ Real.iteratedLog_pos (Finset.mem_Icc.mp hj).2 hA_exp,
      (Real.iteratedExp_zero_lt_one n).trans_le hA_exp⟩
  · rintro t ⟨ht_ioo, ht_notE⟩
    have hM_le := hE_bd t ⟨ht_ioo, ht_notE⟩
    rw [disk_wiman_valiron_const_eq] at hM_le
    calc diskMaxModulus f t
        ≤ (64 * Real.sqrt 3) * normGrowthCoeff f t *
            Real.sqrt (Real.log (normGrowthCoeff f t)) *
            iteratedLogAux n δ (Real.log (normGrowthCoeff f t)) := hM_le
      _ = (64 * Real.sqrt 3) * normGrowthCoeff f t *
            (Real.sqrt (Real.log (normGrowthCoeff f t)) *
              iteratedLogAux n δ (Real.log (normGrowthCoeff f t))) := by ring
      _ = (64 * Real.sqrt 3) * normGrowthCoeff f t *
            ((Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
              iteratedLogFactorProd n (normGrowthCoeff f t) *
              (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ)) := by
          rw [sqrt_log_mul_iteratedLogAux_eq hn δ (normGrowthCoeff f t)]
      _ = (64 * Real.sqrt 3) * normGrowthCoeff f t *
            (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
            iteratedLogFactorProd n (normGrowthCoeff f t) *
            (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by ring

/-- Universal-constant packaging of `thm:disk_wiman_valiron` (`∃ C > 0, ...`). -/
theorem disk_wiman_valiron_exists_const :
    ∃ C > (0 : ℝ),
      ∀ {f : ℂ → ℂ},
        DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
        ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1) →
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ E : Set ℝ,
            HasFiniteLogMeasure E ∧
            ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
              Set.Icc (0 : ℝ) t₀ ⊆ E ∧
              (∀ t ∈ Set.Ioo t₀ 1,
                (∀ j ∈ Finset.Icc 1 n, 0 < Real.iteratedLog j (normGrowthCoeff f t)) ∧
                Real.iteratedExp n 0 < normGrowthCoeff f t) ∧
              ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
                diskMaxModulus f t ≤
                  C * normGrowthCoeff f t *
                    (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
                    iteratedLogFactorProd n (normGrowthCoeff f t) *
                    (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) :=
  ⟨64 * Real.sqrt 3, by positivity, fun {f} hf hub {n} hn {δ} hδ ↦
    disk_wiman_valiron hf hub hn hδ⟩

/-- **Corollary `cor:power` (`eq:disk_power`)**: under the hypotheses of `thm:disk_wiman_valiron`,
for every `ε > 0`, with the same absolute constant `C = 64 * √3`, there exists a measurable set
`E ⊆ [0, 1)` of finite logarithmic measure containing a nondegenerate initial interval `[0, t₀]`
(`t₀ ∈ (0, 1)`) such that `1 < A(t)` and `0 < log (A(t))` on `(t₀, 1)`, and
`M(f, t) ≤ (64 * √3) * A(t) * (log (A(t)))^{1/2 + ε}` for all `t ∈ (0, 1) \ E`. -/
theorem disk_wiman_valiron_power {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          1 < normGrowthCoeff f t ∧ 0 < Real.log (normGrowthCoeff f t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeff f t *
              (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨E₁, hE₁_fin, t₁, ht₁_ioo, ht₁_sub, hE₁_dom, hE₁_bd⟩ :=
    disk_wiman_valiron hf hub (show (2 : ℕ) ≤ 2 by norm_num) (δ := 1) zero_lt_one
  have hlo : (Real.log) =o[atTop] fun u : ℝ ↦ u ^ (ε / 2) :=
    _root_.isLittleO_log_rpow_atTop (half_pos hε)
  obtain ⟨U₁, hU₁⟩ :=
    eventually_atTop.mp ((hlo.bound zero_lt_one).and (eventually_ge_atTop (1 : ℝ)))
  have hlim_logA : Tendsto (fun t : ℝ ↦ Real.log (normGrowthCoeff f t)) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_normGrowthCoeff_atTop hf (exists_ne_zero_taylorCoeff_of_not_bddAbove hf hub))
  obtain ⟨t₂, ht₂_lt, ht₂_ev⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp
    (hlim_logA.eventually (eventually_ge_atTop U₁))
  let t₀ : ℝ := max t₁ t₂
  have ht₀_pos : 0 < t₀ := ht₁_ioo.1.trans_le (le_max_left t₁ t₂)
  have ht₀_lt : t₀ < 1 := max_lt ht₁_ioo.2 ht₂_lt
  let E : Set ℝ := Set.Icc (0 : ℝ) t₀ ∪ E₁
  refine ⟨E, hE₁_fin.union_Icc ht₀_lt, t₀, ⟨ht₀_pos, ht₀_lt⟩, Set.subset_union_left, ?_, ?_⟩
  · intro t ht
    obtain ⟨hlog_pos, hexp2_lt⟩ := hE₁_dom t ⟨(le_max_left t₁ t₂).trans_lt ht.1, ht.2⟩
    have hlog1_pos : 0 < Real.log (normGrowthCoeff f t) := by
      simpa [Real.iteratedLog_one] using hlog_pos 1 (by simp)
    have h1_lt_exp2 : (1 : ℝ) < Real.iteratedExp 2 0 := by
      rw [Real.iteratedExp_succ, Real.iteratedExp_succ, Real.iteratedExp_zero, Real.exp_zero]
      exact Real.one_lt_exp_iff.mpr zero_lt_one
    exact ⟨h1_lt_exp2.trans hexp2_lt, hlog1_pos⟩
  · rintro t ⟨ht_ioo, ht_notE⟩
    have ht_notE₁ : t ∉ E₁ := fun h ↦ ht_notE (Set.mem_union_right (Set.Icc 0 t₀) h)
    have ht_notIcc : t ∉ Set.Icc (0 : ℝ) t₀ := fun h ↦ ht_notE (Set.mem_union_left E₁ h)
    have ht_gt_t₀ : t₀ < t := by
      by_contra! hle
      exact ht_notIcc ⟨ht_ioo.1.le, hle⟩
    have ht_mem_t₁ : t ∈ Set.Ioo t₁ 1 := ⟨(le_max_left t₁ t₂).trans_lt ht_gt_t₀, ht_ioo.2⟩
    have ht_mem_t₂ : t ∈ Set.Ioo t₂ 1 := ⟨(le_max_right t₁ t₂).trans_lt ht_gt_t₀, ht_ioo.2⟩
    obtain ⟨hlog_pos, _⟩ := hE₁_dom t ht_mem_t₁
    have hM_le := hE₁_bd t ⟨ht_ioo, ht_notE₁⟩
    have hlog1_pos : 0 < Real.log (normGrowthCoeff f t) := by
      simpa [Real.iteratedLog_one] using hlog_pos 1 (by simp)
    have hlog2_pos : 0 < Real.iteratedLog 2 (normGrowthCoeff f t) :=
      hlog_pos 2 (by simp)
    have hU₁_le : U₁ ≤ Real.log (normGrowthCoeff f t) := ht₂_ev ht_mem_t₂
    obtain ⟨hlog_bd, _⟩ := hU₁ (Real.log (normGrowthCoeff f t)) hU₁_le
    have hlog2_le : Real.log (Real.log (normGrowthCoeff f t)) ≤
        (Real.log (normGrowthCoeff f t)) ^ (ε / 2) := by
      have h0 : 0 ≤ Real.log (Real.log (normGrowthCoeff f t)) := by
        simpa [Real.iteratedLog_succ, Real.iteratedLog_one] using hlog2_pos.le
      have hrpow_nn : 0 ≤ (Real.log (normGrowthCoeff f t)) ^ (ε / 2) :=
        Real.rpow_nonneg hlog1_pos.le _
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hrpow_nn, one_mul] at hlog_bd
      exact hlog_bd
    have hsq_le : (Real.iteratedLog 2 (normGrowthCoeff f t)) ^ ((1 : ℝ) + 1) ≤
        (Real.log (normGrowthCoeff f t)) ^ ε := by
      have hlog2_eq : Real.iteratedLog 2 (normGrowthCoeff f t) =
          Real.log (Real.log (normGrowthCoeff f t)) := by
        rw [Real.iteratedLog_succ, Real.iteratedLog_one]
      have h0 : 0 ≤ Real.log (Real.log (normGrowthCoeff f t)) := by
        simpa [hlog2_eq] using hlog2_pos.le
      have hpow2 : (Real.iteratedLog 2 (normGrowthCoeff f t)) ^ ((1 : ℝ) + 1) =
          (Real.log (Real.log (normGrowthCoeff f t))) ^ (2 : ℕ) := by
        rw [hlog2_eq, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow2]
      calc (Real.log (Real.log (normGrowthCoeff f t))) ^ (2 : ℕ)
          ≤ ((Real.log (normGrowthCoeff f t)) ^ (ε / 2)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ h0 hlog2_le 2
        _ = (Real.log (normGrowthCoeff f t)) ^ (ε / 2) *
              (Real.log (normGrowthCoeff f t)) ^ (ε / 2) := by ring
        _ = (Real.log (normGrowthCoeff f t)) ^ (ε / 2 + ε / 2) :=
            (Real.rpow_add hlog1_pos _ _).symm
        _ = (Real.log (normGrowthCoeff f t)) ^ ε := by ring_nf
    have hprod2 : iteratedLogFactorProd 2 (normGrowthCoeff f t) = 1 :=
      iteratedLogFactorProd_two _
    rw [hprod2, mul_one] at hM_le
    have hA_nn : 0 ≤ normGrowthCoeff f t := normGrowthCoeff_nonneg hf ht_ioo.1.le ht_ioo.2
    have hpre_nn : 0 ≤ (64 * Real.sqrt 3) * normGrowthCoeff f t *
        (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) := by
      positivity
    calc diskMaxModulus f t
        ≤ (64 * Real.sqrt 3) * normGrowthCoeff f t *
            (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
            (Real.iteratedLog 2 (normGrowthCoeff f t)) ^ ((1 : ℝ) + 1) := hM_le
      _ ≤ (64 * Real.sqrt 3) * normGrowthCoeff f t *
            (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
            (Real.log (normGrowthCoeff f t)) ^ ε :=
          mul_le_mul_of_nonneg_left hsq_le hpre_nn
      _ = (64 * Real.sqrt 3) * normGrowthCoeff f t *
            ((Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
              (Real.log (normGrowthCoeff f t)) ^ ε) := by ring
      _ = (64 * Real.sqrt 3) * normGrowthCoeff f t *
            (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2 + ε) := by
          rw [← Real.rpow_add hlog1_pos]

end MainUnitDisk

/-! ### 2. Common exceptional set remark (`L571–598`) -/

section CommonExceptionalSet

private lemma exists_Ico_diskLogMeasure_le {E : Set ℝ} (hE : HasFiniteLogMeasure E)
    {b : ℝ≥0∞} (hb : 0 < b) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, diskLogMeasure (E ∩ Set.Ico r 1) ≤ b := by
  let S : ℕ → Set ℝ := fun k ↦ E ∩ Set.Ico (1 - (2⁻¹ : ℝ) ^ (k + 1)) 1
  have hS_meas : ∀ k, NullMeasurableSet (S k) diskLogMeasure := fun k ↦
    (hE.1.inter measurableSet_Ico).nullMeasurableSet
  have hS_anti : Antitone S := by
    intro i j hij t ht
    refine ⟨ht.1, ⟨?_, ht.2.2⟩⟩
    have hpow : (2⁻¹ : ℝ) ^ (j + 1) ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [ht.2.1]
  have hS_fin : ∃ k, diskLogMeasure (S k) ≠ ⊤ :=
    ⟨0, ((measure_mono Set.inter_subset_left).trans_lt hE.2.2).ne⟩
  have hS_inter : (⋂ k : ℕ, S k) = ∅ := by
    ext t
    simp only [mem_iInter, S, mem_inter_iff, mem_Ico, mem_empty_iff_false, iff_false]
    intro ht
    have ht1 : t < 1 := (hE.2.1 (ht 0).1).2
    have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by norm_num) (by norm_num)
      exact h0.comp (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_lt_nhds (sub_pos.mpr ht1))).exists
    linarith [(ht k).2.1]
  have htend_m : Tendsto (fun k : ℕ ↦ diskLogMeasure (S k)) atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
    simpa [Function.comp_def, hS_inter] using hlim
  obtain ⟨k, hk⟩ := (htend_m.eventually (Iic_mem_nhds hb)).exists
  have hr_pos : 0 < 1 - (2⁻¹ : ℝ) ^ (k + 1) := by
    have hpow : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hr_lt : 1 - (2⁻¹ : ℝ) ^ (k + 1) < 1 := by
    have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    linarith
  exact ⟨1 - (2⁻¹ : ℝ) ^ (k + 1), ⟨hr_pos, hr_lt⟩, hk⟩

private lemma tsum_prod_inv_two_pow_add_three :
    (∑' p : ℕ × ℕ, (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3)) = (1 / 2 : ℝ≥0∞) := by
  rw [tsum_prod']
  have hinner : ∀ a : ℕ, (∑' b : ℕ, (2⁻¹ : ℝ≥0∞) ^ (a + b + 3)) =
      (2⁻¹ : ℝ≥0∞) ^ (a + 3) * 2 := fun a ↦ by
    have hsplit : (fun b : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (a + b + 3)) =
        fun b : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (a + 3) * (2⁻¹ : ℝ≥0∞) ^ b := by
      funext b
      rw [show a + b + 3 = (a + 3) + b by omega, pow_add]
    rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  simp_rw [hinner]
  have houter : (fun a : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (a + 3) * 2) =
      fun a : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ 3 * 2) * (2⁻¹ : ℝ≥0∞) ^ a := by
    funext a
    rw [pow_add]
    ring
  rw [houter, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ≥0∞) ^ 3 * 2 * 2
      = 2⁻¹ * (2⁻¹ * 2) * (2⁻¹ * 2) := by ring
    _ = 2⁻¹ := by rw [h2, mul_one, mul_one]
    _ = (1 / 2 : ℝ≥0∞) := one_div 2 |>.symm

/-- **Remark (`A common exceptional set`, L571–598)**: for each fixed unbounded holomorphic
function `f` on `D`, there exists a single measurable exceptional set `E ⊆ [0, 1)` with
`HasFiniteLogMeasure E` and `diskLogMeasure E ≤ 1 / 2` such that for every `n ≥ 2` and `δ > 0`,
there exists a threshold `r ∈ (0, 1)` such that for all `t ∈ [r, 1) \ E`, all logarithms
`1 ≤ log_j (A(t))` (`1 ≤ j ≤ n`), `exp_n 0 < A(t)`, and `eq:disk_iterated` holds with
`C = 64 * √3`. -/
theorem disk_wiman_valiron_common_exceptional_set {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1)) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      diskLogMeasure E ≤ (1 / 2 : ℝ≥0∞) ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          ∀ t ∈ Set.Ico r 1 \ E,
            (∀ j ∈ Finset.Icc 1 n, 1 ≤ Real.iteratedLog j (normGrowthCoeff f t)) ∧
            Real.iteratedExp n 0 < normGrowthCoeff f t ∧
            diskMaxModulus f t ≤
              (64 * Real.sqrt 3) * normGrowthCoeff f t *
                (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
                iteratedLogFactorProd n (normGrowthCoeff f t) *
                (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by
  have hlim_A : Tendsto (normGrowthCoeff f) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_normGrowthCoeff_atTop hf (exists_ne_zero_taylorCoeff_of_not_bddAbove hf hub)
  have hchoice : ∀ p : ℕ × ℕ,
      ∃ E' : Set ℝ, ∃ r' ∈ Set.Ioo (0 : ℝ) 1,
        MeasurableSet E' ∧
        E' ⊆ Set.Ico (0 : ℝ) 1 ∧
        diskLogMeasure (E' ∩ Set.Ico r' 1) ≤ (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3) ∧
        (∀ t ∈ Set.Ico r' 1, Real.iteratedExp (p.1 + 2) 1 ≤ normGrowthCoeff f t) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E',
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeff f t *
              (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
              iteratedLogFactorProd (p.1 + 2) (normGrowthCoeff f t) *
              (Real.iteratedLog (p.1 + 2) (normGrowthCoeff f t)) ^
                (1 + ((p.2 + 1 : ℕ) : ℝ)⁻¹)) := by
    intro p
    let n : ℕ := p.1 + 2
    let δ : ℝ := ((p.2 + 1 : ℕ) : ℝ)⁻¹
    have hn : 2 ≤ n := by omega
    have hδ : 0 < δ := by positivity
    obtain ⟨E', hE'_fin, _, _, _, _, hE'_bd⟩ := disk_wiman_valiron hf hub hn hδ
    have hb_pos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3) :=
      ENNReal.pow_pos (by norm_num) _
    obtain ⟨r₁, hr₁_ioo, hr₁_le⟩ := exists_Ico_diskLogMeasure_le hE'_fin hb_pos
    obtain ⟨r₂, hr₂_lt, hr₂_ev⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp
      (hlim_A.eventually (eventually_ge_atTop (Real.iteratedExp n 1)))
    let r' : ℝ := max r₁ ((r₂ + 1) / 2)
    have hr₂_lt' : r₂ < 1 := hr₂_lt
    have hr₂_half_lt : (r₂ + 1) / 2 < 1 := by linarith
    have hr₂_lt_half : r₂ < (r₂ + 1) / 2 := by linarith
    have hr'_pos : 0 < r' := lt_of_lt_of_le hr₁_ioo.1 (le_max_left r₁ _)
    have hr'_lt : r' < 1 := max_lt hr₁_ioo.2 hr₂_half_lt
    have hIco_sub : Set.Ico r' 1 ⊆ Set.Ico r₁ 1 := Set.Ico_subset_Ico_left (le_max_left r₁ _)
    refine ⟨E', r', ⟨hr'_pos, hr'_lt⟩, hE'_fin.1, hE'_fin.2.1, ?_, ?_, ?_⟩
    · exact (measure_mono (Set.inter_subset_inter_right E' hIco_sub)).trans hr₁_le
    · intro t ht
      exact hr₂_ev ⟨hr₂_lt_half.trans_le ((le_max_right r₁ _).trans ht.1), ht.2⟩
    · intro t ht
      exact hE'_bd t ht
  classical
  choose E_fn r_fn hr_ioo hE_meas hE_sub hmeas_le hA_exp hE_bd using hchoice
  let F : ℕ × ℕ → Set ℝ := fun p ↦ E_fn p ∩ Set.Ico (r_fn p) 1
  let E : Set ℝ := ⋃ p : ℕ × ℕ, F p
  have hF_meas : ∀ p : ℕ × ℕ, MeasurableSet (F p) := fun p ↦
    (hE_meas p).inter measurableSet_Ico
  have hF_sub : ∀ p : ℕ × ℕ, F p ⊆ Set.Ico (0 : ℝ) 1 := fun p ↦
    Set.inter_subset_left.trans (hE_sub p)
  have hsum_eq : (∑' p : ℕ × ℕ, (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3)) = (1 / 2 : ℝ≥0∞) :=
    tsum_prod_inv_two_pow_add_three
  have hsum_lt : (∑' p : ℕ × ℕ, (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3)) < ⊤ := by
    rw [hsum_eq]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)
  have hE_fin : HasFiniteLogMeasure E :=
    hasFiniteLogMeasure_iUnion hF_meas hF_sub hmeas_le hsum_lt
  have hE_le : diskLogMeasure E ≤ (1 / 2 : ℝ≥0∞) := by
    calc diskLogMeasure E
        ≤ ∑' p : ℕ × ℕ, diskLogMeasure (F p) := measure_iUnion_le F
      _ ≤ ∑' p : ℕ × ℕ, (2⁻¹ : ℝ≥0∞) ^ (p.1 + p.2 + 3) := tsum_le_tsum hmeas_le
      _ = (1 / 2 : ℝ≥0∞) := hsum_eq
  refine ⟨E, hE_fin, hE_le, ?_⟩
  intro n hn δ hδ
  obtain ⟨m, hm_le⟩ := exists_nat_one_div_lt hδ
  let p : ℕ × ℕ := (n - 2, m)
  have hp1 : p.1 + 2 = n := by dsimp only [p]; omega
  refine ⟨r_fn p, hr_ioo p, ?_⟩
  rintro t ⟨ht_ico, ht_notE⟩
  have ht_notF : t ∉ F p := fun h ↦ ht_notE (Set.mem_iUnion.mpr ⟨p, h⟩)
  have ht_notEp : t ∉ E_fn p := fun h ↦ ht_notF ⟨h, ht_ico⟩
  have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(hr_ioo p).1.trans_le ht_ico.1, ht_ico.2⟩
  have hA_ge : Real.iteratedExp n 1 ≤ normGrowthCoeff f t := by
    simpa only [hp1] using hA_exp p t ht_ico
  have hlogs_ge₁ : ∀ j ∈ Finset.Icc 1 n, 1 ≤ Real.iteratedLog j (normGrowthCoeff f t) :=
    fun j hj ↦ Real.one_le_iteratedLog (Finset.mem_Icc.mp hj).2 hA_ge
  have hexp_lt : Real.iteratedExp n 0 < normGrowthCoeff f t :=
    (Real.iteratedExp_zero_lt_one n).trans_le hA_ge
  have hbd_m := hE_bd p t ⟨ht_ioo, ht_notEp⟩
  rw [hp1] at hbd_m
  have hlogn_ge₁ : 1 ≤ Real.iteratedLog n (normGrowthCoeff f t) :=
    hlogs_ge₁ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hexp_pow_le :
      (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + ((p.2 + 1 : ℕ) : ℝ)⁻¹) ≤
        (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by
    refine Real.rpow_le_rpow_of_exponent_le hlogn_ge₁ ?_
    have hinv_le : ((p.2 + 1 : ℕ) : ℝ)⁻¹ ≤ δ := by
      simpa [p, one_div] using hm_le.le
    linarith
  have hlogA_nn : 0 ≤ Real.log (normGrowthCoeff f t) := by
    have h1 := hlogs_ge₁ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [Real.iteratedLog_one] at h1
    linarith
  have hprod_nn : 0 ≤ iteratedLogFactorProd n (normGrowthCoeff f t) := by
    rw [iteratedLogFactorProd_def]
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj_mem : j ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc] at hj ⊢
      omega
    linarith [hlogs_ge₁ j hj_mem]
  have hA_nn : 0 ≤ normGrowthCoeff f t := normGrowthCoeff_nonneg hf ht_ioo.1.le ht_ioo.2
  have hpre_nn : 0 ≤ (64 * Real.sqrt 3) * normGrowthCoeff f t *
      (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
      iteratedLogFactorProd n (normGrowthCoeff f t) := by
    positivity
  refine ⟨hlogs_ge₁, hexp_lt, ?_⟩
  exact hbd_m.trans (mul_le_mul_of_nonneg_left hexp_pow_le hpre_nn)

end CommonExceptionalSet

/-! ### 3. Two-auxiliary-function composition estimate (`cor:two_auxiliary`) -/

section TwoAuxiliary

private lemma HasFiniteLogMeasure.union {E₁ E₂ : Set ℝ}
    (hE₁ : HasFiniteLogMeasure E₁) (hE₂ : HasFiniteLogMeasure E₂) :
    HasFiniteLogMeasure (E₁ ∪ E₂) :=
  ⟨hE₁.1.union hE₂.1, Set.union_subset hE₁.2.1 hE₂.2.1,
    (measure_union_le E₁ E₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hE₁.2.2, hE₂.2.2⟩)⟩

private lemma tendsto_div_aux_zero {y₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ y)
    (hψ_cont : ContinuousOn ψ (Set.Ici y₀))
    (hψ_mono : MonotoneOn ψ (Set.Ici y₀))
    (hψ_int : IntegrableOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ioi y₀)) :
    Tendsto (fun y : ℝ ↦ y / ψ y) atTop (𝓝 0) := by
  let Y₀ : ℝ := max (2 * y₀) 2
  have hY₀_pos : 0 < Y₀ := by positivity
  have hψ_inv_cont : ContinuousOn (fun u : ℝ ↦ (ψ u)⁻¹) (Set.Ici y₀) :=
    hψ_cont.inv₀ fun u hu ↦ (hψ_pos u hu).ne'
  have hle : ∀ y : ℝ, Y₀ ≤ y →
      0 ≤ (y / 2) / ψ y ∧
        (y / 2) / ψ y ≤ (∫ u in y₀..y, (ψ u)⁻¹) - ∫ u in y₀..(y / 2), (ψ u)⁻¹ := by
    intro y hy
    have hy_pos : 0 < y := hY₀_pos.trans_le hy
    have hy_half_ge : y₀ ≤ y / 2 := by linarith [le_max_left (2 * y₀) 2]
    have hy_ge : y₀ ≤ y := by linarith
    have hψy_pos : 0 < ψ y := hψ_pos y hy_ge
    refine ⟨div_nonneg (by positivity) hψy_pos.le, ?_⟩
    have hconst_le : (y / 2) / ψ y ≤ ∫ u in (y / 2)..y, (ψ u)⁻¹ := by
      have hsub : Set.Icc (y / 2) y ⊆ Set.Ici y₀ := fun u hu ↦ hy_half_ge.trans hu.1
      have h_int_inv : IntervalIntegrable (fun u : ℝ ↦ (ψ u)⁻¹) volume (y / 2) y :=
        (hψ_inv_cont.mono hsub).intervalIntegrable_of_Icc (by linarith)
      have h_int_const : IntervalIntegrable (fun _ : ℝ ↦ (ψ y)⁻¹) volume (y / 2) y :=
        intervalIntegrable_const
      have hmono_int : (∫ _ in (y / 2)..y, (ψ y)⁻¹) ≤ ∫ u in (y / 2)..y, (ψ u)⁻¹ := by
        refine intervalIntegral.integral_mono_on (by linarith) h_int_const h_int_inv ?_
        intro u hu
        have hu_mem : u ∈ Set.Ici y₀ := hy_half_ge.trans hu.1
        exact inv_anti₀ (hψ_pos u hu_mem) (hψ_mono hu_mem hy_ge hu.2)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show y - y / 2 = y / 2 by ring, ← div_eq_mul_inv] at hmono_int
      exact hmono_int
    have hsub1 : Set.Icc y₀ (y / 2) ⊆ Set.Ici y₀ := Set.Icc_subset_Ici_self
    have hsub2 : Set.Icc (y / 2) y ⊆ Set.Ici y₀ := fun _ hu ↦ hy_half_ge.trans hu.1
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (ψ u)⁻¹) volume y₀ (y / 2) :=
      (hψ_inv_cont.mono hsub1).intervalIntegrable_of_Icc hy_half_ge
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ (ψ u)⁻¹) volume (y / 2) y :=
      (hψ_inv_cont.mono hsub2).intervalIntegrable_of_Icc (by linarith)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith [hconst_le, hadj]
  have hlim1 : Tendsto (fun y : ℝ ↦ ∫ u in y₀..y, (ψ u)⁻¹) atTop
      (𝓝 (∫ u in Set.Ioi y₀, (ψ u)⁻¹)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi y₀ hψ_int tendsto_id
  have hlim2 : Tendsto (fun y : ℝ ↦ ∫ u in y₀..(y / 2), (ψ u)⁻¹) atTop
      (𝓝 (∫ u in Set.Ioi y₀, (ψ u)⁻¹)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi y₀ hψ_int
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hlim_diff : Tendsto
      (fun y : ℝ ↦ (∫ u in y₀..y, (ψ u)⁻¹) - ∫ u in y₀..(y / 2), (ψ u)⁻¹) atTop (𝓝 0) := by
    simpa only [sub_self] using hlim1.sub hlim2
  have hlim_half : Tendsto (fun y : ℝ ↦ (y / 2) / ψ y) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_diff ?_ ?_
    · filter_upwards [eventually_ge_atTop Y₀] with y hy; exact (hle y hy).1
    · filter_upwards [eventually_ge_atTop Y₀] with y hy; exact (hle y hy).2
  have hlim_mul := hlim_half.const_mul (2 : ℝ)
  simpa only [mul_zero, show ∀ y : ℝ, 2 * ((y / 2) / ψ y) = y / ψ y by intro y; ring]
    using hlim_mul

private lemma tendsto_aux_atTop {y₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ y)
    (hψ_cont : ContinuousOn ψ (Set.Ici y₀))
    (hψ_mono : MonotoneOn ψ (Set.Ici y₀))
    (hψ_int : IntegrableOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ioi y₀)) :
    Tendsto ψ atTop atTop := by
  have hlim := tendsto_div_aux_zero hψ_pos hψ_cont hψ_mono hψ_int
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).and
      (eventually_ge_atTop (max y₀ (max M 1))))
  refine ⟨Y, fun y hy ↦ ?_⟩
  obtain ⟨hdiv, hy_ge⟩ := hY y hy
  have hy_y₀ : y₀ ≤ y := (le_max_left y₀ _).trans hy_ge
  have hy_M : M ≤ y := ((le_max_left M 1).trans (le_max_right y₀ _)).trans hy_ge
  have hy_pos : 0 < y := (zero_lt_one.trans_le ((le_max_right M 1).trans
    (le_max_right y₀ _))).trans_le hy_ge
  have hψ_p : 0 < ψ y := hψ_pos y hy_y₀
  have hle : y ≤ ψ y := by
    rw [div_lt_one hψ_p] at hdiv
    exact hdiv.le
  exact hy_M.trans hle

/-- **Corollary `cor:two_auxiliary` (`eq:two_auxiliary_majorant`, `eq:two_auxiliary`)**: for an
unbounded analytic function `f` on `D` and positive, continuous, nondecreasing functions `ψ₁, ψ₂`
on `[y₀, ∞)` with `∫_{y₀}^∞ (ψⱼ y)⁻¹ dy < ∞` (`j = 1, 2`), with absolute constant `C = 32 / 3`,
there exists a measurable set `E ⊆ [0, 1)` of finite logarithmic measure containing a nondegenerate
initial interval `[0, t₀]` (`t₀ ∈ (0, 1)`) such that on `(t₀, 1)`, `Ω_f(t) > 0`, `A(t) > 0`, and
both compositions are defined in `[y₀, ∞)`, while on `(0, 1) \ E`:
`M(f, t) ≤ Ω_f(t) ≤ (32 / 3) * A(t) * √(ψ₂(ψ₁((1/2) * log Ω_f(t)))) ≤`
`(32 / 3) * A(t) * √(ψ₂(ψ₁(log A(t))))`. -/
theorem disk_two_auxiliary_functions {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    {y₀ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₁ y)
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici y₀))
    (hψ₁_mono : MonotoneOn ψ₁ (Set.Ici y₀))
    (hψ₁_int : IntegrableOn (fun y : ℝ ↦ (ψ₁ y)⁻¹) (Set.Ioi y₀))
    (hψ₂_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₂ y)
    (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici y₀))
    (hψ₂_mono : MonotoneOn ψ₂ (Set.Ici y₀))
    (hψ₂_int : IntegrableOn (fun y : ℝ ↦ (ψ₂ y)⁻¹) (Set.Ioi y₀)) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          0 < (coeffMajorant f (t : ℂ)).re ∧
          0 < normGrowthCoeff f t ∧
          y₀ ≤ (1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re ∧
          y₀ ≤ ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re) ∧
          y₀ ≤ Real.log (normGrowthCoeff f t) ∧
          y₀ ≤ ψ₁ (Real.log (normGrowthCoeff f t))) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤ (coeffMajorant f (t : ℂ)).re ∧
          (coeffMajorant f (t : ℂ)).re ≤
            (32 / 3 : ℝ) * normGrowthCoeff f t *
              Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re))) ∧
          (32 / 3 : ℝ) * normGrowthCoeff f t *
              Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re))) ≤
            (32 / 3 : ℝ) * normGrowthCoeff f t *
              Real.sqrt (ψ₂ (ψ₁ (Real.log (normGrowthCoeff f t)))) := by
  let g := coeffMajorant f
  have hf_g : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := differentiableOn_coeffMajorant hf
  have hnn_g := coeffMajorant_taylorCoeffAtZero_nonneg hf
  have hne_g := exists_ne_zero_taylorCoeffAtZero_coeffMajorant hf hub
  have hub_g := not_bddAbove_coeffMajorant hf hub
  obtain ⟨E₀, hE₀_fin, t₀_pow, _, ht₀_pow_sub, hE₀_dom, hE₀_bd⟩ :=
    disk_wiman_valiron_power hf_g hub_g (ε := (1 / 2 : ℝ)) (by norm_num)
  have hdiv_zero : Tendsto (fun y : ℝ ↦ y / ψ₁ y) atTop (𝓝 0) :=
    tendsto_div_aux_zero hψ₁_pos hψ₁_cont hψ₁_mono hψ₁_int
  have hdiv_half : Tendsto (fun y : ℝ ↦ (y / 2) / ψ₁ (y / 2)) atTop (𝓝 0) :=
    hdiv_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (hdiv_half.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 4)))
  let Y : ℝ := max (2 * max y₀ 1) Y₁
  have hY_ge_half : max y₀ 1 ≤ Y / 2 := by
    have h2 : 2 * max y₀ 1 ≤ Y := le_max_left _ _
    linarith
  have hY_half_y₀ : y₀ ≤ Y / 2 := (le_max_left y₀ 1).trans hY_ge_half
  have hY_pos : 0 < Y := by
    have h1 : (2 : ℝ) ≤ 2 * max y₀ 1 := by linarith [le_max_right y₀ 1]
    linarith [le_max_left (2 * max y₀ 1) Y₁]
  have hY_ge_y₀ : y₀ ≤ Y := by
    have h1 : max y₀ 1 ≤ 2 * max y₀ 1 := by linarith [le_max_right y₀ 1]
    exact (le_max_left y₀ 1).trans (h1.trans (le_max_left _ _))
  let ψ₁_tilde : ℝ → ℝ := fun y ↦ ψ₁ (y / 2) / 2
  have hψ₁t_cont : ContinuousOn ψ₁_tilde (Set.Ici Y) := by
    have hhalf_cont : ContinuousOn (fun y : ℝ ↦ y / 2) (Set.Ici Y) :=
      (continuous_id.div_const 2).continuousOn
    have hsub : Set.MapsTo (fun y : ℝ ↦ y / 2) (Set.Ici Y) (Set.Ici y₀) := fun y hy ↦
      hY_half_y₀.trans (by linarith [show Y ≤ y from hy])
    exact (hψ₁_cont.comp hhalf_cont hsub).div_const 2
  have hψ₁t_pos : ∀ y ∈ Set.Ici Y, 0 < ψ₁_tilde y := fun y hy ↦ by
    have hy_half : y₀ ≤ y / 2 := hY_half_y₀.trans (by linarith [show Y ≤ y from hy])
    exact half_pos (hψ₁_pos (y / 2) hy_half)
  have hψ₁t_int : IntegrableOn (fun y : ℝ ↦ (ψ₁_tilde y)⁻¹) (Set.Ioi Y) := by
    have hhalf_int : IntegrableOn (fun y : ℝ ↦ (ψ₁ ((1 / 2 : ℝ) * y))⁻¹) (Set.Ioi Y) := by
      rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun u ↦ (ψ₁ u)⁻¹) Y
        (by norm_num : (0 : ℝ) < 1 / 2)]
      exact hψ₁_int.mono_set (Set.Ioi_subset_Ioi (by linarith))
    have hhalf_mul : IntegrableOn (fun y : ℝ ↦ 2 * (ψ₁ ((1 / 2 : ℝ) * y))⁻¹) (Set.Ioi Y) :=
      hhalf_int.const_mul 2
    refine hhalf_mul.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp only [ψ₁_tilde, one_div, inv_div]
    ring
  have hψ₂_cont_Y : ContinuousOn ψ₂ (Set.Ici Y) :=
    hψ₂_cont.mono (Set.Ici_subset_Ici.mpr hY_ge_y₀)
  have hψ₂_pos_Y : ∀ y ∈ Set.Ici Y, 0 < ψ₂ y := fun y hy ↦
    hψ₂_pos y (hY_ge_y₀.trans hy)
  have hψ₂_mono_Y : MonotoneOn ψ₂ (Set.Ici Y) :=
    hψ₂_mono.mono (Set.Ici_subset_Ici.mpr hY_ge_y₀)
  have hψ₂_int_Y : IntegrableOn (fun y : ℝ ↦ (ψ₂ y)⁻¹) (Set.Ioi Y) :=
    hψ₂_int.mono_set (Set.Ioi_subset_Ioi hY_ge_y₀)
  obtain ⟨x₀, B, hB_meas, _, hB_fin, _, hge_Y, hbound⟩ :=
    boundary_calculus_bound (s₀ := (-1 : ℝ)) (by norm_num)
      ((contDiffOn_fulcrum hf_g hnn_g hne_g).mono fun _ hs ↦ hs.2)
      (fun _ hs ↦ deriv_fulcrum_nonneg hf_g hnn_g hne_g hs.2)
      (fun _ hs ↦ iteratedDeriv_two_fulcrum_nonneg hf_g hnn_g hne_g hs.2)
      (tendsto_fulcrum_atTop hf_g hnn_g hub_g)
      hψ₁t_cont hψ₁t_pos hψ₁t_int hψ₂_cont_Y hψ₂_pos_Y hψ₂_mono_Y hψ₂_int_Y
  obtain ⟨hE₁_fin, ht₁_ioo, _, htrans⟩ :=
    hasFiniteLogMeasure_transfer (x₀ := x₀) hB_meas hB_fin
  let E₁ : Set ℝ := Set.Icc (0 : ℝ) (logCoordMap x₀) ∪ logCoordMap '' B
  let C₀ : ℝ := 64 * Real.sqrt 3
  have hC₀_pos : 0 < C₀ := by positivity
  have hlim_A : Tendsto (normGrowthCoeff f) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_normGrowthCoeff_atTop hf (exists_ne_zero_taylorCoeff_of_not_bddAbove hf hub)
  have hlim_logA : Tendsto (fun t : ℝ ↦ Real.log (normGrowthCoeff f t)) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hlim_A
  have hlim_g : Tendsto (fun t : ℝ ↦ (g (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_coeffMajorant_atTop hf hub
  have hlim_half_logg :
      Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (g (t : ℂ)).re) (𝓝[<] (1 : ℝ)) atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_log_atTop.comp hlim_g)
  have hlim_ψ₁ : Tendsto ψ₁ atTop atTop :=
    tendsto_aux_atTop hψ₁_pos hψ₁_cont hψ₁_mono hψ₁_int
  have hlim_expx : Tendsto (fun t : ℝ ↦ Real.exp (logCoordInv t)) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_exp_atTop.comp tendsto_logCoordInv_nhdsLT
  have hψ₂Y_pos : 0 < Real.sqrt (ψ₂ Y) := Real.sqrt_pos.mpr (hψ₂_pos Y hY_ge_y₀)
  have hlog_o : Real.log =o[atTop] id := Real.isLittleO_log_id_atTop
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (hlog_o.bound (show (0 : ℝ) < 1 / 2 by norm_num))
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      max (max A₁ 1) (2 * Real.log C₀) ≤ Real.log (normGrowthCoeff f t) ∧
      (Real.sqrt (ψ₂ Y))⁻¹ ≤ Real.exp (logCoordInv t) ∧
      0 < (g (t : ℂ)).re ∧
      0 < normGrowthCoeff f t ∧
      y₀ ≤ (1 / 2 : ℝ) * Real.log (g (t : ℂ)).re ∧
      y₀ ≤ ψ₁ ((1 / 2 : ℝ) * Real.log (g (t : ℂ)).re) ∧
      y₀ ≤ Real.log (normGrowthCoeff f t) ∧
      y₀ ≤ ψ₁ (Real.log (normGrowthCoeff f t)) :=
    (hlim_logA.eventually (eventually_ge_atTop (max (max A₁ 1) (2 * Real.log C₀)))).and <|
    (hlim_expx.eventually (eventually_ge_atTop (Real.sqrt (ψ₂ Y))⁻¹)).and <|
    (hlim_g.eventually (eventually_gt_atTop 0)).and <|
    (hlim_A.eventually (eventually_gt_atTop 0)).and <|
    (hlim_half_logg.eventually (eventually_ge_atTop y₀)).and <|
    ((hlim_ψ₁.comp hlim_half_logg).eventually (eventually_ge_atTop y₀)).and <|
    (hlim_logA.eventually (eventually_ge_atTop y₀)).and
    ((hlim_ψ₁.comp hlim_logA).eventually (eventually_ge_atTop y₀))
  obtain ⟨t₂, ht₂_lt, ht₂_ev⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp hev
  let t₀ : ℝ := max t₂ (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_right t₂ _)
  have ht₀_lt : t₀ < 1 := max_lt ht₂_lt (by norm_num)
  let E : Set ℝ := Set.Icc (0 : ℝ) t₀ ∪ (E₀ ∪ E₁)
  refine ⟨E, (hE₀_fin.union hE₁_fin).union_Icc ht₀_lt,
    t₀, ⟨ht₀_pos, ht₀_lt⟩, Set.subset_union_left, ?_, ?_⟩
  · intro t ht
    have ht_mem_t₂ : t ∈ Set.Ioo t₂ 1 := ⟨(le_max_left t₂ (1 / 2)).trans_lt ht.1, ht.2⟩
    obtain ⟨_, _, hdom⟩ := ht₂_ev ht_mem_t₂
    exact hdom
  rintro t ⟨ht_ioo, ht_notE⟩
  have ht_notIcc : t ∉ Set.Icc (0 : ℝ) t₀ := fun h ↦ ht_notE (Set.mem_union_left _ h)
  have ht_notE₀ : t ∉ E₀ := fun h ↦ ht_notE (Set.mem_union_right _ (Set.mem_union_left _ h))
  have ht_notE₁ : t ∉ E₁ := fun h ↦ ht_notE (Set.mem_union_right _ (Set.mem_union_right _ h))
  have ht_gt_t₀ : t₀ < t := by
    by_contra! hle
    exact ht_notIcc ⟨ht_ioo.1.le, hle⟩
  have ht_mem_t₂ : t ∈ Set.Ioo t₂ 1 := ⟨(le_max_left t₂ (1 / 2)).trans_lt ht_gt_t₀, ht_ioo.2⟩
  obtain ⟨ha_ge, hexp_ge, _⟩ := ht₂_ev ht_mem_t₂
  obtain ⟨hx_mem, hx_map, hx_exp_le⟩ := htrans t ⟨ht_ioo, ht_notE₁⟩
  have hY_le_H : Y ≤ fulcrum g (-Real.exp (-logCoordInv t)) := hge_Y (logCoordInv t) hx_mem.1
  have hbc := hbound (logCoordInv t) hx_mem
  have hx_eq_t : Real.exp (-Real.exp (-logCoordInv t)) = t := by
    simpa [logCoordMap_apply] using hx_map
  have hH_eq : fulcrum g (-Real.exp (-logCoordInv t)) = Real.log (g (t : ℂ)).re := by
    rw [fulcrum_apply, hx_eq_t]
  rw [hH_eq] at hY_le_H hbc
  let h : ℝ := Real.log (g (t : ℂ)).re
  let a : ℝ := Real.log (normGrowthCoeff f t)
  have h_half_ge : y₀ ≤ (1 / 2 : ℝ) * h := by
    have : (1 / 2 : ℝ) * Y ≤ (1 / 2 : ℝ) * h := by linarith
    linarith [hY_half_y₀]
  have h_le_ψ₁ : h + ψ₁_tilde h ≤ ψ₁ (h / 2) := by
    have hh_ge_Y₁ : Y₁ ≤ h := (le_max_right (2 * max y₀ 1) Y₁).trans hY_le_H
    have hdiv_le := hY₁ h hh_ge_Y₁
    have h_half_y₀ : y₀ ≤ h / 2 := by
      linarith [show h / 2 = (1 / 2 : ℝ) * h by ring, h_half_ge]
    have hψ_pos_h : 0 < ψ₁ (h / 2) := hψ₁_pos (h / 2) h_half_y₀
    have h2h_le : 2 * h ≤ ψ₁ (h / 2) := by
      rw [div_le_iff₀ hψ_pos_h] at hdiv_le
      linarith
    simp only [ψ₁_tilde]
    linarith
  have hY_le_ψ₁ : Y ≤ ψ₁ ((1 / 2 : ℝ) * h) := by
    have hψt_pos : 0 < ψ₁_tilde h := hψ₁t_pos h hY_le_H
    rw [show (1 / 2 : ℝ) * h = h / 2 by ring]
    linarith [hY_le_H, h_le_ψ₁]
  have hy₀_le_ψ₁h : y₀ ≤ ψ₁ ((1 / 2 : ℝ) * h) := hY_ge_y₀.trans hY_le_ψ₁
  have hvar_eq : iteratedDeriv 2 (fulcrum g) (-Real.exp (-logCoordInv t)) =
      khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2 := by
    rw [iteratedDeriv_two_fulcrum_eq hf_g hnn_g hne_g (neg_lt_zero.mpr (Real.exp_pos _))]
    congr 1
  rw [hvar_eq] at hbc
  have hψ₂_arg_le : ψ₂ (h + ψ₁_tilde h) ≤ ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) := by
    refine hψ₂_mono (hY_ge_y₀.trans (hY_le_H.trans (le_add_of_nonneg_right
      (hψ₁t_pos h hY_le_H).le))) hy₀_le_ψ₁h ?_
    simpa only [show (1 / 2 : ℝ) * h = h / 2 by ring] using h_le_ψ₁
  have hvar_le : Real.exp (-2 * logCoordInv t) *
      khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2 ≤ ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) :=
    hbc.trans hψ₂_arg_le
  have hσ_le : Real.sqrt (khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2) ≤
      Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) := by
    have hψ₂_pos' : 0 < ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) := hψ₂_pos _ hy₀_le_ψ₁h
    have hmul : khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2 ≤
        (Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)))) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hvar_le (Real.exp_pos (2 * logCoordInv t)).le
      have hexp_c : Real.exp (2 * logCoordInv t) * Real.exp (-2 * logCoordInv t) = 1 := by
        rw [← Real.exp_add]; simp
      have hsq : Real.exp (2 * logCoordInv t) * ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) =
          (Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hψ₂_pos'.le, ← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]
      rw [← mul_assoc, hexp_c, one_mul, hsq] at hm
      exact hm
    have hrhs_nn : 0 ≤ Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) :=
      mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq hrhs_nn)
  have h1_le_exp_sqrt : 1 ≤ Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) := by
    have hψ₂_ge : ψ₂ Y ≤ ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) :=
      hψ₂_mono hY_ge_y₀ hy₀_le_ψ₁h hY_le_ψ₁
    have hsqrt_ge : Real.sqrt (ψ₂ Y) ≤ Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) :=
      Real.sqrt_le_sqrt hψ₂_ge
    calc (1 : ℝ) = (Real.sqrt (ψ₂ Y))⁻¹ * Real.sqrt (ψ₂ Y) :=
          (inv_mul_cancel₀ hψ₂Y_pos.ne').symm
      _ ≤ Real.exp (logCoordInv t) * Real.sqrt (ψ₂ Y) :=
          mul_le_mul_of_nonneg_right hexp_ge hψ₂Y_pos.le
      _ ≤ Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_pos _).le
  have hrosen := re_le_sixteen_thirds_maxTerm_variance hf_g hnn_g hne_g ht_ioo.1 ht_ioo.2
  rw [maxTerm_coeffMajorant_eq hf] at hrosen
  have hμ_nn : 0 ≤ maxTerm f t := maxTerm_nonneg hf ht_ioo.1.le ht_ioo.2
  have hg_le_maj : (g (t : ℂ)).re ≤
      (32 / 3 : ℝ) * normGrowthCoeff f t * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) := by
    have hone_σ : 1 + Real.sqrt (khinchinVar g hf_g hnn_g hne_g t ht_ioo.1 ht_ioo.2) ≤
        2 * (Real.exp (logCoordInv t) * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)))) := by
      linarith [hσ_le, h1_le_exp_sqrt]
    have hstep1 := hrosen.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hone_σ (by norm_num)) hμ_nn)
    have hstep2 : Real.exp (logCoordInv t) * maxTerm f t ≤ normGrowthCoeff f t := by
      rw [normGrowthCoeff_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hx_exp_le hμ_nn
    calc (g (t : ℂ)).re
        ≤ (32 / 3 : ℝ) * (Real.exp (logCoordInv t) * maxTerm f t) *
            Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) := by
          refine hstep1.trans_eq ?_; ring
      _ ≤ (32 / 3 : ℝ) * normGrowthCoeff f t * Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep2 (by norm_num)) (Real.sqrt_nonneg _)
  have ht_pow_ioo : t ∈ Set.Ioo t₀_pow 1 := by
    refine ⟨?_, ht_ioo.2⟩
    by_contra! hle
    exact ht_notE₀ (ht₀_pow_sub ⟨ht_ioo.1.le, hle⟩)
  obtain ⟨hA_gt₁, ha_pos⟩ := hE₀_dom t ht_pow_ioo
  have hg_E₀ := hE₀_bd t ⟨ht_ioo, ht_notE₀⟩
  rw [normGrowthCoeff_coeffMajorant_eq hf t] at hA_gt₁ ha_pos hg_E₀
  rw [diskMaxModulus_coeffMajorant_eq hf ht_ioo.1.le ht_ioo.2] at hg_E₀
  have hg_pos : 0 < (g (t : ℂ)).re :=
    re_apply_pos_of_nonneg hf_g hnn_g hne_g ht_ioo.1 ht_ioo.2
  have ha_ge_1 : 1 ≤ a := (le_max_right A₁ 1).trans ((le_max_left _ _).trans ha_ge)
  have ha_ge_A₁ : A₁ ≤ a := (le_max_left A₁ 1).trans ((le_max_left _ _).trans ha_ge)
  have ha_ge_C₀ : 2 * Real.log C₀ ≤ a := (le_max_right _ _).trans ha_ge
  have hlog_a_le : Real.log a ≤ a / 2 := by
    have hb := hA₁ a ha_ge_A₁
    dsimp only [id] at hb
    have hlog_a_nn : 0 ≤ Real.log a := Real.log_nonneg ha_ge_1
    rw [Real.norm_of_nonneg hlog_a_nn, Real.norm_of_nonneg (zero_le_one.trans ha_ge_1)] at hb
    linarith
  have hh_le_2a : h ≤ 2 * a := by
    have hrpow_one : a ^ ((1 : ℝ) / 2 + 1 / 2) = a := by
      rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hA_pos : 0 < normGrowthCoeff f t := zero_lt_one.trans hA_gt₁
    have hlog_bd := Real.log_le_log hg_pos (hg_E₀.trans_eq (by rw [hrpow_one]))
    change h ≤ Real.log (C₀ * normGrowthCoeff f t * a) at hlog_bd
    rw [Real.log_mul (mul_pos hC₀_pos hA_pos).ne' ha_pos.ne',
      Real.log_mul hC₀_pos.ne' hA_pos.ne'] at hlog_bd
    linarith
  have hhalf_le_a : (1 / 2 : ℝ) * h ≤ a := by linarith
  have hy₀_le_a : y₀ ≤ a := h_half_ge.trans hhalf_le_a
  have hψ₁_le : ψ₁ ((1 / 2 : ℝ) * h) ≤ ψ₁ a := hψ₁_mono h_half_ge hy₀_le_a hhalf_le_a
  have hy₀_le_ψ₁a : y₀ ≤ ψ₁ a := hy₀_le_ψ₁h.trans hψ₁_le
  have hψ₂_le : ψ₂ (ψ₁ ((1 / 2 : ℝ) * h)) ≤ ψ₂ (ψ₁ a) :=
    hψ₂_mono hy₀_le_ψ₁h hy₀_le_ψ₁a hψ₁_le
  have hsqrt_le : Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * h))) ≤ Real.sqrt (ψ₂ (ψ₁ a)) :=
    Real.sqrt_le_sqrt hψ₂_le
  have hM_le_g : diskMaxModulus f t ≤ (g (t : ℂ)).re :=
    diskMaxModulus_le_coeffMajorant hf ht_ioo.1.le ht_ioo.2
  have hA_nn : 0 ≤ normGrowthCoeff f t := normGrowthCoeff_nonneg hf ht_ioo.1.le ht_ioo.2
  refine ⟨hM_le_g, hg_le_maj, mul_le_mul_of_nonneg_left hsqrt_le (by positivity)⟩

end TwoAuxiliary

/-! ### 4. General radius `0 < R < ∞` extensions (Section 5.2, L815–824) -/

section GeneralRadius

private lemma re_coeffMajorant_diskDilateRadius {f : ℂ → ℂ} {R r : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) :
    (coeffMajorant (diskDilateRadius f R) (r : ℂ)).re =
      (coeffMajorant f ((R * r : ℝ) : ℂ)).re := by
  rw [re_coeffMajorant_ofReal, re_coeffMajorant_ofReal]
  congr 1 with k
  rw [taylorCoeffAtZero_diskDilateRadius hR hf k, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le, mul_pow]
  ring

private lemma transfer_exceptional_radius {R : ℝ} (hR : 0 < R) {E₀ : Set ℝ}
    (hE₀_fin : HasFiniteLogMeasure E₀) {r₀ : ℝ} (hr₀_ioo : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hr₀_sub : Set.Icc (0 : ℝ) r₀ ⊆ E₀) :
    let E : Set ℝ := (fun r : ℝ ↦ R * r) '' E₀
    MeasurableSet E ∧
    E ⊆ Set.Ico (0 : ℝ) R ∧
    diskLogMeasureRadius R E < ⊤ ∧
    R * r₀ ∈ Set.Ioo (0 : ℝ) R ∧
    Set.Icc (0 : ℝ) (R * r₀) ⊆ E ∧
    (∀ t ∈ Set.Ioo (R * r₀) R, t / R ∈ Set.Ioo r₀ 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) R \ E, t / R ∈ Set.Ioo (0 : ℝ) 1 \ E₀ := by
  dsimp only
  let E : Set ℝ := (fun r : ℝ ↦ R * r) '' E₀
  have hE_meas : MeasurableSet E :=
    (Homeomorph.mulLeft₀ R hR.ne').measurableEmbedding.measurableSet_image.mpr hE₀_fin.1
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) R := by
    rintro _ ⟨r, hr, rfl⟩
    have hr01 := hE₀_fin.2.1 hr
    exact ⟨mul_nonneg hR.le hr01.1, mul_lt_of_lt_one_right hR hr01.2⟩
  have hE_fin : diskLogMeasureRadius R E < ⊤ := by
    rw [diskLogMeasureRadius_image_mul hR hE₀_fin.1 hE₀_fin.2.1]
    exact hE₀_fin.2.2
  refine ⟨hE_meas, hE_sub, hE_fin,
    ⟨mul_pos hR hr₀_ioo.1, mul_lt_of_lt_one_right hR hr₀_ioo.2⟩, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨t / R, hr₀_sub ⟨div_nonneg ht.1 hR.le, (div_le_iff₀ hR).mpr ?_⟩,
      mul_div_cancel₀ t hR.ne'⟩
    linarith [ht.2]
  · intro t ht
    exact ⟨(lt_div_iff₀ hR).mpr (by linarith [ht.1]), (div_lt_one hR).mpr ht.2⟩
  · rintro t ⟨ht_ioo, ht_notE⟩
    refine ⟨⟨div_pos ht_ioo.1 hR, (div_lt_one hR).mpr ht_ioo.2⟩, fun hr_mem ↦ ?_⟩
    exact ht_notE ⟨t / R, hr_mem, mul_div_cancel₀ t hR.ne'⟩

private lemma exists_radius_of_unitDisk {R : ℝ} (hR : 0 < R)
    {D₀ P₀ D P : ℝ → Prop}
    (hunit : ∃ E₀ : Set ℝ,
      HasFiniteLogMeasure E₀ ∧
      ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) r₀ ⊆ E₀ ∧
        (∀ r ∈ Set.Ioo r₀ 1, D₀ r) ∧
        ∀ r ∈ Set.Ioo (0 : ℝ) 1 \ E₀, P₀ r)
    (hdom : ∀ t : ℝ, D₀ (t / R) → D t)
    (hmap : ∀ t : ℝ, P₀ (t / R) → P t) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) R,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ R, D t) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) R \ E, P t := by
  obtain ⟨E₀, hE₀_fin, r₀, hr₀_ioo, hr₀_sub, hE₀_dom, hE₀_bd⟩ := hunit
  obtain ⟨hE_meas, hE_sub, hE_fin, ht₀_ioo, ht₀_sub, hpull_dom, hpull⟩ :=
    transfer_exceptional_radius hR hE₀_fin hr₀_ioo hr₀_sub
  exact ⟨(fun r : ℝ ↦ R * r) '' E₀, hE_meas, hE_sub, hE_fin, R * r₀, ht₀_ioo, ht₀_sub,
    fun t ht ↦ hdom t (hE₀_dom (t / R) (hpull_dom t ht)),
    fun t ht ↦ hmap t (hE₀_bd (t / R) (hpull t ht))⟩

/-- General-radius (`0 < R < ∞`) version of `thm:general_L` (`Section 5.2`). -/
theorem general_L_bound_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R))
    {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) R,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ R,
          0 < normGrowthCoeffRadius f R t ∧ y₀ ≤ Real.log (normGrowthCoeffRadius f R t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) R \ E,
          diskMaxModulus f t ≤
            (Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))) *
              normGrowthCoeffRadius f R t * Real.sqrt (Real.log (normGrowthCoeffRadius f R t)) *
              L (Real.log (normGrowthCoeffRadius f R t)) := by
  refine exists_radius_of_unitDisk hR
    (general_L_bound (differentiableOn_diskDilateRadius hR hf)
      (not_bddAbove_diskDilateRadius hR hub) hL)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rwa [normGrowthCoeff_diskDilateRadius hR hf, mul_div_cancel₀ t hR.ne'] at ht
  · rwa [diskMaxModulus_diskDilateRadius hR, normGrowthCoeff_diskDilateRadius hR hf,
      mul_div_cancel₀ t hR.ne'] at ht

/-- General-radius (`0 < R < ∞`) version of `thm:disk_wiman_valiron` (`Section 5.2`). -/
theorem disk_wiman_valiron_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R))
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) R,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ R,
          (∀ j ∈ Finset.Icc 1 n, 0 < Real.iteratedLog j (normGrowthCoeffRadius f R t)) ∧
          Real.iteratedExp n 0 < normGrowthCoeffRadius f R t) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) R \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeffRadius f R t *
              (Real.log (normGrowthCoeffRadius f R t)) ^ ((1 : ℝ) / 2) *
              iteratedLogFactorProd n (normGrowthCoeffRadius f R t) *
              (Real.iteratedLog n (normGrowthCoeffRadius f R t)) ^ (1 + δ) := by
  refine exists_radius_of_unitDisk hR
    (disk_wiman_valiron (differentiableOn_diskDilateRadius hR hf)
      (not_bddAbove_diskDilateRadius hR hub) hn hδ)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rwa [normGrowthCoeff_diskDilateRadius hR hf, mul_div_cancel₀ t hR.ne'] at ht
  · rwa [diskMaxModulus_diskDilateRadius hR, normGrowthCoeff_diskDilateRadius hR hf,
      mul_div_cancel₀ t hR.ne'] at ht

/-- General-radius (`0 < R < ∞`) version of `cor:power` (`Section 5.2`). -/
theorem disk_wiman_valiron_power_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) R,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ R,
          1 < normGrowthCoeffRadius f R t ∧ 0 < Real.log (normGrowthCoeffRadius f R t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) R \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeffRadius f R t *
              (Real.log (normGrowthCoeffRadius f R t)) ^ ((1 : ℝ) / 2 + ε) := by
  refine exists_radius_of_unitDisk hR
    (disk_wiman_valiron_power (differentiableOn_diskDilateRadius hR hf)
      (not_bddAbove_diskDilateRadius hR hub) hε)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rwa [normGrowthCoeff_diskDilateRadius hR hf, mul_div_cancel₀ t hR.ne'] at ht
  · rwa [diskMaxModulus_diskDilateRadius hR, normGrowthCoeff_diskDilateRadius hR hf,
      mul_div_cancel₀ t hR.ne'] at ht

/-- General-radius (`0 < R < ∞`) version of `cor:two_auxiliary` (`Section 5.2`). -/
theorem disk_two_auxiliary_functions_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R))
    {y₀ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₁ y)
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici y₀))
    (hψ₁_mono : MonotoneOn ψ₁ (Set.Ici y₀))
    (hψ₁_int : IntegrableOn (fun y : ℝ ↦ (ψ₁ y)⁻¹) (Set.Ioi y₀))
    (hψ₂_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₂ y)
    (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici y₀))
    (hψ₂_mono : MonotoneOn ψ₂ (Set.Ici y₀))
    (hψ₂_int : IntegrableOn (fun y : ℝ ↦ (ψ₂ y)⁻¹) (Set.Ioi y₀)) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) R,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ R,
          0 < (coeffMajorant f (t : ℂ)).re ∧
          0 < normGrowthCoeffRadius f R t ∧
          y₀ ≤ (1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re ∧
          y₀ ≤ ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re) ∧
          y₀ ≤ Real.log (normGrowthCoeffRadius f R t) ∧
          y₀ ≤ ψ₁ (Real.log (normGrowthCoeffRadius f R t))) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) R \ E,
          diskMaxModulus f t ≤ (coeffMajorant f (t : ℂ)).re ∧
          (coeffMajorant f (t : ℂ)).re ≤
            (32 / 3 : ℝ) * normGrowthCoeffRadius f R t *
              Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re))) ∧
          (32 / 3 : ℝ) * normGrowthCoeffRadius f R t *
              Real.sqrt (ψ₂ (ψ₁ ((1 / 2 : ℝ) * Real.log (coeffMajorant f (t : ℂ)).re))) ≤
            (32 / 3 : ℝ) * normGrowthCoeffRadius f R t *
              Real.sqrt (ψ₂ (ψ₁ (Real.log (normGrowthCoeffRadius f R t)))) := by
  refine exists_radius_of_unitDisk hR
    (disk_two_auxiliary_functions (differentiableOn_diskDilateRadius hR hf)
      (not_bddAbove_diskDilateRadius hR hub)
      hψ₁_pos hψ₁_cont hψ₁_mono hψ₁_int hψ₂_pos hψ₂_cont hψ₂_mono hψ₂_int)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rwa [normGrowthCoeff_diskDilateRadius hR hf, re_coeffMajorant_diskDilateRadius hR hf,
      mul_div_cancel₀ t hR.ne'] at ht
  · rwa [diskMaxModulus_diskDilateRadius hR, normGrowthCoeff_diskDilateRadius hR hf,
      re_coeffMajorant_diskDilateRadius hR hf, mul_div_cancel₀ t hR.ne'] at ht

/-- General-radius (`0 < R < ∞`) version of the common exceptional set remark (`Section 5.2`). -/
theorem disk_wiman_valiron_common_exceptional_set_radius {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hub : ¬ BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) R)) :
    ∃ E : Set ℝ,
      MeasurableSet E ∧
      E ⊆ Set.Ico (0 : ℝ) R ∧
      diskLogMeasureRadius R E ≤ (1 / 2 : ℝ≥0∞) ∧
      diskLogMeasureRadius R E < ⊤ ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ r ∈ Set.Ioo (0 : ℝ) R,
          ∀ t ∈ Set.Ico r R \ E,
            (∀ j ∈ Finset.Icc 1 n, 1 ≤ Real.iteratedLog j (normGrowthCoeffRadius f R t)) ∧
            Real.iteratedExp n 0 < normGrowthCoeffRadius f R t ∧
            diskMaxModulus f t ≤
              (64 * Real.sqrt 3) * normGrowthCoeffRadius f R t *
                (Real.log (normGrowthCoeffRadius f R t)) ^ ((1 : ℝ) / 2) *
                iteratedLogFactorProd n (normGrowthCoeffRadius f R t) *
                (Real.iteratedLog n (normGrowthCoeffRadius f R t)) ^ (1 + δ) := by
  obtain ⟨E₀, hE₀_fin, hE₀_le, hE₀_bd⟩ :=
    disk_wiman_valiron_common_exceptional_set (differentiableOn_diskDilateRadius hR hf)
      (not_bddAbove_diskDilateRadius hR hub)
  let E : Set ℝ := (fun r : ℝ ↦ R * r) '' E₀
  have hE_meas : MeasurableSet E :=
    (Homeomorph.mulLeft₀ R hR.ne').measurableEmbedding.measurableSet_image.mpr hE₀_fin.1
  have hE_sub : E ⊆ Set.Ico (0 : ℝ) R := by
    rintro _ ⟨r, hr, rfl⟩
    have hr01 := hE₀_fin.2.1 hr
    exact ⟨mul_nonneg hR.le hr01.1, mul_lt_of_lt_one_right hR hr01.2⟩
  have hE_eq : diskLogMeasureRadius R E = diskLogMeasure E₀ :=
    diskLogMeasureRadius_image_mul hR hE₀_fin.1 hE₀_fin.2.1
  refine ⟨E, hE_meas, hE_sub, hE_eq ▸ hE₀_le, hE_eq ▸ hE₀_fin.2.2, ?_⟩
  intro n hn δ hδ
  obtain ⟨r₀, hr₀_ioo, hr₀_bd⟩ := hE₀_bd hn hδ
  refine ⟨R * r₀, ⟨mul_pos hR hr₀_ioo.1, mul_lt_of_lt_one_right hR hr₀_ioo.2⟩, ?_⟩
  rintro t ⟨ht_ico, ht_notE⟩
  have htr_ico : t / R ∈ Set.Ico r₀ 1 :=
    ⟨(le_div_iff₀ hR).mpr (by linarith [ht_ico.1]), (div_lt_one hR).mpr ht_ico.2⟩
  have htr_notE₀ : t / R ∉ E₀ := fun h ↦ ht_notE ⟨t / R, h, mul_div_cancel₀ t hR.ne'⟩
  have hbd := hr₀_bd (t / R) ⟨htr_ico, htr_notE₀⟩
  rwa [diskMaxModulus_diskDilateRadius hR, normGrowthCoeff_diskDilateRadius hR hf,
    mul_div_cancel₀ t hR.ne'] at hbd

end GeneralRadius

/-! ### 5. Bounded nonzero analytic functions on `D` (Section 5.2, L826) -/

section BoundedNonzero

private lemma diskMaxModulus_le_bound_of_bddAbove {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    diskMaxModulus f t ≤ M := by
  have hs : ContinuousOn f (Metric.sphere (0 : ℂ) t) :=
    hf.continuousOn.mono
      (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball ht1))
  rw [diskMaxModulus_def, Complex.circleMaxNorm_le_iff ht0 hs]
  intro z hz
  exact hM z (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).symm ▸ ht1))

private lemma exists_initial_Icc_of_bdd_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    {C : ℝ} (hC : 0 < C) (B : ℝ) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1, 0 < normGrowthCoeff f t ∧ B ≤ normGrowthCoeff f t) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          0 ≤ normGrowthCoeff f t ∧
          B ≤ normGrowthCoeff f t ∧
          diskMaxModulus f t ≤ C * normGrowthCoeff f t := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M := fun z hz ↦ hM ⟨z, hz, rfl⟩
  have hne := exists_ne_zero_taylorCoeff_of_exists_ne_zero hf hnz
  obtain ⟨t₁, ht₁_lt, ht₁_ev⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).mp
    ((tendsto_normGrowthCoeff_atTop hf hne).eventually
      (eventually_ge_atTop (max 1 (max B (M / C)))))
  let t₀ : ℝ := max t₁ (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) (le_max_right t₁ _)
  have ht₀_lt : t₀ < 1 := max_lt ht₁_lt (by norm_num)
  have hE_fin : HasFiniteLogMeasure (Set.Icc (0 : ℝ) t₀) := by
    have hempty : HasFiniteLogMeasure (∅ : Set ℝ) :=
      hasFiniteLogMeasure_iff.mpr ⟨MeasurableSet.empty, Set.empty_subset _, by simp⟩
    simpa using hempty.union_Icc ht₀_lt
  refine ⟨Set.Icc (0 : ℝ) t₀, hE_fin, t₀, ⟨ht₀_pos, ht₀_lt⟩, Subset.rfl, ?_, ?_⟩
  · intro t ht
    have hA_max := ht₁_ev ⟨(le_max_left t₁ (1 / 2)).trans_lt ht.1, ht.2⟩
    exact ⟨zero_lt_one.trans_le ((le_max_left 1 _).trans hA_max),
      (le_max_left B _).trans ((le_max_right 1 _).trans hA_max)⟩
  · rintro t ⟨ht_ioo, ht_not⟩
    have ht_gt : t₀ < t := by
      by_contra! hle
      exact ht_not ⟨ht_ioo.1.le, hle⟩
    have hA_max := ht₁_ev ⟨(le_max_left t₁ (1 / 2)).trans_lt ht_gt, ht_ioo.2⟩
    have hM_bd := diskMaxModulus_le_bound_of_bddAbove hf hM_mem ht_ioo.1.le ht_ioo.2
    refine ⟨normGrowthCoeff_nonneg hf ht_ioo.1.le ht_ioo.2,
      (le_max_left B _).trans ((le_max_right 1 _).trans hA_max), ?_⟩
    calc diskMaxModulus f t ≤ M := hM_bd
      _ = C * (M / C) := by field_simp [hC.ne']
      _ ≤ C * normGrowthCoeff f t :=
          mul_le_mul_of_nonneg_left
            ((le_max_right B _).trans ((le_max_right 1 _).trans hA_max)) hC.le

/-- Bounded nonzero extension of `thm:general_L` (`Section 5.2`, L826). -/
theorem general_L_bound_of_bdd_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    {L : ℝ → ℝ} {y₀ K : ℝ} (hL : IsAdmissibleAux L y₀ K) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          0 < normGrowthCoeff f t ∧ y₀ ≤ Real.log (normGrowthCoeff f t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))) *
              normGrowthCoeff f t * Real.sqrt (Real.log (normGrowthCoeff f t)) *
              L (Real.log (normGrowthCoeff f t)) := by
  let C : ℝ := Real.sqrt 3 * K ^ 2 * ((16 / 3 : ℝ) * (1 + Real.sqrt (2 * K)))
  have hK_pos : 0 < K := zero_lt_one.trans_le hL.one_le_K
  have hC_pos : 0 < C := by positivity
  obtain ⟨E, hE_fin, t₀, ht₀, hsub, hdom, hE_bd⟩ :=
    exists_initial_Icc_of_bdd_ne_zero hf hbdd hnz hC_pos (Real.exp y₀)
  refine ⟨E, hE_fin, t₀, ht₀, hsub, ?_, ?_⟩
  · intro t ht
    obtain ⟨hA_pos, hA_exp⟩ := hdom t ht
    exact ⟨hA_pos, (Real.log_exp y₀).symm.trans_le (Real.log_le_log (Real.exp_pos y₀) hA_exp)⟩
  · intro t ht
    obtain ⟨hA_nn, hA_exp, hM_le⟩ := hE_bd t ht
    have hlog_ge : y₀ ≤ Real.log (normGrowthCoeff f t) :=
      (Real.log_exp y₀).symm.trans_le (Real.log_le_log (Real.exp_pos y₀) hA_exp)
    have hsqrt_ge : 1 ≤ Real.sqrt (Real.log (normGrowthCoeff f t)) :=
      Real.one_le_sqrt.mpr (hL.one_lt_y₀.le.trans hlog_ge)
    have hL_ge : 1 ≤ L (Real.log (normGrowthCoeff f t)) := hL.one_le_L hlog_ge
    refine hM_le.trans ?_
    calc C * normGrowthCoeff f t = C * normGrowthCoeff f t * 1 * 1 := by ring
      _ ≤ C * normGrowthCoeff f t * Real.sqrt (Real.log (normGrowthCoeff f t)) *
            L (Real.log (normGrowthCoeff f t)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge (mul_nonneg hC_pos.le hA_nn))
            hL_ge zero_le_one (by positivity)

/-- Bounded nonzero extension of `thm:disk_wiman_valiron` (`Section 5.2`, L826). -/
theorem disk_wiman_valiron_of_bdd_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          (∀ j ∈ Finset.Icc 1 n, 0 < Real.iteratedLog j (normGrowthCoeff f t)) ∧
          Real.iteratedExp n 0 < normGrowthCoeff f t) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeff f t *
              (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
              iteratedLogFactorProd n (normGrowthCoeff f t) *
              (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by
  let C : ℝ := 64 * Real.sqrt 3
  have hC_pos : 0 < C := by positivity
  obtain ⟨E, hE_fin, t₀, ht₀, hsub, hdom, hE_bd⟩ :=
    exists_initial_Icc_of_bdd_ne_zero hf hbdd hnz hC_pos (Real.iteratedExp n 1)
  refine ⟨E, hE_fin, t₀, ht₀, hsub, ?_, ?_⟩
  · intro t ht
    have hA_exp := (hdom t ht).2
    exact ⟨fun j hj ↦ Real.iteratedLog_pos (Finset.mem_Icc.mp hj).2 hA_exp,
      (Real.iteratedExp_zero_lt_one n).trans_le hA_exp⟩
  · intro t ht
    obtain ⟨hA_nn, hA_exp, hM_le⟩ := hE_bd t ht
    have hlog_ge₁ : ∀ j ∈ Finset.Icc 1 n, 1 ≤ Real.iteratedLog j (normGrowthCoeff f t) :=
      fun j hj ↦ Real.one_le_iteratedLog (Finset.mem_Icc.mp hj).2 hA_exp
    have hlog1_ge₁ : 1 ≤ Real.log (normGrowthCoeff f t) := by
      simpa [Real.iteratedLog_one] using hlog_ge₁ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hlogn_ge₁ : 1 ≤ Real.iteratedLog n (normGrowthCoeff f t) :=
      hlog_ge₁ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hprod_ge₁ : 1 ≤ iteratedLogFactorProd n (normGrowthCoeff f t) := by
      rw [iteratedLogFactorProd_def]
      refine Finset.one_le_prod₀ fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hj ⊢; omega
      exact hlog_ge₁ j hj_mem
    have hfac_ge₁ : 1 ≤ (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
        iteratedLogFactorProd n (normGrowthCoeff f t) *
        (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlog1_ge₁ (by norm_num)) hprod_ge₁)
        (Real.one_le_rpow hlogn_ge₁ (by linarith))
    refine hM_le.trans ?_
    calc C * normGrowthCoeff f t = C * normGrowthCoeff f t * 1 := by ring
      _ ≤ C * normGrowthCoeff f t * ((Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
            iteratedLogFactorProd n (normGrowthCoeff f t) *
            (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_left hfac_ge₁ (mul_nonneg hC_pos.le hA_nn)
      _ = C * normGrowthCoeff f t * (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2) *
            iteratedLogFactorProd n (normGrowthCoeff f t) *
            (Real.iteratedLog n (normGrowthCoeff f t)) ^ (1 + δ) := by ring

/-- Bounded nonzero extension of `cor:power` (`Section 5.2`, L826). -/
theorem disk_wiman_valiron_power_of_bdd_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          1 < normGrowthCoeff f t ∧ 0 < Real.log (normGrowthCoeff f t)) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (64 * Real.sqrt 3) * normGrowthCoeff f t *
              (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2 + ε) := by
  let C : ℝ := 64 * Real.sqrt 3
  have hC_pos : 0 < C := by positivity
  obtain ⟨E, hE_fin, t₀, ht₀, hsub, hdom, hE_bd⟩ :=
    exists_initial_Icc_of_bdd_ne_zero hf hbdd hnz hC_pos (Real.exp 1)
  refine ⟨E, hE_fin, t₀, ht₀, hsub, ?_, ?_⟩
  · intro t ht
    have hA_exp := (hdom t ht).2
    have h1_lt_A : 1 < normGrowthCoeff f t :=
      (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hA_exp
    have hlog_ge₁ : 1 ≤ Real.log (normGrowthCoeff f t) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hA_exp)
    exact ⟨h1_lt_A, zero_lt_one.trans_le hlog_ge₁⟩
  · intro t ht
    obtain ⟨hA_nn, hA_exp, hM_le⟩ := hE_bd t ht
    have hlog_ge₁ : 1 ≤ Real.log (normGrowthCoeff f t) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hA_exp)
    refine hM_le.trans ?_
    calc C * normGrowthCoeff f t = C * normGrowthCoeff f t * 1 := by ring
      _ ≤ C * normGrowthCoeff f t * (Real.log (normGrowthCoeff f t)) ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hlog_ge₁ (by linarith))
            (mul_nonneg hC_pos.le hA_nn)

/-- Bounded nonzero extension of `cor:two_auxiliary` for the upper bound in terms of `A(t)`
(`Section 5.2`, L826). -/
theorem disk_two_auxiliary_of_bdd_ne_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove ((fun z ↦ ‖f z‖) '' Metric.ball (0 : ℂ) 1))
    (hnz : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    {y₀ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₁ y)
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici y₀))
    (hψ₁_mono : MonotoneOn ψ₁ (Set.Ici y₀))
    (hψ₁_int : IntegrableOn (fun y : ℝ ↦ (ψ₁ y)⁻¹) (Set.Ioi y₀))
    (hψ₂_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₂ y)
    (hψ₂_mono : MonotoneOn ψ₂ (Set.Ici y₀)) :
    ∃ E : Set ℝ,
      HasFiniteLogMeasure E ∧
      ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        Set.Icc (0 : ℝ) t₀ ⊆ E ∧
        (∀ t ∈ Set.Ioo t₀ 1,
          0 < normGrowthCoeff f t ∧
          y₀ ≤ Real.log (normGrowthCoeff f t) ∧
          y₀ ≤ ψ₁ (Real.log (normGrowthCoeff f t))) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
          diskMaxModulus f t ≤
            (32 / 3 : ℝ) * normGrowthCoeff f t *
              Real.sqrt (ψ₂ (ψ₁ (Real.log (normGrowthCoeff f t)))) := by
  have hlim_ψ₁ : Tendsto ψ₁ atTop atTop :=
    tendsto_aux_atTop hψ₁_pos hψ₁_cont hψ₁_mono hψ₁_int
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp (hlim_ψ₁.eventually (eventually_ge_atTop y₀))
  let Y : ℝ := max y₀ Y₁
  let c : ℝ := (32 / 3 : ℝ) * Real.sqrt (ψ₂ y₀)
  have hψ₂_y₀ : 0 < ψ₂ y₀ := hψ₂_pos y₀ self_mem_Ici
  have hc_pos : 0 < c := by positivity
  obtain ⟨E, hE_fin, t₀, ht₀, hsub, hdom, hE_bd⟩ :=
    exists_initial_Icc_of_bdd_ne_zero hf hbdd hnz hc_pos (Real.exp Y)
  refine ⟨E, hE_fin, t₀, ht₀, hsub, ?_, ?_⟩
  · intro t ht
    obtain ⟨hA_pos, hA_exp⟩ := hdom t ht
    have hlog_ge_Y : Y ≤ Real.log (normGrowthCoeff f t) :=
      (Real.log_exp Y).symm.trans_le (Real.log_le_log (Real.exp_pos Y) hA_exp)
    exact ⟨hA_pos, (le_max_left y₀ Y₁).trans hlog_ge_Y,
      hY₁ _ ((le_max_right y₀ Y₁).trans hlog_ge_Y)⟩
  · intro t ht
    obtain ⟨hA_nn, hA_exp, hM_le⟩ := hE_bd t ht
    have hlog_ge_Y : Y ≤ Real.log (normGrowthCoeff f t) :=
      (Real.log_exp Y).symm.trans_le (Real.log_le_log (Real.exp_pos Y) hA_exp)
    have hψ₁_ge_y₀ : y₀ ≤ ψ₁ (Real.log (normGrowthCoeff f t)) :=
      hY₁ _ ((le_max_right y₀ Y₁).trans hlog_ge_Y)
    have hsqrt_ge : Real.sqrt (ψ₂ y₀) ≤ Real.sqrt (ψ₂ (ψ₁ (Real.log (normGrowthCoeff f t)))) :=
      Real.sqrt_le_sqrt (hψ₂_mono self_mem_Ici hψ₁_ge_y₀ hψ₁_ge_y₀)
    refine hM_le.trans ?_
    calc c * normGrowthCoeff f t = (32 / 3 : ℝ) * normGrowthCoeff f t * Real.sqrt (ψ₂ y₀) := by
          simp only [c]; ring
      _ ≤ (32 / 3 : ℝ) * normGrowthCoeff f t *
            Real.sqrt (ψ₂ (ψ₁ (Real.log (normGrowthCoeff f t)))) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)

end BoundedNonzero

end Papers.arxiv_2609_28814
