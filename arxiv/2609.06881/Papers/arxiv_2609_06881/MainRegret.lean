module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.ExplorationBound
public import Papers.arxiv_2609_06881.MainRegretArrivals
public import Papers.arxiv_2609_06881.MainRegretOverflow

import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bounded Expected Regret Theorem, Non-Vacuity Witness, and Source Discrepancies

Assembles the exploration bound (`lem_exploration`), misestimation bounds
(`lem_est_out_of_range`, `lem_est_error`), conditional overflow bound (`lem_overflow`), and uniform
arrival second-moment bound (`uniform_episodeArrivals_sq_bound`) inside the Cauchy--Schwarz regret
decomposition (`integral_lasedRegret_le`) to prove bounded and convergent expected regret for
$\mathrm{LASED}$ against $\mathrm{SED}(r^*)$ (`\label{thm:regret_ub}`, `RegretBound.tex`,
`Appendix_RegretUB.tex`) for `arXiv:2609.06881v1` under standard Lean axioms. Also proves joint
hypothesis non-vacuity and formal counterexamples for four discrepancies in the source preprint.

## Main declarations

`thm_regret_ub`, `thm_regret_ub_nonvacuous`, `erratum_disagree_ql_ratio`,
`erratum_uValCandidates_empty`, `erratum_init_rBar_notMem_Icc`, `erratum_overflow_floor_ineq`.

## Source correspondence

* `\label{thm:regret_ub}` (`RegretBound.tex:121-147`, `Appendix_RegretUB.tex:1-111`):
  `thm_regret_ub`, `thm_regret_ub_nonvacuous`.
* Source discrepancies (`ModelDescription.tex`, `RegretBound.tex`, `Appendix.tex`,
  `Appendix_RegretUB.tex`): `erratum_disagree_ql_ratio`, `erratum_uValCandidates_empty`,
  `erratum_init_rBar_notMem_Icc`, `erratum_overflow_floor_ineq`.

## Formalization Notes

* `\eqref{eq:disagree_ql_ratio}` (`ModelDescription.tex:44-50`): `erratum_disagree_ql_ratio`.
* `\eqref{eq:def_u_M}` (`ModelDescription.tex:60-66`): `erratum_uValCandidates_empty`.
* `\label{alg:LASED}` line 3 (`RegretBound.tex:17`) & `Appendix.tex:1813` /
  `Appendix_RegretUB.tex:73`: `erratum_init_rBar_notMem_Icc`.
* `Appendix_RegretUB.tex:58-60` floor-shift inequality: `erratum_overflow_floor_ineq`.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Asymptotic elementary bounds for exploration, misestimation, and overflow -/

private lemma term_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    t ^ m / (m.factorial : ℝ) ≤ Real.exp t := by
  have h1 : t ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), t ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ t ^ i / (i.factorial : ℝ)) (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact h1.trans (Real.sum_le_exp_of_nonneg ht (m + 1))

private lemma log_add_one_pow_four_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      Real.log ((k : ℝ) + 1) ^ 4 ≤ ε * (k : ℝ) := by
  refine ⟨max 2 ⌈(6144 / ε) ^ 2⌉₊, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_real2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog2 : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real2
  have hlog_add : Real.log ((k : ℝ) + 1) ≤ 2 * Real.log (k : ℝ) := by
    have hle : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
    calc
      Real.log ((k : ℝ) + 1) ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log hk1_pos hle
      _ = Real.log 2 + Real.log (k : ℝ) := Real.log_mul (by norm_num) hk_pos.ne'
      _ ≤ 2 * Real.log (k : ℝ) := by linarith
  have hpow1 : Real.log ((k : ℝ) + 1) ^ 4 ≤ 16 * Real.log (k : ℝ) ^ 4 := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_add 4
    linarith [show (2 * Real.log (k : ℝ)) ^ 4 = 16 * Real.log (k : ℝ) ^ 4 by ring]
  let u : ℝ := Real.log (Real.sqrt (k : ℝ))
  have hsqrt1 : 1 ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu : 0 ≤ u := Real.log_nonneg hsqrt1
  have hlog_eq : Real.log (k : ℝ) = 2 * u := by
    have hsq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      (Real.mul_self_sqrt hk_pos.le).symm
    conv_lhs => rw [hsq]
    rw [Real.log_mul (Real.sqrt_pos.mpr hk_pos).ne' (Real.sqrt_pos.mpr hk_pos).ne']
    dsimp only [u]
    ring
  have hu4 : u ^ 4 ≤ 24 * Real.sqrt (k : ℝ) := by
    have ht := term_le_exp_of_nonneg hu 4
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, Real.exp_log (Real.sqrt_pos.mpr hk_pos)] at ht
    linarith
  have hk_bound : (6144 / ε) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hk)
  have hsqrt_ge : 6144 / ε ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 6144 / ε)]
    exact Real.sqrt_le_sqrt hk_bound
  have h6144 : 6144 * Real.sqrt (k : ℝ) ≤ ε * (k : ℝ) := by
    have h1 : 6144 ≤ ε * Real.sqrt (k : ℝ) := (div_le_iff₀' hε).mp hsqrt_ge
    calc
      6144 * Real.sqrt (k : ℝ) ≤ (ε * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = ε * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = ε * (k : ℝ) := by rw [Real.mul_self_sqrt hk_pos.le]
  have hlog4_eq : Real.log (k : ℝ) ^ 4 = 16 * u ^ 4 := by rw [hlog_eq]; ring
  linarith

private lemma explr_prob_asymptotic {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hMin : 0 < μMin) (h₁Min : μMin < μ₁) (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂)
    (h₂Max : μ₂ < μMax) (hstab : lam < μ₁ + μ₂) :
    ∃ K₁ : ℕ, 2 ≤ K₁ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ k : ℕ, K₁ ≤ k →
      (systemMeasure lam μ₁ μ₂).real (explrEvent μMin μMax alphaThresh k) ≤
        C₁ * (k : ℝ) ^ (-3 : ℝ) := by
  have hμ₁ : 0 < μ₁ := hMin.trans h₁Min
  have hμ₂ : 0 < μ₂ := hMin.trans h₂Min
  set v : ℝ := vStar lam μ₁ μ₂
  have hv_pos : 0 < v := vStar_pos hlam hμ₁ hμ₂
  obtain ⟨kₐ, hkₐ2, hkₐ⟩ := log_add_one_pow_four_le_mul (ε := v / 128) (by positivity)
  let K₁ : ℕ := max kₐ ⌈8 / v + 2⌉₊
  have hK₁2 : 2 ≤ K₁ := hkₐ2.trans (le_max_left _ _)
  let C₁ : ℝ := 12 * 64 ^ 3 / v ^ 6 + 2 ^ 13 * Real.exp 17
  refine ⟨K₁, hK₁2, C₁, by positivity, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := hK₁2.trans hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_km1 : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk_thresh : 4 * (alphaThresh k : ℝ) / v + 1 ≤ (k : ℝ) := by
    have hceil : (alphaThresh k : ℝ) < Real.log ((k : ℝ) + 1) ^ 4 + 1 := by
      rw [alphaThresh_def]
      exact Nat.ceil_lt_add_one (by positivity)
    have hlog4 : Real.log ((k : ℝ) + 1) ^ 4 ≤ (v / 128) * (k : ℝ) :=
      hkₐ k ((le_max_left _ _).trans hk)
    have hα_le : (alphaThresh k : ℝ) ≤ (v / 128) * (k : ℝ) + 1 := by linarith
    have hk_big : 8 / v + 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right kₐ _).trans hk)
    have h4v : 4 / v + 1 ≤ (k : ℝ) / 2 := by
      linarith [show (8 : ℝ) / v = 2 * (4 / v) by ring]
    have hdiv_le : 4 * ((v / 128) * (k : ℝ) + 1) / v + 1 ≤ (k : ℝ) := by
      have heq1 : 4 * ((v / 128) * (k : ℝ) + 1) / v + 1 =
          (k : ℝ) / 32 + 4 / v + 1 := by
        field_simp [hv_pos.ne']
        ring
      rw [heq1]
      linarith
    have hmul_le : 4 * (alphaThresh k : ℝ) / v + 1 ≤
        4 * ((v / 128) * (k : ℝ) + 1) / v + 1 := by
      gcongr
    exact hmul_le.trans hdiv_le
  have hexpl := lem_exploration hlam hμ₁ hμ₂ hstab hMin h₁Min h₁Max h₂Min h₂Max hk1 hk_thresh
  let w : ℝ := v ^ 2 * (k : ℝ) / 64
  have hw_pos : 0 < w := by positivity
  have hexp_term : 2 * Real.exp (-w) ≤ (12 * 64 ^ 3 / v ^ 6) * (k : ℝ) ^ (-3 : ℝ) := by
    have ht := term_le_exp_of_nonneg hw_pos.le 3
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at ht
    have hw3_pos : 0 < w ^ 3 / 6 := by positivity
    have hinv : (Real.exp w)⁻¹ ≤ (w ^ 3 / 6)⁻¹ := inv_anti₀ hw3_pos ht
    have hpow3 : (k : ℝ) ^ (-3 : ℝ) = ((k : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le, Real.rpow_natCast]
    have hrhs_eq : (12 * 64 ^ 3 / v ^ 6) * ((k : ℝ) ^ 3)⁻¹ = 2 * (w ^ 3 / 6)⁻¹ := by
      dsimp only [w]
      field_simp [hv_pos.ne', hk_pos.ne']
      ring
    rw [Real.exp_neg, hpow3, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hinv zero_le_two
  have hpoly_term : (2 : ℝ) ^ 10 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ) ≤
      ((2 : ℝ) ^ 13 * Real.exp 17) * (k : ℝ) ^ (-3 : ℝ) := by
    have hk_half_pos : 0 < (k : ℝ) / 2 := by positivity
    have hkm1_pos : 0 < (k : ℝ) - 1 := hk_half_pos.trans_le hk_km1
    have hpow_le : ((k : ℝ) - 1) ^ (-3 : ℝ) ≤ ((k : ℝ) / 2) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hkm1_pos.le,
        Real.rpow_neg hk_half_pos.le, Real.rpow_natCast, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hk_half_pos 3) (pow_le_pow_left₀ hk_half_pos.le hk_km1 3)
    have hhalf_eq : ((k : ℝ) / 2) ^ (-3 : ℝ) = 8 * (k : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_half_pos.le,
        Real.rpow_neg hk_pos.le, Real.rpow_natCast, Real.rpow_natCast, div_pow, inv_div]
      ring
    calc
      (2 : ℝ) ^ 10 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ)
        ≤ (2 : ℝ) ^ 10 * Real.exp 17 * (8 * (k : ℝ) ^ (-3 : ℝ)) := by
          gcongr
          exact hpow_le.trans_eq hhalf_eq
      _ = ((2 : ℝ) ^ 13 * Real.exp 17) * (k : ℝ) ^ (-3 : ℝ) := by ring
  refine hexpl.trans ?_
  calc
    2 * Real.exp (-(v ^ 2 * (k : ℝ)) / 64) +
        (2 : ℝ) ^ 10 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ)
      = 2 * Real.exp (-w) + (2 : ℝ) ^ 10 * Real.exp 17 * ((k : ℝ) - 1) ^ (-3 : ℝ) := by
        congr 2; dsimp only [w]; ring
    _ ≤ (12 * 64 ^ 3 / v ^ 6) * (k : ℝ) ^ (-3 : ℝ) +
        ((2 : ℝ) ^ 13 * Real.exp 17) * (k : ℝ) ^ (-3 : ℝ) := add_le_add hexp_term hpoly_term
    _ = C₁ * (k : ℝ) ^ (-3 : ℝ) := by dsimp only [C₁]; ring

private lemma rStar_eq_coprime_rat {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hq₁ : μ₁ ∈ Set.range ((↑) : ℚ → ℝ)) (hq₂ : μ₂ ∈ Set.range ((↑) : ℚ → ℝ)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ rStar μ₁ μ₂ = (a : ℝ) / (b : ℝ) := by
  obtain ⟨q₁, hq₁_eq⟩ := hq₁
  obtain ⟨q₂, hq₂_eq⟩ := hq₂
  have hq₁_pos : 0 < q₁ := Rat.cast_pos.mp (hq₁_eq ▸ hμ₁)
  have hq₂_pos : 0 < q₂ := Rat.cast_pos.mp (hq₂_eq ▸ hμ₂)
  let q : ℚ := q₂ / q₁
  have hq_pos : 0 < q := div_pos hq₂_pos hq₁_pos
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  refine ⟨q.num.natAbs, q.den,
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq_num_pos.ne'), q.pos, q.reduced, ?_⟩
  have ha_real : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (Int.cast_pos.mpr hq_num_pos)]
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    have hnd := congrArg ((↑) : ℚ → ℝ) (Rat.num_div_den q).symm
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using hnd
  rw [rStar_apply, ← hq₁_eq, ← hq₂_eq, ← Rat.cast_div, show q₂ / q₁ = q from rfl, hq_eq, ha_real]

private lemma mis_prob_asymptotic {lam μ₁ μ₂ μMin μMax c₁ : ℝ} (hlam : 0 < lam)
    (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (h₁Min : μMin < μ₁) (h₁Max : μ₁ < μMax)
    (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax) (hq₁ : μ₁ ∈ Set.range ((↑) : ℚ → ℝ))
    (hq₂ : μ₂ ∈ Set.range ((↑) : ℚ → ℝ)) (hc₁ : 0 < c₁) :
    ∃ K₂ : ℕ, 2 ≤ K₂ ∧ ∀ k : ℕ, K₂ ≤ k →
      (systemMeasure lam μ₁ μ₂).real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) ≤
        4 * (k : ℝ) ^ (-3 : ℝ) := by
  have hμ₁ : 0 < μ₁ := hMin.trans h₁Min
  have hμ₂ : 0 < μ₂ := hMin.trans h₂Min
  have hMinMax : μMin < μMax := h₁Min.trans h₁Max
  obtain ⟨a, b, ha, hb, hcop, hr_eq⟩ := rStar_eq_coprime_rat hμ₁ hμ₂ hq₁ hq₂
  obtain ⟨k₀, hk₀, h_oor⟩ := lem_est_out_of_range (lam := lam) hMin h₁Min h₁Max h₂Min h₂Max hc₁
    alphaThresh
  let K₂ : ℕ := max k₀ (max 2 (max ⌈Real.exp (1 / c₁)⌉₊
    ⌈Real.exp (1536 * (a : ℝ) ^ 2 * c₁ ^ 2)⌉₊))
  have hK₂2 : 2 ≤ K₂ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨K₂, hK₂2, fun k hk ↦ ?_⟩
  have hk_oor : k₀ ≤ k := (le_max_left _ _).trans hk
  have hk2 : 2 ≤ k := hK₂2.trans hk
  have hk1 : 1 ≤ k := by omega
  have hkexp : Real.exp (1 / c₁) ≤ (k : ℝ) := by
    have h1 : ⌈Real.exp (1 / c₁)⌉₊ ≤ k :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hk)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hkexp3 : Real.exp (1536 * (a : ℝ) ^ 2 * c₁ ^ 2) ≤ (k : ℝ) := by
    have h1 : ⌈Real.exp (1536 * (a : ℝ) ^ 2 * c₁ ^ 2)⌉₊ ≤ k :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hk)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hoor_k := h_oor k hk_oor
  have herr_k := lem_est_error (μMin := μMin) (μMax := μMax) hlam hμ₁ hμ₂ hstab hMin hMinMax
    hc₁ ha hb hcop hr_eq hk2 hkexp
  have hlog_ge : 1536 * (a : ℝ) ^ 2 * c₁ ^ 2 ≤ Real.log (k : ℝ) := by
    rw [← Real.log_exp (1536 * (a : ℝ) ^ 2 * c₁ ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hkexp3
  have hexp_le : -(Real.log (k : ℝ) / (512 * (a : ℝ) ^ 2 * c₁ ^ 2)) ≤ (-3 : ℝ) := by
    have hden : 0 < 512 * (a : ℝ) ^ 2 * c₁ ^ 2 := by positivity
    rw [neg_le_neg_iff, le_div_iff₀ hden]
    linarith
  have hk_real1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hrpow_le : (k : ℝ) ^ (-(Real.log (k : ℝ) / (512 * (a : ℝ) ^ 2 * c₁ ^ 2))) ≤
      (k : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_real1 hexp_le
  have hset_eq : misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k =
      {ω | lasedRHat μMin μMax alphaThresh k ω ∉
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) ∨
        uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
          |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} := by
    rw [misEvent_def]; rfl
  rw [hset_eq]
  exact hoor_k.trans (herr_k.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)))

private lemma ovf_prob_asymptotic {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax) :
    let c₁ := 3 / thetaStar lam μ₁ μ₂ μMin μMax
    ∃ K₃ : ℕ, 2 ≤ K₃ ∧ ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ k : ℕ, K₃ ≤ k →
      (systemMeasure lam μ₁ μ₂).real (ovfEvent μMin μMax c₁ alphaThresh k) ≤
        (systemMeasure lam μ₁ μ₂).real (explrEvent μMin μMax alphaThresh k) +
          C₃ * (k : ℝ) ^ (-3 : ℝ) := by
  let P := systemMeasure lam μ₁ μ₂
  let θ := thetaStar lam μ₁ μ₂ μMin μMax
  let ξ := xiStar lam μ₁ μ₂ μMin μMax
  let p := pStar lam μ₁ μ₂ μMin μMax
  have hθ_pos : 0 < θ := thetaStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax
  have hp_pos : 0 < p := (pStar_mem_Ioo hlam hμ₁ hμ₂ hstab hMin hMinMax).1
  have hξ_pos : 0 < ξ := xiStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax
  let c₁ : ℝ := 3 / θ
  have hc₁ : 0 < c₁ := by positivity
  let N : ℕ := ⌈ξ⌉₊
  obtain ⟨k_sr, hk_sr⟩ := (tendsto_atTop_atTop.mp (tendsto_safetyRadius_atTop hc₁)) N
  let K₃ : ℕ := max k_sr 2
  let C₃ : ℝ := p⁻¹ * Real.exp (θ * (ξ + 1))
  refine ⟨K₃, le_max_right _ _, C₃, by positivity, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkN : N ≤ safetyRadius c₁ k := hk_sr k ((le_max_left _ _).trans hk)
  have hxi : ξ ≤ (safetyRadius c₁ k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hkN)
  have hsub : ovfEvent μMin μMax c₁ alphaThresh k ⊆
      explrEvent μMin μMax alphaThresh k ∪
        (ovfEvent μMin μMax c₁ alphaThresh k ∩ (explrEvent μMin μMax alphaThresh k)ᶜ) := by
    intro ω hω
    by_cases he : ω ∈ explrEvent μMin μMax alphaThresh k
    · exact Or.inl he
    · exact Or.inr ⟨hω, he⟩
  have hsplit : P.real (ovfEvent μMin μMax c₁ alphaThresh k) ≤
      P.real (explrEvent μMin μMax alphaThresh k) +
        P.real (ovfEvent μMin μMax c₁ alphaThresh k ∩ (explrEvent μMin μMax alphaThresh k)ᶜ) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hinter := lem_overflow_inter hlam hμ₁ hμ₂ hstab hMin hMinMax c₁ alphaThresh hk2 hxi
  have hc_lt : c₁ * Real.log (k : ℝ) - 1 < (safetyRadius c₁ k : ℝ) := by
    rw [safetyRadius_def]
    exact Nat.sub_one_lt_floor (c₁ * Real.log (k : ℝ))
  have hθc : θ * c₁ = 3 := by dsimp only [c₁]; field_simp [hθ_pos.ne']
  have hexp_arg : -θ * ((safetyRadius c₁ k : ℝ) - ξ) ≤
      θ * (ξ + 1) - 3 * Real.log (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (show ξ - (safetyRadius c₁ k : ℝ) ≤
      ξ + 1 - c₁ * Real.log (k : ℝ) by linarith) hθ_pos.le
    calc
      -θ * ((safetyRadius c₁ k : ℝ) - ξ) = θ * (ξ - (safetyRadius c₁ k : ℝ)) := by ring
      _ ≤ θ * (ξ + 1 - c₁ * Real.log (k : ℝ)) := hmul
      _ = θ * (ξ + 1) - (θ * c₁) * Real.log (k : ℝ) := by ring
      _ = θ * (ξ + 1) - 3 * Real.log (k : ℝ) := by rw [hθc]
  have hrpow : Real.exp (θ * (ξ + 1) - 3 * Real.log (k : ℝ)) =
      Real.exp (θ * (ξ + 1)) * (k : ℝ) ^ (-3 : ℝ) := by
    rw [Real.rpow_def_of_pos hk_pos, sub_eq_add_neg, Real.exp_add]
    congr 2; ring
  have hP_le : P.real (explrEvent μMin μMax alphaThresh k)ᶜ ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hinter2 : P.real (ovfEvent μMin μMax c₁ alphaThresh k ∩
        (explrEvent μMin μMax alphaThresh k)ᶜ) ≤
      C₃ * (k : ℝ) ^ (-3 : ℝ) := by
    have h1 := hinter.trans (mul_le_of_le_one_left (by positivity) hP_le)
    have h2 : p⁻¹ * Real.exp (-θ * ((safetyRadius c₁ k : ℝ) - ξ)) ≤ C₃ * (k : ℝ) ^ (-3 : ℝ) := by
      dsimp only [C₃]
      rw [mul_assoc, ← hrpow]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)
    exact h1.trans h2
  exact hsplit.trans (add_le_add le_rfl hinter2)

/-! ### 2. Main bounded expected regret theorem and non-vacuity witness -/

/-- **Bounded Expected Regret of LASED**: under
$0 < \mu_{\min} < \mu_{\max}$, $\mu_1, \mu_2 \in \mathbb{Q}_{>0} \cap (\mu_{\min}, \mu_{\max})$,
subcritical arrival rate $0 < \lambda < \mu_1 + \mu_2$, and exploration schedule
$\alpha(k) = \lceil \ln(k + 1)^4 \rceil$, the expected cumulative regret
$\mathbb{E}(R_{r^*}^{\mathrm{LASED}}(n))$ is uniformly bounded and converges to a finite limit as
$n \to \infty$. -/
theorem thm_regret_ub {lam μ₁ μ₂ μMin μMax : ℝ} (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (h₁Min : μMin < μ₁) (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax)
    (hq₁ : μ₁ ∈ Set.range ((↑) : ℚ → ℝ)) (hq₂ : μ₂ ∈ Set.range ((↑) : ℚ → ℝ))
    (hlam : 0 < lam) (hstab : lam < μ₁ + μ₂) :
    (∃ C : ℝ, ∀ n : ℕ,
      ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ)
        ∂(systemMeasure lam μ₁ μ₂) ≤ C) ∧
    (∃ R_lim : ℝ, Tendsto (fun n ↦
      ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ)
        ∂(systemMeasure lam μ₁ μ₂)) atTop (𝓝 R_lim)) := by
  let P := systemMeasure lam μ₁ μ₂
  have hμ₁ : 0 < μ₁ := hMin.trans h₁Min
  have hμ₂ : 0 < μ₂ := hMin.trans h₂Min
  let c₁ : ℝ := 3 / thetaStar lam μ₁ μ₂ μMin μMax
  have hc₁ : 0 < c₁ := div_pos (by norm_num) (thetaStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax)
  obtain ⟨c₄, hc₄, hArr⟩ := uniform_episodeArrivals_sq_bound hlam hμ₁ hμ₂ hstab hMin hMinMax
  obtain ⟨K₁, -, C₁, hC₁, hExpl⟩ :=
    explr_prob_asymptotic hlam hMin h₁Min h₁Max h₂Min h₂Max hstab
  obtain ⟨K₂, -, hMis⟩ :=
    mis_prob_asymptotic hlam hstab hMin h₁Min h₁Max h₂Min h₂Max hq₁ hq₂ hc₁
  obtain ⟨K₃, -, C₃, hC₃, hOvf⟩ :=
    ovf_prob_asymptotic hlam hμ₁ hμ₂ hstab hMin hMinMax
  let K₀ : ℕ := max 2 (max K₁ (max K₂ K₃))
  let C_sum : ℝ := 2 * C₁ + 4 + C₃
  have hC_sum : 0 ≤ C_sum := by positivity
  have h_summ : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S_tail : ℝ := ∑' k : ℕ, ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹
  let C_bnd : ℝ := (K₀ : ℝ) * (3 * Real.sqrt c₄) + Real.sqrt (3 * c₄ * C_sum) * S_tail
  have h_ub : ∀ n : ℕ,
      ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ) ∂P ≤ C_bnd := by
    intro n
    have harr2 : ∀ k ∈ Finset.Icc 1 n,
        Integrable (fun ω ↦ (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2) P :=
      fun k hk ↦ (integrable_episodeArrivals_and_sq hlam hμ₁ hμ₂ hstab hMin hMinMax
        (Finset.mem_Icc.mp hk).1).2
    have hsplit := (integral_lasedRegret_le μMin μMax μ₁ μ₂ c₁ hMin hMinMax hμ₁ hμ₂ alphaThresh
      (by rw [alphaThresh_one]) n harr2).2
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        Real.sqrt (3 * (∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P) *
          (P.real (explrEvent μMin μMax alphaThresh k) +
           P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
           P.real (ovfEvent μMin μMax c₁ alphaThresh k))) ≤
        (if k < K₀ then 3 * Real.sqrt c₄ else 0) +
          Real.sqrt (3 * c₄ * C_sum) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hE2_nn : 0 ≤ ∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hE2_le : ∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P ≤ c₄ := hArr k hk1
      by_cases hlt : k < K₀
      · simp only [hlt, ↓reduceIte]
        have hp1 : P.real (explrEvent μMin μMax alphaThresh k) ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have hp2 : P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have hp3 : P.real (ovfEvent μMin μMax c₁ alphaThresh k) ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have harg : 3 * (∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P) *
            (P.real (explrEvent μMin μMax alphaThresh k) +
             P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
             P.real (ovfEvent μMin μMax c₁ alphaThresh k)) ≤ 9 * c₄ := by
          nlinarith
        have hsqrt_le : Real.sqrt
            (3 * (∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P) *
              (P.real (explrEvent μMin μMax alphaThresh k) +
               P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
               P.real (ovfEvent μMin μMax c₁ alphaThresh k))) ≤ 3 * Real.sqrt c₄ := by
          refine (Real.sqrt_le_sqrt harg).trans_eq ?_
          rw [show (9 : ℝ) * c₄ = 3 ^ 2 * c₄ by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
        have htail_nn : 0 ≤ Real.sqrt (3 * c₄ * C_sum) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          by positivity
        linarith
      · simp only [hlt, ↓reduceIte, zero_add]
        have hkK : K₀ ≤ k := not_lt.mp hlt
        have hkK1 : K₁ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hkK
        have hkK2 : K₂ ≤ k :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hkK
        have hkK3 : K₃ ≤ k :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hkK
        have hprob_sum : P.real (explrEvent μMin μMax alphaThresh k) +
            P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
            P.real (ovfEvent μMin μMax c₁ alphaThresh k) ≤ C_sum * (k : ℝ) ^ (-3 : ℝ) := by
          have he := hExpl k hkK1
          have hm := hMis k hkK2
          have ho := hOvf k hkK3
          dsimp only [C_sum]
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have harg : 3 * (∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P) *
            (P.real (explrEvent μMin μMax alphaThresh k) +
             P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
             P.real (ovfEvent μMin μMax c₁ alphaThresh k)) ≤
            (3 * c₄ * C_sum) * (k : ℝ) ^ (-3 : ℝ) := by
          have hmul1 : 3 * (∫ ω, (episodeArrivals μMin μMax alphaThresh k ω : ℝ) ^ 2 ∂P) *
              (P.real (explrEvent μMin μMax alphaThresh k) +
               P.real (misEvent μMin μMax μ₁ μ₂ c₁ alphaThresh k) +
               P.real (ovfEvent μMin μMax c₁ alphaThresh k)) ≤
              (3 * c₄) * (C_sum * (k : ℝ) ^ (-3 : ℝ)) := by
            refine mul_le_mul (by linarith) hprob_sum ?_ (by positivity)
            exact add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
          linarith [show (3 * c₄) * (C_sum * (k : ℝ) ^ (-3 : ℝ)) =
            (3 * c₄ * C_sum) * (k : ℝ) ^ (-3 : ℝ) by ring]
        refine (Real.sqrt_le_sqrt harg).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((k : ℝ) ^ (-3 : ℝ)),
          ← Real.rpow_mul hk_pos.le,
          show (-3 : ℝ) * (1 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg hk_pos.le]
    have hsum1 : ∑ k ∈ Finset.Icc 1 n, (if k < K₀ then 3 * Real.sqrt c₄ else 0) ≤
        (K₀ : ℝ) * (3 * Real.sqrt c₄) := by
      have hsub : Finset.Icc 1 n ⊆ Finset.range (max (n + 1) K₀) := fun k hk ↦
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (lt_of_lt_of_le
          (Nat.lt_succ_self n) (le_max_left _ _)))
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k ↦ if k < K₀ then 3 * Real.sqrt c₄ else 0) hsub
        (fun k _ _ ↦ by split_ifs <;> positivity)
      have h2 : ∑ k ∈ Finset.range (max (n + 1) K₀), (if k < K₀ then 3 * Real.sqrt c₄ else 0) =
          ∑ k ∈ Finset.range K₀, (3 * Real.sqrt c₄) := by
        rw [← Finset.sum_filter]
        have hf : (Finset.range (max (n + 1) K₀)).filter (fun k ↦ k < K₀) = Finset.range K₀ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (le_max_right _ _), h⟩⟩
        rw [hf]
      refine h1.trans_eq ?_
      rw [h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum2 : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (3 * c₄ * C_sum) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        Real.sqrt (3 * c₄ * C_sum) * S_tail := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact h_summ.sum_le_tsum (Finset.Icc 1 n) fun k _ ↦ by positivity
    refine hsplit.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib]
    exact add_le_add hsum1 hsum2
  refine ⟨⟨C_bnd, h_ub⟩, ?_⟩
  let f : ℕ → ℝ := fun n ↦
    ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ) ∂P
  have hf_int : ∀ n : ℕ, Integrable (fun ω ↦
      (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ)) P := fun n ↦
    (integral_lasedRegret_le μMin μMax μ₁ μ₂ c₁ hMin hMinMax hμ₁ hμ₂ alphaThresh
      (by rw [alphaThresh_one]) n fun k hk ↦ (integrable_episodeArrivals_and_sq hlam hμ₁ hμ₂ hstab
        hMin hMinMax (Finset.mem_Icc.mp hk).1).2).1
  have hf_mono : Monotone f := by
    intro m n hmn
    refine integral_mono (hf_int m) (hf_int n) fun ω ↦ ?_
    rw [lasedRegret_def, lasedRegret_def]
    exact_mod_cast Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hmn)
      (f := fun k ↦ episodeRegret μMin μMax alphaThresh (rStar μ₁ μ₂) k ω)
  have hf_bdd : BddAbove (Set.range f) := ⟨C_bnd, by rintro _ ⟨n, rfl⟩; exact h_ub n⟩
  exact ⟨⨆ n, f n, tendsto_atTop_ciSup hf_mono hf_bdd⟩

/-- Non-vacuity witness confirming joint consistency of all hypotheses of `thm_regret_ub`. -/
theorem thm_regret_ub_nonvacuous :
    let lam : ℝ := 1
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 3 / 2
    let μMin : ℝ := 1 / 2
    let μMax : ℝ := 2
    0 < μMin ∧ μMin < μMax ∧ μMin < μ₁ ∧ μ₁ < μMax ∧ μMin < μ₂ ∧ μ₂ < μMax ∧
      μ₁ ∈ Set.range ((↑) : ℚ → ℝ) ∧ μ₂ ∈ Set.range ((↑) : ℚ → ℝ) ∧
      0 < lam ∧ lam < μ₁ + μ₂ ∧
      ((∃ C : ℝ, ∀ n : ℕ,
          ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ)
            ∂(systemMeasure lam μ₁ μ₂) ≤ C) ∧
        (∃ R_lim : ℝ, Tendsto (fun n ↦
          ∫ ω, (lasedRegret μMin μMax alphaThresh (rStar μ₁ μ₂) n ω : ℝ)
            ∂(systemMeasure lam μ₁ μ₂)) atTop (𝓝 R_lim))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨1, by norm_num⟩, ⟨3 / 2, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  exact thm_regret_ub (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨1, by norm_num⟩ ⟨3 / 2, by norm_num⟩ (by norm_num) (by norm_num)

/-! ### 3. Verified source-preprint errata counterexamples -/

/-- Counterexample to `\eqref{eq:disagree_ql_ratio}` (`ModelDescription.tex:44-50`): under
server-1 tie breaking, `r = 2`, `rHat = 1`, and `q = (0, 0)` satisfy `sedDecision rHat q ∉
sedOptimalSet r q`, yet `((q₂ + 1)/(q₁ + 1) - r) * ((q₂ + 1)/(q₁ + 1) - rHat) = 0`, not `< 0`. -/
theorem erratum_disagree_ql_ratio :
    let r : ℝ := 2
    let rHat : ℝ := 1
    let q : ℕ × ℕ := (0, 0)
    (0 < r ∧ 0 < rHat ∧ r ≠ rHat) ∧
      sedDecision rHat q ∉ sedOptimalSet r q ∧
      ¬ ((((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - r) *
          (((q.2 : ℝ) + 1) / ((q.1 : ℝ) + 1) - rHat) < 0) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, by norm_num⟩
  have hd : sedDecision (1 : ℝ) (0, 0) = .one :=
    (sedDecision_eq_one_iff 1 (0, 0)).mpr (by norm_num)
  rw [hd, one_mem_sedOptimalSet_iff]
  norm_num

/-- Counterexample to `\eqref{eq:def_u_M}` (`ModelDescription.tex:60-66`): at `r = 1 > 0` and
`m = 0`, the candidate index set `uValCandidates 1 0` is empty. -/
theorem erratum_uValCandidates_empty :
    let r : ℝ := 1
    let m : ℕ := 0
    0 < r ∧ uValCandidates r m = ∅ := by
  refine ⟨by norm_num, Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
  rw [mem_uValCandidates_iff] at hq
  rcases hq with ⟨hq1, hq2, hne⟩
  have h01 : q.1 = 0 := Nat.le_zero.mp hq1
  have h02 : q.2 = 0 := Nat.le_zero.mp hq2
  simp [h01, h02] at hne

/-- Counterexample to `\bar{r}_k ∈ [r_{\min}, r_{\max}]` at episode `k = 1`
(`\label{alg:LASED}` line 3, `RegretBound.tex:17`; `Appendix.tex:1813`, `Appendix_RegretUB.tex:73`):
for `μMin = 2, μMax = 3`, `initLasedSummary` sets `rBar = 5 / 12 < 2 / 3 = rMinParam`. -/
theorem erratum_init_rBar_notMem_Icc :
    let μMin : ℝ := 2
    let μMax : ℝ := 3
    (0 < μMin ∧ μMin < μMax) ∧
      (initLasedSummary μMin μMax).rBar ∉
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [Set.mem_Icc, initLasedSummary_rBar, rMinParam_apply, rMaxParam_apply]
  norm_num

/-- Counterexample showing the floor-shift inequality in `Appendix_RegretUB.tex:58-60`
($\exp(-\theta_* (m(k) - \xi_*)) \le \exp(\theta_* (\xi_* - 1)) \exp(-\theta_* c_1 \ln k)$)
holds strictly in the reverse direction for all `k ≥ 1` whenever `0 < θ`, since
`⌊c₁ ln k⌋ ≤ c₁ ln k < c₁ ln k + 1`. -/
theorem erratum_overflow_floor_ineq {lam μ₁ μ₂ μMin μMax c₁ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (hc₁ : 0 < c₁) {k : ℕ} (hk1 : 1 ≤ k) :
    let p := pStar lam μ₁ μ₂ μMin μMax
    let ξ := xiStar lam μ₁ μ₂ μMin μMax
    let θ := thetaStar lam μ₁ μ₂ μMin μMax
    p⁻¹ * Real.exp (θ * (ξ - 1)) * Real.exp (-θ * c₁ * Real.log (k : ℝ)) <
      p⁻¹ * Real.exp (-θ * ((safetyRadius c₁ k : ℝ) - ξ)) := by
  dsimp only
  have hθ : 0 < thetaStar lam μ₁ μ₂ μMin μMax := thetaStar_pos hlam hμ₁ hμ₂ hstab hMin hMinMax
  have hp : 0 < pStar lam μ₁ μ₂ μMin μMax := (pStar_mem_Ioo hlam hμ₁ hμ₂ hstab hMin hMinMax).1
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_real
  have hfloor : (safetyRadius c₁ k : ℝ) ≤ c₁ * Real.log (k : ℝ) := by
    rw [safetyRadius_def]
    exact Nat.floor_le (mul_nonneg hc₁.le hlog_nn)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (inv_pos.mpr hp)
  nlinarith

end Papers.arxiv_2609_06881
end
