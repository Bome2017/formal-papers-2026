module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "A remark on the comparison
   of the sum and the maximum of positive random variables", arXiv:2604.10395,
   https://arxiv.org/abs/2604.10395. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Density

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Upper-Tail Analysis, Exponential Moments, and Heavy-Tail Sum-vs-Maximum Bounds

Formalization of the upper-tail analysis in Section 2 of Kazuki Okamura's
"A remark on the comparison of the sum and the maximum of positive random variables"
(`arXiv:2604.10395v3`), covering:
1. Eventual density envelopes from `-log f(x) / x ^ β → c₂`, integration by parts for
   `∫_{z}^{∞} exp(-t ^ β) dt`, and two-sided upper-tail bounds for `P(X_1 > x)`;
2. The asymptotic maximum-to-single tail ratio `P(M_n > x) / P(X_1 > x) → n` and the
   resulting lower bound on `P(M_n > x)`;
3. Exponential moment finiteness `E[exp((1 - ε) ^ β X_1 ^ β)] < ∞` and the convex power
   upper bound on `P(S_n > x)` for `β ≥ 1`;
4. Infinite ordinary exponential moments `E[exp(t X_1)] = ∞` for `0 < β < 1` and a direct
   self-contained proof of Denisov–Foss–Korshunov (2008, Theorem 2):
   `liminf_{x → ∞} P(S_n > x) / P(M_n > x) < ∞`.

## Main declarations

- `Papers.arxiv_2604_10395.eventually_exp_bounds_of_tendsto_neg_log_div_rpow`,
  `Papers.arxiv_2604_10395.eventually_exp_bounds_of_tendsto_neg_log_div_rpow'`:
  density envelope bounds from `-log f(x) / x ^ β → c₂`.
- `Papers.arxiv_2604_10395.integral_Ioi_exp_neg_rpow_eq`,
  `Papers.arxiv_2604_10395.integral_Ioi_exp_neg_rpow_bounds`:
  integration-by-parts identity and two-sided bounds for `∫ t in Ioi z, exp (-t ^ β)`.
- `Papers.arxiv_2604_10395.eventually_tail_X_bounds`,
  `Papers.arxiv_2604_10395.eventually_tail_X_bounds_of_tendsto`:
  two-sided tail bounds for `P.real {ω | x < X ω}` (`c₂ = 1` and general `c₂ > 0`).
- `Papers.arxiv_2604_10395.tendsto_prob_iSup_tail_div_single`,
  `Papers.arxiv_2604_10395.eventually_prob_iSup_lower`:
  asymptotic ratio `P(M_n > x) / P(X_0 > x) → n` and lower tail bound for `M_n`.
- `Papers.arxiv_2604_10395.integrable_exp_rpow_of_density_bound`,
  `Papers.arxiv_2604_10395.sum_rpow_le_mul_sum_rpow`,
  `Papers.arxiv_2604_10395.prob_sum_gt_le_exp_mul`:
  exponential moment integrability and exponential Chebyshev upper bound for `β ≥ 1`.
- `Papers.arxiv_2604_10395.not_integrable_exp_mul_of_sublinear_rpow`,
  `Papers.arxiv_2604_10395.dfk_theorem_two`,
  `Papers.arxiv_2604_10395.frequently_prob_sum_le_mul_iSup`:
  infinite MGF for `0 < β < 1` and the Denisov–Foss–Korshunov heavy-tail comparison theorem
  proved under standard Lean axioms.

## Source correspondence

`disprove-AV-arXiv-v3.tex` (Section 2, lines 154–228).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2604_10395

/-! ### 1. Density Envelopes, Integration by Parts, and Tail Bounds -/

section TailIntegration

/-- From `-log (f x) / x ^ β → c₂` with `0 < c₂` and `0 < β`, for every `ε ∈ (0, 1 / 2)` the
density `f x` is eventually sandwiched between `exp (-(c₂ * (1 + ε) ^ β * x ^ β))` and
`exp (-(c₂ * (1 - ε) ^ β * x ^ β))`. -/
theorem eventually_exp_bounds_of_tendsto_neg_log_div_rpow' {f : ℝ → ℝ} {c₂ β ε : ℝ}
    (hc₂ : 0 < c₂) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hf_pos : ∀ x > 0, 0 < f x)
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    ∀ᶠ x in atTop,
      Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) ≤ f x ∧
        f x ≤ Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) := by
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1m_lt : (1 - ε) ^ β < 1 := Real.rpow_lt_one h1m_pos.le (by linarith) hβ
  have h1p_gt : 1 < (1 + ε) ^ β := Real.one_lt_rpow (by linarith) hβ
  have hlo : c₂ * (1 - ε) ^ β < c₂ := mul_lt_of_lt_one_right hc₂ h1m_lt
  have hhi : c₂ < c₂ * (1 + ε) ^ β := lt_mul_of_one_lt_right hc₂ h1p_gt
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Ioo_mem_nhds hlo hhi)]
    with x hx ⟨hx_lo, hx_hi⟩
  have hxp : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hf_eq : Real.exp (Real.log (f x)) = f x := Real.exp_log (hf_pos x hx)
  constructor
  · rw [← hf_eq, Real.exp_le_exp]
    have h1 : -Real.log (f x) ≤ c₂ * (1 + ε) ^ β * x ^ β := (div_le_iff₀ hxp).mp hx_hi.le
    linarith
  · rw [← hf_eq, Real.exp_le_exp]
    have h1 : c₂ * (1 - ε) ^ β * x ^ β ≤ -Real.log (f x) := (le_div_iff₀ hxp).mp hx_lo.le
    linarith

/-- Specialization of `eventually_exp_bounds_of_tendsto_neg_log_div_rpow'` to `c₂ = 1`. -/
theorem eventually_exp_bounds_of_tendsto_neg_log_div_rpow {f : ℝ → ℝ} {β ε : ℝ}
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hf_pos : ∀ x > 0, 0 < f x)
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 1)) :
    ∀ᶠ x in atTop,
      Real.exp (-((1 + ε) ^ β * x ^ β)) ≤ f x ∧
        f x ≤ Real.exp (-((1 - ε) ^ β * x ^ β)) := by
  simpa using eventually_exp_bounds_of_tendsto_neg_log_div_rpow' one_pos hβ hε0 hε1 hf_pos hlim

private theorem rpow_mul_exp_neg_mul_rpow_le {β c q : ℝ} (hc : 0 < c)
    (k : ℕ) (hk : q + 2 ≤ β * k) {t : ℝ} (ht : 1 ≤ t) :
    t ^ q * Real.exp (-(c * t ^ β)) ≤ (Nat.factorial k : ℝ) / c ^ k * t ^ (-2 : ℝ) := by
  have ht0 : 0 ≤ t := by linarith
  have htb : 0 ≤ t ^ β := Real.rpow_nonneg ht0 β
  have hctb : 0 ≤ c * t ^ β := mul_nonneg hc.le htb
  have hexp : (c * t ^ β) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * t ^ β) :=
    Real.pow_div_factorial_le_exp (c * t ^ β) hctb k
  have hpow : t ^ (q + 2) ≤ (t ^ β) ^ k := by
    rw [← Real.rpow_natCast (t ^ β) k, ← Real.rpow_mul ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht hk
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hck_pos : 0 < c ^ k := pow_pos hc k
  have htbk_pos : 0 < (t ^ β) ^ k := pow_pos (Real.rpow_pos_of_pos (by linarith) β) k
  have hctbk_pos : 0 < (c * t ^ β) ^ k := mul_pow c (t ^ β) k ▸ mul_pos hck_pos htbk_pos
  have hinv : Real.exp (-(c * t ^ β)) ≤ (Nat.factorial k : ℝ) / (c * t ^ β) ^ k := by
    rw [Real.exp_neg, le_div_iff₀ hctbk_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ hfact_pos).mp hexp
  have htq2_pos : 0 < t ^ (q + 2) := Real.rpow_pos_of_pos (by linarith) _
  have hdiv : (Nat.factorial k : ℝ) / (c * t ^ β) ^ k ≤
      (Nat.factorial k : ℝ) / (c ^ k * t ^ (q + 2)) := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_left hfact_pos.le (mul_pos hck_pos htq2_pos)
      (mul_le_mul_of_nonneg_left hpow hck_pos.le)
  calc
    t ^ q * Real.exp (-(c * t ^ β))
        ≤ t ^ q * ((Nat.factorial k : ℝ) / (c ^ k * t ^ (q + 2))) :=
          mul_le_mul_of_nonneg_left (hinv.trans hdiv) (Real.rpow_nonneg ht0 q)
    _ = (Nat.factorial k : ℝ) / c ^ k * t ^ (-2 : ℝ) := by
          have ht_pos : 0 < t := by linarith
          rw [← div_div, mul_div_assoc', mul_comm (t ^ q), mul_div_assoc, ← Real.rpow_sub ht_pos]
          ring_nf

/-- For every `β > 0`, `c > 0`, `q : ℝ`, and `z > 0`, `t ↦ t ^ q * exp (-(c * t ^ β))` is
integrable on `Ioi z`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (q : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t ↦ t ^ q * Real.exp (-(c * t ^ β))) (Ioi z) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((q + 2) / β)
  have hkq : q + 2 ≤ β * k := by
    have := (div_lt_iff₀' hβ).mp hk
    linarith
  let M : ℝ := max z 1
  have hM_pos : 0 < M := lt_max_of_lt_left hz
  have h1M : 1 ≤ M := le_max_right z 1
  have hzM : z ≤ M := le_max_left z 1
  have hcont : ContinuousOn (fun t ↦ t ^ q * Real.exp (-(c * t ^ β))) (Icc z M) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_) ?_
    · exact Or.inl (lt_of_lt_of_le hz ht.1).ne'
    · exact Real.continuous_exp.comp_continuousOn (ContinuousOn.neg
        (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le)))
  have hint_left : IntegrableOn (fun t ↦ t ^ q * Real.exp (-(c * t ^ β))) (Ioc z M) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint_dom :
      IntegrableOn (fun t : ℝ ↦ (Nat.factorial k : ℝ) / c ^ k * t ^ (-2 : ℝ)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hM_pos).const_mul ((Nat.factorial k : ℝ) / c ^ k)
  have hint_right : IntegrableOn (fun t ↦ t ^ q * Real.exp (-(c * t ^ β))) (Ioi M) := by
    refine hint_dom.mono' ?_ ?_
    · exact ((measurable_id.pow_const q).mul
        ((measurable_id.pow_const β).const_mul c).neg.exp).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := h1M.trans (le_of_lt ht)
      have hnn : 0 ≤ t ^ q * Real.exp (-(c * t ^ β)) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) q) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      exact rpow_mul_exp_neg_mul_rpow_le hc k hkq ht1
  have h_union : Ioi z = Ioc z M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hzM).symm
  rw [h_union]
  exact hint_left.union hint_right

private theorem integrableOn_exp_neg_rpow_Ioi {β : ℝ} (hβ : 0 < β) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t ↦ Real.exp (-t ^ β)) (Ioi z) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ one_pos 0 hz

private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ q * Real.exp (-t ^ β)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((q + 2) / β)
  have hkq : q + 2 ≤ β * k := by
    have := (div_lt_iff₀' hβ).mp hk
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ (Nat.factorial k : ℝ) * t ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (Nat.factorial k : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht q) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa using rpow_mul_exp_neg_mul_rpow_le one_pos k hkq ht

/-- Exact integration-by-parts identity for `∫ t in Ioi z, exp (-t ^ β)` (`β > 0`, `z > 0`). -/
theorem integral_Ioi_exp_neg_rpow_eq {β : ℝ} (hβ : 0 < β) {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi z, Real.exp (-t ^ β) =
      Real.exp (-z ^ β) * z ^ (1 - β) / β -
        ((β - 1) / β) * ∫ t in Ioi z, t ^ (-β) * Real.exp (-t ^ β) := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t ^ β) * t ^ (1 - β) / β
  let f' : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ β) + ((β - 1) / β) * (t ^ (-β) * Real.exp (-t ^ β))
  have hderiv : ∀ t ∈ Ici z, HasDerivAt F (f' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hz ht
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-s ^ β))
        (β * t ^ (β - 1) * Real.exp (-t ^ β)) t := by
      have hp := (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht_pos.ne')).neg.exp.neg
      convert hp using 1
      dsimp
      ring
    have h2 : HasDerivAt (fun s ↦ s ^ (1 - β)) ((1 - β) * t ^ (-β)) t := by
      simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl ht_pos.ne')
    have hprod := (h1.mul h2).div_const β
    convert hprod using 1
    have hpow : t ^ (β - 1) * t ^ (1 - β) = 1 := by
      rw [← Real.rpow_add ht_pos, show (β - 1) + (1 - β) = 0 by ring, Real.rpow_zero]
    have hcalc : (β * t ^ (β - 1) * Real.exp (-t ^ β) * t ^ (1 - β) +
        -Real.exp (-t ^ β) * ((1 - β) * t ^ (-β))) / β = f' t := by
      dsimp [f']
      calc
        (β * t ^ (β - 1) * Real.exp (-t ^ β) * t ^ (1 - β) +
            -Real.exp (-t ^ β) * ((1 - β) * t ^ (-β))) / β
            = (β * (t ^ (β - 1) * t ^ (1 - β)) * Real.exp (-t ^ β) +
                (β - 1) * (t ^ (-β) * Real.exp (-t ^ β))) / β := by ring
        _ = (β * 1 * Real.exp (-t ^ β) + (β - 1) * (t ^ (-β) * Real.exp (-t ^ β))) / β := by
              rw [hpow]
        _ = Real.exp (-t ^ β) + ((β - 1) / β) * (t ^ (-β) * Real.exp (-t ^ β)) := by
              field_simp [hβ.ne']
    exact hcalc.symm
  have hint1 : IntegrableOn (fun t ↦ Real.exp (-t ^ β)) (Ioi z) :=
    integrableOn_exp_neg_rpow_Ioi hβ hz
  have hint2 : IntegrableOn (fun t ↦ ((β - 1) / β) * (t ^ (-β) * Real.exp (-t ^ β))) (Ioi z) := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ one_pos (-β) hz).const_mul
      ((β - 1) / β)
    simpa [IntegrableOn, one_mul] using h
  have hint : IntegrableOn f' (Ioi z) := hint1.add hint2
  have hlimF : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ -(t ^ (1 - β) * Real.exp (-t ^ β)) / β) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_rpow_atTop hβ (1 - β)).neg.div_const β
    refine h0.congr (fun t ↦ ?_)
    dsimp [F]
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlimF
  have hadd : ∫ t in Ioi z, f' t =
      (∫ t in Ioi z, Real.exp (-t ^ β)) +
        ((β - 1) / β) * ∫ t in Ioi z, t ^ (-β) * Real.exp (-t ^ β) := by
    rw [integral_add hint1 hint2, integral_const_mul]
  rw [hadd] at hftc
  have hnegF : 0 - F z = Real.exp (-z ^ β) * z ^ (1 - β) / β := by
    dsimp [F]
    ring
  rw [hnegF] at hftc
  linarith

/-- Explicit two-sided upper and lower bounds for `∫ t in Ioi z, exp (-t ^ β)` when `β > 0`
and `z ≥ max 1 ((2 / β) ^ (1 / β))`. -/
theorem integral_Ioi_exp_neg_rpow_bounds_of_le {β : ℝ} (hβ : 0 < β) {z : ℝ}
    (hz1 : 1 ≤ z) (hz2 : (2 / β) ^ (1 / β) ≤ z) :
    (1 / 2) * (Real.exp (-z ^ β) / (β * z ^ (β - 1))) ≤ ∫ t in Ioi z, Real.exp (-t ^ β) ∧
      ∫ t in Ioi z, Real.exp (-t ^ β) ≤ 2 * (Real.exp (-z ^ β) / (β * z ^ (β - 1))) := by
  have hz : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  let I : ℝ := ∫ t in Ioi z, Real.exp (-t ^ β)
  let J : ℝ := ∫ t in Ioi z, t ^ (-β) * Real.exp (-t ^ β)
  have hI_nonneg : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t _ ↦ (Real.exp_pos _).le
  have hJ_nonneg : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (lt_trans hz ht).le _) (Real.exp_pos _).le
  have hint1 : IntegrableOn (fun t ↦ Real.exp (-t ^ β)) (Ioi z) :=
    integrableOn_exp_neg_rpow_Ioi hβ hz
  have hint2 : IntegrableOn (fun t ↦ t ^ (-β) * Real.exp (-t ^ β)) (Ioi z) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ one_pos (-β) hz
  have hJ_le : J ≤ z ^ (-β) * I := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint2 (hint1.const_mul (z ^ (-β))) measurableSet_Ioi fun t ht ↦ ?_
    have hpow : t ^ (-β) ≤ z ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hz (le_of_lt ht) (neg_nonpos.mpr hβ.le)
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hibp : I = Real.exp (-z ^ β) * z ^ (1 - β) / β - ((β - 1) / β) * J :=
    integral_Ioi_exp_neg_rpow_eq hβ hz
  have hrew : Real.exp (-z ^ β) * z ^ (1 - β) / β =
      Real.exp (-z ^ β) / (β * z ^ (β - 1)) := by
    rw [show (1 - β : ℝ) = -(β - 1) by ring, Real.rpow_neg hz.le]
    ring
  rw [hrew] at hibp
  have hterm_nonneg : 0 ≤ Real.exp (-z ^ β) / (β * z ^ (β - 1)) := by positivity
  rcases le_or_gt 1 β with hβ1 | hβ1
  · have hcoef_nonneg : 0 ≤ (β - 1) / β := div_nonneg (sub_nonneg.mpr hβ1) hβ.le
    have hcoef_le : (β - 1) / β ≤ 1 := (div_le_one hβ).mpr (by linarith)
    have hzb_ge : 1 ≤ z ^ β := Real.one_le_rpow hz1 hβ.le
    have hznb_le : z ^ (-β) ≤ 1 := by
      rw [Real.rpow_neg hz.le]
      exact inv_le_one_of_one_le₀ hzb_ge
    have hrem_nonneg : 0 ≤ ((β - 1) / β) * J := mul_nonneg hcoef_nonneg hJ_nonneg
    have hrem_le : ((β - 1) / β) * J ≤ I := by
      calc
        ((β - 1) / β) * J ≤ 1 * (z ^ (-β) * I) :=
          mul_le_mul hcoef_le hJ_le hJ_nonneg zero_le_one
        _ ≤ 1 * (1 * I) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hznb_le hI_nonneg) zero_le_one
        _ = I := by ring
    constructor <;> linarith
  · have h1mb_pos : 0 < (1 - β) / β := div_pos (sub_pos.mpr hβ1) hβ
    have hzb_ge : 2 / β ≤ z ^ β := by
      have := Real.rpow_le_rpow (by positivity) hz2 hβ.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one] at this
    have hznb_le : z ^ (-β) ≤ β / 2 := by
      rw [Real.rpow_neg hz.le]
      calc
        (z ^ β)⁻¹ ≤ (2 / β)⁻¹ := inv_anti₀ (by positivity) hzb_ge
        _ = β / 2 := inv_div 2 β
    have hcoef_mul_le : ((1 - β) / β) * z ^ (-β) ≤ 1 / 2 := by
      calc
        ((1 - β) / β) * z ^ (-β) ≤ ((1 - β) / β) * (β / 2) :=
          mul_le_mul_of_nonneg_left hznb_le h1mb_pos.le
        _ = (1 - β) / 2 := by field_simp [hβ.ne']
        _ ≤ 1 / 2 := by linarith
    have hrem_le : ((1 - β) / β) * J ≤ (1 / 2) * I := by
      calc
        ((1 - β) / β) * J ≤ ((1 - β) / β) * (z ^ (-β) * I) :=
          mul_le_mul_of_nonneg_left hJ_le h1mb_pos.le
        _ = (((1 - β) / β) * z ^ (-β)) * I := by ring
        _ ≤ (1 / 2) * I := mul_le_mul_of_nonneg_right hcoef_mul_le hI_nonneg
    have hibp' : I = Real.exp (-z ^ β) / (β * z ^ (β - 1)) + ((1 - β) / β) * J := by
      rw [hibp]; ring
    have hrem_nonneg : 0 ≤ ((1 - β) / β) * J := mul_nonneg h1mb_pos.le hJ_nonneg
    constructor <;> linarith

/-- Eventual two-sided upper and lower bounds for `∫ t in Ioi z, exp (-t ^ β)` as `z → ∞`. -/
theorem integral_Ioi_exp_neg_rpow_bounds {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ z in atTop,
      (1 / 2) * (Real.exp (-z ^ β) / (β * z ^ (β - 1))) ≤ ∫ t in Ioi z, Real.exp (-t ^ β) ∧
        ∫ t in Ioi z, Real.exp (-t ^ β) ≤ 2 * (Real.exp (-z ^ β) / (β * z ^ (β - 1))) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((2 / β) ^ (1 / β))]
    with z hz1 hz2
  exact integral_Ioi_exp_neg_rpow_bounds_of_le hβ hz1 hz2

/-- If a real random variable `X` has density `f` with `f > 0` on `(0, ∞)` and `f = 0` on
`(-∞, 0]`, then `0 < X` almost surely and `0 < P.real {ω | x < X ω}` for every `x : ℝ`. -/
theorem prob_tail_pos_of_density {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} (hX_meas : Measurable X)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ x : ℝ, 0 < P.real {ω | x < X ω}) := by
  have hle0 : P {ω | X ω ≤ 0} = 0 := by
    have hpre : {ω | X ω ≤ 0} = X ⁻¹' Iic 0 := rfl
    rw [hpre, ← Measure.map_apply hX_meas measurableSet_Iic, hpdf,
      withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
    simp [hf_zero x hx]
  have hae_pos : ∀ᵐ ω ∂P, 0 < X ω := by
    rw [ae_iff]
    simpa [not_lt] using hle0
  refine ⟨hae_pos, fun x ↦ ?_⟩
  have hpre : {ω | x < X ω} = X ⁻¹' Ioi x := rfl
  rw [measureReal_def, hpre, ← Measure.map_apply hX_meas measurableSet_Ioi, hpdf,
    withDensity_apply _ measurableSet_Ioi]
  have hsub : Ioi (max x 0) ⊆ Ioi x := Ioi_subset_Ioi (le_max_left x 0)
  have hlt_top : ∫⁻ t in Ioi x, ENNReal.ofReal (f t) < ⊤ := by
    have hle : ∫⁻ t in Ioi x, ENNReal.ofReal (f t) ≤
        (volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact setLIntegral_le_lintegral _ _
    rw [← hpdf, Measure.map_apply hX_meas MeasurableSet.univ, preimage_univ, measure_univ] at hle
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have hpos_int : 0 < ∫⁻ t in Ioi (max x 0), ENNReal.ofReal (f t) := by
    rw [setLIntegral_pos_iff (hf_meas.ennreal_ofReal)]
    have heq : Function.support (fun t ↦ ENNReal.ofReal (f t)) ∩ Ioi (max x 0) =
        Ioi (max x 0) := by
      ext t
      simp only [mem_inter_iff, Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero,
        not_le, mem_Ioi, and_iff_right_iff_imp]
      intro ht
      exact hf_pos t (lt_of_le_of_lt (le_max_right x 0) ht)
    rw [heq, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hpos_x : 0 < ∫⁻ t in Ioi x, ENNReal.ofReal (f t) :=
    lt_of_lt_of_le hpos_int (lintegral_mono_set hsub)
  exact ENNReal.toReal_pos hpos_x.ne' hlt_top.ne

/-- Two-sided upper-tail bounds for `P.real {ω | x < X ω}` when `-log (f x) / x ^ β → c₂`
(`c₂ > 0`, `β > 0`). -/
theorem eventually_tail_X_bounds_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {c₂ β ε : ℝ}
    (hc₂ : 0 < c₂) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hX_meas : Measurable X) (hf_meas : Measurable f)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    ∀ᶠ x in atTop,
      (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
          (β * c₂ * (1 + ε) ^ β * x ^ (β - 1)) ≤
        P.real {ω | x < X ω} ∧
      P.real {ω | x < X ω} ≤
        2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
          (β * c₂ * (1 - ε) ^ β * x ^ (β - 1)) := by
  have hf_nn : ∀ᵐ t ∂volume, 0 ≤ f t := ae_of_all _ fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hf_zero t ht]
    · exact (hf_pos t ht).le
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hpdf hf_meas.aemeasurable hf_nn
  have hf_env := eventually_exp_bounds_of_tendsto_neg_log_div_rpow' hc₂ hβ hε0 hε1 hf_pos hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hf_env
  let a_hi : ℝ := c₂ ^ (1 / β) * (1 + ε)
  let a_lo : ℝ := c₂ ^ (1 / β) * (1 - ε)
  have ha_hi_pos : 0 < a_hi := by positivity
  have ha_lo_pos : 0 < a_lo := mul_pos (Real.rpow_pos_of_pos hc₂ _) (by linarith)
  have ha_hi_pow : a_hi ^ β = c₂ * (1 + ε) ^ β := by
    dsimp [a_hi]
    rw [Real.mul_rpow (Real.rpow_nonneg hc₂.le _) (by linarith),
      ← Real.rpow_mul hc₂.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have ha_lo_pow : a_lo ^ β = c₂ * (1 - ε) ^ β := by
    dsimp [a_lo]
    rw [Real.mul_rpow (Real.rpow_nonneg hc₂.le _) (by linarith),
      ← Real.rpow_mul hc₂.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hIBP_hi : ∀ᶠ x in atTop,
      (1 / 2) * (Real.exp (-(a_hi * x) ^ β) / (β * (a_hi * x) ^ (β - 1))) ≤
        ∫ u in Ioi (a_hi * x), Real.exp (-u ^ β) :=
    ((tendsto_id.const_mul_atTop ha_hi_pos).eventually
      (integral_Ioi_exp_neg_rpow_bounds hβ)).mono fun _ hx ↦ hx.1
  have hIBP_lo : ∀ᶠ x in atTop,
      ∫ u in Ioi (a_lo * x), Real.exp (-u ^ β) ≤
        2 * (Real.exp (-(a_lo * x) ^ β) / (β * (a_lo * x) ^ (β - 1))) :=
    ((tendsto_id.const_mul_atTop ha_lo_pos).eventually
      (integral_Ioi_exp_neg_rpow_bounds hβ)).mono fun _ hx ↦ hx.2
  filter_upwards [eventually_ge_atTop (max R₀ 1), hIBP_hi, hIBP_lo] with x hx hlo hhi
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hx)
  have hxR : R₀ ≤ x := (le_max_left R₀ 1).trans hx
  have htail_eq : P.real {ω | x < X ω} = ∫ t in Ioi x, f t := by
    have hpre : {ω | x < X ω} = X ⁻¹' Ioi x := rfl
    rw [measureReal_def, hpre, ← Measure.map_apply hX_meas measurableSet_Ioi, hpdf,
      ← measureReal_def]
    exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hf_nn)
      measurableSet_Ioi hf_meas.aemeasurable
  have hscale_hi : ∫ t in Ioi x, Real.exp (-(c₂ * (1 + ε) ^ β * t ^ β)) =
      a_hi⁻¹ * ∫ u in Ioi (a_hi * x), Real.exp (-u ^ β) := by
    have hcomp := integral_comp_mul_left_Ioi (fun u ↦ Real.exp (-u ^ β)) x ha_hi_pos
    rw [smul_eq_mul] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (lt_trans hx0 ht).le
    rw [Real.mul_rpow ha_hi_pos.le ht0, ha_hi_pow]
  have hscale_lo : ∫ t in Ioi x, Real.exp (-(c₂ * (1 - ε) ^ β * t ^ β)) =
      a_lo⁻¹ * ∫ u in Ioi (a_lo * x), Real.exp (-u ^ β) := by
    have hcomp := integral_comp_mul_left_Ioi (fun u ↦ Real.exp (-u ^ β)) x ha_lo_pos
    rw [smul_eq_mul] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (lt_trans hx0 ht).le
    rw [Real.mul_rpow ha_lo_pos.le ht0, ha_lo_pow]
  have hint_hi : IntegrableOn (fun t ↦ Real.exp (-(c₂ * (1 + ε) ^ β * t ^ β))) (Ioi x) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ
      (show 0 < c₂ * (1 + ε) ^ β by positivity) 0 hx0
    simpa using h
  have hint_lo : IntegrableOn (fun t ↦ Real.exp (-(c₂ * (1 - ε) ^ β * t ^ β))) (Ioi x) := by
    have h1m : 0 < 1 - ε := by linarith
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ
      (show 0 < c₂ * (1 - ε) ^ β by positivity) 0 hx0
    simpa using h
  have hmono_hi : ∫ t in Ioi x, Real.exp (-(c₂ * (1 + ε) ^ β * t ^ β)) ≤ ∫ t in Ioi x, f t :=
    setIntegral_mono_on hint_hi hf_int.integrableOn measurableSet_Ioi fun t ht ↦
      (hR₀ t (hxR.trans (le_of_lt ht))).1
  have hmono_lo : ∫ t in Ioi x, f t ≤ ∫ t in Ioi x, Real.exp (-(c₂ * (1 - ε) ^ β * t ^ β)) :=
    setIntegral_mono_on hf_int.integrableOn hint_lo measurableSet_Ioi fun t ht ↦
      (hR₀ t (hxR.trans (le_of_lt ht))).2
  rw [htail_eq]
  constructor
  · have h_eq :
        a_hi⁻¹ * ((1 / 2) * (Real.exp (-(a_hi * x) ^ β) / (β * (a_hi * x) ^ (β - 1)))) =
          (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
            (β * c₂ * (1 + ε) ^ β * x ^ (β - 1)) := by
      rw [Real.mul_rpow ha_hi_pos.le hx0.le, Real.mul_rpow ha_hi_pos.le hx0.le, ha_hi_pow]
      have hpow_hi : a_hi * a_hi ^ (β - 1) = c₂ * (1 + ε) ^ β := by
        calc
          a_hi * a_hi ^ (β - 1) = a_hi ^ (1 : ℝ) * a_hi ^ (β - 1) := by rw [Real.rpow_one]
          _ = a_hi ^ (1 + (β - 1)) := (Real.rpow_add ha_hi_pos 1 (β - 1)).symm
          _ = a_hi ^ β := by ring_nf
          _ = c₂ * (1 + ε) ^ β := ha_hi_pow
      calc
        a_hi⁻¹ * ((1 / 2) * (Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
            (β * (a_hi ^ (β - 1) * x ^ (β - 1)))))
            = (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
                (β * (a_hi * a_hi ^ (β - 1)) * x ^ (β - 1)) := by
              field_simp [ha_hi_pos.ne']
        _ = (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
              (β * c₂ * (1 + ε) ^ β * x ^ (β - 1)) := by
            rw [hpow_hi]; ring
    calc
      (1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
          (β * c₂ * (1 + ε) ^ β * x ^ (β - 1))
          = a_hi⁻¹ * ((1 / 2) * (Real.exp (-(a_hi * x) ^ β) / (β * (a_hi * x) ^ (β - 1)))) :=
            h_eq.symm
      _ ≤ a_hi⁻¹ * ∫ u in Ioi (a_hi * x), Real.exp (-u ^ β) :=
            mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr ha_hi_pos.le)
      _ = ∫ t in Ioi x, Real.exp (-(c₂ * (1 + ε) ^ β * t ^ β)) := hscale_hi.symm
      _ ≤ ∫ t in Ioi x, f t := hmono_hi
  · have h_eq :
        a_lo⁻¹ * (2 * (Real.exp (-(a_lo * x) ^ β) / (β * (a_lo * x) ^ (β - 1)))) =
          2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
            (β * c₂ * (1 - ε) ^ β * x ^ (β - 1)) := by
      rw [Real.mul_rpow ha_lo_pos.le hx0.le, Real.mul_rpow ha_lo_pos.le hx0.le, ha_lo_pow]
      have hpow_lo : a_lo * a_lo ^ (β - 1) = c₂ * (1 - ε) ^ β := by
        calc
          a_lo * a_lo ^ (β - 1) = a_lo ^ (1 : ℝ) * a_lo ^ (β - 1) := by rw [Real.rpow_one]
          _ = a_lo ^ (1 + (β - 1)) := (Real.rpow_add ha_lo_pos 1 (β - 1)).symm
          _ = a_lo ^ β := by ring_nf
          _ = c₂ * (1 - ε) ^ β := ha_lo_pow
      calc
        a_lo⁻¹ * (2 * (Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
            (β * (a_lo ^ (β - 1) * x ^ (β - 1)))))
            = 2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
                (β * (a_lo * a_lo ^ (β - 1)) * x ^ (β - 1)) := by
              field_simp [ha_lo_pos.ne']
        _ = 2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
              (β * c₂ * (1 - ε) ^ β * x ^ (β - 1)) := by
            rw [hpow_lo]; ring
    calc
      ∫ t in Ioi x, f t ≤ ∫ t in Ioi x, Real.exp (-(c₂ * (1 - ε) ^ β * t ^ β)) := hmono_lo
      _ = a_lo⁻¹ * ∫ u in Ioi (a_lo * x), Real.exp (-u ^ β) := hscale_lo
      _ ≤ a_lo⁻¹ * (2 * (Real.exp (-(a_lo * x) ^ β) / (β * (a_lo * x) ^ (β - 1)))) :=
            mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr ha_lo_pos.le)
      _ = 2 * Real.exp (-(c₂ * (1 - ε) ^ β * x ^ β)) /
            (β * c₂ * (1 - ε) ^ β * x ^ (β - 1)) := h_eq

/-- Specialization of `eventually_tail_X_bounds_of_tendsto` to `c₂ = 1`, giving
upper and lower tail bounds for `P.real {ω | x < X ω}`. -/
theorem eventually_tail_X_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {β ε : ℝ}
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hX_meas : Measurable X) (hf_meas : Measurable f)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 1)) :
    ∀ᶠ x in atTop,
      (1 / 2) * Real.exp (-((1 + ε) ^ β * x ^ β)) / (β * (1 + ε) ^ β * x ^ (β - 1)) ≤
        P.real {ω | x < X ω} ∧
      P.real {ω | x < X ω} ≤
        2 * Real.exp (-((1 - ε) ^ β * x ^ β)) / (β * (1 - ε) ^ β * x ^ (β - 1)) := by
  simpa using eventually_tail_X_bounds_of_tendsto one_pos hβ hε0 hε1 hX_meas hf_meas hf_pos
    hf_zero hpdf hlim

end TailIntegration

/-! ### 2. Maximum Tail Ratio and Lower Bound -/

section MaxTail

/-- For any measurable real random variable `Y` on a probability space, `P.real {ω | x < Y ω} → 0`
as `x → ∞`. -/
theorem tendsto_prob_gt_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) :
    Tendsto (fun x : ℝ ↦ P.real {ω | x < Y ω}) atTop (𝓝 0) := by
  have hanti : Antitone (fun k : ℕ ↦ {ω | (k : ℝ) < Y ω}) := fun i j hij ω (hω : (j : ℝ) < Y ω) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hij) hω
  have hinter : ⋂ k : ℕ, {ω | (k : ℝ) < Y ω} = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge (Y ω)
  have hlim_nat : Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ) < Y ω}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (fun k ↦ (hY measurableSet_Ioi).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P _⟩
    change Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ) < Y ω}) atTop (𝓝 (P (⋂ k : ℕ, {ω | (k : ℝ) < Y ω})))
      at h
    simpa [hinter] using h
  have hlim_real : Tendsto (fun k : ℕ ↦ P.real {ω | (k : ℝ) < Y ω}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_nat
  rw [Metric.tendsto_atTop] at hlim_real ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim_real ε hε
  refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
  have hsub : {ω | x < Y ω} ⊆ {ω | (N : ℝ) < Y ω} := fun ω hω ↦ lt_of_le_of_lt hx hω
  have hle : P.real {ω | x < Y ω} ≤ P.real {ω | (N : ℝ) < Y ω} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hN_lt : P.real {ω | (N : ℝ) < Y ω} < ε := by
    have := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt hle hN_lt

/-- Exact formula for `P.real {ω | x < ⨆ i : Fin n, X i ω}` for i.i.d. random variables when
`0 < n`. -/
theorem prob_iSup_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (x : ℝ) :
    P.real {ω | x < ⨆ i : Fin n, X i ω} =
      1 - (1 - P.real {ω | x < X 0 ω}) ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcompl : {ω | x < ⨆ i : Fin n, X i ω}ᶜ = ⋂ i : Fin n, {ω | X i ω ≤ x} := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, mem_iInter]
    exact ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range _))
  have hmeas_sup : MeasurableSet {ω | x < ⨆ i : Fin n, X i ω} :=
    (Measurable.iSup (fun i : Fin n ↦ hX_meas i)) measurableSet_Ioi
  have hIndep_fin : iIndepFun (fun i : Fin n ↦ X i) P := hIndep.precomp Fin.val_injective
  have hprod : P (⋂ i : Fin n, {ω | X i ω ≤ x}) = ∏ i : Fin n, P {ω | X i ω ≤ x} :=
    hIndep_fin.meas_iInter fun i ↦ ⟨Iic x, measurableSet_Iic, rfl⟩
  have hident_le : ∀ i : Fin n, P {ω | X i ω ≤ x} = P {ω | X 0 ω ≤ x} := fun i ↦ by
    have hpre1 : {ω | X i ω ≤ x} = X i ⁻¹' Iic x := rfl
    have hpre0 : {ω | X 0 ω ≤ x} = X 0 ⁻¹' Iic x := rfl
    rw [hpre1, hpre0, ← Measure.map_apply (hX_meas i) measurableSet_Iic,
      ← Measure.map_apply (hX_meas 0) measurableSet_Iic, (hIdent i).map_eq]
  have hcompl0 : {ω | X 0 ω ≤ x} = {ω | x < X 0 ω}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
  have hmeas0 : MeasurableSet {ω | x < X 0 ω} := (hX_meas 0) measurableSet_Ioi
  have huniv : P.real univ = 1 := by simp [measureReal_def]
  calc
    P.real {ω | x < ⨆ i : Fin n, X i ω}
        = 1 - P.real {ω | x < ⨆ i : Fin n, X i ω}ᶜ := by
          rw [measureReal_compl hmeas_sup, huniv, sub_sub_cancel]
    _ = 1 - P.real (⋂ i : Fin n, {ω | X i ω ≤ x}) := by rw [hcompl]
    _ = 1 - (P (⋂ i : Fin n, {ω | X i ω ≤ x})).toReal := rfl
    _ = 1 - (∏ i : Fin n, P {ω | X i ω ≤ x}).toReal := by rw [hprod]
    _ = 1 - (P {ω | X 0 ω ≤ x} ^ n).toReal := by
          simp_rw [hident_le, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = 1 - (P.real {ω | X 0 ω ≤ x}) ^ n := by rw [ENNReal.toReal_pow]; rfl
    _ = 1 - (1 - P.real {ω | x < X 0 ω}) ^ n := by
          rw [hcompl0, measureReal_compl hmeas0, huniv]

/-- Ratio limit `\eqref{eq:ratio-max-single}`:
`P(M_n > x) / P(X_0 > x) → n` as `x → ∞` for `n ≥ 1`. -/
theorem tendsto_prob_iSup_tail_div_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hpos : ∀ x > 0, 0 < P.real {ω | x < X 0 ω}) :
    Tendsto (fun x ↦ P.real {ω | x < ⨆ i : Fin n, X i ω} / P.real {ω | x < X 0 ω})
      atTop (𝓝 (n : ℝ)) := by
  have hlim0 : Tendsto (fun x : ℝ ↦ P.real {ω | x < X 0 ω}) atTop (𝓝 0) :=
    tendsto_prob_gt_atTop (hX_meas 0)
  have hlim_sum :
      Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range n, (1 - P.real {ω | x < X 0 ω}) ^ k)
        atTop (𝓝 (n : ℝ)) := by
    have hconst : (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
    rw [hconst]
    exact tendsto_finsetSum (Finset.range n) fun k _ ↦ by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim0).pow k
  refine hlim_sum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpx : 0 < P.real {ω | x < X 0 ω} := hpos x hx
  rw [prob_iSup_gt_eq hn hX_meas hIndep hIdent x]
  have hgeom : (1 : ℝ) - (1 - P.real {ω | x < X 0 ω}) ^ n =
      P.real {ω | x < X 0 ω} * ∑ k ∈ Finset.range n, (1 - P.real {ω | x < X 0 ω}) ^ k := by
    have h := geom_sum_mul_neg (1 - P.real {ω | x < X 0 ω}) n
    linarith
  rw [hgeom, mul_div_cancel_left₀ _ hpx.ne']

/-- Lower bound `\eqref{eq:max-infinity-lower}` on `P.real {ω | x < ⨆ i : Fin n, X i ω}` for
general `c₂ > 0`. -/
theorem eventually_prob_iSup_lower_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} {c₂ β ε : ℝ}
    (hn : 0 < n) (hc₂ : 0 < c₂) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map (X 0) P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    ∀ᶠ x in atTop,
      (n : ℝ) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
          (4 * β * c₂ * (1 + ε) ^ β * x ^ (β - 1)) ≤
        P.real {ω | x < ⨆ i : Fin n, X i ω} := by
  have hpos := (prob_tail_pos_of_density (hX_meas 0) hf_meas hf_pos hf_zero hpdf).2
  have hratio := tendsto_prob_iSup_tail_div_single hn hX_meas hIndep hIdent fun x _ ↦ hpos x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio_ge : ∀ᶠ x in atTop,
      (n : ℝ) / 2 ≤ P.real {ω | x < ⨆ i : Fin n, X i ω} / P.real {ω | x < X 0 ω} :=
    hratio.eventually (le_mem_nhds (by linarith))
  have hX_bounds := eventually_tail_X_bounds_of_tendsto hc₂ hβ hε0 hε1 (hX_meas 0) hf_meas hf_pos
    hf_zero hpdf hlim
  filter_upwards [hratio_ge, hX_bounds] with x hx_ratio ⟨hx_lo, _⟩
  have hpx_pos : 0 < P.real {ω | x < X 0 ω} := hpos x
  have h1 : (n : ℝ) / 2 * P.real {ω | x < X 0 ω} ≤
      P.real {ω | x < ⨆ i : Fin n, X i ω} := (le_div_iff₀ hpx_pos).mp hx_ratio
  have h2 : (n : ℝ) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
      (4 * β * c₂ * (1 + ε) ^ β * x ^ (β - 1)) =
      (n : ℝ) / 2 * ((1 / 2) * Real.exp (-(c₂ * (1 + ε) ^ β * x ^ β)) /
        (β * c₂ * (1 + ε) ^ β * x ^ (β - 1))) := by ring
  rw [h2]
  exact le_trans (mul_le_mul_of_nonneg_left hx_lo (by positivity)) h1

/-- Specialization of `eventually_prob_iSup_lower_of_tendsto` to `c₂ = 1`
(`\eqref{eq:max-infinity-lower}`). -/
theorem eventually_prob_iSup_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} {β ε : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hf_meas : Measurable f) (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map (X 0) P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 1)) :
    ∀ᶠ x in atTop,
      (n : ℝ) * Real.exp (-((1 + ε) ^ β * x ^ β)) / (4 * β * (1 + ε) ^ β * x ^ (β - 1)) ≤
        P.real {ω | x < ⨆ i : Fin n, X i ω} := by
  simpa using eventually_prob_iSup_lower_of_tendsto hn one_pos hβ hε0 hε1 hX_meas hIndep hIdent
    hf_meas hf_pos hf_zero hpdf hlim

end MaxTail

/-! ### 3. Exponential Moment Finiteness and Sum Upper Bound for `β ≥ 1` -/

section BetaGeOne

/-- Finiteness of the stretched-exponential moment `E[exp (c₂ * (1 - ε) ^ β * X ^ β)]` for
`ε ∈ (0, 1)`, `c₂ > 0`, and `β > 0`. -/
theorem integrable_exp_rpow_of_density_bound' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {c₂ β ε : ℝ}
    (hc₂ : 0 < c₂) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX_meas : Measurable X) (hf_meas : Measurable f)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    Integrable (fun ω ↦ Real.exp (c₂ * (1 - ε) ^ β * (X ω) ^ β)) P := by
  have hf_nn : ∀ᵐ t ∂volume, 0 ≤ f t := ae_of_all _ fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hf_zero t ht]
    · exact (hf_pos t ht).le
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hpdf hf_meas.aemeasurable hf_nn
  let δ : ℝ := ε / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 2 := by dsimp [δ]; linarith
  have hf_env := eventually_exp_bounds_of_tendsto_neg_log_div_rpow' hc₂ hβ hδ0 hδ1 hf_pos hlim
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hf_env
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let b : ℝ := c₂ * (1 - ε) ^ β
  let a : ℝ := c₂ * (1 - δ) ^ β
  have hab : b < a := by
    dsimp [a, b]
    refine mul_lt_mul_of_pos_left ?_ hc₂
    exact Real.rpow_lt_rpow (by linarith) (by dsimp [δ]; linarith) hβ
  have hmeas_g : Measurable (fun x : ℝ ↦ Real.exp (b * x ^ β)) :=
    ((measurable_id.pow_const β).const_mul b).exp
  rw [show (fun ω ↦ Real.exp (b * (X ω) ^ β)) = (fun x ↦ Real.exp (b * x ^ β)) ∘ X from rfl,
    ← integrable_map_measure hmeas_g.aestronglyMeasurable hX_meas.aemeasurable,
    hpdf, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable hf_nn]
  have hint1 : IntegrableOn (fun x ↦ f x • Real.exp (b * x ^ β)) (Iic 0) := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    simp [hf_zero x hx]
  have hint2 : IntegrableOn (fun x ↦ f x • Real.exp (b * x ^ β)) (Ioc 0 R) := by
    refine (hf_int.integrableOn.const_mul (Real.exp (b * R ^ β))).mono' ?_ ?_
    · exact (hf_meas.smul hmeas_g).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxb : x ^ β ≤ R ^ β := Real.rpow_le_rpow hx0 hx.2 hβ.le
      have hb_nn : 0 ≤ b := mul_nonneg hc₂.le (Real.rpow_nonneg (by linarith) β)
      have hexp_le : Real.exp (b * x ^ β) ≤ Real.exp (b * R ^ β) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxb hb_nn)
      have hfx_nn : 0 ≤ f x := (hf_pos x hx.1).le
      rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hfx_nn (Real.exp_pos _).le)]
      calc
        f x * Real.exp (b * x ^ β) ≤ f x * Real.exp (b * R ^ β) :=
          mul_le_mul_of_nonneg_left hexp_le hfx_nn
        _ = Real.exp (b * R ^ β) * f x := mul_comm _ _
  have hint3 : IntegrableOn (fun x ↦ f x • Real.exp (b * x ^ β)) (Ioi R) := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi hβ (sub_pos.mpr hab) 0 hR_pos
    refine hdom.mono' (hf_meas.smul hmeas_g).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxR : R₀ ≤ x := (le_max_left R₀ 1).trans (le_of_lt hx)
    have hx0 : 0 < x := lt_trans hR_pos hx
    have hfx_nn : 0 ≤ f x := (hf_pos x hx0).le
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hfx_nn (Real.exp_pos _).le)]
    have hfx_le : f x ≤ Real.exp (-(a * x ^ β)) := (hR₀ x hxR).2
    calc
      f x * Real.exp (b * x ^ β) ≤ Real.exp (-(a * x ^ β)) * Real.exp (b * x ^ β) :=
        mul_le_mul_of_nonneg_right hfx_le (Real.exp_pos _).le
      _ = x ^ (0 : ℝ) * Real.exp (-((a - b) * x ^ β)) := by
        rw [Real.rpow_zero, one_mul, ← Real.exp_add]
        congr 1
        ring
  have hcover : (univ : Set ℝ) = (Iic 0 ∪ Ioc 0 R) ∪ Ioi R := by
    ext x
    simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
    rcases le_or_gt x 0 with hx0 | hx0
    · exact Or.inl (Or.inl hx0)
    · rcases le_or_gt x R with hxR | hxR
      · exact Or.inl (Or.inr ⟨hx0, hxR⟩)
      · exact Or.inr hxR
  rw [← integrableOn_univ, hcover]
  exact (hint1.union hint2).union hint3

/-- Specialization of `integrable_exp_rpow_of_density_bound'` to `c₂ = 1`. -/
theorem integrable_exp_rpow_of_density_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f : ℝ → ℝ} {β ε : ℝ}
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hX_meas : Measurable X) (hf_meas : Measurable f)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 1)) :
    Integrable (fun ω ↦ Real.exp ((1 - ε) ^ β * (X ω) ^ β)) P := by
  simpa using integrable_exp_rpow_of_density_bound' one_pos hβ hε0 hε1 hX_meas hf_meas hf_pos
    hf_zero hpdf hlim

/-- Convexity inequality for powers `β ≥ 1`:
`(n : ℝ) ^ (1 - β) * (∑ i : Fin n, x i) ^ β ≤ ∑ i : Fin n, (x i) ^ β` for `x i ≥ 0`. -/
theorem sum_rpow_le_mul_sum_rpow {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 1 ≤ β)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (n : ℝ) ^ (1 - β) * (∑ i : Fin n, x i) ^ β ≤ ∑ i : Fin n, (x i) ^ β := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (z := x) (fun _ _ ↦ by positivity)
    (by simp [hn_pos.ne']) (fun i _ ↦ hx i) hβ
  have hlhs : (∑ i : Fin n, (n : ℝ)⁻¹ * x i) ^ β =
      (n : ℝ) ^ (-β) * (∑ i : Fin n, x i) ^ β := by
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hx i),
      ← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le, neg_one_mul]
  have hrhs : ∑ i : Fin n, (n : ℝ)⁻¹ * (x i) ^ β = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ β := by
    rw [← Finset.mul_sum]
  rw [hlhs, hrhs] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  have h1 : (n : ℝ) * ((n : ℝ) ^ (-β) * (∑ i : Fin n, x i) ^ β) =
      (n : ℝ) ^ (1 - β) * (∑ i : Fin n, x i) ^ β := by
    rw [← mul_assoc]
    have hpow : (n : ℝ) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (-β)) := (Real.rpow_add hn_pos 1 (-β)).symm
        _ = (n : ℝ) ^ (1 - β) := by ring_nf
    rw [hpow]
  have h2 : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i) ^ β) = ∑ i : Fin n, (x i) ^ β := by
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  linarith

private lemma ae_forall_fin_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX_meas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) :
    ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ X i ω := by
  rw [ae_all_iff]
  intro i
  have h0 : P {ω | ¬ (0 ≤ X i ω)} = P {ω | ¬ (0 ≤ X 0 ω)} := by
    have hpre1 : {ω | ¬ (0 ≤ X i ω)} = X i ⁻¹' Iio 0 := by ext ω; simp
    have hpre0 : {ω | ¬ (0 ≤ X 0 ω)} = X 0 ⁻¹' Iio 0 := by ext ω; simp
    rw [hpre1, hpre0, ← Measure.map_apply (hX_meas i) measurableSet_Iio,
      ← Measure.map_apply (hX_meas 0) measurableSet_Iio, (hIdent i).map_eq]
  rw [ae_iff] at hX_nonneg ⊢
  rw [h0]
  exact hX_nonneg

/-- Exponential Chebyshev upper bound `\eqref{eq:sum-infinity-upper}` for `β ≥ 1` and general
`c₂ > 0`. -/
theorem prob_sum_gt_le_exp_mul' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {c₂ β ε x : ℝ}
    (hn : 0 < n) (hc₂ : 0 < c₂) (hβ : 1 ≤ β) (hε0 : 0 < ε) (hε1 : ε < 1) (hx : 0 < x)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hint : Integrable (fun ω ↦ Real.exp (c₂ * (1 - ε) ^ β * (X 0 ω) ^ β)) P) :
    P.real {ω | x < ∑ i : Fin n, X i ω} ≤
      Real.exp (-(c₂ * (1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) *
        (∫ ω, Real.exp (c₂ * (1 - ε) ^ β * (X 0 ω) ^ β) ∂P) ^ n := by
  let t : ℝ := c₂ * (1 - ε) ^ β
  have ht_pos : 0 < t := by
    have : 0 < 1 - ε := by linarith
    positivity
  let Y : Fin n → Ω → ℝ := fun i ω ↦ (X i ω) ^ β
  have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun i ↦ (hX_meas i).pow_const β
  have hY_indep : iIndepFun Y P :=
    (hIndep.precomp Fin.val_injective).comp (fun _ z ↦ z ^ β) fun _ ↦ measurable_id.pow_const β
  have hY_ident : ∀ i j : Fin n, IdentDistrib (Y i) (Y j) P P := fun i j ↦
    ((hIdent i).trans (hIdent j).symm).comp (measurable_id.pow_const β)
  have hae_nn : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ X i ω :=
    ae_forall_fin_nonneg hX_meas hIdent hX_nonneg
  have hsub_ae : {ω | x < ∑ i : Fin n, X i ω} ≤ᵐ[P]
      {ω | (n : ℝ) ^ (1 - β) * x ^ β ≤ (∑ i : Fin n, Y i) ω} := by
    filter_upwards [hae_nn] with ω hω hlt
    have hpow : x ^ β ≤ (∑ i : Fin n, X i ω) ^ β :=
      Real.rpow_le_rpow hx.le hlt.le (by linarith)
    have hconv := sum_rpow_le_mul_sum_rpow hn hβ hω
    have hmul : (n : ℝ) ^ (1 - β) * x ^ β ≤ (n : ℝ) ^ (1 - β) * (∑ i : Fin n, X i ω) ^ β :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    simpa [Y, Finset.sum_apply] using hmul.trans hconv
  have hmeas_mono : P.real {ω | x < ∑ i : Fin n, X i ω} ≤
      P.real {ω | (n : ℝ) ^ (1 - β) * x ^ β ≤ (∑ i : Fin n, Y i) ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  let h0 : Fin n := ⟨0, hn⟩
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (t * Y i ω)) P := fun i ↦ by
    have hident_exp :
        IdentDistrib (fun ω ↦ Real.exp (t * Y i ω))
          (fun ω ↦ Real.exp (c₂ * (1 - ε) ^ β * (X 0 ω) ^ β)) P P := by
      simpa [Y, t, Function.comp_def] using
        (hIdent i).comp ((measurable_id.pow_const β).const_mul t).exp
    exact hident_exp.symm.integrable_iff.mp hint
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, Y i) ω)) P :=
    hY_indep.integrable_exp_mul_sum hY_meas fun i _ ↦ hint_i i
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i : Fin n, Y i) (t := t)
    ((n : ℝ) ^ (1 - β) * x ^ β) ht_pos.le hint_sum
  have hmgf : mgf (∑ i : Fin n, Y i) P t = (mgf (Y h0) P t) ^ n := by
    simpa using mgf_sum_of_identDistrib (s := Finset.univ) (j := h0) hY_meas hY_indep
      (fun i _ j _ ↦ hY_ident i j) (Finset.mem_univ h0) t
  have hmgf0 : mgf (Y h0) P t = ∫ ω, Real.exp (c₂ * (1 - ε) ^ β * (X 0 ω) ^ β) ∂P := by
    have heq : (h0 : ℕ) = 0 := rfl
    simp [mgf, Y, t, heq]
  rw [hmgf, hmgf0] at hchernoff
  refine hmeas_mono.trans (hchernoff.trans_eq ?_)
  congr 1
  dsimp [t]
  ring_nf

/-- Specialization of `prob_sum_gt_le_exp_mul'` to `c₂ = 1` (`\eqref{eq:sum-infinity-upper}`). -/
theorem prob_sum_gt_le_exp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} {β ε x : ℝ}
    (hn : 0 < n) (hβ : 1 ≤ β) (hε0 : 0 < ε) (hε1 : ε < 1) (hx : 0 < x)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hint : Integrable (fun ω ↦ Real.exp ((1 - ε) ^ β * (X 0 ω) ^ β)) P) :
    P.real {ω | x < ∑ i : Fin n, X i ω} ≤
      Real.exp (-((1 - ε) ^ β * (n : ℝ) ^ (1 - β) * x ^ β)) *
        (∫ ω, Real.exp ((1 - ε) ^ β * (X 0 ω) ^ β) ∂P) ^ n := by
  simpa using prob_sum_gt_le_exp_mul' hn one_pos hβ hε0 hε1 hx hX_meas hIndep hIdent hX_nonneg
    (by simpa using hint)

end BetaGeOne

/-! ### 4. Heavy-Tail Case `0 < β < 1` and Denisov–Foss–Korshunov Theorem 2 -/

section HeavyTailDFK

/-- When `0 < β < 1` and `-log (f x) / x ^ β → c₂ > 0`, `exp (t * X)` has infinite expectation
for every `t > 0`. -/
theorem not_integrable_exp_mul_of_sublinear_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} {c₂ β t : ℝ}
    (hc₂ : 0 < c₂) (hβ0 : 0 < β) (hβ1 : β < 1) (ht : 0 < t)
    (hX_meas : Measurable X) (hf_meas : Measurable f)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_zero : ∀ x ≤ 0, f x = 0)
    (hpdf : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hlim : Tendsto (fun x ↦ -Real.log (f x) / x ^ β) atTop (𝓝 c₂)) :
    ¬ Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  intro hint
  have hf_nn : ∀ᵐ x ∂volume, 0 ≤ f x := ae_of_all _ fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [hf_zero x hx]
    · exact (hf_pos x hx).le
  have hmeas_g : Measurable (fun x : ℝ ↦ Real.exp (t * x)) := (measurable_const_mul t).exp
  rw [show (fun ω ↦ Real.exp (t * X ω)) = (fun x ↦ Real.exp (t * x)) ∘ X from rfl,
    ← integrable_map_measure hmeas_g.aestronglyMeasurable hX_meas.aemeasurable,
    hpdf, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable hf_nn] at hint
  have hf_env := eventually_exp_bounds_of_tendsto_neg_log_div_rpow' hc₂ hβ0
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2) hf_pos hlim
  let C : ℝ := c₂ * (1 + 1 / 4 : ℝ) ^ β
  have hC_pos : 0 < C := by positivity
  have hpow_lim : Tendsto (fun x : ℝ ↦ C * x ^ (β - 1)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)
    have h' : Tendsto (fun x : ℝ ↦ x ^ (β - 1)) atTop (𝓝 0) := by
      simpa [neg_sub] using h
    simpa using h'.const_mul C
  have hle_tx : ∀ᶠ x in atTop, C * x ^ β ≤ t * x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpow_lim.eventually (ge_mem_nhds ht)]
      with x hx0 hCx
    have h1 : C * x ^ (β - 1) * x ≤ t * x := mul_le_mul_of_nonneg_right hCx hx0.le
    rwa [mul_assoc, ← Real.rpow_add_one hx0.ne', sub_add_cancel] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hf_env.and (hle_tx.and (eventually_gt_atTop (0 : ℝ))))
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi R) := by
    refine hint.integrableOn.mono' (aestronglyMeasurable_const) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨⟨hfx_lo, _⟩, hCx_le, _⟩ := hR x (le_of_lt hx)
    have h1_le : (1 : ℝ) ≤ f x * Real.exp (t * x) := by
      have hexp_ge : 1 ≤ Real.exp (t * x - C * x ^ β) :=
        Real.one_le_exp (sub_nonneg.mpr hCx_le)
      calc
        (1 : ℝ) ≤ Real.exp (t * x - C * x ^ β) := hexp_ge
        _ = Real.exp (-(C * x ^ β)) * Real.exp (t * x) := by
          rw [← Real.exp_add]; ring_nf
        _ ≤ f x * Real.exp (t * x) := mul_le_mul_of_nonneg_right hfx_lo (Real.exp_pos _).le
    rw [Real.norm_of_nonneg zero_le_one, smul_eq_mul]
    exact h1_le
  rw [integrableOn_const_iff] at hint_const
  rcases hint_const with hzero | hlt
  · simp at hzero
  · rw [Real.volume_Ioi] at hlt
    exact lt_irrefl (⊤ : ℝ≥0∞) hlt

private lemma min_finset_sum_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {T : ℝ} (hT : 0 ≤ T) :
    min (∑ i : Fin n, x i) T ≤ ∑ i : Fin n, min (x i) T := by
  by_cases h_all : ∀ i : Fin n, x i ≤ T
  · have hmin_eq : ∑ i : Fin n, min (x i) T = ∑ i : Fin n, x i :=
      Finset.sum_congr rfl fun i _ ↦ min_eq_left (h_all i)
    rw [hmin_eq]
    exact min_le_left _ _
  · push Not at h_all
    obtain ⟨j, hj⟩ := h_all
    have hle : T ≤ ∑ i : Fin n, min (x i) T := by
      have hj_eq : min (x j) T = T := min_eq_right hj.le
      calc
        T = min (x j) T := hj_eq.symm
        _ ≤ ∑ i : Fin n, min (x i) T :=
          Finset.single_le_sum (fun i _ ↦ le_min (hx i) hT) (Finset.mem_univ j)
    exact (min_le_right _ _).trans hle

private lemma integrableOn_exp_tail_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) {t a b : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ t * Real.exp (t * x) * P.real {ω | x < Y ω}) (Ioc a b) := by
  have hanti : Antitone (fun x : ℝ ↦ P.real {ω | x < Y ω}) := fun u v huv ↦
    measureReal_mono (fun ω (hω : v < Y ω) ↦ lt_of_le_of_lt huv hω) (measure_ne_top P _)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ t * Real.exp (t * x) * P.real {ω | x < Y ω}) (volume.restrict (Ioc a b)) :=
    ((((measurable_const_mul t).exp.const_mul t)).mul hanti.measurable).aestronglyMeasurable
  refine Integrable.mono' (integrableOn_const (C := t * Real.exp (t * b)) (hs := by simp))
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hnn : 0 ≤ t * Real.exp (t * x) * P.real {ω | x < Y ω} :=
    mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) measureReal_nonneg
  rw [Real.norm_of_nonneg hnn]
  calc
    t * Real.exp (t * x) * P.real {ω | x < Y ω}
        ≤ t * Real.exp (t * b) * 1 := by
          refine mul_le_mul ?_ measureReal_le_one measureReal_nonneg
            (mul_nonneg ht.le (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hx.2 ht.le)) ht.le
    _ = t * Real.exp (t * b) := mul_one _

private lemma integrable_exp_mul_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {t T : ℝ} (ht : 0 < t) :
    Integrable (fun ω ↦ Real.exp (t * min (max (Y ω) 0) T)) P := by
  refine (integrable_const (Real.exp (t * T))).mono' ?_ ?_
  · exact ((((hY.max measurable_const).min measurable_const).const_mul t).exp).aestronglyMeasurable
  · refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.le)

private lemma integral_exp_mul_min_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {t T : ℝ} (ht : 0 < t)
    (hT : 0 ≤ T) :
    ∫ ω, Real.exp (t * min (max (Y ω) 0) T) ∂P =
      1 + ∫ x in Ioc 0 T, t * Real.exp (t * x) * P.real {ω | x < Y ω} := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let F : Ω → ℝ → ℝ := fun ω x ↦ if x < max (Y ω) 0 then t * Real.exp (t * x) else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ (((measurable_const_mul t).comp measurable_snd).exp.const_mul t)
      measurable_const
    exact measurableSet_lt measurable_snd ((hY.max measurable_const).comp measurable_fst)
  have hF_int : Integrable (Function.uncurry F) (P.prod ν) := by
    have hbound : ∀ᵐ p ∂(P.prod ν), ‖Function.uncurry F p‖ ≤ t * Real.exp (t * T) := by
      have hν_ae : ∀ᵐ x ∂ν, x ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
      have hprod_ae : ∀ᵐ p ∂(P.prod ν), p.2 ∈ Ioc 0 T := by
        rw [ae_iff]
        have hset : {p : Ω × ℝ | p.2 ∉ Ioc 0 T} = univ ×ˢ (Ioc 0 T)ᶜ := by ext p; simp
        have hnull : ν (Ioc 0 T)ᶜ = 0 := by
          change ν {x | ¬ (0 < x ∧ x ≤ T)} = 0
          rw [ae_iff] at hν_ae
          exact hν_ae
        rw [hset, Measure.prod_prod, hnull, mul_zero]
      filter_upwards [hprod_ae] with p hp
      dsimp [Function.uncurry, F]
      split_ifs with hlt
      · have hpos : 0 ≤ t * Real.exp (t * p.2) := mul_nonneg ht.le (Real.exp_pos _).le
        rw [abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2 ht.le)) ht.le
      · rw [abs_zero]
        exact mul_nonneg ht.le (Real.exp_pos _).le
    exact (integrable_const (t * Real.exp (t * T))).mono' hF_meas.aestronglyMeasurable hbound
  have hswap := integral_integral_swap (μ := P) (ν := ν) hF_int
  have hLHS_inner : ∀ ω : Ω,
      ∫ x in Ioc 0 T, F ω x = Real.exp (t * min (max (Y ω) 0) T) - 1 := fun ω ↦ by
    let y : ℝ := max (Y ω) 0
    have hy0 : 0 ≤ y := le_max_right _ _
    have h_ind : (fun x ↦ F ω x) = (Iio y).indicator (fun x ↦ t * Real.exp (t * x)) := by
      ext x; simp [F, y, Set.indicator]
    rw [h_ind, setIntegral_indicator measurableSet_Iio]
    have hderiv : ∀ x ∈ uIcc 0 (min y T),
        HasDerivAt (fun s ↦ Real.exp (t * s)) (t * Real.exp (t * x)) x := fun x _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul t).exp
    have hint_int : IntervalIntegrable (fun x ↦ t * Real.exp (t * x)) volume 0 (min y T) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (min y T)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int
    simp only [mul_zero, Real.exp_zero] at hftc
    rw [intervalIntegral.integral_of_le (le_min hy0 hT)] at hftc
    rcases le_or_gt y T with hyT | hTy
    · have hinter_eq : Ioc 0 T ∩ Iio y = Ioo 0 y := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hyT⟩, h2⟩⟩
      rw [hinter_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, min_eq_left hyT]
      simpa [min_eq_left hyT] using hftc
    · have hinter_eq : Ioc 0 T ∩ Iio y = Ioc 0 T := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, and_iff_left_iff_imp]
        intro hx; exact lt_of_le_of_lt hx.2 hTy
      rw [hinter_eq, min_eq_right hTy.le]
      simpa [min_eq_right hTy.le] using hftc
  have hRHS_inner : ∀ x ∈ Ioc 0 T,
      ∫ ω, F ω x ∂P = t * Real.exp (t * x) * P.real {ω | x < Y ω} := fun x hx ↦ by
    have h_ind : (fun ω ↦ F ω x) =
        ({ω | x < Y ω}).indicator (fun _ ↦ t * Real.exp (t * x)) := by
      ext ω
      have hx0 : 0 < x := hx.1
      have hiff : x < max (Y ω) 0 ↔ x < Y ω := by
        simp [lt_max_iff, hx0.not_gt]
      simp only [F, Set.indicator_apply, mem_ofPred_eq]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h3) h1
      · rfl
    have hpre : {ω | x < Y ω} = Y ⁻¹' Ioi x := rfl
    rw [h_ind, hpre, integral_indicator_const _ (hY measurableSet_Ioi), smul_eq_mul, mul_comm]
  have hint_exp := integrable_exp_mul_min (P := P) hY ht (T := T)
  have hLHS_eq : ∫ ω, (∫ x in Ioc 0 T, F ω x) ∂P =
      (∫ ω, Real.exp (t * min (max (Y ω) 0) T) ∂P) - 1 := by
    simp_rw [hLHS_inner]
    rw [integral_sub hint_exp (integrable_const 1)]
    simp
  have hRHS_eq : ∫ x in Ioc 0 T, (∫ ω, F ω x ∂P) =
      ∫ x in Ioc 0 T, t * Real.exp (t * x) * P.real {ω | x < Y ω} :=
    setIntegral_congr_fun measurableSet_Ioc hRHS_inner
  have hswap' : ∫ ω, (∫ x in Ioc 0 T, F ω x) ∂P =
      ∫ x in Ioc 0 T, (∫ ω, F ω x ∂P) := hswap
  rw [hLHS_eq, hRHS_eq] at hswap'
  linarith

private lemma integral_Ioc_zero_exp_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) {t x₀ δ : ℝ} (ht : 0 < t) (hx₀ : 0 ≤ x₀)
    (ht_le : Real.exp (t * x₀) - 1 ≤ δ ^ 2) :
    ∫ x in Ioc 0 x₀, t * Real.exp (t * x) * P.real {ω | x < Y ω} ≤ δ ^ 2 := by
  have hint1 := integrableOn_exp_tail_Ioc (P := P) Y ht (a := 0) (b := x₀)
  have hle_exp : ∫ x in Ioc 0 x₀, t * Real.exp (t * x) * P.real {ω | x < Y ω} ≤
      ∫ x in Ioc 0 x₀, t * Real.exp (t * x) := by
    refine setIntegral_mono_on hint1 (Continuous.integrableOn_Ioc (by fun_prop))
      measurableSet_Ioc fun x _ ↦ ?_
    exact mul_le_of_le_one_right (mul_nonneg ht.le (Real.exp_pos _).le) measureReal_le_one
  have hftc0 : ∫ x in Ioc 0 x₀, t * Real.exp (t * x) = Real.exp (t * x₀) - 1 := by
    rw [← intervalIntegral.integral_of_le hx₀]
    have hd : ∀ x ∈ uIcc 0 x₀,
        HasDerivAt (fun s ↦ Real.exp (t * s)) (t * Real.exp (t * x)) x := fun x _ ↦ by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul t).exp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 x₀)
    rw [h]
    simp
  linarith

/-- **Denisov–Foss–Korshunov (2008, Theorem 2)**, single-tail formulation:
for i.i.d. nonnegative random variables `X_i` (`n ≥ 1`) with infinite exponential moment
`∀ t > 0, ¬ Integrable (fun ω ↦ exp (t * X 0 ω)) P`, for every `ε > 0` there exist
arbitrarily large `x` such that `P(S_n > x) ≤ (n + ε) * P(X_0 > x)`. -/
theorem dfk_theorem_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hInfiniteExp : ∀ t > 0, ¬ Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P) :
    ∀ ε > 0, ∃ᶠ x in atTop,
      P.real {ω | x < ∑ i : Fin n, X i ω} ≤ ((n : ℝ) + ε) * P.real {ω | x < X 0 ω} := by
  intro ε hε
  rw [frequently_atTop]
  intro x₀_raw
  by_contra! hcontra
  let x₀ : ℝ := max x₀_raw 0
  have hx₀_nn : 0 ≤ x₀ := le_max_right x₀_raw 0
  have hgt_all : ∀ x ≥ x₀,
      ((n : ℝ) + ε) * P.real {ω | x < X 0 ω} < P.real {ω | x < ∑ i : Fin n, X i ω} :=
    fun x hx ↦ hcontra x ((le_max_left x₀_raw 0).trans hx)
  let g : ℝ → ℝ := fun δ ↦ (1 + δ + δ ^ 2) ^ n - 1 - ((n : ℝ) + ε) * δ
  have hg_deriv : HasDerivAt g (-ε) 0 := by
    have h1 : HasDerivAt (fun δ : ℝ ↦ 1 + δ + δ ^ 2) 1 0 := by
      have ha := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      have hb := ha.add (hasDerivAt_pow 2 (0 : ℝ))
      convert hb using 1
      · ext δ; simp
      · simp
    have h2 := ((h1.pow n).sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) + ε))
    convert h2 using 1
    · ext δ; simp [g]
    · simp
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ (1 + δ + δ ^ 2) ^ n < 1 + ((n : ℝ) + ε) * δ := by
    have htend : Tendsto (fun δ : ℝ ↦ (g δ - g 0) / δ) (𝓝[>] 0) (𝓝 (-ε)) :=
      ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        hg_deriv.hasDerivWithinAt).congr'
        (eventually_mem_nhdsWithin.mono fun δ (hδ : 0 < δ) ↦ by
          simp [slope_def_field])
    obtain ⟨δ, hδ_neg, hδ_pos⟩ :=
      ((htend.eventually (gt_mem_nhds (neg_lt_zero.mpr hε))).and self_mem_nhdsWithin).exists
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, div_lt_iff₀ hδ_pos, zero_mul] at hδ_neg
    refine ⟨δ, hδ_pos, ?_⟩
    dsimp [g] at hδ_neg
    linarith
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_exists
  have hlam_exists : ∃ t : ℝ, 0 < t ∧ Real.exp (t * x₀) - 1 ≤ δ ^ 2 := by
    have htend : Tendsto (fun t : ℝ ↦ Real.exp (t * x₀) - 1) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * x₀) - 1) := by fun_prop
      have h0 := hcont.tendsto 0
      simp only [zero_mul, Real.exp_zero, sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨t', ht'_lt, ht'_pos⟩ :=
      ((htend.eventually (gt_mem_nhds (sq_pos_of_pos hδ_pos))).and self_mem_nhdsWithin).exists
    exact ⟨t', ht'_pos, ht'_lt.le⟩
  obtain ⟨t, ht_pos, ht_le⟩ := hlam_exists
  let φ : ℝ → ℝ := fun x ↦ t * Real.exp (t * x) * P.real {ω | x < X 0 ω}
  let J : ℝ → ℝ := fun T ↦ ∫ x in x₀..T, φ x
  have hφ_int : ∀ T : ℝ, x₀ ≤ T → IntervalIntegrable φ volume x₀ T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (integrableOn_exp_tail_Ioc (P := P) (X 0) ht_pos)
  have hJ_unbounded : ∃ T₁ : ℝ, x₀ ≤ T₁ ∧ δ ≤ J T₁ := by
    by_contra! hJ_bdd
    have hlin_bdd : ∀ k : ℕ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * min (max (X 0 ω) 0) (x₀ + k))) ∂P ≤
          ENNReal.ofReal (1 + δ ^ 2 + δ) := fun k ↦ by
      let Tk : ℝ := x₀ + k
      have hTk_ge : x₀ ≤ Tk := by dsimp [Tk]; linarith
      have hTk_nn : 0 ≤ Tk := hx₀_nn.trans hTk_ge
      have hid := integral_exp_mul_min_eq (P := P) (hX_meas 0) ht_pos hTk_nn
      have hsplit : Ioc 0 Tk = Ioc 0 x₀ ∪ Ioc x₀ Tk := (Ioc_union_Ioc_eq_Ioc hx₀_nn hTk_ge).symm
      have hint_part1 := integrableOn_exp_tail_Ioc (P := P) (X 0) ht_pos (a := 0) (b := x₀)
      have hint_part2 := integrableOn_exp_tail_Ioc (P := P) (X 0) ht_pos (a := x₀) (b := Tk)
      have hdisj : Disjoint (Ioc 0 x₀) (Ioc x₀ Tk) := Ioc_disjoint_Ioc_of_le le_rfl
      have hadd_int : ∫ x in Ioc 0 Tk, φ x = (∫ x in Ioc 0 x₀, φ x) + ∫ x in Ioc x₀ Tk, φ x := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_part1 hint_part2]
      have hpart1_le := integral_Ioc_zero_exp_tail_le (P := P) (X 0) ht_pos hx₀_nn ht_le
      have hpart2_lt : ∫ x in Ioc x₀ Tk, φ x < δ := by
        rw [← intervalIntegral.integral_of_le hTk_ge]
        exact hJ_bdd Tk hTk_ge
      have hint_bound : ∫ ω, Real.exp (t * min (max (X 0 ω) 0) Tk) ∂P ≤ 1 + δ ^ 2 + δ := by
        rw [hid]
        change 1 + ∫ x in Ioc 0 Tk, φ x ≤ 1 + δ ^ 2 + δ
        rw [hadd_int]
        linarith
      have hint_expk := integrable_exp_mul_min (P := P) (hX_meas 0) ht_pos (T := Tk)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_expk
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hint_bound
    have hmono_fn : Monotone (fun k : ℕ ↦ fun ω ↦
        ENNReal.ofReal (Real.exp (t * min (max (X 0 ω) 0) (x₀ + k)))) := fun i j hij ω ↦ by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ ht_pos.le))
      exact min_le_min le_rfl (by gcongr)
    have hmeas_fn : ∀ k : ℕ,
        Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (t * min (max (X 0 ω) 0) (x₀ + k)))) :=
      fun k ↦ ((((hX_meas 0).max measurable_const).min measurable_const).const_mul
        t).exp.ennreal_ofReal
    have hlim_pt : ∀ ω : Ω,
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (t * min (max (X 0 ω) 0) (x₀ + k))))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (t * max (X 0 ω) 0)))) := fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (max (X 0 ω) 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      have hle : max (X 0 ω) 0 ≤ x₀ + k := by
        calc
          max (X 0 ω) 0 ≤ (N : ℝ) := hN
          _ ≤ (k : ℝ) := Nat.cast_le.mpr hk
          _ ≤ x₀ + k := by linarith
      rw [min_eq_left hle]
    have hlim_int : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * max (X 0 ω) 0)) ∂P ≤
        ENNReal.ofReal (1 + δ ^ 2 + δ) := by
      have hmct := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
        (fun k ↦ (hmeas_fn k).aemeasurable)
        (ae_of_all P fun ω ↦ fun i j hij ↦ hmono_fn hij ω) (ae_of_all P hlim_pt)
      have hle_const : Tendsto (fun _ : ℕ ↦ ENNReal.ofReal (1 + δ ^ 2 + δ)) atTop
          (𝓝 (ENNReal.ofReal (1 + δ ^ 2 + δ))) := tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hmct hle_const (Eventually.of_forall hlin_bdd)
    have hint_max : Integrable (fun ω ↦ Real.exp (t * max (X 0 ω) 0)) P := by
      refine ⟨(((hX_meas 0).max measurable_const).const_mul t).exp.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun ω ↦ ‖Real.exp (t * max (X 0 ω) 0)‖ₑ) =
          fun ω ↦ ENNReal.ofReal (Real.exp (t * max (X 0 ω) 0)) := by
        ext ω; exact Real.eNorm_eq_ofReal (Real.exp_pos _).le
      rw [heq]
      exact lt_of_le_of_lt hlim_int ENNReal.ofReal_lt_top
    have hint_orig : Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P := by
      refine hint_max.congr ?_
      filter_upwards [hX_nonneg] with ω hω
      rw [max_eq_left hω]
    exact hInfiniteExp t ht_pos hint_orig
  obtain ⟨T₁, hT₁_ge, hT₁_δ⟩ := hJ_unbounded
  have hJ_cont : ContinuousOn J (Icc x₀ T₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hφ_int T₁ hT₁_ge) left_mem_uIcc
    simpa [J, uIcc_of_le hT₁_ge] using h
  have hJ0 : J x₀ = 0 := by simp [J]
  have hmem : δ ∈ Icc (J x₀) (J T₁) := ⟨by rw [hJ0]; exact hδ_pos.le, hT₁_δ⟩
  obtain ⟨T, ⟨hx₀T, _⟩, hJT⟩ := intermediate_value_Icc hT₁_ge hJ_cont hmem
  have hT_nn : 0 ≤ T := hx₀_nn.trans hx₀T
  have hae_nn : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 ≤ X i ω :=
    ae_forall_fin_nonneg hX_meas hIdent hX_nonneg
  let Z : Fin n → Ω → ℝ := fun i ω ↦ min (X i ω) T
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦ (hX_meas i).min measurable_const
  have hZ_indep : iIndepFun Z P :=
    (hIndep.precomp Fin.val_injective).comp (fun _ z ↦ min z T)
      fun _ ↦ measurable_id.min measurable_const
  have hZ_ident : ∀ i j : Fin n, IdentDistrib (Z i) (Z j) P P := fun i j ↦
    ((hIdent i).trans (hIdent j).symm).comp (measurable_id.min measurable_const)
  have hS_meas : Measurable (fun ω ↦ ∑ i : Fin n, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hLHS_id := integral_exp_mul_min_eq (P := P) hS_meas ht_pos hT_nn
  have hLHS_ge : 1 + ((n : ℝ) + ε) * δ ≤
      ∫ ω, Real.exp (t * min (max (∑ i : Fin n, X i ω) 0) T) ∂P := by
    rw [hLHS_id]
    have hsplit : Ioc 0 T = Ioc 0 x₀ ∪ Ioc x₀ T := (Ioc_union_Ioc_eq_Ioc hx₀_nn hx₀T).symm
    have hint_S1 :=
      integrableOn_exp_tail_Ioc (P := P) (fun ω ↦ ∑ i : Fin n, X i ω) ht_pos (a := 0) (b := x₀)
    have hint_S2 :=
      integrableOn_exp_tail_Ioc (P := P) (fun ω ↦ ∑ i : Fin n, X i ω) ht_pos (a := x₀) (b := T)
    have hdisj : Disjoint (Ioc 0 x₀) (Ioc x₀ T) := Ioc_disjoint_Ioc_of_le le_rfl
    have hadd_S : ∫ x in Ioc 0 T, t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} =
        (∫ x in Ioc 0 x₀, t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω}) +
          ∫ x in Ioc x₀ T, t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_S1 hint_S2]
    have hpart1_nn : 0 ≤ ∫ x in Ioc 0 x₀,
        t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} :=
      setIntegral_nonneg measurableSet_Ioc fun x _ ↦
        mul_nonneg (mul_nonneg ht_pos.le (Real.exp_pos _).le) measureReal_nonneg
    have hint_J : IntegrableOn (fun x ↦ ((n : ℝ) + ε) * φ x) (Ioc x₀ T) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀T).mp
        (hφ_int T hx₀T)).const_mul ((n : ℝ) + ε)
    have hpart2_ge : ((n : ℝ) + ε) * δ ≤
        ∫ x in Ioc x₀ T, t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} := by
      calc
        ((n : ℝ) + ε) * δ = ((n : ℝ) + ε) * J T := by rw [hJT]
        _ = ∫ x in Ioc x₀ T, ((n : ℝ) + ε) * φ x := by
          dsimp [J]
          rw [intervalIntegral.integral_of_le hx₀T, integral_const_mul]
        _ ≤ ∫ x in Ioc x₀ T, t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} := by
          refine setIntegral_mono_on hint_J hint_S2 measurableSet_Ioc fun x hx ↦ ?_
          have hgt := (hgt_all x hx.1.le).le
          calc
            ((n : ℝ) + ε) * φ x
                = t * Real.exp (t * x) * (((n : ℝ) + ε) * P.real {ω | x < X 0 ω}) := by
                  dsimp [φ]; ring
            _ ≤ t * Real.exp (t * x) * P.real {ω | x < ∑ i : Fin n, X i ω} :=
              mul_le_mul_of_nonneg_left hgt (mul_nonneg ht_pos.le (Real.exp_pos _).le)
    rw [hadd_S]
    linarith
  have hRHS_id := integral_exp_mul_min_eq (P := P) (hX_meas 0) ht_pos hT_nn
  have hRHS_0_le : ∫ ω, Real.exp (t * min (max (X 0 ω) 0) T) ∂P ≤ 1 + δ ^ 2 + δ := by
    rw [hRHS_id]
    have hsplit : Ioc 0 T = Ioc 0 x₀ ∪ Ioc x₀ T := (Ioc_union_Ioc_eq_Ioc hx₀_nn hx₀T).symm
    have hint_part1 := integrableOn_exp_tail_Ioc (P := P) (X 0) ht_pos (a := 0) (b := x₀)
    have hint_part2 := integrableOn_exp_tail_Ioc (P := P) (X 0) ht_pos (a := x₀) (b := T)
    have hdisj : Disjoint (Ioc 0 x₀) (Ioc x₀ T) := Ioc_disjoint_Ioc_of_le le_rfl
    have hadd_int : ∫ x in Ioc 0 T, φ x = (∫ x in Ioc 0 x₀, φ x) + ∫ x in Ioc x₀ T, φ x := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_part1 hint_part2]
    have hpart1_le := integral_Ioc_zero_exp_tail_le (P := P) (X 0) ht_pos hx₀_nn ht_le
    have hpart2_eq : ∫ x in Ioc x₀ T, φ x = δ := by
      rw [← intervalIntegral.integral_of_le hx₀T]
      exact hJT
    change 1 + ∫ x in Ioc 0 T, φ x ≤ 1 + δ ^ 2 + δ
    rw [hadd_int, hpart2_eq]
    linarith
  have hLHS_int := integrable_exp_mul_min (P := P) hS_meas ht_pos (T := T)
  have hZ_int : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (t * Z i ω)) P := fun i ↦ by
    refine (integrable_const (Real.exp (t * T))).mono' ?_ ?_
    · exact (((hZ_meas i).const_mul t).exp).aestronglyMeasurable
    · refine ae_of_all _ fun ω ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht_pos.le)
  have hZ_sum_int : Integrable (fun ω ↦ Real.exp (t * (∑ i : Fin n, Z i) ω)) P :=
    hZ_indep.integrable_exp_mul_sum hZ_meas fun i _ ↦ hZ_int i
  have hLHS_le_mgf : ∫ ω, Real.exp (t * min (max (∑ i : Fin n, X i ω) 0) T) ∂P ≤
      mgf (∑ i : Fin n, Z i) P t := by
    refine integral_mono_ae hLHS_int hZ_sum_int ?_
    filter_upwards [hae_nn] with ω hω
    have hsum_nn : 0 ≤ ∑ i : Fin n, X i ω := Finset.sum_nonneg fun i _ ↦ hω i
    rw [max_eq_left hsum_nn, Finset.sum_apply]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_finset_sum_le hω hT_nn) ht_pos.le)
  let h0 : Fin n := ⟨0, hn⟩
  have hmgf_eq : mgf (∑ i : Fin n, Z i) P t = (mgf (Z h0) P t) ^ n := by
    simpa using mgf_sum_of_identDistrib (s := Finset.univ) (j := h0) hZ_meas hZ_indep
      (fun i _ j _ ↦ hZ_ident i j) (Finset.mem_univ h0) t
  have hmgf0_eq : mgf (Z h0) P t = ∫ ω, Real.exp (t * min (max (X 0 ω) 0) T) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX_nonneg] with ω hω
    have hX0 : (h0 : ℕ) = 0 := rfl
    simp [Z, hX0, max_eq_left hω]
  have hRHS_pow : mgf (∑ i : Fin n, Z i) P t ≤ (1 + δ ^ 2 + δ) ^ n := by
    rw [hmgf_eq, hmgf0_eq]
    have hpos_int : 0 ≤ ∫ ω, Real.exp (t * min (max (X 0 ω) 0) T) ∂P :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    exact pow_le_pow_left₀ hpos_int hRHS_0_le n
  have hfinal : 1 + ((n : ℝ) + ε) * δ ≤ (1 + δ + δ ^ 2) ^ n := by
    calc
      1 + ((n : ℝ) + ε) * δ ≤ ∫ ω, Real.exp (t * min (max (∑ i : Fin n, X i ω) 0) T) ∂P := hLHS_ge
      _ ≤ mgf (∑ i : Fin n, Z i) P t := hLHS_le_mgf
      _ ≤ (1 + δ ^ 2 + δ) ^ n := hRHS_pow
      _ = (1 + δ + δ ^ 2) ^ n := by ring_nf
  linarith

/-- Heavy-tail comparison `\eqref{eq:subexp}` (`\liminf_{x → ∞} P(S_n > x) / P(M_n > x) < ∞`):
for any `n ≥ 1`, there exist arbitrarily large `x` with
`P.real {ω | x < ∑ i : Fin n, X i ω} ≤ ((n : ℝ) + 1) * P.real {ω | x < ⨆ i : Fin n, X i ω}`. -/
theorem frequently_prob_sum_le_mul_iSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n)
    (hX_meas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hInfiniteExp : ∀ t > 0, ¬ Integrable (fun ω ↦ Real.exp (t * X 0 ω)) P) :
    ∃ᶠ x in atTop,
      P.real {ω | x < ∑ i : Fin n, X i ω} ≤
        ((n : ℝ) + 1) * P.real {ω | x < ⨆ i : Fin n, X i ω} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (dfk_theorem_two hn hX_meas hIndep hIdent hX_nonneg hInfiniteExp 1 one_pos).mono ?_
  intro x hx
  have hsub : {ω | x < X 0 ω} ⊆ {ω | x < ⨆ i : Fin n, X i ω} := fun ω (hω : x < X 0 ω) ↦ by
    let h0 : Fin n := ⟨0, hn⟩
    have hX0 : X (h0 : ℕ) ω = X 0 ω := rfl
    rw [← hX0] at hω
    exact lt_of_lt_of_le hω
      (le_ciSup (f := fun i : Fin n ↦ X i ω) (Set.Finite.bddAbove (Set.finite_range _)) h0)
  have hmono : P.real {ω | x < X 0 ω} ≤ P.real {ω | x < ⨆ i : Fin n, X i ω} :=
    measureReal_mono hsub (measure_ne_top P _)
  exact hx.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

end HeavyTailDFK

end Papers.arxiv_2604_10395
