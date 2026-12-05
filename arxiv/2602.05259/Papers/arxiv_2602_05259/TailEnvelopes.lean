module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Ram, Aaditya Ramdas, "An Asymptotic
   Law of the Iterated Logarithm for $\mathrm{KL}_{\inf}$", arXiv:2602.05259,
   https://arxiv.org/abs/2602.05259v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2602_05259.Defs

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tail-Regime Sample Envelopes and $p = 2$ Tightness Counterexample

This module formalizes deterministic almost-sure sample-envelope constructions across subgaussian,
subexponential, finite $p$-th moment ($p > 2$), and finite second-moment ($p = 2$) tail regimes,
together with the explicit symmetric heavy-tailed finite-variance counterexample demonstrating
tightness of the $\sqrt{t / \log\log t}$ envelope threshold for `arXiv:2602.05259v1` in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2602_05259.lilEnvelopeScale`: iterated-logarithm threshold sequence
  $b_t = \sqrt{t / \log\log t}$.
* `Papers.arxiv_2602_05259.subgaussianEnvelope`,
  `ae_mem_envelopeEvent_subgaussianEnvelope`, `isLittleO_subgaussianEnvelope`: almost-sure envelope
  $B_t = |\mu| + \sqrt{2 (v + \varepsilon) \log t}$ and $o(\sqrt{t / \log\log t})$ growth under
  subgaussian tails.
* `Papers.arxiv_2602_05259.subexpEnvelope`, `ae_mem_envelopeEvent_subexpEnvelope`,
  `isLittleO_subexpEnvelope`: almost-sure envelope
  $B_t = |\mu| + ((1 + \varepsilon) / c) \log \max(t, 3)$ and $o(\sqrt{t / \log\log t})$ growth
  under subexponential tails.
* `Papers.arxiv_2602_05259.momentScale`, `momentEnvelope`,
  `ae_mem_envelopeEvent_momentEnvelope`, `isLittleO_momentEnvelope`: running-maximum envelope
  $B_t = \max_{3 \le s \le \max(t, 3)} s^{1/p} (\log s)^\gamma$ and $o(\sqrt{t / \log\log t})$
  growth under a finite $p$-th absolute moment with $p > 2$ and $\gamma > 1 / p$.
* `Papers.arxiv_2602_05259.ae_mem_envelopeEvent_of_summable_inv_sq`, `p2Scale`, `p2Envelope`,
  `summable_inv_sq_p2Envelope`, `ae_mem_envelopeEvent_p2Envelope`,
  `tendsto_p2Envelope_div_lilScale_atTop`: general $\sum_t B_t^{-2} < \infty$ finite-variance
  criterion and $B_t = \max_{3 \le s \le \max(t, 3)} \sqrt{s} (\log s)^\gamma$ ($\gamma > 1 / 2$).
* `Papers.arxiv_2602_05259.criticalP2Measure`, `criticalP2SampleMeasure`, `criticalP2Process`,
  `exists_p2_no_small_envelope`: explicit symmetric mean-zero, finite-positive-variance
  distribution whose i.i.d. sequence exceeds $\sqrt{t / \log\log t}$ (and hence every
  $o(\sqrt{t / \log\log t})$ sequence) infinitely often with probability one, causing every such
  deterministic sample envelope to fail almost surely.

## Source correspondence

* `sec:further-applications-beyond-bounded` (`colt/omitted_proofs.tex`):
  `lem:envelope-subG` (`subgaussianEnvelope`, `ae_mem_envelopeEvent_subgaussianEnvelope`,
  `isLittleO_subgaussianEnvelope`), `lem:envelope-subexp` (`subexpEnvelope`,
  `ae_mem_envelopeEvent_subexpEnvelope`, `isLittleO_subexpEnvelope`), `lem:envelope-moment`
  (`momentScale`, `momentEnvelope`, `ae_mem_envelopeEvent_momentEnvelope`,
  `isLittleO_momentEnvelope`).
* `sec:env-tightness` (`colt/additional_cases.tex`):
  `lem:envelope-p2` (`ae_mem_envelopeEvent_of_summable_inv_sq`, `p2Scale`, `p2Envelope`,
  `summable_inv_sq_p2Envelope`, `ae_mem_envelopeEvent_p2Envelope`,
  `tendsto_p2Envelope_div_lilScale_atTop`), `prop:p2-no-small-envelope` (`lilEnvelopeScale`,
  `criticalP2Measure`, `criticalP2Measure_real_abs_gt`, `memLp_id_criticalP2Measure`,
  `integral_id_criticalP2Measure`, `variance_id_criticalP2Measure`, `criticalP2SampleMeasure`,
  `criticalP2Process`, `measure_frequently_gt_lilEnvelopeScale_criticalP2`,
  `measure_envelopeEvent_eq_zero_of_isLittleO_criticalP2`, `exists_p2_no_small_envelope`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05259

/-! ### Iterated-Logarithm Envelope Scale, Bertrand Series, and Upgrade Machinery -/

section SharedMachinery

/-- Deterministic iterated-logarithm envelope threshold sequence
$b_t = \sqrt{t / \log\log t}$. -/
noncomputable def lilEnvelopeScale (t : ℕ) : ℝ :=
  Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ)))

/-- Definitional unfolding of `lilEnvelopeScale`. -/
theorem lilEnvelopeScale_def (t : ℕ) :
    lilEnvelopeScale t = Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) := by rfl

private lemma one_lt_log_natCast_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    1 < Real.log (t : ℝ) := by
  have hexp : Real.exp 1 < (t : ℝ) := Real.exp_one_lt_three.trans_le (by exact_mod_cast ht)
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_log_natCast_pos_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    0 < Real.log (Real.log (t : ℝ)) :=
  Real.log_pos (one_lt_log_natCast_of_three_le ht)

private lemma lilEnvelopeScale_pos_of_three_le {t : ℕ} (ht : 3 ≤ t) :
    0 < lilEnvelopeScale t := by
  rw [lilEnvelopeScale_def]
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (log_log_natCast_pos_of_three_le ht))

private lemma monotone_log_natCast : Monotone (fun t : ℕ ↦ Real.log (t : ℝ)) := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · simpa using Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb : (1 : ℝ) ≤ b)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)

private lemma tendsto_log_natCast_atTop :
    Tendsto (fun t : ℕ ↦ Real.log (t : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Tendsto (fun t : ℕ ↦ Real.log (Real.log (t : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

/-- For every exponent $a < 1 / 2$ and every logarithmic power $r \in \mathbb{R}$,
$x^a (\log x)^r / \sqrt{x / \log\log x} \to 0$ as $x \to \infty$. -/
private lemma tendsto_rpow_mul_log_rpow_div_lil_atTop {a r : ℝ} (ha : a < 1 / 2) :
    Tendsto (fun x : ℝ ↦ x ^ a * (Real.log x) ^ r / Real.sqrt (x / Real.log (Real.log x)))
      atTop (𝓝 0) := by
  have hδ : 0 < 1 / 2 - a := by linarith
  have hupper : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (r + 1 / 2) / x ^ (1 / 2 - a))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (r + 1 / 2) hδ).tendsto_div_nhds_zero
  have hbounds : ∀ᶠ x : ℝ in atTop,
      0 ≤ x ^ a * (Real.log x) ^ r / Real.sqrt (x / Real.log (Real.log x)) ∧
        x ^ a * (Real.log x) ^ r / Real.sqrt (x / Real.log (Real.log x)) ≤
          (Real.log x) ^ (r + 1 / 2) / x ^ (1 / 2 - a) := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx
    have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
    have hlog_ge : Real.exp 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
    have hlog_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlog_ge
    have hll_ge : 1 ≤ Real.log (Real.log x) := by
      simpa using Real.log_le_log (Real.exp_pos 1) hlog_ge
    have hll_pos : 0 < Real.log (Real.log x) := zero_lt_one.trans_le hll_ge
    refine ⟨by positivity, ?_⟩
    have hll_le_log : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
    have hsqrt_ll : Real.sqrt (Real.log (Real.log x)) ≤ (Real.log x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hll_le_log
    have hsqrt_div : Real.sqrt (x / Real.log (Real.log x)) =
        x ^ (1 / 2 : ℝ) / Real.sqrt (Real.log (Real.log x)) := by
      rw [Real.sqrt_div hx0.le, Real.sqrt_eq_rpow]
    have hxpow : x ^ a / x ^ (1 / 2 : ℝ) = 1 / x ^ (1 / 2 - a) := by
      rw [← Real.rpow_sub hx0, show a - 1 / 2 = -(1 / 2 - a) by ring,
        Real.rpow_neg hx0.le, inv_eq_one_div]
    calc
      x ^ a * (Real.log x) ^ r / Real.sqrt (x / Real.log (Real.log x))
          = (x ^ a / x ^ (1 / 2 : ℝ)) * ((Real.log x) ^ r * Real.sqrt (Real.log (Real.log x))) := by
            rw [hsqrt_div]
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)),
              ne_of_gt (Real.sqrt_pos.mpr hll_pos)]
      _ ≤ (x ^ a / x ^ (1 / 2 : ℝ)) * ((Real.log x) ^ r * (Real.log x) ^ (1 / 2 : ℝ)) := by gcongr
      _ = (Real.log x) ^ (r + 1 / 2) / x ^ (1 / 2 - a) := by
            rw [hxpow, ← Real.rpow_add hlog_pos]
            ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private lemma tendsto_inv_lilEnvelopeScale_atTop :
    Tendsto (fun t : ℕ ↦ 1 / lilEnvelopeScale t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_log_rpow_div_lil_atTop (a := 0) (r := 0) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, lilEnvelopeScale_def] using h

private lemma tendsto_lilEnvelopeScale_atTop :
    Tendsto lilEnvelopeScale atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  rcases le_or_gt M 0 with hM | hM
  · exact ⟨3, fun t ht ↦ hM.trans (lilEnvelopeScale_pos_of_three_le ht).le⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_inv_lilEnvelopeScale_atTop.eventually (gt_mem_nhds (inv_pos.mpr hM)))
    refine ⟨max N 3, fun t ht ↦ ?_⟩
    have hpos : 0 < lilEnvelopeScale t :=
      lilEnvelopeScale_pos_of_three_le ((le_max_right N 3).trans ht)
    have hlt : (lilEnvelopeScale t)⁻¹ < M⁻¹ := by
      simpa [one_div] using hN t ((le_max_left N 3).trans ht)
    exact ((inv_lt_inv₀ hpos hM).mp hlt).le

private lemma isLittleO_lilEnvelopeScale_of_tendsto_div {B : ℕ → ℝ}
    (hlim : Tendsto (fun t : ℕ ↦ B t / lilEnvelopeScale t) atTop (𝓝 0)) :
    B =o[atTop] lilEnvelopeScale := by
  refine isLittleO_of_tendsto' ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with t ht hzero
  exact absurd hzero (lilEnvelopeScale_pos_of_three_le ht).ne'

/-- Cauchy condensation characterization of the Bertrand series
$\sum_{n=0}^\infty 1 / (n (\log n)^q)$ for $q \ge 0$: it converges if and only if $q > 1$. -/
private lemma summable_inv_mul_log_rpow_iff {q : ℝ} (hq0 : 0 ≤ q) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ q)) ↔ 1 < q := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ q)
  have h_nonneg : 0 ≤ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le hn)
    dsimp [f]
    positivity
  have h_mono : ∀ᶠ k : ℕ in atTop, f (k + 1) ≤ f k := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk0 : 0 < (k : ℝ) := by positivity
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_pos : 0 < Real.log (k : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le hk)
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hk_le
    dsimp [f]
    gcongr
  rw [← summable_condensed_iff_of_eventually_nonneg h_nonneg h_mono]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : (Real.log 2) ^ q ≠ 0 := (Real.rpow_pos_of_pos hlog2 q).ne'
  have hcongr : (fun k : ℕ ↦ (2 : ℝ) ^ k * f (2 ^ k)) =
      fun k : ℕ ↦ ((Real.log 2) ^ q)⁻¹ * (1 / (k : ℝ) ^ q) := by
    ext k
    dsimp [f]
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.mul_rpow (Nat.cast_nonneg k) hlog2.le]
    field_simp [h2k, hlog2_ne]
  rw [hcongr, summable_mul_left_iff (inv_ne_zero hlog2_ne), Real.summable_one_div_nat_rpow]

/-- Divergence of the iterated-logarithm Bertrand series
$\sum_{n=0}^\infty 1 / (n \log n \log\log n)$. -/
private lemma not_summable_inv_mul_log_mul_log_log :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hlog16 : Real.exp 1 < Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hll_pos : ∀ {n : ℕ}, 16 ≤ n → 0 < Real.log (Real.log (n : ℝ)) := by
    intro n hn
    have hlog_gt : Real.exp 1 < Real.log (n : ℝ) :=
      hlog16.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn : (16 : ℝ) ≤ n))
    exact zero_lt_one.trans (by simpa using Real.log_lt_log (Real.exp_pos 1) hlog_gt)
  have h_nonneg : 0 ≤ᶠ[atTop] g := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hlog : 0 < Real.log (n : ℝ) :=
      zero_lt_one.trans (one_lt_log_natCast_of_three_le (by omega))
    have hll : 0 < Real.log (Real.log (n : ℝ)) := hll_pos hn
    dsimp [g]
    positivity
  have h_mono : ∀ᶠ k : ℕ in atTop, g (k + 1) ≤ g k := by
    filter_upwards [eventually_ge_atTop 16] with k hk
    have hk0 : 0 < (k : ℝ) := by positivity
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_pos : 0 < Real.log (k : ℝ) :=
      zero_lt_one.trans (one_lt_log_natCast_of_three_le (by omega))
    have hlog_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk0 hk_le
    have hll_k : 0 < Real.log (Real.log (k : ℝ)) := hll_pos hk
    have hll_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log ((k + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlog_pos hlog_le
    dsimp [g]
    gcongr
  intro hg
  have hcond4 : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 4) * g (2 ^ (k + 4))) :=
    (_root_.summable_nat_add_iff 4).mpr
      ((summable_condensed_iff_of_eventually_nonneg h_nonneg h_mono).mpr hg)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hcomp : Summable (fun k : ℕ ↦ (Real.log 2)⁻¹ *
      (1 / (((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hcond4
    · have hl : 0 < Real.log ((k + 4 : ℕ) : ℝ) :=
        zero_lt_one.trans (one_lt_log_natCast_of_three_le (by omega))
      positivity
    · set m : ℕ := k + 4
      have h2m16 : 16 ≤ 2 ^ m :=
        (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 4 k)
      have hm_pos : 0 < (m : ℝ) := by positivity
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have hlog_2m : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hll_2m_pos : 0 < Real.log ((m : ℝ) * Real.log 2) := by
        simpa [hlog_2m] using hll_pos h2m16
      have hll_le : Real.log ((m : ℝ) * Real.log 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (mul_pos hm_pos hlog2_pos)
          (mul_le_of_le_one_right hm_pos.le hlog2_lt_one.le)
      dsimp [g]
      rw [hlog_2m]
      have hrewrite :
          (2 : ℝ) ^ m * (1 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) * Real.log 2) *
              Real.log ((m : ℝ) * Real.log 2))) =
            (Real.log 2)⁻¹ * (1 / ((m : ℝ) * Real.log ((m : ℝ) * Real.log 2))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        field_simp [h2m_ne, hlog2_pos.ne', hm_pos.ne', hll_2m_pos.ne']
      rw [hrewrite]
      gcongr
  have hcomp0 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))) :=
    (_root_.summable_nat_add_iff 4).mp
      ((summable_mul_left_iff (inv_ne_zero hlog2_pos.ne')).mp hcomp)
  exact lt_irrefl 1
    ((summable_inv_mul_log_rpow_iff (q := 1) zero_le_one).mp (by simpa using hcomp0))

/-- Stationarity transfers strict tail probabilities `P.real {ω | u < |X (i + 1) ω - μ|}` to
`X 1`. -/
private lemma measureReal_abs_sub_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (μ u : ℝ) (i : ℕ) :
    P.real {ω | u < |X (i + 1) ω - μ|} = P.real {ω | u < |X 1 ω - μ|} := by
  have hmeas : MeasurableSet {x : ℝ | u < |x - μ|} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  rw [measureReal_def, measureReal_def]
  exact congrArg ENNReal.toReal ((hident i).measure_mem_eq hmeas)

/-- First Borel–Cantelli + monotonicity + divergence upgrade: if
$\sum_t P(|X_{t+1} - \mu| > u_{t+1}) < \infty$, $B$ is nondecreasing on $[1, \infty)$ with
$B_t \to \infty$, and $|\mu| + u_t \le B_t$ eventually, then $\omega \in \mathcal{E}_B$ almost
surely. -/
private lemma ae_mem_envelopeEvent_of_summable_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {B u : ℕ → ℝ} {μ : ℝ}
    (hB_mono : MonotoneOn B (Set.Ici 1)) (hB_top : Tendsto B atTop atTop)
    (huB : ∀ᶠ t : ℕ in atTop, |μ| + u t ≤ B t)
    (hsum : Summable (fun t : ℕ ↦ P.real {ω | u (t + 1) < |X (t + 1) ω - μ|})) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X := by
  let A : ℕ → Set Ω := fun t ↦ {ω | u (t + 1) < |X (t + 1) ω - μ|}
  have htsum_ne_top : (∑' t : ℕ, P (A t)) ≠ ∞ := by
    have heq : (fun t : ℕ ↦ P (A t)) = fun t : ℕ ↦ ENNReal.ofReal (P.real (A t)) := by
      ext t
      exact (ofReal_measureReal (h := measure_ne_top P (A t))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp huB
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
  let T₀ : ℕ := max (N₀ + 1) (max N₁ 1)
  have hT₀_pos : 1 ≤ T₀ := le_trans (le_max_right N₁ 1) (le_max_right _ _)
  have htail_le : ∀ i : ℕ, T₀ ≤ i → |X i ω| ≤ B i := by
    intro i hi
    have hi1 : 1 ≤ i := hT₀_pos.trans hi
    have hi_sub : N₀ ≤ i - 1 := by
      have : N₀ + 1 ≤ i := (le_max_left _ _).trans hi
      omega
    have hX_le : |X i ω - μ| ≤ u i := by
      have hsub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
      simpa [A, hsub, not_lt] using hN₀ (i - 1) hi_sub
    have hiN₁ : N₁ ≤ i := le_trans (le_trans (le_max_left N₁ 1) (le_max_right _ _)) hi
    calc
      |X i ω| = |(X i ω - μ) + μ| := by ring_nf
      _ ≤ |X i ω - μ| + |μ| := abs_add_le _ _
      _ ≤ |μ| + u i := by linarith
      _ ≤ B i := hN₁ i hiN₁
  have hfin_nonempty : ((Finset.Icc 1 T₀).image (fun i ↦ |X i ω|)).Nonempty :=
    Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT₀_pos⟩⟩ _
  let M₀ : ℝ := ((Finset.Icc 1 T₀).image (fun i ↦ |X i ω|)).max' hfin_nonempty
  obtain ⟨T₁, hT₁⟩ := (tendsto_atTop_atTop.mp hB_top) M₀
  rw [mem_envelopeEvent_iff]
  refine ⟨max T₀ T₁, fun t ht i hi1 hit ↦ ?_⟩
  by_cases hiT₀ : i ≤ T₀
  · exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hi1, hiT₀⟩))).trans
      (hT₁ t ((le_max_right T₀ T₁).trans ht))
  · push Not at hiT₀
    exact (htail_le i hiT₀.le).trans
      (hB_mono (Set.mem_Ici.mpr hi1) (Set.mem_Ici.mpr (hi1.trans hit)) hit)

end SharedMachinery

/-! ### Subgaussian Sample Envelopes -/

section Subgaussian

/-- Deterministic sample envelope for $\mu$-centered $v$-subgaussian observations:
$B_t = |\mu| + \sqrt{2 (v + \varepsilon) \log t}$. -/
noncomputable def subgaussianEnvelope (μ v ε : ℝ) (t : ℕ) : ℝ :=
  |μ| + Real.sqrt (2 * (v + ε) * Real.log (t : ℝ))

/-- Definitional unfolding of `subgaussianEnvelope`. -/
theorem subgaussianEnvelope_def (μ v ε : ℝ) (t : ℕ) :
    subgaussianEnvelope μ v ε t = |μ| + Real.sqrt (2 * (v + ε) * Real.log (t : ℝ)) := by rfl

/-- When $0 \le v + \varepsilon$, `subgaussianEnvelope μ v ε` is nondecreasing on all of `ℕ`. -/
theorem monotone_subgaussianEnvelope (μ : ℝ) {v ε : ℝ} (hvε : 0 ≤ v + ε) :
    Monotone (subgaussianEnvelope μ v ε) := by
  intro a b hab
  rw [subgaussianEnvelope_def, subgaussianEnvelope_def]
  have hlog : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := monotone_log_natCast hab
  gcongr

/-- When $0 < v + \varepsilon$, `subgaussianEnvelope μ v ε` diverges to $+\infty$. -/
theorem tendsto_subgaussianEnvelope_atTop (μ : ℝ) {v ε : ℝ} (hvε : 0 < v + ε) :
    Tendsto (subgaussianEnvelope μ v ε) atTop atTop :=
  tendsto_atTop_add_const_left _ |μ|
    (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_log_natCast_atTop))

/-- Almost-sure sample-envelope property under identically distributed subgaussian tails
$\mathbb{P}(|X_1 - \mu| > x) \le 2 \exp(-x^2 / (2 v))$ for $x \ge 0$. -/
theorem ae_mem_envelopeEvent_subgaussianEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ v ε : ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hv : 0 < v) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x < |X 1 ω - μ|} ≤ 2 * Real.exp (-x ^ 2 / (2 * v))) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent (subgaussianEnvelope μ v ε) X := by
  let u : ℕ → ℝ := fun t ↦ Real.sqrt (2 * (v + ε) * Real.log (t : ℝ))
  refine ae_mem_envelopeEvent_of_summable_tail (u := u) (μ := μ)
    ((monotone_subgaussianEnvelope μ (by linarith)).monotoneOn _)
    (tendsto_subgaussianEnvelope_atTop μ (by linarith))
    (Eventually.of_forall fun _ ↦ le_rfl) ?_
  have hexp_gt : 1 < (v + ε) / v := by
    rw [add_div, div_self hv.ne']
    linarith [div_pos hε hv]
  have hpseries : Summable (fun t : ℕ ↦ 2 * (1 / ((t + 1 : ℕ) : ℝ) ^ ((v + ε) / v))) :=
    ((_root_.summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hexp_gt)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hpseries
  rw [measureReal_abs_sub_gt_eq hident μ (u (t + 1)) t]
  have hlog_nn : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_pos t)
  have harg_nn : 0 ≤ 2 * (v + ε) * Real.log ((t + 1 : ℕ) : ℝ) := by positivity
  have ht1_pos : 0 < ((t + 1 : ℕ) : ℝ) := by positivity
  calc
    P.real {ω | u (t + 1) < |X 1 ω - μ|}
        ≤ 2 * Real.exp (-(u (t + 1)) ^ 2 / (2 * v)) := htail (u (t + 1)) (Real.sqrt_nonneg _)
    _ = 2 * Real.exp (-(((v + ε) / v) * Real.log ((t + 1 : ℕ) : ℝ))) := by
          dsimp [u]
          rw [Real.sq_sqrt harg_nn]
          congr 2
          field_simp [hv.ne']
    _ = 2 * (1 / ((t + 1 : ℕ) : ℝ) ^ ((v + ε) / v)) := by
          rw [Real.exp_neg, ← one_div, mul_comm ((v + ε) / v), ← Real.rpow_def_of_pos ht1_pos]

/-- Normalized limit `subgaussianEnvelope μ v ε t / √(t / log log t) → 0` as $t \to \infty$. -/
theorem tendsto_subgaussianEnvelope_div_atTop (μ v ε : ℝ) :
    Tendsto (fun t : ℕ ↦
        subgaussianEnvelope μ v ε t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop (𝓝 0) := by
  have h1 := tendsto_inv_lilEnvelopeScale_atTop.const_mul |μ|
  have hlog := ((tendsto_rpow_mul_log_rpow_div_lil_atTop (a := 0) (r := 1 / 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop).const_mul (Real.sqrt (2 * (v + ε)))
  have hsum := h1.add hlog
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  have hlog_nn : 0 ≤ Real.log (t : ℝ) := (zero_lt_one.trans (one_lt_log_natCast_of_three_le ht)).le
  simp only [Function.comp_def]
  rw [subgaussianEnvelope_def, lilEnvelopeScale_def, add_div,
    Real.sqrt_mul' _ hlog_nn, Real.sqrt_eq_rpow (Real.log (t : ℝ)), Real.rpow_zero]
  ring

/-- The subgaussian envelope grows strictly slower than $\sqrt{t / \log\log t}$:
`subgaussianEnvelope μ v ε =o[atTop] fun t ↦ √(t / log log t)`. -/
theorem isLittleO_subgaussianEnvelope (μ v ε : ℝ) :
    subgaussianEnvelope μ v ε =o[atTop]
      fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) :=
  isLittleO_lilEnvelopeScale_of_tendsto_div (tendsto_subgaussianEnvelope_div_atTop μ v ε)

end Subgaussian

/-! ### Subexponential Sample Envelopes -/

section Subexponential

/-- Deterministic sample envelope for $\mu$-centered $(K, c)$-subexponential observations:
$B_t = |\mu| + \frac{1 + \varepsilon}{c} \log \max(t, 3)$, satisfying
$B_0 = B_1 = B_2 = B_3$. -/
noncomputable def subexpEnvelope (μ c ε : ℝ) (t : ℕ) : ℝ :=
  |μ| + (1 + ε) / c * Real.log ((max t 3 : ℕ) : ℝ)

/-- Definitional unfolding of `subexpEnvelope`. -/
theorem subexpEnvelope_def (μ c ε : ℝ) (t : ℕ) :
    subexpEnvelope μ c ε t = |μ| + (1 + ε) / c * Real.log ((max t 3 : ℕ) : ℝ) := by rfl

/-- Constant initial segment $B_0 = B_1 = B_2 = B_3$ of `subexpEnvelope`. -/
theorem subexpEnvelope_of_le_three (μ c ε : ℝ) {t : ℕ} (ht : t ≤ 3) :
    subexpEnvelope μ c ε t = subexpEnvelope μ c ε 3 := by
  simp [subexpEnvelope_def, Nat.max_eq_right ht]

/-- Explicit formula $B_t = |\mu| + ((1 + \varepsilon) / c) \log t$ for $t \ge 3$. -/
theorem subexpEnvelope_of_three_le (μ c ε : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    subexpEnvelope μ c ε t = |μ| + (1 + ε) / c * Real.log (t : ℝ) := by
  simp [subexpEnvelope_def, Nat.max_eq_left ht]

/-- When $0 < c$ and $0 < \varepsilon$, `subexpEnvelope μ c ε` is nondecreasing on `ℕ`. -/
theorem monotone_subexpEnvelope (μ : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Monotone (subexpEnvelope μ c ε) := fun a b hab ↦ by
  rw [subexpEnvelope_def, subexpEnvelope_def]
  have hlog := monotone_log_natCast (max_le_max_right 3 hab)
  have hcoef : 0 ≤ (1 + ε) / c := by positivity
  gcongr

/-- When $0 < c$ and $0 < \varepsilon$, `subexpEnvelope μ c ε` diverges to $+\infty$. -/
theorem tendsto_subexpEnvelope_atTop (μ : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (subexpEnvelope μ c ε) atTop atTop := by
  have hcoef : 0 < (1 + ε) / c := by positivity
  refine (tendsto_atTop_add_const_left _ |μ|
    (Tendsto.const_mul_atTop hcoef tendsto_log_natCast_atTop)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  exact (subexpEnvelope_of_three_le μ c ε ht).symm

/-- Almost-sure sample-envelope property under identically distributed subexponential tails
$\mathbb{P}(|X_1 - \mu| > x) \le K e^{-c x}$ for $x \ge 0$. -/
theorem ae_mem_envelopeEvent_subexpEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ K c ε : ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hK : 0 < K) (hc : 0 < c) (hε : 0 < ε)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x < |X 1 ω - μ|} ≤ K * Real.exp (-c * x)) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent (subexpEnvelope μ c ε) X := by
  let u : ℕ → ℝ := fun t ↦ (1 + ε) / c * Real.log ((max t 3 : ℕ) : ℝ)
  refine ae_mem_envelopeEvent_of_summable_tail (u := u) (μ := μ)
    ((monotone_subexpEnvelope μ hc hε).monotoneOn _)
    (tendsto_subexpEnvelope_atTop μ hc hε) (Eventually.of_forall fun _ ↦ le_rfl) ?_
  have hpseries : Summable (fun t : ℕ ↦ K * (1 / ((t + 1 : ℕ) : ℝ) ^ (1 + ε))) :=
    ((_root_.summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith))).mul_left K
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hpseries
  rw [measureReal_abs_sub_gt_eq hident μ (u (t + 1)) t]
  set m : ℕ := max (t + 1) 3
  have ht1_pos : 0 < ((t + 1 : ℕ) : ℝ) := by positivity
  have hm_ge : ((t + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (t + 1) 3
  have hm_pos : 0 < (m : ℝ) := ht1_pos.trans_le hm_ge
  have hlog_pos : 0 < Real.log (m : ℝ) :=
    zero_lt_one.trans (one_lt_log_natCast_of_three_le (le_max_right _ _))
  have hu_nn : 0 ≤ u (t + 1) := by dsimp [u]; positivity
  calc
    P.real {ω | u (t + 1) < |X 1 ω - μ|}
        ≤ K * Real.exp (-c * u (t + 1)) := htail (u (t + 1)) hu_nn
    _ = K * (1 / (m : ℝ) ^ (1 + ε)) := by
          have hexp : -c * u (t + 1) = -((1 + ε) * Real.log (m : ℝ)) := by
            dsimp [u, m]; field_simp [hc.ne']
          rw [hexp, Real.exp_neg, ← one_div, mul_comm (1 + ε), ← Real.rpow_def_of_pos hm_pos]
    _ ≤ K * (1 / ((t + 1 : ℕ) : ℝ) ^ (1 + ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK.le
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht1_pos _)
            (Real.rpow_le_rpow ht1_pos.le hm_ge (by positivity))

/-- Normalized limit `subexpEnvelope μ c ε t / √(t / log log t) → 0` as $t \to \infty$. -/
theorem tendsto_subexpEnvelope_div_atTop (μ c ε : ℝ) :
    Tendsto (fun t : ℕ ↦
        subexpEnvelope μ c ε t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop (𝓝 0) := by
  have hsum := (tendsto_inv_lilEnvelopeScale_atTop.const_mul |μ|).add
    (((tendsto_rpow_mul_log_rpow_div_lil_atTop (a := 0) (r := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul ((1 + ε) / c))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  simp only [Function.comp_def]
  rw [subexpEnvelope_of_three_le μ c ε ht, lilEnvelopeScale_def, add_div,
    Real.rpow_zero, Real.rpow_one]
  ring

/-- The subexponential envelope grows strictly slower than $\sqrt{t / \log\log t}$:
`subexpEnvelope μ c ε =o[atTop] fun t ↦ √(t / log log t)`. -/
theorem isLittleO_subexpEnvelope (μ c ε : ℝ) :
    subexpEnvelope μ c ε =o[atTop]
      fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) :=
  isLittleO_lilEnvelopeScale_of_tendsto_div (tendsto_subexpEnvelope_div_atTop μ c ε)

end Subexponential

/-! ### Finite $p$-th Moment ($p > 2$) Sample Envelopes -/

section MomentEnvelope

/-- Pointwise polynomial-logarithmic scale $u_s = s^{1/p} (\log s)^\gamma$ for the $p$-th moment
envelope. -/
noncomputable def momentScale (p γ : ℝ) (s : ℕ) : ℝ :=
  (s : ℝ) ^ (1 / p) * (Real.log (s : ℝ)) ^ γ

/-- Definitional unfolding of `momentScale`. -/
theorem momentScale_def (p γ : ℝ) (s : ℕ) :
    momentScale p γ s = (s : ℝ) ^ (1 / p) * (Real.log (s : ℝ)) ^ γ := by rfl

/-- Running-maximum deterministic sample envelope
$B_t = \max_{3 \le s \le \max(t, 3)} s^{1/p} (\log s)^\gamma$, satisfying
$B_0 = B_1 = B_2 = B_3$. -/
noncomputable def momentEnvelope (p γ : ℝ) (t : ℕ) : ℝ :=
  ((Finset.Icc 3 (max t 3)).image (momentScale p γ)).max' (by simp)

/-- Definitional unfolding of `momentEnvelope`. -/
theorem momentEnvelope_def (p γ : ℝ) (t : ℕ) :
    momentEnvelope p γ t = ((Finset.Icc 3 (max t 3)).image (momentScale p γ)).max' (by simp) := by
  rfl

/-- Constant initial segment $B_0 = B_1 = B_2 = B_3$ of `momentEnvelope`. -/
theorem momentEnvelope_of_le_three (p γ : ℝ) {t : ℕ} (ht : t ≤ 3) :
    momentEnvelope p γ t = momentEnvelope p γ 3 := by simp [momentEnvelope_def, Nat.max_eq_right ht]

/-- Running-maximum monotonicity: `momentEnvelope p γ` is nondecreasing on all of `ℕ`. -/
theorem monotone_momentEnvelope (p γ : ℝ) : Monotone (momentEnvelope p γ) := fun _ _ hab ↦
  Finset.max'_subset _ (Finset.image_subset_image
    (Finset.Icc_subset_Icc_right (max_le_max_right 3 hab)))

private lemma momentScale_le_momentEnvelope_of_three_le (p γ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    momentScale p γ t ≤ momentEnvelope p γ t :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨ht, le_max_left t 3⟩))

/-- When $p > 0$ and $\gamma \ge 0$, `momentScale p γ` is nondecreasing on $[3, \infty)$, so
`momentEnvelope p γ t = momentScale p γ t` for every $t \ge 3$. -/
theorem momentEnvelope_eq_momentScale_of_three_le {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ)
    {t : ℕ} (ht : 3 ≤ t) : momentEnvelope p γ t = momentScale p γ t := by
  apply le_antisymm _ (momentScale_le_momentEnvelope_of_three_le p γ ht)
  rw [momentEnvelope_def, Finset.max'_le_iff]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  rw [Nat.max_eq_left ht, Finset.mem_Icc] at hs
  rcases hs with ⟨hs3, hst⟩
  have hs0 : 0 < (s : ℝ) := by positivity
  have hlog_s : 0 < Real.log (s : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le hs3)
  have hlog_le : Real.log (s : ℝ) ≤ Real.log (t : ℝ) := Real.log_le_log hs0 (by exact_mod_cast hst)
  have hp_nn : 0 ≤ 1 / p := by positivity
  rw [momentScale_def, momentScale_def]; gcongr

/-- For $p > 2$ and $\gamma > 1 / p$, `momentEnvelope p γ` diverges to $+\infty$. -/
theorem tendsto_momentEnvelope_atTop {p γ : ℝ} (hp : 2 < p) (hγ : 1 / p < γ) :
    Tendsto (momentEnvelope p γ) atTop atTop := by
  have hp0 : 0 < p := by linarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ.le
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_rpow_atTop (one_div_pos.mpr hp0)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3] with t ht
  rw [momentEnvelope_eq_momentScale_of_three_le hp0 hγ0 ht, momentScale_def]
  exact le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg t) _)
    (Real.one_le_rpow (one_lt_log_natCast_of_three_le ht).le hγ0)

/-- Almost-sure sample-envelope property under finite $p$-th absolute moment ($p > 2$,
$\gamma > 1 / p$) for identically distributed sequences. -/
theorem ae_mem_envelopeEvent_momentEnvelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p γ : ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) (hp : 2 < p) (hγ : 1 / p < γ)
    (hmom : Integrable (fun ω ↦ |X 1 ω| ^ p) P) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent (momentEnvelope p γ) X := by
  have hp0 : 0 < p := by linarith
  refine ae_mem_envelopeEvent_of_summable_tail (u := momentScale p γ) (μ := 0)
    ((monotone_momentEnvelope p γ).monotoneOn _) (tendsto_momentEnvelope_atTop hp hγ)
    (by filter_upwards [eventually_ge_atTop 3] with t ht
        simpa using momentScale_le_momentEnvelope_of_three_le p γ ht) ?_
  have hpγ : 1 < p * γ := by
    have := mul_lt_mul_of_pos_left hγ hp0; rwa [mul_one_div_cancel hp0.ne'] at this
  have hbertrand_shift : Summable (fun t : ℕ ↦ (∫ ω, |X 1 ω| ^ p ∂P) *
      (1 / (((t + 3 : ℕ) : ℝ) * (Real.log ((t + 3 : ℕ) : ℝ)) ^ (p * γ)))) :=
    (_root_.summable_nat_add_iff 3).mpr
      (((summable_inv_mul_log_rpow_iff (by linarith)).mpr hpγ).mul_left _)
  rw [← _root_.summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hbertrand_shift
  have hshift : t + 2 + 1 = t + 3 := by omega
  have hstat := measureReal_abs_sub_gt_eq hident 0 (momentScale p γ (t + 3)) (t + 2)
  simp only [hshift, sub_zero] at hstat ⊢
  rw [hstat]
  set s : ℕ := t + 3
  have hs_pos : 0 < (s : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (s : ℝ) :=
    zero_lt_one.trans (one_lt_log_natCast_of_three_le (Nat.le_add_left 3 t))
  have hu_pos : 0 < momentScale p γ s := by rw [momentScale_def]; positivity
  have hsub : {ω | momentScale p γ s < |X 1 ω|} ⊆ {ω | (momentScale p γ s) ^ p ≤ |X 1 ω| ^ p} :=
    fun _ hω ↦ Real.rpow_le_rpow hu_pos.le (le_of_lt hω) hp0.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ by positivity : 0 ≤ᵐ[P] fun ω ↦ |X 1 ω| ^ p)
    hmom ((momentScale p γ s) ^ p)
  have hup_eq : (momentScale p γ s) ^ p = (s : ℝ) * (Real.log (s : ℝ)) ^ (p * γ) := by
    rw [momentScale_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hlog_pos.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one, mul_comm γ p]
  calc
    P.real {ω | momentScale p γ s < |X 1 ω|}
        ≤ P.real {ω | (momentScale p γ s) ^ p ≤ |X 1 ω| ^ p} := measureReal_mono hsub
    _ ≤ (∫ ω, |X 1 ω| ^ p ∂P) * (1 / (momentScale p γ s) ^ p) := by
          rw [mul_one_div, le_div_iff₀' (Real.rpow_pos_of_pos hu_pos p)]; exact hmarkov
    _ = (∫ ω, |X 1 ω| ^ p ∂P) * (1 / ((s : ℝ) * (Real.log (s : ℝ)) ^ (p * γ))) := by rw [hup_eq]

/-- Normalized limit `momentEnvelope p γ t / √(t / log log t) → 0` as $t \to \infty$ for
$p > 2$ and $\gamma > 1 / p$. -/
theorem tendsto_momentEnvelope_div_atTop {p γ : ℝ} (hp : 2 < p) (hγ : 1 / p < γ) :
    Tendsto (fun t : ℕ ↦
        momentEnvelope p γ t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hγ0 : 0 ≤ γ := le_trans (by positivity) hγ.le
  refine ((tendsto_rpow_mul_log_rpow_div_lil_atTop (r := γ)
    (one_div_lt_one_div_of_lt zero_lt_two hp)).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with t ht
  simp [momentEnvelope_eq_momentScale_of_three_le hp0 hγ0 ht, momentScale_def]

/-- For $p > 2$ and $\gamma > 1 / p$, `momentEnvelope p γ` grows strictly slower than
$\sqrt{t / \log\log t}$:
`momentEnvelope p γ =o[atTop] fun t ↦ √(t / log log t)`. -/
theorem isLittleO_momentEnvelope {p γ : ℝ} (hp : 2 < p) (hγ : 1 / p < γ) :
    momentEnvelope p γ =o[atTop]
      fun t : ℕ ↦ Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))) :=
  isLittleO_lilEnvelopeScale_of_tendsto_div (tendsto_momentEnvelope_div_atTop hp hγ)

end MomentEnvelope

/-! ### Finite Second-Moment ($p = 2$) Sample Envelopes -/

section P2Envelope

/-- Under a finite second moment $\mathbb{E}[X_1^2] < \infty$, any deterministic sequence
`B : ℕ → ℝ` that is nondecreasing on $[1, \infty)$, diverges to $+\infty$, and satisfies
$\sum_{t=0}^\infty 1 / B_{t+1}^2 < \infty$ is an almost-sure sample envelope. -/
theorem ae_mem_envelopeEvent_of_summable_inv_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hmom : Integrable (fun ω ↦ (X 1 ω) ^ 2) P) {B : ℕ → ℝ}
    (hB_mono : MonotoneOn B (Set.Ici 1)) (hB_top : Tendsto B atTop atTop)
    (hB_sum : Summable (fun t : ℕ ↦ 1 / (B (t + 1)) ^ 2)) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X := by
  refine ae_mem_envelopeEvent_of_summable_tail (u := B) (μ := 0) hB_mono hB_top
    (Eventually.of_forall fun _ ↦ by simp) ?_
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hB_top) 1
  have hsum_shift : Summable (fun t : ℕ ↦ (∫ ω, (X 1 ω) ^ 2 ∂P) * (1 / (B (t + N + 1)) ^ 2)) :=
    ((_root_.summable_nat_add_iff N).mpr hB_sum).mul_left _
  rw [← _root_.summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) hsum_shift
  have hstat := measureReal_abs_sub_gt_eq hident 0 (B (t + N + 1)) (t + N)
  simp only [sub_zero] at hstat ⊢
  rw [hstat]
  have hB_pos : 0 < B (t + N + 1) := zero_lt_one.trans_le (hN (t + N + 1) (by omega))
  have hsub : {ω | B (t + N + 1) < |X 1 ω|} ⊆ {ω | (B (t + N + 1)) ^ 2 ≤ (X 1 ω) ^ 2} := by
    intro ω hω
    change (B (t + N + 1)) ^ 2 ≤ (X 1 ω) ^ 2
    have hlt : B (t + N + 1) < |X 1 ω| := hω
    rw [← sq_abs (X 1 ω)]
    exact pow_le_pow_left₀ hB_pos.le hlt.le 2
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _) hmom
      ((B (t + N + 1)) ^ 2)
  calc
    P.real {ω | B (t + N + 1) < |X 1 ω|}
        ≤ P.real {ω | (B (t + N + 1)) ^ 2 ≤ (X 1 ω) ^ 2} := measureReal_mono hsub
    _ ≤ (∫ ω, (X 1 ω) ^ 2 ∂P) * (1 / (B (t + N + 1)) ^ 2) := by
          rw [mul_one_div, le_div_iff₀' (sq_pos_of_pos hB_pos)]
          exact hmarkov

/-- Convenience specialization of `ae_mem_envelopeEvent_of_summable_inv_sq` for sequences
`Monotone B` on all of `ℕ`. -/
theorem ae_mem_envelopeEvent_of_monotone_of_summable_inv_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hmom : Integrable (fun ω ↦ (X 1 ω) ^ 2) P) {B : ℕ → ℝ}
    (hB_mono : Monotone B) (hB_top : Tendsto B atTop atTop)
    (hB_sum : Summable (fun t : ℕ ↦ 1 / (B (t + 1)) ^ 2)) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent B X :=
  ae_mem_envelopeEvent_of_summable_inv_sq hident hmom (hB_mono.monotoneOn _) hB_top hB_sum

/-- Pointwise finite-variance envelope scale $u_s = \sqrt{s} (\log s)^\gamma$. -/
noncomputable def p2Scale (γ : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt (s : ℝ) * (Real.log (s : ℝ)) ^ γ

/-- Definitional unfolding of `p2Scale`. -/
theorem p2Scale_def (γ : ℝ) (s : ℕ) :
    p2Scale γ s = Real.sqrt (s : ℝ) * (Real.log (s : ℝ)) ^ γ := by rfl

/-- Running-maximum deterministic finite-variance envelope
$B_t = \max_{3 \le s \le \max(t, 3)} \sqrt{s} (\log s)^\gamma$, satisfying
$B_0 = B_1 = B_2 = B_3$. -/
noncomputable def p2Envelope (γ : ℝ) (t : ℕ) : ℝ :=
  ((Finset.Icc 3 (max t 3)).image (p2Scale γ)).max' (by simp)

/-- Definitional unfolding of `p2Envelope`. -/
theorem p2Envelope_def (γ : ℝ) (t : ℕ) :
    p2Envelope γ t = ((Finset.Icc 3 (max t 3)).image (p2Scale γ)).max' (by simp) := by rfl

private lemma p2Scale_eq_momentScale (γ : ℝ) : p2Scale γ = momentScale 2 γ := by
  ext s
  rw [p2Scale_def, momentScale_def, Real.sqrt_eq_rpow]

private lemma p2Envelope_eq_momentEnvelope (γ : ℝ) : p2Envelope γ = momentEnvelope 2 γ := by
  ext t
  simp only [p2Envelope_def, momentEnvelope_def, p2Scale_eq_momentScale]

/-- Constant initial segment $B_0 = B_1 = B_2 = B_3$ of `p2Envelope`. -/
theorem p2Envelope_of_le_three (γ : ℝ) {t : ℕ} (ht : t ≤ 3) :
    p2Envelope γ t = p2Envelope γ 3 := by
  simp [p2Envelope_eq_momentEnvelope, momentEnvelope_of_le_three 2 γ ht]

/-- Strict positivity `0 < p2Envelope γ t` for every $\gamma \in \mathbb{R}$ and
$t \in \mathbb{N}$. -/
theorem p2Envelope_pos (γ : ℝ) (t : ℕ) : 0 < p2Envelope γ t := by
  have hmem : p2Scale γ 3 ∈ (Finset.Icc 3 (max t 3)).image (p2Scale γ) :=
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right t 3⟩)
  have hpos3 : 0 < p2Scale γ 3 := by
    rw [p2Scale_def]
    have hlog3 : 0 < Real.log (3 : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le le_rfl)
    positivity
  exact hpos3.trans_le (Finset.le_max' _ _ hmem)

/-- Monotonicity of `p2Envelope γ` on all of `ℕ`. -/
theorem monotone_p2Envelope (γ : ℝ) : Monotone (p2Envelope γ) := by
  rw [p2Envelope_eq_momentEnvelope]
  exact monotone_momentEnvelope 2 γ

private lemma p2Scale_le_p2Envelope_of_three_le (γ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    p2Scale γ t ≤ p2Envelope γ t := by
  simpa [p2Scale_eq_momentScale, p2Envelope_eq_momentEnvelope] using
    momentScale_le_momentEnvelope_of_three_le 2 γ ht

/-- When $\gamma \ge 0$, `p2Scale γ` is nondecreasing on $[3, \infty)$, so
`p2Envelope γ t = p2Scale γ t` for every $t \ge 3$. -/
theorem p2Envelope_eq_p2Scale_of_three_le {γ : ℝ} (hγ : 0 ≤ γ) {t : ℕ} (ht : 3 ≤ t) :
    p2Envelope γ t = p2Scale γ t := by
  simpa [p2Scale_eq_momentScale, p2Envelope_eq_momentEnvelope] using
    momentEnvelope_eq_momentScale_of_three_le zero_lt_two hγ ht

/-- For $\gamma > 1 / 2$, `p2Envelope γ` diverges to $+\infty$. -/
theorem tendsto_p2Envelope_atTop {γ : ℝ} (hγ : 1 / 2 < γ) :
    Tendsto (p2Envelope γ) atTop atTop := by
  have hγ0 : 0 ≤ γ := by linarith
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 3] with t ht
  rw [p2Envelope_eq_p2Scale_of_three_le hγ0 ht, p2Scale_def]
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_rpow (one_lt_log_natCast_of_three_le ht).le hγ0)

/-- For $\gamma > 1 / 2$,
$\sum_{t=0}^\infty 1 / (\mathrm{p2Envelope}\,\gamma\,(t + 1))^2 < \infty$. -/
theorem summable_inv_sq_p2Envelope {γ : ℝ} (hγ : 1 / 2 < γ) :
    Summable (fun t : ℕ ↦ 1 / (p2Envelope γ (t + 1)) ^ 2) := by
  have hbertrand :
      Summable (fun t : ℕ ↦
        1 / (((t + 3 : ℕ) : ℝ) * (Real.log ((t + 3 : ℕ) : ℝ)) ^ (2 * γ))) :=
    (_root_.summable_nat_add_iff 3).mpr
      ((summable_inv_mul_log_rpow_iff (by linarith)).mpr (by linarith : 1 < 2 * γ))
  rw [← _root_.summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) hbertrand
  have hshift : t + 2 + 1 = t + 3 := by omega
  rw [hshift]
  set s : ℕ := t + 3
  have hs3 : 3 ≤ s := Nat.le_add_left 3 t
  have hlog_pos : 0 < Real.log (s : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le hs3)
  have hu_pos : 0 < p2Scale γ s := by rw [p2Scale_def]; positivity
  have hu_le : p2Scale γ s ≤ p2Envelope γ s := p2Scale_le_p2Envelope_of_three_le γ hs3
  have hsq_eq : (p2Scale γ s) ^ 2 = (s : ℝ) * (Real.log (s : ℝ)) ^ (2 * γ) := by
    rw [p2Scale_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s),
      ← Real.rpow_natCast ((Real.log (s : ℝ)) ^ γ) 2, ← Real.rpow_mul hlog_pos.le]
    ring_nf
  rw [← hsq_eq]
  gcongr

/-- For $\gamma > 1 / 2$ and identically distributed observations with $\mathbb{E}[X_1^2] < \infty$,
`p2Envelope γ` is an almost-sure sample envelope. -/
theorem ae_mem_envelopeEvent_p2Envelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {γ : ℝ}
    (hident : ∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P)
    (hmom : Integrable (fun ω ↦ (X 1 ω) ^ 2) P) (hγ : 1 / 2 < γ) :
    ∀ᵐ ω ∂P, ω ∈ envelopeEvent (p2Envelope γ) X :=
  ae_mem_envelopeEvent_of_monotone_of_summable_inv_sq hident hmom
    (monotone_p2Envelope γ) (tendsto_p2Envelope_atTop hγ) (summable_inv_sq_p2Envelope hγ)

/-- For $\gamma > 1 / 2$, `p2Envelope γ` grows strictly faster than the iterated-logarithm scale:
`p2Envelope γ t / √(t / log log t) → +∞` as $t \to \infty$. -/
theorem tendsto_p2Envelope_div_lilScale_atTop {γ : ℝ} (hγ : 1 / 2 < γ) :
    Tendsto (fun t : ℕ ↦
        p2Envelope γ t / Real.sqrt ((t : ℝ) / Real.log (Real.log (t : ℝ))))
      atTop atTop := by
  have hγ_pos : 0 < γ := by linarith
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hγ_pos).comp tendsto_log_natCast_atTop)
  filter_upwards [eventually_ge_atTop 3,
    tendsto_log_log_natCast_atTop.eventually_ge_atTop 1] with t ht3 hll
  have ht_pos : 0 < (t : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
  have hll_pos : 0 < Real.log (Real.log (t : ℝ)) := zero_lt_one.trans_le hll
  have hsqrt_ll_ge : 1 ≤ Real.sqrt (Real.log (Real.log (t : ℝ))) := by
    simpa using Real.sqrt_le_sqrt hll
  have hlog_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans (one_lt_log_natCast_of_three_le ht3)
  rw [p2Envelope_eq_p2Scale_of_three_le hγ_pos.le ht3, p2Scale_def, Real.sqrt_div ht_pos.le]
  have hcancel :
      Real.sqrt (t : ℝ) * (Real.log (t : ℝ)) ^ γ /
          (Real.sqrt (t : ℝ) / Real.sqrt (Real.log (Real.log (t : ℝ)))) =
        (Real.log (t : ℝ)) ^ γ * Real.sqrt (Real.log (Real.log (t : ℝ))) := by
    field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr hll_pos).ne']
  rw [hcancel]
  exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hlog_pos γ).le hsqrt_ll_ge

end P2Envelope

/-! ### Critical $p = 2$ Heavy-Tailed Counterexample and Envelope Tightness -/

section CriticalP2Counterexample

private noncomputable def p2Cutoff : ℝ := Real.exp (Real.exp 1)
private noncomputable def p2TailMass : ℝ := Real.exp (-(2 * Real.exp 1 + 1))

private noncomputable def p2Survival (y : ℝ) : ℝ :=
  (y ^ 2 * Real.log y * (Real.log (Real.log y)) ^ 2)⁻¹

private noncomputable def p2Density (y : ℝ) : ℝ :=
  (2 * Real.log y * Real.log (Real.log y) + Real.log (Real.log y) + 2) /
    (y ^ 3 * (Real.log y) ^ 2 * (Real.log (Real.log y)) ^ 3)

private noncomputable def criticalP2Density (x : ℝ) : ℝ≥0∞ :=
  if p2Cutoff ≤ |x| then ENNReal.ofReal (p2Density |x| / 2) else 0

/-- Explicit symmetric heavy-tailed probability measure on $\mathbb{R}$ with zero mean and finite
positive variance $\mathrm{Var}(X) = e^{-1} + 2$, satisfying
$\mu(\{x : |x| > y\}) = (y^2 \log y (\log\log y)^2)^{-1}$ for all $y \ge e^e$. -/
noncomputable def criticalP2Measure : Measure ℝ :=
  ENNReal.ofReal (1 - p2TailMass) • Measure.dirac 0 + volume.withDensity criticalP2Density

private lemma p2Cutoff_pos : 0 < p2Cutoff := Real.exp_pos _
private lemma log_p2Cutoff : Real.log p2Cutoff = Real.exp 1 := Real.log_exp _

private lemma p2Survival_cutoff : p2Survival p2Cutoff = p2TailMass := by
  rw [p2Survival, log_p2Cutoff, Real.log_exp]
  dsimp [p2Cutoff, p2TailMass]
  rw [one_pow, mul_one, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add, ← Real.exp_neg]

private lemma p2TailMass_mem_Ioo : p2TailMass ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos (1 : ℝ)])⟩

private lemma log_ge_exp_one_of_cutoff_le {y : ℝ} (hy : p2Cutoff ≤ y) :
    Real.exp 1 ≤ Real.log y := by simpa [log_p2Cutoff] using Real.log_le_log p2Cutoff_pos hy

private lemma log_log_ge_one_of_cutoff_le {y : ℝ} (hy : p2Cutoff ≤ y) :
    1 ≤ Real.log (Real.log y) := by
  simpa using Real.log_le_log (Real.exp_pos 1) (log_ge_exp_one_of_cutoff_le hy)

private lemma p2Density_pos_of_cutoff_le {y : ℝ} (hy : p2Cutoff ≤ y) : 0 < p2Density y := by
  have hy0 : 0 < y := p2Cutoff_pos.trans_le hy
  have hlog : 0 < Real.log y := (Real.exp_pos 1).trans_le (log_ge_exp_one_of_cutoff_le hy)
  have hll : 0 < Real.log (Real.log y) := zero_lt_one.trans_le (log_log_ge_one_of_cutoff_le hy)
  rw [p2Density]; positivity

private lemma p2Survival_pos_of_cutoff_le {y : ℝ} (hy : p2Cutoff ≤ y) : 0 < p2Survival y := by
  have hy0 : 0 < y := p2Cutoff_pos.trans_le hy
  have hlog : 0 < Real.log y := (Real.exp_pos 1).trans_le (log_ge_exp_one_of_cutoff_le hy)
  have hll : 0 < Real.log (Real.log y) := zero_lt_one.trans_le (log_log_ge_one_of_cutoff_le hy)
  rw [p2Survival]; positivity

private lemma measurable_p2Density : Measurable p2Density := by unfold p2Density; fun_prop

private lemma measurable_criticalP2Density : Measurable criticalP2Density := by
  unfold criticalP2Density
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    ((measurable_p2Density.comp continuous_abs.measurable).div_const 2).ennreal_ofReal
    measurable_const

private lemma hasDerivAt_log_log_sq {y : ℝ} (hy0 : 0 < y) (hlog : 0 < Real.log y) :
    HasDerivAt (fun x : ℝ ↦ (Real.log (Real.log x)) ^ 2)
      (2 * Real.log (Real.log y) * ((Real.log y)⁻¹ * y⁻¹)) y := by
  have hd_ll : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) ((Real.log y)⁻¹ * y⁻¹) y :=
    (Real.hasDerivAt_log hlog.ne').comp y (Real.hasDerivAt_log hy0.ne')
  simpa [Function.comp_def, pow_one] using (hasDerivAt_pow 2 (Real.log (Real.log y))).comp y hd_ll

private lemma hasDerivAt_neg_p2Survival {y : ℝ} (hy : y ∈ Set.Ici p2Cutoff) :
    HasDerivAt (fun x ↦ -p2Survival x) (p2Density y) y := by
  have hy_ge : p2Cutoff ≤ y := hy
  have hy0 : 0 < y := p2Cutoff_pos.trans_le hy_ge
  have hlog : 0 < Real.log y := (Real.exp_pos 1).trans_le (log_ge_exp_one_of_cutoff_le hy_ge)
  have hll : 0 < Real.log (Real.log y) := zero_lt_one.trans_le (log_log_ge_one_of_cutoff_le hy_ge)
  have hd_sq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hd_denom :=
    (hd_sq.mul (Real.hasDerivAt_log hy0.ne')).mul (hasDerivAt_log_log_sq hy0 hlog)
  have hdenom_ne : y ^ 2 * Real.log y * (Real.log (Real.log y)) ^ 2 ≠ 0 := by positivity
  change HasDerivAt (fun x : ℝ ↦ -(x ^ 2 * Real.log x * (Real.log (Real.log x)) ^ 2)⁻¹)
    (p2Density y) y
  refine (hd_denom.inv hdenom_ne).neg.congr_deriv ?_
  dsimp [p2Density]; field_simp [hy0.ne', hlog.ne', hll.ne']

private lemma tendsto_neg_p2Survival_atTop :
    Tendsto (fun x : ℝ ↦ -p2Survival x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h2 := h1.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hll := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  simpa [p2Survival, neg_zero] using (h2.atTop_mul_atTop₀ hll).inv_tendsto_atTop.neg

private lemma integrableOn_p2Density {y : ℝ} (hy : p2Cutoff ≤ y) :
    IntegrableOn p2Density (Set.Ioi y) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ hx ↦ hasDerivAt_neg_p2Survival (hy.trans hx))
    (fun _ hx ↦ (p2Density_pos_of_cutoff_le (hy.trans hx.out.le)).le)
    tendsto_neg_p2Survival_atTop

private lemma integral_Ioi_p2Density {y : ℝ} (hy : p2Cutoff ≤ y) :
    ∫ x in Set.Ioi y, p2Density x = p2Survival y := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hx ↦ hasDerivAt_neg_p2Survival (hy.trans hx))
    (fun _ hx ↦ (p2Density_pos_of_cutoff_le (hy.trans hx.out.le)).le)
    tendsto_neg_p2Survival_atTop

private noncomputable def p2SecondMomentAntideriv (x : ℝ) : ℝ :=
  -(Real.log x * (Real.log (Real.log x)) ^ 2)⁻¹ - 2 * (Real.log (Real.log x))⁻¹

private lemma hasDerivAt_p2SecondMomentAntideriv {y : ℝ} (hy : y ∈ Set.Ici p2Cutoff) :
    HasDerivAt p2SecondMomentAntideriv (y ^ 2 * p2Density y) y := by
  have hy_ge : p2Cutoff ≤ y := hy
  have hy0 : 0 < y := p2Cutoff_pos.trans_le hy_ge
  have hlog : 0 < Real.log y := (Real.exp_pos 1).trans_le (log_ge_exp_one_of_cutoff_le hy_ge)
  have hll : 0 < Real.log (Real.log y) := zero_lt_one.trans_le (log_log_ge_one_of_cutoff_le hy_ge)
  have hd_ll : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) ((Real.log y)⁻¹ * y⁻¹) y :=
    (Real.hasDerivAt_log hlog.ne').comp y (Real.hasDerivAt_log hy0.ne')
  have hd1_denom := (Real.hasDerivAt_log hy0.ne').mul (hasDerivAt_log_log_sq hy0 hlog)
  have h1_ne : Real.log y * (Real.log (Real.log y)) ^ 2 ≠ 0 := by positivity
  have hd := ((hd1_denom.inv h1_ne).neg).sub ((hd_ll.inv hll.ne').const_mul (2 : ℝ))
  change HasDerivAt
    (fun x : ℝ ↦ -(Real.log x * (Real.log (Real.log x)) ^ 2)⁻¹ - 2 * (Real.log (Real.log x))⁻¹)
    (y ^ 2 * p2Density y) y
  refine hd.congr_deriv ?_
  dsimp [p2Density]; field_simp [hy0.ne', hlog.ne', hll.ne']; ring

private lemma tendsto_p2SecondMomentAntideriv_atTop :
    Tendsto p2SecondMomentAntideriv atTop (𝓝 0) := by
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hll_sq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hll
  have h1 : Tendsto (fun x : ℝ ↦ -(Real.log x * (Real.log (Real.log x)) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.atTop_mul_atTop₀ hll_sq).inv_tendsto_atTop.neg
  have h2 : Tendsto (fun x : ℝ ↦ 2 * (Real.log (Real.log x))⁻¹) atTop (𝓝 0) := by
    simpa using hll.inv_tendsto_atTop.const_mul (2 : ℝ)
  unfold p2SecondMomentAntideriv; simpa only [sub_zero] using h1.sub h2

private lemma integrableOn_sq_mul_p2Density :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * p2Density x) (Set.Ioi p2Cutoff) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ hx ↦ hasDerivAt_p2SecondMomentAntideriv hx)
    (fun _ hx ↦ by have := p2Density_pos_of_cutoff_le hx.out.le; positivity)
    tendsto_p2SecondMomentAntideriv_atTop

private lemma integral_Ioi_sq_mul_p2Density :
    ∫ x in Set.Ioi p2Cutoff, x ^ 2 * p2Density x = Real.exp (-1) + 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hx ↦ hasDerivAt_p2SecondMomentAntideriv hx)
    (fun _ hx ↦ by have := p2Density_pos_of_cutoff_le hx.out.le; positivity)
    tendsto_p2SecondMomentAntideriv_atTop
  rw [h, zero_sub, p2SecondMomentAntideriv, log_p2Cutoff, Real.log_exp, Real.exp_neg]; ring

private lemma criticalP2Density_neg (x : ℝ) : criticalP2Density (-x) = criticalP2Density x := by
  simp [criticalP2Density]

private instance : Measure.IsNegInvariant criticalP2Measure where
  neg_eq_self := by
    ext s hs; unfold Measure.neg
    rw [Measure.map_apply measurable_neg hs, criticalP2Measure, add_apply, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' 0 (hs.preimage measurable_neg), Measure.dirac_apply' 0 hs,
      withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs,
      ← lintegral_indicator (hs.preimage measurable_neg), ← lintegral_indicator hs,
      ← lintegral_neg_eq_self (fun x ↦ (Neg.neg ⁻¹' s).indicator criticalP2Density x)]
    have h0 : ((Neg.neg ⁻¹' s).indicator 1 (0 : ℝ) : ℝ≥0∞) = s.indicator 1 0 := by
      by_cases h0s : (0 : ℝ) ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h0s]
    have hind : (fun x : ℝ ↦ (Neg.neg ⁻¹' s).indicator criticalP2Density (-x)) =
        s.indicator criticalP2Density := by
      ext x; by_cases hx : x ∈ s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, criticalP2Density_neg]
    rw [h0, hind]

private lemma setLIntegral_Iio_neg_of_even {y : ℝ} {f : ℝ → ℝ≥0∞} (hf : ∀ x, f (-x) = f x) :
    ∫⁻ x in Set.Iio (-y), f x = ∫⁻ x in Set.Ioi y, f x := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self]
  have hind : (fun x : ℝ ↦ (Set.Iio (-y)).indicator f (-x)) = (Set.Ioi y).indicator f := by
    ext x
    by_cases hx : y < x
    · simp [Set.indicator_of_mem, hx, neg_lt_neg hx, hf]
    · simp [Set.indicator_of_notMem, hx]
  rw [hind, lintegral_indicator measurableSet_Ioi]

private lemma setLIntegral_abs_le_p2Cutoff_eq_zero {f : ℝ → ℝ≥0∞}
    (hf : ∀ x ∈ Set.Ioo (-p2Cutoff) p2Cutoff, f x = 0) :
    ∫⁻ x in {x : ℝ | |x| ≤ p2Cutoff}, f x = 0 := by
  have hsub : {x : ℝ | |x| ≤ p2Cutoff} =
      Set.Ioo (-p2Cutoff) p2Cutoff ∪ ({-p2Cutoff, p2Cutoff} : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, abs_le, Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le h1 with h1' | h1'
      · exact Or.inr (Or.inl h1'.symm)
      · exact (eq_or_lt_of_le h2).elim (fun h2' ↦ Or.inr (Or.inr h2')) (fun h2' ↦ Or.inl ⟨h1', h2'⟩)
    · rcases h with ⟨h1, h2⟩ | rfl | rfl <;> constructor <;> linarith [p2Cutoff_pos]
  have hIoo : ∫⁻ x in Set.Ioo (-p2Cutoff) p2Cutoff, f x = 0 :=
    (setLIntegral_congr_fun measurableSet_Ioo hf).trans lintegral_zero
  have hpair : ∫⁻ x in ({-p2Cutoff, p2Cutoff} : Set ℝ), f x = 0 :=
    setLIntegral_measure_zero _ _ (measure_union_null (Real.volume_singleton (a := -p2Cutoff))
      (Real.volume_singleton (a := p2Cutoff)))
  rw [hsub]
  exact nonpos_iff_eq_zero.mp ((lintegral_union_le _ _ _).trans (by simp [hIoo, hpair]))

private lemma withDensity_criticalP2_Ioi {y : ℝ} (hy : p2Cutoff ≤ y) :
    (volume.withDensity criticalP2Density) (Set.Ioi y) = ENNReal.ofReal (p2Survival y / 2) := by
  rw [withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∫⁻ x in Set.Ioi y, criticalP2Density x =
      ∫⁻ x in Set.Ioi y, ENNReal.ofReal (p2Density x / 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_gt : p2Cutoff < x := hy.trans_lt hx
    simp [criticalP2Density, abs_of_pos (p2Cutoff_pos.trans hx_gt), hx_gt.le]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_p2Density hy).div_const 2)]
  · rw [integral_div, integral_Ioi_p2Density hy]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have := p2Density_pos_of_cutoff_le (hy.trans hx.out.le); positivity

private lemma withDensity_criticalP2_Iio {y : ℝ} (hy : p2Cutoff ≤ y) :
    (volume.withDensity criticalP2Density) (Set.Iio (-y)) = ENNReal.ofReal (p2Survival y / 2) := by
  rw [withDensity_apply _ measurableSet_Iio,
    setLIntegral_Iio_neg_of_even criticalP2Density_neg,
    ← withDensity_apply _ measurableSet_Ioi, withDensity_criticalP2_Ioi hy]

private lemma criticalP2Measure_abs_gt {y : ℝ} (hy : p2Cutoff ≤ y) :
    criticalP2Measure {x : ℝ | y < |x|} = ENNReal.ofReal (p2Survival y) := by
  have hy0 : 0 < y := p2Cutoff_pos.trans_le hy
  have hsurv_nn : 0 ≤ p2Survival y / 2 := by have := p2Survival_pos_of_cutoff_le hy; positivity
  have hmeas : MeasurableSet {x : ℝ | y < |x|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hset : {x : ℝ | y < |x|} = Set.Iio (-y) ∪ Set.Ioi y := by
    ext x
    simp only [Set.mem_ofPred_eq, lt_abs, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Set.Iio (-y)) (Set.Ioi y) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.out, hx2.out]
  have h0_notMem : (0 : ℝ) ∉ {x : ℝ | y < |x|} := by simp [hy0.le]
  rw [criticalP2Measure, add_apply, smul_apply, Measure.dirac_apply' 0 hmeas,
    Set.indicator_of_notMem h0_notMem, smul_zero, zero_add, hset,
    measure_union hdisj measurableSet_Ioi, withDensity_criticalP2_Iio hy,
    withDensity_criticalP2_Ioi hy, ← ENNReal.ofReal_add hsurv_nn hsurv_nn, add_halves]

/-- `criticalP2Measure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureCriticalP2Measure : IsProbabilityMeasure criticalP2Measure where
  measure_univ := by
    have hc0 : 0 < p2Cutoff := p2Cutoff_pos
    have hsplit : (Set.univ : Set ℝ) = {x : ℝ | |x| ≤ p2Cutoff} ∪ {x : ℝ | p2Cutoff < |x|} := by
      ext x; simp [le_or_gt]
    have hdisj : Disjoint {x : ℝ | |x| ≤ p2Cutoff} {x : ℝ | p2Cutoff < |x|} :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        change |x| ≤ p2Cutoff at hx1; change p2Cutoff < |x| at hx2; exact not_lt_of_ge hx1 hx2
    have hmeas_le : MeasurableSet {x : ℝ | |x| ≤ p2Cutoff} :=
      measurableSet_le continuous_abs.measurable measurable_const
    have hmeas_gt : MeasurableSet {x : ℝ | p2Cutoff < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hd_le : (volume.withDensity criticalP2Density) {x : ℝ | |x| ≤ p2Cutoff} = 0 := by
      rw [withDensity_apply _ hmeas_le]
      exact setLIntegral_abs_le_p2Cutoff_eq_zero fun x hx ↦ by
        simp [criticalP2Density, not_le.mpr (abs_lt.mpr hx)]
    have hd_univ : (volume.withDensity criticalP2Density) Set.univ = ENNReal.ofReal p2TailMass := by
      rw [hsplit, measure_union hdisj hmeas_gt, hd_le, zero_add]
      have h0_notMem : (0 : ℝ) ∉ {x : ℝ | p2Cutoff < |x|} := by simp [hc0.le]
      have htot := criticalP2Measure_abs_gt (le_rfl : p2Cutoff ≤ p2Cutoff)
      rw [criticalP2Measure, add_apply, smul_apply, Measure.dirac_apply' 0 hmeas_gt,
        Set.indicator_of_notMem h0_notMem, smul_zero, zero_add, p2Survival_cutoff] at htot
      exact htot
    have hA := p2TailMass_mem_Ioo
    rw [criticalP2Measure, add_apply, smul_apply, Measure.dirac_apply' 0 .univ,
      Set.indicator_of_mem (Set.mem_univ 0), Pi.one_apply, smul_eq_mul, mul_one, hd_univ,
      ← ENNReal.ofReal_add (by linarith [hA.2]) hA.1.le, sub_add_cancel, ENNReal.ofReal_one]

/-- Exact heavy-tail survival identity of `criticalP2Measure`: for every $y \ge e^e$,
`criticalP2Measure.real {x | y < |x|} = (y^2 * log y * (log (log y))^2)⁻¹`. -/
theorem criticalP2Measure_real_abs_gt {y : ℝ} (hy : Real.exp (Real.exp 1) ≤ y) :
    criticalP2Measure.real {x : ℝ | y < |x|} =
      (y ^ 2 * Real.log y * (Real.log (Real.log y)) ^ 2)⁻¹ := by
  have hy' : p2Cutoff ≤ y := hy
  rw [measureReal_def, criticalP2Measure_abs_gt hy',
    ENNReal.toReal_ofReal (p2Survival_pos_of_cutoff_le hy').le, p2Survival]

private lemma lintegral_sq_criticalP2Measure :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂criticalP2Measure =
      ENNReal.ofReal (Real.exp (-1) + 2) := by
  rw [criticalP2Measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' 0 (by fun_prop)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
    smul_zero, zero_add]
  rw [lintegral_withDensity_eq_lintegral_mul₀ measurable_criticalP2Density.aemeasurable
    (by fun_prop)]
  dsimp only [Pi.mul_apply]
  let h : ℝ → ℝ≥0∞ := fun x ↦ criticalP2Density x * ENNReal.ofReal (x ^ 2)
  have h_even : ∀ x : ℝ, h (-x) = h x := fun x ↦ by simp [h, criticalP2Density_neg]
  have h_mid : ∫⁻ x in {x : ℝ | |x| ≤ p2Cutoff}, h x = 0 :=
    setLIntegral_abs_le_p2Cutoff_eq_zero fun x hx ↦ by
      simp [h, criticalP2Density, not_le.mpr (abs_lt.mpr hx)]
  have h_pos_tail :
      ∫⁻ x in Set.Ioi p2Cutoff, h x = ENNReal.ofReal ((Real.exp (-1) + 2) / 2) := by
    have hcongr : ∫⁻ x in Set.Ioi p2Cutoff, h x =
        ∫⁻ x in Set.Ioi p2Cutoff, ENNReal.ofReal (x ^ 2 * p2Density x / 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := p2Cutoff_pos.trans hx
      have hp : 0 ≤ p2Density x / 2 := by have := p2Density_pos_of_cutoff_le hx.out.le; positivity
      dsimp [h, criticalP2Density]
      rw [abs_of_pos hx0]
      split_ifs with hcond
      · rw [← ENNReal.ofReal_mul hp]; ring_nf
      · exact absurd hx.out.le hcond
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_mul_p2Density.div_const 2)]
    · rw [integral_div, integral_Ioi_sq_mul_p2Density]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have := p2Density_pos_of_cutoff_le hx.out.le; positivity
  have h_neg_tail :
      ∫⁻ x in Set.Iio (-p2Cutoff), h x = ENNReal.ofReal ((Real.exp (-1) + 2) / 2) :=
    (setLIntegral_Iio_neg_of_even h_even).trans h_pos_tail
  have huniv : (Set.univ : Set ℝ) =
      {x : ℝ | |x| ≤ p2Cutoff} ∪ (Set.Iio (-p2Cutoff) ∪ Set.Ioi p2Cutoff) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio, Set.mem_Ioi, true_iff]
    rcases le_or_gt |x| p2Cutoff with hle | hgt
    · exact Or.inl hle
    · exact (lt_abs.mp hgt).elim (fun h ↦ Or.inr (Or.inr h)) fun h ↦ Or.inr (Or.inl (by linarith))
  have hdisj1 : Disjoint {x : ℝ | |x| ≤ p2Cutoff} (Set.Iio (-p2Cutoff) ∪ Set.Ioi p2Cutoff) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx (hx1 | hx2) <;> change |x| ≤ p2Cutoff at hx
    · linarith [(abs_le.mp hx).1, hx1.out]
    · linarith [(abs_le.mp hx).2, hx2.out]
  have hdisj2 : Disjoint (Set.Iio (-p2Cutoff)) (Set.Ioi p2Cutoff) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.out, hx2.out, p2Cutoff_pos]
  change ∫⁻ x, h x ∂volume = _
  rw [← setLIntegral_univ, huniv,
    lintegral_union (measurableSet_Iio.union measurableSet_Ioi) hdisj1,
    lintegral_union measurableSet_Ioi hdisj2, h_mid, zero_add, h_neg_tail, h_pos_tail,
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The identity random variable belongs to $L^2(\mathrm{criticalP2Measure})$. -/
theorem memLp_id_criticalP2Measure : MemLp (id : ℝ → ℝ) 2 criticalP2Measure := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    aestronglyMeasurable_id]
  simp only [ENNReal.toReal_ofNat, id_eq, one_div]
  have hcongr : (fun x : ℝ ↦ ‖x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) := by
    ext x; rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg x)]
  rw [hcongr, lintegral_sq_criticalP2Measure]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- Symmetry gives mean zero: $\int x\,d\mathrm{criticalP2Measure}(x) = 0$. -/
theorem integral_id_criticalP2Measure : ∫ x : ℝ, x ∂criticalP2Measure = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ ↦ x) criticalP2Measure
  rw [integral_neg] at hneg; linarith

/-- Exact finite positive variance:
$\mathrm{Var}_{X \sim \mathrm{criticalP2Measure}}(X) = e^{-1} + 2$. -/
theorem variance_id_criticalP2Measure :
    Var[(id : ℝ → ℝ); criticalP2Measure] = Real.exp (-1) + 2 := by
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable
    (by simpa using integral_id_criticalP2Measure)]
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) criticalP2Measure :=
    memLp_id_criticalP2Measure.integrable_sq
  have hofReal : ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂criticalP2Measure) =
      ENNReal.ofReal (Real.exp (-1) + 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun x ↦ sq_nonneg x),
      lintegral_sq_criticalP2Measure]
  have hpos : 0 ≤ Real.exp (-1) + 2 := by positivity
  have hpos_int : 0 ≤ ∫ x : ℝ, x ^ 2 ∂criticalP2Measure := integral_nonneg fun x ↦ sq_nonneg x
  simpa [ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal hpos_int] using
    congrArg ENNReal.toReal hofReal

/-- Strict positivity of the variance of `criticalP2Measure`. -/
theorem variance_id_criticalP2Measure_pos : 0 < Var[(id : ℝ → ℝ); criticalP2Measure] := by
  rw [variance_id_criticalP2Measure]; positivity

/-- Infinite product probability measure $\bigotimes_{i \in \mathbb{N}} \mathrm{criticalP2Measure}$
on sample paths `ℕ → ℝ`. -/
noncomputable def criticalP2SampleMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ criticalP2Measure)

/-- Definitional unfolding of `criticalP2SampleMeasure`. -/
theorem criticalP2SampleMeasure_def :
    criticalP2SampleMeasure = Measure.infinitePi (fun _ : ℕ ↦ criticalP2Measure) := by rfl

instance instIsProbabilityMeasureCriticalP2SampleMeasure :
    IsProbabilityMeasure criticalP2SampleMeasure := by
  rw [criticalP2SampleMeasure_def]; infer_instance

/-- Coordinate process $X_i(\omega) = \omega(i)$ on `(ℕ → ℝ, criticalP2SampleMeasure)`. -/
@[expose] def criticalP2Process (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

/-- Definitional unfolding of `criticalP2Process`. -/
theorem criticalP2Process_def (i : ℕ) (ω : ℕ → ℝ) : criticalP2Process i ω = ω i := by rfl

@[simp, grind =]
theorem criticalP2Process_apply (i : ℕ) (ω : ℕ → ℝ) : criticalP2Process i ω = ω i := rfl

private lemma iIndepFun_all_criticalP2Process :
    iIndepFun criticalP2Process criticalP2SampleMeasure := by
  rw [criticalP2SampleMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ criticalP2Measure)

/-- Mutual independence of the 1-indexed sequence `(criticalP2Process (i + 1))_{i : ℕ}`. -/
theorem iIndepFun_criticalP2Process :
    iIndepFun (fun i : ℕ ↦ criticalP2Process (i + 1)) criticalP2SampleMeasure :=
  iIndepFun_all_criticalP2Process.precomp Nat.succ_injective

/-- Stationarity (identical distribution) of `(criticalP2Process (i + 1))_{i : ℕ}`. -/
theorem identDistrib_criticalP2Process (i : ℕ) :
    IdentDistrib (criticalP2Process (i + 1)) (criticalP2Process 1)
      criticalP2SampleMeasure criticalP2SampleMeasure := by
  rw [criticalP2SampleMeasure_def]
  exact Measure.identDistrib_eval_infinitePi criticalP2Measure (i + 1) 1

private lemma identDistrib_criticalP2Process_id (i : ℕ) :
    IdentDistrib (criticalP2Process i) (id : ℝ → ℝ) criticalP2SampleMeasure criticalP2Measure :=
  ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
    have heval : criticalP2Process i = fun x : ℕ → ℝ ↦ x i := rfl
    rw [criticalP2SampleMeasure_def, heval, Measure.infinitePi_map_eval, Measure.map_id]⟩

/-- `criticalP2Process 1` belongs to $L^2(\mathrm{criticalP2SampleMeasure})$. -/
theorem memLp_criticalP2Process : MemLp (criticalP2Process 1) 2 criticalP2SampleMeasure :=
  (identDistrib_criticalP2Process_id 1).symm.memLp_snd memLp_id_criticalP2Measure

/-- `criticalP2Process 1` has mean zero under `criticalP2SampleMeasure`. -/
theorem integral_criticalP2Process : criticalP2SampleMeasure[criticalP2Process 1] = 0 := by
  rw [(identDistrib_criticalP2Process_id 1).integral_eq]; exact integral_id_criticalP2Measure

/-- `criticalP2Process 1` has exact variance $e^{-1} + 2$ under `criticalP2SampleMeasure`. -/
theorem variance_criticalP2Process :
    Var[criticalP2Process 1; criticalP2SampleMeasure] = Real.exp (-1) + 2 := by
  rw [(identDistrib_criticalP2Process_id 1).variance_eq]; exact variance_id_criticalP2Measure

/-- `criticalP2Process 1` has strictly positive variance under `criticalP2SampleMeasure`. -/
theorem variance_criticalP2Process_pos :
    0 < Var[criticalP2Process 1; criticalP2SampleMeasure] := by
  rw [variance_criticalP2Process]; positivity

private lemma measurableSet_frequently_gt (b : ℕ → ℝ) :
    MeasurableSet {ω : ℕ → ℝ | ∃ᶠ t : ℕ in atTop, b t < |criticalP2Process t ω|} := by
  let E : ℕ → Set (ℕ → ℝ) := fun t ↦ {ω | b t < |criticalP2Process t ω|}
  have heq : {ω : ℕ → ℝ | ∃ᶠ t : ℕ in atTop, b t < |criticalP2Process t ω|} = limsup E atTop := by
    ext ω; simpa only [Set.mem_ofPred_eq, E] using (mem_limsup_iff_frequently_mem (s := E)).symm
  rw [heq, limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    (isOpen_lt continuous_const continuous_abs).measurableSet.preimage (measurable_pi_apply k)

/-- Probability-one iterated-logarithm exceedance: under `criticalP2SampleMeasure`, the event
$\{|X_t| > \sqrt{t / \log\log t}\text{ i.o.}\}$ has probability $1$. -/
theorem measure_frequently_gt_lilEnvelopeScale_criticalP2 :
    criticalP2SampleMeasure
      {ω | ∃ᶠ t : ℕ in atTop, lilEnvelopeScale t < |criticalP2Process t ω|} = 1 := by
  let E : ℕ → Set (ℕ → ℝ) := fun t ↦ {ω | lilEnvelopeScale t < |criticalP2Process t ω|}
  have hopen : ∀ c : ℝ, MeasurableSet {x : ℝ | c < |x|} := fun _ ↦
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hE_meas : ∀ t : ℕ, MeasurableSet (E t) := fun t ↦
    (hopen _).preimage (measurable_pi_apply t)
  have hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) criticalP2SampleMeasure) := fun i j hij ↦
    (indepFun_iff_indepSet_preimage (measurable_pi_apply i) (measurable_pi_apply j)).mp
      (iIndepFun_all_criticalP2Process.indepFun hij) _ _ (hopen _) (hopen _)
  have hdiv : ¬ Summable (fun t : ℕ ↦ criticalP2SampleMeasure.real (E t)) := by
    have hb_ge := tendsto_lilEnvelopeScale_atTop.eventually_ge_atTop (Real.exp (Real.exp 1))
    have hll_ge := tendsto_log_log_natCast_atTop.eventually_ge_atTop 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and (hb_ge.and hll_ge))
    intro hsum
    have hlower :
        Summable (fun t : ℕ ↦ 1 / (((t + N : ℕ) : ℝ) * Real.log ((t + N : ℕ) : ℝ) *
          Real.log (Real.log ((t + N : ℕ) : ℝ)))) := by
      refine Summable.of_nonneg_of_le (fun t ↦ ?_) (fun t ↦ ?_)
        ((_root_.summable_nat_add_iff N).mpr hsum)
      · rcases hN (t + N) (Nat.le_add_left N t) with ⟨ht3, _, _⟩
        have := zero_lt_one.trans (one_lt_log_natCast_of_three_le ht3)
        have := log_log_natCast_pos_of_three_le ht3
        positivity
      · set m : ℕ := t + N
        rcases hN m (Nat.le_add_left N t) with ⟨hm3, hbm, hllm⟩
        have hm_pos : 0 < (m : ℝ) := by positivity
        have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := log_log_natCast_pos_of_three_le hm3
        have heq_meas : criticalP2SampleMeasure (E m) =
            criticalP2Measure {x : ℝ | lilEnvelopeScale m < |x|} :=
          (identDistrib_criticalP2Process_id m).measure_mem_eq (hopen _)
        rw [measureReal_def, heq_meas, ← measureReal_def, criticalP2Measure_real_abs_gt hbm]
        have hb_pos : 0 < lilEnvelopeScale m := (Real.exp_pos _).trans_le hbm
        have hb_gt1 : 1 < lilEnvelopeScale m :=
          (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le hbm
        have hb_sq : (lilEnvelopeScale m) ^ 2 = (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
          rw [lilEnvelopeScale_def, Real.sq_sqrt (div_nonneg hm_pos.le hll_pos.le)]
        have hb_le_m : lilEnvelopeScale m ≤ (m : ℝ) :=
          (by nlinarith : lilEnvelopeScale m ≤ (lilEnvelopeScale m) ^ 2).trans
            (hb_sq ▸ div_le_self hm_pos.le hllm)
        have hlog_b_pos : 0 < Real.log (lilEnvelopeScale m) := Real.log_pos hb_gt1
        have hlog_b_le : Real.log (lilEnvelopeScale m) ≤ Real.log (m : ℝ) :=
          Real.log_le_log hb_pos hb_le_m
        have hll_b_pos : 0 < Real.log (Real.log (lilEnvelopeScale m)) :=
          zero_lt_one.trans_le (log_log_ge_one_of_cutoff_le hbm)
        have hll_b_le :
            Real.log (Real.log (lilEnvelopeScale m)) ≤ Real.log (Real.log (m : ℝ)) :=
          Real.log_le_log hlog_b_pos hlog_b_le
        have hdenom_pos : 0 < (lilEnvelopeScale m) ^ 2 * Real.log (lilEnvelopeScale m) *
            (Real.log (Real.log (lilEnvelopeScale m))) ^ 2 := by positivity
        have hdenom_le :
            (lilEnvelopeScale m) ^ 2 * Real.log (lilEnvelopeScale m) *
                (Real.log (Real.log (lilEnvelopeScale m))) ^ 2 ≤
              (m : ℝ) * Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) := by
          calc
            (lilEnvelopeScale m) ^ 2 * Real.log (lilEnvelopeScale m) *
                (Real.log (Real.log (lilEnvelopeScale m))) ^ 2
                = ((m : ℝ) / Real.log (Real.log (m : ℝ))) * Real.log (lilEnvelopeScale m) *
                    (Real.log (Real.log (lilEnvelopeScale m))) ^ 2 := by rw [hb_sq]
            _ ≤ ((m : ℝ) / Real.log (Real.log (m : ℝ))) * Real.log (m : ℝ) *
                  (Real.log (Real.log (m : ℝ))) ^ 2 := by gcongr
            _ = (m : ℝ) * Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) := by
                  field_simp [hll_pos.ne']
        rw [← one_div]
        exact one_div_le_one_div_of_le hdenom_pos hdenom_le
    exact not_summable_inv_mul_log_mul_log_log ((_root_.summable_nat_add_iff N).mp hlower)
  have hbc := measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hIndep hdiv
  have hset : limsup E atTop =
      {ω | ∃ᶠ t : ℕ in atTop, lilEnvelopeScale t < |criticalP2Process t ω|} := by
    ext ω; simpa only [Set.mem_ofPred_eq, E] using (mem_limsup_iff_frequently_mem (s := E))
  rwa [hset] at hbc

/-- Almost-sure iterated-logarithm exceedance: for `criticalP2SampleMeasure`-a.e. $\omega$,
$|X_t(\omega)| > \sqrt{t / \log\log t}$ infinitely often. -/
theorem ae_frequently_gt_lilEnvelopeScale_criticalP2 :
    ∀ᵐ ω ∂criticalP2SampleMeasure,
      ∃ᶠ t : ℕ in atTop, lilEnvelopeScale t < |criticalP2Process t ω| := by
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (measurableSet_frequently_gt lilEnvelopeScale)).mpr
    measure_frequently_gt_lilEnvelopeScale_criticalP2

/-- Almost-sure exceedance for every deterministic sequence `B =o[atTop] lilEnvelopeScale`:
$|X_t(\omega)| > B_t$ infinitely often almost surely. -/
theorem ae_frequently_gt_of_isLittleO_criticalP2 {B : ℕ → ℝ}
    (hB : B =o[atTop] lilEnvelopeScale) :
    ∀ᵐ ω ∂criticalP2SampleMeasure, ∃ᶠ t : ℕ in atTop, B t < |criticalP2Process t ω| := by
  have hle : ∀ᶠ t : ℕ in atTop, B t ≤ lilEnvelopeScale t := by
    filter_upwards [hB.bound zero_lt_one] with t ht
    simp only [Real.norm_eq_abs, one_mul] at ht
    have hnn : 0 ≤ lilEnvelopeScale t := by rw [lilEnvelopeScale_def]; exact Real.sqrt_nonneg _
    rw [abs_of_nonneg (a := lilEnvelopeScale t) hnn] at ht
    exact (le_abs_self (B t)).trans ht
  filter_upwards [ae_frequently_gt_lilEnvelopeScale_criticalP2] with ω hω
  exact (hω.and_eventually hle).mono fun t ⟨ht1, ht2⟩ ↦ ht2.trans_lt ht1

/-- Probability-one exceedance for every deterministic sequence `B =o[atTop] lilEnvelopeScale`:
$\mathbb{P}(|X_t| > B_t\text{ i.o.}) = 1$. -/
theorem measure_frequently_gt_of_isLittleO_criticalP2 {B : ℕ → ℝ}
    (hB : B =o[atTop] lilEnvelopeScale) :
    criticalP2SampleMeasure {ω | ∃ᶠ t : ℕ in atTop, B t < |criticalP2Process t ω|} = 1 :=
  (prob_compl_eq_zero_iff (measurableSet_frequently_gt B)).mp
    (ae_iff.mp (ae_frequently_gt_of_isLittleO_criticalP2 hB))

/-- Almost-sure failure of the sample-envelope event $\mathcal{E}_B$ for every deterministic
sequence `B =o[atTop] lilEnvelopeScale`. -/
theorem ae_notMem_envelopeEvent_of_isLittleO_criticalP2 {B : ℕ → ℝ}
    (hB : B =o[atTop] lilEnvelopeScale) :
    ∀ᵐ ω ∂criticalP2SampleMeasure, ω ∉ envelopeEvent B criticalP2Process := by
  filter_upwards [ae_frequently_gt_of_isLittleO_criticalP2 hB] with ω hfreq hmem
  rcases mem_envelopeEvent_iff.mp hmem with ⟨T, hT⟩
  refine hfreq ?_
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  exact not_lt_of_ge (hT t ((le_max_left T 1).trans ht) t ((le_max_right T 1).trans ht) le_rfl)

/-- Zero-probability of the sample-envelope event $\mathcal{E}_B$ for every deterministic
sequence `B =o[atTop] lilEnvelopeScale`: $\mathbb{P}(\mathcal{E}_B) = 0$. -/
theorem measure_envelopeEvent_eq_zero_of_isLittleO_criticalP2 {B : ℕ → ℝ}
    (hB : B =o[atTop] lilEnvelopeScale) :
    criticalP2SampleMeasure (envelopeEvent B criticalP2Process) = 0 := by
  have h := ae_iff.mp (ae_notMem_envelopeEvent_of_isLittleO_criticalP2 hB)
  have hset : {ω | ¬ ω ∉ envelopeEvent B criticalP2Process} =
      envelopeEvent B criticalP2Process := by ext ω; exact not_not
  rwa [hset] at h

/-- Existence of an i.i.d. mean-zero sequence with finite positive variance that exceeds
$b_t = \sqrt{t / \log\log t}$ infinitely often with probability $1$, and hence causes the sample
envelope event $\mathcal{E}_B$ to fail with probability $1$ for every deterministic sequence
$B_t = o(\sqrt{t / \log\log t})$. -/
theorem exists_p2_no_small_envelope :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun (fun i : ℕ ↦ X (i + 1)) P ∧
      (∀ i : ℕ, IdentDistrib (X (i + 1)) (X 1) P P) ∧
      MemLp (X 1) 2 P ∧
      P[X 1] = 0 ∧
      0 < Var[X 1; P] ∧
      (∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop, lilEnvelopeScale t < |X t ω|) ∧
      P {ω | ∃ᶠ t : ℕ in atTop, lilEnvelopeScale t < |X t ω|} = 1 ∧
      ∀ B : ℕ → ℝ, B =o[atTop] lilEnvelopeScale →
        (∀ᵐ ω ∂P, ∃ᶠ t : ℕ in atTop, B t < |X t ω|) ∧
        P {ω | ∃ᶠ t : ℕ in atTop, B t < |X t ω|} = 1 ∧
        (∀ᵐ ω ∂P, ω ∉ envelopeEvent B X) ∧
        P (envelopeEvent B X) = 0 :=
  ⟨ℕ → ℝ, inferInstance, criticalP2SampleMeasure, inferInstance, criticalP2Process,
    iIndepFun_criticalP2Process, identDistrib_criticalP2Process, memLp_criticalP2Process,
    integral_criticalP2Process, variance_criticalP2Process_pos,
    ae_frequently_gt_lilEnvelopeScale_criticalP2,
    measure_frequently_gt_lilEnvelopeScale_criticalP2,
    fun _ hB ↦ ⟨ae_frequently_gt_of_isLittleO_criticalP2 hB,
      measure_frequently_gt_of_isLittleO_criticalP2 hB,
      ae_notMem_envelopeEvent_of_isLittleO_criticalP2 hB,
      measure_envelopeEvent_eq_zero_of_isLittleO_criticalP2 hB⟩⟩

end CriticalP2Counterexample

end Papers.arxiv_2602_05259
