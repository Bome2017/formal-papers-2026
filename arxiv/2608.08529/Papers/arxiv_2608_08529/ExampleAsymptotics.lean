module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.Examples
public import Papers.arxiv_2608_08529.LowerDeviation
public import Papers.arxiv_2608_08529.UpperDeviation
public import Papers.arxiv_2608_08529.VarianceBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Deviations and `L²`-Convergence for Power-Law and Exponential BRGGs

This module connects the Section 2 illustrative edge-weight families (`IsPowerLawTail` and
`IsExponentialTail`) from `Examples.lean` directly to the main BRGG deviation theorems (`Theorem 1`
in `LowerDeviation.lean` and `UpperDeviation.lean`) and the variance theorem (`Theorem 2` in
`VarianceBounds.lean`), proving all four asymptotic claims of Section 2 of Ghurumuruhan Ganesan,
*Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`):

* `Papers.arxiv_2608_08529.powerLaw_whp_deviation` (`\eqref{tau_n_power_law}`): high-probability
  connectivity and `Θ((n r_n^2 p_n)^(1/s))` scaling of `τ_n / n` and `𝔼[τ_n] / n` under
  `IsPowerLawTail` (`s > 2`).
* `Papers.arxiv_2608_08529.exponential_whp_deviation` (`\eqref{tau_n_exponential}`):
  high-probability connectivity and `Θ((log (n r_n^2 p_n))^(1/α))` scaling of `τ_n / n` and
  `𝔼[τ_n] / n` under `IsExponentialTail` (`α > 0`).
* `Papers.arxiv_2608_08529.powerLaw_l2_convergence` (`\eqref{l2_conv_power}`): variance-ratio
  upper bound and `L²`-convergence `τ_n / 𝔼[τ_n] → 1` for `IsPowerLawTail` (`s > 3`) with
  `r_n = n^(-θ)`, `p_n = n^(-β)`.
* `Papers.arxiv_2608_08529.exponential_l2_convergence` (`\eqref{l2_conv_expo}`): variance-ratio
  upper bound and `L²`-convergence `τ_n / 𝔼[τ_n] → 1` for `IsExponentialTail` with
  `r_n = n^(-θ)`, `p_n = n^(-β)`, `(1/2)(1/2 - β) < θ < 1/2 - β`, and `ζ > 1 / α`.

## Source correspondence

* Section 2 power-law and exponential examples following Theorem 1
  (`\eqref{tau_n_power_law}`, `\eqref{tau_n_exponential}`, `max_wt_mst15.tex:233-246`):
  `powerLaw_whp_deviation`, `exponential_whp_deviation`.
* Section 2 power-law and exponential `L²`-convergence examples following Theorem 2
  (`\eqref{l2_conv_power}`, `\eqref{tau_expo_est}`, `\eqref{l2_conv_expo}`,
  `max_wt_mst15.tex:665-692`): `powerLaw_l2_convergence`, `exponential_l2_convergence`.

## Formalization Notes

* Remark clarification on `max_wt_mst15.tex:675,691`: the prose mentions the stronger sparsity
  condition `2 * θ + 2 * β < 1` (`n r_n^2 p_n^2 ≥ M log n`), whereas Theorem 2 only uses
  `2 * θ + β < 1` (`n r_n^2 p_n ≥ M log n`); both `L²`-convergence theorems hold under the
  weaker hypothesis (`2 * θ + β < 1` here, and `(1/2)(1/2 - β) < θ < 1/2 - β` implies
  `2 * θ + 2 * β < 1` as well). In `\eqref{l2_conv_expo}` (`max_wt_mst15.tex:680-683`), "large
  enough `ζ > 0`" is formalized sharply as `ζ > 1 / α` (the printed intermediate bound
  `exp(-D₁ (log n)^2)` assumes `ζ * α ≥ 2`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2608_08529

section Helpers

private lemma integral_div_mean_sub_one_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f P) (hmean : ∫ ω, f ω ∂P ≠ 0) :
    ∫ ω, (f ω / (∫ ω', f ω' ∂P) - 1) ^ 2 ∂P = Var[f; P] / (∫ ω', f ω' ∂P) ^ 2 := by
  let m : ℝ := ∫ ω', f ω' ∂P
  have hrew : (fun ω ↦ (f ω / m - 1) ^ 2) = fun ω ↦ (m ^ 2)⁻¹ * (f ω - m) ^ 2 := by
    ext ω
    have h1 : f ω / m - 1 = (f ω - m) * m⁻¹ := by
      rw [sub_mul, div_eq_mul_inv, mul_inv_cancel₀ hmean]
    rw [h1, mul_pow, inv_pow, mul_comm]
  rw [hrew, integral_const_mul, ← ProbabilityTheory.variance_eq_integral hf, inv_mul_eq_div]

private lemma measurableSet_connected_and_le (n : ℕ) (r c : ℝ) :
    MeasurableSet {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
      maxTreeWeight r ω ≤ c} := by
  have hconn : MeasurableSet {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected} :=
    ((measurable_brggGraph n r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (t := {G : SimpleGraph (Fin n) | G.Connected}) trivial
  exact hconn.inter (measurableSet_le (measurable_maxTreeWeight n r) measurable_const)

private lemma measurableSet_connected_and_ge (n : ℕ) (r c : ℝ) :
    MeasurableSet {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
      c ≤ maxTreeWeight r ω} := by
  have hconn : MeasurableSet {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected} :=
    ((measurable_brggGraph n r).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (t := {G : SimpleGraph (Fin n) | G.Connected}) trivial
  exact hconn.inter (measurableSet_le measurable_const (measurable_maxTreeWeight n r))

private lemma tendsto_log_div_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [pow_one, one_mul, add_zero] using h
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (x ^ a) / x ^ a) atTop (𝓝 0) :=
    h1.comp (tendsto_rpow_atTop ha)
  have h3 := h2.const_mul a⁻¹
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_rpow hx]
  field_simp [ha.ne']

private lemma eventually_mul_log_le_rpow_nat {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ a := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 0) :=
    (tendsto_log_div_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  let ε : ℝ := (max C 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  filter_upwards [hlim.eventually (eventually_lt_nhds hε), eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hna : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
  have hdiv : Real.log (n : ℝ) / (n : ℝ) ^ a ≤ (max C 1)⁻¹ := hn.le
  have h1 : Real.log (n : ℝ) ≤ (max C 1)⁻¹ * (n : ℝ) ^ a := (div_le_iff₀ hna).mp hdiv
  have h2 : max C 1 * Real.log (n : ℝ) ≤ (n : ℝ) ^ a := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ max C 1)
    have hmax_ne : max C 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'
    rwa [← mul_assoc, mul_inv_cancel₀ hmax_ne, one_mul] at hmul
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) hlog_nn).trans h2

private lemma eventually_rpow_exp_neg_rpow_le {c k a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ a) ≤ 1 := by
  let C : ℝ := max (k / c) 0
  filter_upwards [eventually_mul_log_le_rpow_nat ha C, eventually_ge_atTop 1] with n hlog hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hC : k / c ≤ C := le_max_left _ _
  have hkc : k * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ a := by
    have h1 : (k / c) * Real.log (n : ℝ) ≤ C * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC hlog_nn
    have h2 : k * Real.log (n : ℝ) ≤ c * (C * Real.log (n : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [← mul_assoc, mul_div_cancel₀ k hc.ne'] at h3
    exact h2.trans (mul_le_mul_of_nonneg_left hlog hc.le)
  have hpow : (n : ℝ) ^ k ≤ Real.exp (c * (n : ℝ) ^ a) := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) k]
    exact Real.exp_le_exp.mpr hkc
  calc
    (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ a)
      ≤ Real.exp (c * (n : ℝ) ^ a) * Real.exp (-c * (n : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

private lemma half_log_le_log_mul {γ u : ℝ} (hγ : 0 < γ) (hu : γ⁻¹ ^ 2 ≤ u) :
    (1 / 2 : ℝ) * Real.log u ≤ Real.log (γ * u) := by
  have hγu_pos : 0 < γ⁻¹ ^ 2 := by positivity
  have hu_pos : 0 < u := hγu_pos.trans_le hu
  have hsqrt : γ⁻¹ ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (inv_pos.mpr hγ).le]
    exact Real.sqrt_le_sqrt hu
  have h1 : 1 ≤ γ * Real.sqrt u := by
    have := mul_le_mul_of_nonneg_left hsqrt hγ.le
    rwa [mul_inv_cancel₀ hγ.ne'] at this
  have hsqrt_le : u ^ (1 / 2 : ℝ) ≤ γ * u := by
    rw [← Real.sqrt_eq_rpow]
    calc
      Real.sqrt u = 1 * Real.sqrt u := (one_mul _).symm
      _ ≤ (γ * Real.sqrt u) * Real.sqrt u := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg u)
      _ = γ * (Real.sqrt u * Real.sqrt u) := by ring
      _ = γ * u := by rw [Real.mul_self_sqrt hu_pos.le]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hu_pos _) hsqrt_le
  rwa [Real.log_rpow hu_pos] at hlog

private lemma tendsto_prob_one_of_two_events {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n))
    {A B E : ∀ n, Set (Ω n)}
    (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hsub : ∀ᶠ n in atTop, A n ∩ B n ⊆ E n)
    {a b : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 1 - a n ≤ (P n).real (A n))
    (hb : ∀ᶠ n in atTop, 1 - b n ≤ (P n).real (B n))
    (ha0 : Tendsto a atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n ↦ 1 - (a n + b n)) atTop (𝓝 1) := by
    simpa only [add_zero, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (ha0.add hb0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ have := hP n; measureReal_le_one)
  filter_upwards [hsub, ha, hb] with n hn hna hnb
  have := hP n
  have hAc : (P n).real (A n)ᶜ ≤ a n := by
    have := probReal_compl_eq_one_sub (hAm n) (μ := P n)
    linarith
  have hBc : (P n).real (B n)ᶜ ≤ b n := by
    have := probReal_compl_eq_one_sub (hBm n) (μ := P n)
    linarith
  have hmAB : MeasurableSet (A n ∩ B n) := (hAm n).inter (hBm n)
  have hcomp_eq : (A n ∩ B n)ᶜ = (A n)ᶜ ∪ (B n)ᶜ := Set.compl_inter (A n) (B n)
  have hcomp_le : (P n).real (A n ∩ B n)ᶜ ≤ a n + b n := by
    rw [hcomp_eq]
    exact (measureReal_union_le _ _).trans (add_le_add hAc hBc)
  have hAB : 1 - (a n + b n) ≤ (P n).real (A n ∩ B n) := by
    have := probReal_compl_eq_one_sub hmAB (μ := P n)
    linarith
  exact hAB.trans (measureReal_mono hn (measure_ne_top (P n) _))

private lemma tendsto_rpow_log_div_rpow_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (Real.log x) ^ b / x ^ a) atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil b + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hb_le_k : b ≤ (k : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast Nat.le_succ _)
  have hb_le_kk : b ≤ ((k * k : ℕ) : ℝ) := by
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hkk : k ≤ k * k := Nat.le_mul_self k
    exact hb_le_k.trans (by exact_mod_cast hkk)
  let c : ℝ := a / (k : ℝ)
  have hc : 0 < c := div_pos ha hk_pos
  have h1 : Tendsto (fun u : ℝ ↦ Real.log u ^ k / u) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    simpa only [one_mul, add_zero] using h
  have h2 : Tendsto (fun x : ℝ ↦ Real.log (x ^ c) ^ k / x ^ c) atTop (𝓝 0) :=
    h1.comp (tendsto_rpow_atTop hc)
  have h3 : Tendsto (fun x : ℝ ↦ (Real.log (x ^ c) ^ k / x ^ c) ^ k) atTop (𝓝 0) := by
    simpa only [zero_pow (by positivity : k ≠ 0)] using h2.pow k
  have h4 : Tendsto (fun x : ℝ ↦ (c ^ k) ^ k * (Real.log x ^ (k * k) / x ^ a)) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← Real.rpow_natCast (x ^ c) k, ← Real.rpow_mul hx.le]
    have hca : c * (k : ℝ) = a := div_mul_cancel₀ a hk_pos.ne'
    rw [hca, mul_div_assoc]
  have h5 : Tendsto (fun x : ℝ ↦ Real.log x ^ (k * k) / x ^ a) atTop (𝓝 0) := by
    have hck_ne : (c ^ k) ^ k ≠ 0 := by positivity
    have hmul := h4.const_mul ((c ^ k) ^ k)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards with x
    simp [hck_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5 ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _) (Real.rpow_nonneg hx0.le _)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx0]
      exact hx
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le a)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hb_le_kk

private lemma nrp_rpow_eq {n : ℕ} (hn : 0 < (n : ℝ)) (θ β : ℝ) :
    (n : ℝ) * ((n : ℝ) ^ (-θ)) ^ 2 * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - 2 * θ - β) := by
  calc
    (n : ℝ) * ((n : ℝ) ^ (-θ)) ^ 2 * (n : ℝ) ^ (-β)
      = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 * θ) * (n : ℝ) ^ (-β) := by
          rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, Nat.cast_ofNat]
          ring_nf
    _ = (n : ℝ) ^ (1 - 2 * θ - β) := by
          rw [← Real.rpow_add hn, ← Real.rpow_add hn]
          ring_nf

end Helpers

/-! ### 1. Power-Law Asymptotic Deviations and `L²`-Convergence -/

section PowerLawAsymptotics

/-- High-probability connectivity and `Θ((n r_n^2 p_n)^(1/s))` deviation and expectation bounds
for power-law edge weights (`\eqref{tau_n_power_law}`, `max_wt_mst15.tex:235-239`). -/
theorem powerLaw_whp_deviation {ε₁ ε₂ A₁ A₂ x₀ s : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 2 < s)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hpow : IsPowerLawTail μW A₁ A₂ x₀ s) :
    ∃ M₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∀ (r p : ℕ → ℝ) (M : ℝ), M₀ < M →
        (∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n < 1 ∧ 0 < p n ∧ p n ≤ 1 ∧
          M * Real.log (n : ℝ) ≤ (n : ℝ) * (r n) ^ 2 * (p n)) →
        (∀ᶠ n : ℕ in atTop,
          δ₁ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) ≤
            ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ∧
          ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ≤
            δ₂ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) ∧
        Tendsto (fun n : ℕ ↦ (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) ≤
              maxTreeWeight (r n) ω / (n : ℝ) ∧
            maxTreeWeight (r n) ω / (n : ℝ) ≤
              δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)})
          atTop (𝓝 1) := by
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hreg : IsTailRegular μW (A₂ / A₁) x₀ s := hpow.isTailRegular
  have hint : Integrable id μW := hreg.integrable_id hpos hs
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, hlow⟩ := thm_mst_max_lower hε₁ hε₂
  obtain ⟨γ₂, hγ₂, γ₃, hγ₃, hup⟩ := thm_mst_max_upper hε₁ hε₂ hs hpos hreg
  obtain ⟨B₁, hB₁, B₂, hB₂, Z₀, _, hquant⟩ := hpow.weightQuantile_bounds
  let δ₁ : ℝ := γ₁ * B₁ * γ₁ ^ (1 / s)
  let δ₂ : ℝ := γ₂ * B₂
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  let M₀ : ℝ := max γ₀ (max γ₂ (max Z₀ (Z₀ / γ₁) / Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM₀ : 0 < M₀ := lt_of_lt_of_le hγ₀ (le_max_left _ _)
  refine ⟨M₀, hM₀, δ₁, hδ₁, δ₂, hδ₂, ?_⟩
  intro r p M hM hseq
  have hM_γ₀ : γ₀ < M := (le_max_left _ _).trans_lt hM
  have hM_γ₂ : γ₂ < M := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hM
  have hM_Z : max Z₀ (Z₀ / γ₁) / Real.log 2 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM.le
  have hM_pos : 0 < M := hM₀.trans hM
  have hev : ∀ᶠ n : ℕ in atTop,
      (δ₁ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) ≤
        ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ∧
      ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ≤
        δ₂ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) ∧
      (1 - Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
        (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
              maxTreeWeight (r n) ω} ∧
       1 - ((n : ℝ) ^ 2 * (r n) ^ 2 * (p n)) ^ (-γ₃) ≤
        (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            maxTreeWeight (r n) ω ≤
              γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))} ∧
       {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
              maxTreeWeight (r n) ω} ∩
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            maxTreeWeight (r n) ω ≤
              γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))} ⊆
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) ≤
              maxTreeWeight (r n) ω / (n : ℝ) ∧
            maxTreeWeight (r n) ω / (n : ℝ) ≤
              δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)}) := by
    filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, hr1, hp0, hp1, hnrp⟩ hn2
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
    have hZ_max : max Z₀ (Z₀ / γ₁) ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by
      have h1 : max Z₀ (Z₀ / γ₁) = (max Z₀ (Z₀ / γ₁) / Real.log 2) * Real.log 2 := by
        field_simp [hlog2.ne']
      exact h1.trans_le ((mul_le_mul hM_Z hlog_ge hlog2.le hM_pos.le).trans hnrp)
    have hu_ge_Z₀ : Z₀ ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_left _ _).trans hZ_max
    have hγu_ge_Z₀ : Z₀ ≤ γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) := by
      have h1 : Z₀ / γ₁ ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_right _ _).trans hZ_max
      have h2 := (div_le_iff₀ hγ₁).mp h1
      linarith [show γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) = γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) by
        ring]
    have hq_lo : δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) ≤
        γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by
      have hqb := (hquant _ hγu_ge_Z₀).1
      have hnrp_nn : 0 ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by positivity
      have hmul_eq : (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) =
          γ₁ ^ (1 / s) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) := by
        rw [show γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) = γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) by ring,
          Real.mul_rpow hγ₁.le hnrp_nn]
      rw [hmul_eq] at hqb
      calc
        δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)
          = γ₁ * (B₁ * (γ₁ ^ (1 / s) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s))) := by
            dsimp [δ₁]; ring
        _ ≤ γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) :=
            mul_le_mul_of_nonneg_left hqb hγ₁.le
    have hq_hi : γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) ≤
        δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) := by
      have hqb := (hquant _ hu_ge_Z₀).2
      calc
        γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))
          ≤ γ₂ * (B₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) :=
            mul_le_mul_of_nonneg_left hqb hγ₂.le
        _ = δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) := by dsimp [δ₂]; ring
    obtain ⟨hlow_dev, _, hlow_int⟩ := hlow hn2 hX hpos hr0 hr1 hp0 hp1 hM_γ₀ hnrp
    obtain ⟨hup_dev, hup_int⟩ := hup hn2 hX hr0 hr1 hp0 hp1 hM_γ₂ hnrp
    have hlow_e := hlow_int hint
    refine ⟨⟨?_, ?_⟩, hlow_dev, hup_dev, ?_⟩
    · calc
        δ₁ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)
          = (n : ℝ) * (δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) := by ring
        _ ≤ (n : ℝ) * (γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) :=
            mul_le_mul_of_nonneg_left hq_lo hn_pos.le
        _ = γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by ring
        _ ≤ ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) := hlow_e
    · calc
        ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW)
          ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) := hup_int
        _ = (n : ℝ) * (γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))) := by ring
        _ ≤ (n : ℝ) * (δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) :=
            mul_le_mul_of_nonneg_left hq_hi hn_pos.le
        _ = δ₂ * (n : ℝ) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) := by ring
    · rintro ω ⟨⟨hconn, hlo⟩, ⟨_, hhi⟩⟩
      refine ⟨hconn, (le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩
      · calc
          δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) * (n : ℝ)
            = (n : ℝ) * (δ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) := by ring
          _ ≤ (n : ℝ) * (γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) :=
              mul_le_mul_of_nonneg_left hq_lo hn_pos.le
          _ = γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by ring
          _ ≤ maxTreeWeight (r n) ω := hlo
      · calc
          maxTreeWeight (r n) ω
            ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) := hhi
          _ = (n : ℝ) * (γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))) := by ring
          _ ≤ (n : ℝ) * (δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s)) :=
              mul_le_mul_of_nonneg_left hq_hi hn_pos.le
          _ = δ₂ * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 / s) * (n : ℝ) := by ring
  refine ⟨hev.mono fun _ h ↦ h.1, ?_⟩
  have hP_prob : ∀ n, IsProbabilityMeasure (brggMeasure n (p n) μX μW) := fun _ ↦ inferInstance
  have ha0 : Tendsto (fun n : ℕ ↦ Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(γ₁ * M))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (mul_pos hγ₁ hM_pos)).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨_, _, _, _, hnrp⟩ hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : γ₁ * M * Real.log (n : ℝ) ≤ γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) := by
      have := mul_le_mul_of_nonneg_left hnrp hγ₁.le
      linarith [show γ₁ * (M * Real.log (n : ℝ)) = γ₁ * M * Real.log (n : ℝ) by ring,
        show γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) = γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) by ring]
    calc
      Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))
        ≤ Real.exp (-(γ₁ * M) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(γ₁ * M)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hb0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 * (r n) ^ 2 * (p n)) ^ (-γ₃)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ ((M * Real.log 2) * (n : ℝ)) ^ (-γ₃)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (M * Real.log 2) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hM_pos hlog2) tendsto_natCast_atTop_atTop
      have h1 := (tendsto_rpow_neg_atTop hγ₃).comp hmul
      simpa only [Function.comp_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
    · filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, _, hp0, _, _⟩ hn2
      positivity
    · filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, _, hp0, _, hnrp⟩ hn2
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
      have hle : (M * Real.log 2) * (n : ℝ) ≤ (n : ℝ) ^ 2 * (r n) ^ 2 * (p n) := by
        have h1 : M * Real.log 2 ≤ (n : ℝ) * (r n) ^ 2 * (p n) :=
          (mul_le_mul_of_nonneg_left hlog_ge hM_pos.le).trans hnrp
        calc
          (M * Real.log 2) * (n : ℝ) ≤ ((n : ℝ) * (r n) ^ 2 * (p n)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (n : ℝ) ^ 2 * (r n) ^ 2 * (p n) := by ring
      have hbase_pos : 0 < (M * Real.log 2) * (n : ℝ) :=
        mul_pos (mul_pos hM_pos hlog2) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hbase_pos hle (neg_nonpos.mpr hγ₃.le)
  exact tendsto_prob_one_of_two_events hP_prob
    (fun n ↦ measurableSet_connected_and_ge n (r n) _)
    (fun n ↦ measurableSet_connected_and_le n (r n) _)
    (hev.mono fun _ h ↦ h.2.2.2) (hev.mono fun _ h ↦ h.2.1) (hev.mono fun _ h ↦ h.2.2.1)
    ha0 hb0

private lemma powerLaw_l2_ratio_at_n {n : ℕ} {μX : Measure Point2} {μW : Measure ℝ}
    [IsProbabilityMeasure μW] {r_n p_n L_n s s₁ γ A₂ B₂ δ₁ : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hs2 : 2 < s) (hA₂_pos : 0 < A₂) (hB₂ : 0 < B₂) (hδ₁ : 0 < δ₁)
    (hγ : 0 < γ) (h1s₁ : (1 / 3 : ℝ) ≤ 1 - 2 / s₁)
    (hr0 : 0 ≤ r_n) (hr1 : r_n ≤ 1) (hp0 : 0 ≤ p_n) (hp1 : p_n ≤ 1)
    (hL_1 : 1 ≤ L_n) (hu_1 : 1 ≤ (n : ℝ) * r_n ^ 2 * p_n)
    (hvar_n : Var[maxTreeWeight r_n; brggMeasure n p_n μX μW] ≤
      γ * (n : ℝ) *
        (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 *
            (L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
              (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁)) +
          (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) +
          (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2))
    (hccdf_L : ccdf μW L_n ≤ A₂ / L_n ^ s)
    (h4_le : (n : ℝ) ^ 4 / L_n ^ s ≤ L_n ^ 2)
    (h2_le : (n : ℝ) ^ 2 / L_n ^ (s / 3) ≤ L_n ^ 2)
    (hexp6 : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) ≤ 1)
    (hq_le : weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n) ≤
      B₂ * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s))
    (hmean : δ₁ * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s) ≤
      ∫ ω, maxTreeWeight r_n ω ∂(brggMeasure n p_n μX μW)) :
    let K_var : ℝ := γ * (1 + A₂ + A₂ ^ (1 / 3 : ℝ) + 1 + B₂ ^ 2)
    let P := brggMeasure n p_n μX μW
    let μτ := ∫ ω, maxTreeWeight r_n ω ∂P
    ∫ ω, (maxTreeWeight r_n ω / μτ - 1) ^ 2 ∂P ≤
      (K_var / δ₁ ^ 2 / (n : ℝ)) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 - 2 / s) * L_n ^ 2 := by
  intro K_var P μτ
  have hL_pos : 0 < L_n := zero_lt_one.trans_le hL_1
  have hu_pos : 0 < (n : ℝ) * r_n ^ 2 * p_n := zero_lt_one.trans_le hu_1
  have ht1 : (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n ≤ A₂ * L_n ^ 2 := by
    have hr2_le1 : r_n ^ 2 ≤ 1 := (sq_le_one_iff₀ hr0).mpr hr1
    have hrp1 : r_n ^ 2 * p_n ≤ 1 :=
      (mul_le_mul hr2_le1 hp1 hp0 zero_le_one).trans_eq (one_mul 1)
    calc
      (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n
        ≤ (n : ℝ) ^ 4 * 1 * (A₂ / L_n ^ s) := by
            refine mul_le_mul ?_ hccdf_L (ccdf_nonneg _ _) (by positivity)
            rw [show (n : ℝ) ^ 4 * r_n ^ 2 * p_n = (n : ℝ) ^ 4 * (r_n ^ 2 * p_n) by ring]
            exact mul_le_mul_of_nonneg_left hrp1 (by positivity)
      _ = A₂ * ((n : ℝ) ^ 4 / L_n ^ s) := by ring
      _ ≤ A₂ * L_n ^ 2 := mul_le_mul_of_nonneg_left h4_le hA₂_pos.le
  have ht2 : (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ A₂ ^ (1 / 3 : ℝ) * L_n ^ 2 := by
    have hc_pow : (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ (A₂ / L_n ^ s) ^ (1 / 3 : ℝ) := by
      have h_exp : (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ (ccdf μW L_n) ^ (1 / 3 : ℝ) := by
        rcases eq_or_lt_of_le (ccdf_nonneg μW L_n) with hc0 | hc_pos
        · rw [← hc0, Real.zero_rpow (by linarith), Real.zero_rpow (by positivity)]
        · exact Real.rpow_le_rpow_of_exponent_ge hc_pos (ccdf_le_one _ _) h1s₁
      exact h_exp.trans (Real.rpow_le_rpow (ccdf_nonneg _ _) hccdf_L (by positivity))
    have hLs3 : (L_n ^ s) ^ (1 / 3 : ℝ) = L_n ^ (s / 3) := by
      rw [← Real.rpow_mul hL_pos.le]; ring_nf
    have hrhs : (A₂ / L_n ^ s) ^ (1 / 3 : ℝ) = A₂ ^ (1 / 3 : ℝ) / L_n ^ (s / 3) := by
      rw [Real.div_rpow hA₂_pos.le (by positivity), hLs3]
    calc
      (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁)
        ≤ (n : ℝ) ^ 2 * (A₂ ^ (1 / 3 : ℝ) / L_n ^ (s / 3)) :=
          mul_le_mul_of_nonneg_left (hrhs ▸ hc_pow) (by positivity)
      _ = A₂ ^ (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / L_n ^ (s / 3)) := by ring
      _ ≤ A₂ ^ (1 / 3 : ℝ) * L_n ^ 2 :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
  have hu2_1 : 1 ≤ ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 := one_le_pow₀ hu_1
  have hL2_1 : 1 ≤ L_n ^ 2 := one_le_pow₀ hL_1
  have ht3 : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) ≤
      ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 :=
    hexp6.trans (hL2_1.trans (le_mul_of_one_le_left (zero_le_one.trans hL2_1) hu2_1))
  have ht4 : (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
      B₂ ^ 2 * (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) := by
    have hq_sq : (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
        B₂ ^ 2 * ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 / s) := by
      have h1 : (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
          (B₂ * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2 :=
        sq_le_sq' (by linarith [weightQuantile_nonneg μW ((n : ℝ) * r_n ^ 2 * p_n)]) hq_le
      have h2 : (B₂ * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2 =
          B₂ ^ 2 * ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 / s) := by
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) 2,
          ← Real.rpow_mul hu_pos.le]
        ring_nf
      exact h1.trans_eq h2
    have hpow_le : ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 / s) ≤ ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) * r_n ^ 2 * p_n) 2]
      have h2s : 2 / s ≤ (2 : ℝ) := by
        have : 2 / s ≤ 2 / 2 := div_le_div_of_nonneg_left zero_le_two (by norm_num) hs2.le
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hu_1 h2s
    have hu2_le : ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 / s) ≤
        ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 :=
      hpow_le.trans (le_mul_of_one_le_right (sq_nonneg _) hL2_1)
    exact hq_sq.trans (mul_le_mul_of_nonneg_left hu2_le (sq_nonneg _))
  have hcomb : ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 *
        (L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
          (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁)) +
      (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) +
      (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
      (1 + A₂ + A₂ ^ (1 / 3 : ℝ) + 1 + B₂ ^ 2) *
        (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) := by
    have hpar : L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
        (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤
        (1 + A₂ + A₂ ^ (1 / 3 : ℝ)) * L_n ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpar (sq_nonneg ((n : ℝ) * r_n ^ 2 * p_n))
    linarith only [hmul, ht3, ht4]
  have hvar_sim : Var[maxTreeWeight r_n; P] ≤
      K_var * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 := by
    have hmul_c := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ γ * (n : ℝ))
    refine hvar_n.trans (hmul_c.trans_eq ?_)
    dsimp [K_var]; ring
  have hmean_pos : 0 < μτ := by
    have : 0 < δ₁ * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s) := by positivity
    linarith
  have hmean_sq : (δ₁ * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2 ≤ μτ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmean 2
  rw [integral_div_mean_sub_one_sq (measurable_maxTreeWeight n r_n).aemeasurable hmean_pos.ne']
  have hdiv_le : Var[maxTreeWeight r_n; P] / μτ ^ 2 ≤
      (K_var * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) /
        (δ₁ * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2 :=
    div_le_div₀ (by positivity) hvar_sim (by positivity) hmean_sq
  refine hdiv_le.trans_eq ?_
  have hexp_eq : ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 /
      (((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2 =
      ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 - 2 / s) := by
    rw [← Real.rpow_natCast ((n : ℝ) * r_n ^ 2 * p_n) 2,
      ← Real.rpow_natCast (((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) 2,
      ← Real.rpow_mul hu_pos.le, ← Real.rpow_sub hu_pos]
    congr 1; ring
  calc
    (K_var * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) /
        (δ₁ * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2
      = (K_var / δ₁ ^ 2 / (n : ℝ)) *
          (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 /
            (((n : ℝ) * r_n ^ 2 * p_n) ^ (1 / s)) ^ 2) * L_n ^ 2 := by
          field_simp [hn_pos.ne', hδ₁.ne']
    _ = (K_var / δ₁ ^ 2 / (n : ℝ)) * ((n : ℝ) * r_n ^ 2 * p_n) ^ (2 - 2 / s) * L_n ^ 2 := by
          rw [hexp_eq]

/-- Variance-ratio bound (`\eqref{l2_conv_power}`) and `L²`-convergence `τ_n / 𝔼[τ_n] → 1` for
power-law edge weights (`IsPowerLawTail`, `s > 3`) with `r_n = n^(-θ)`, `p_n = n^(-β)`,
`2 * θ + β < 1`, and `(1 - 2θ - β)(2 - 2/s) + 2 max (4/(2+s)) (6/(6+s)) < 1`
(`max_wt_mst15.tex:667-676`). -/
theorem powerLaw_l2_convergence {ε₁ ε₂ A₁ A₂ x₀ s θ β : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) (hs : 3 < s)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hpow : IsPowerLawTail μW A₁ A₂ x₀ s)
    (hθ : 0 < θ) (hβ : 0 < β) (hsparse : 2 * θ + β < 1)
    (hcond : (1 - 2 * θ - β) * (2 - 2 / s) + 2 * max (4 / (2 + s)) (6 / (6 + s)) < 1) :
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-θ)
    let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
    let L : ℕ → ℝ := fun n ↦ (n : ℝ) ^ max (4 / (2 + s)) (6 / (6 + s))
    (∃ D₂ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P ≤
        (D₂ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (2 - 2 / s) * (L n) ^ 2) ∧
    Tendsto (fun n : ℕ ↦
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P) atTop (𝓝 0) := by
  intro r p L
  have hreg : IsTailRegular μW (A₂ / A₁) x₀ s := hpow.isTailRegular
  have hs2 : 2 < s := by linarith
  have ha : 0 < 1 - 2 * θ - β := by linarith
  obtain ⟨γ, hγ, hvar⟩ := thm_var_est hε₁ hε₂ hs hpos hreg
  obtain ⟨M₀, hM₀, δ₁, hδ₁, _, _, hdev⟩ := powerLaw_whp_deviation hε₁ hε₂ hs2 hX hpos hpow
  obtain ⟨_, _, B₂, hB₂, Z₀, _, hquant⟩ := hpow.weightQuantile_bounds
  let M : ℝ := max (γ + 1) (M₀ + 1)
  have hM_γ : γ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_M₀ : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let s₁ : ℝ := (3 + s) / 2
  have hs₁_lo : 2 < s₁ := by dsimp [s₁]; linarith
  have hs₁_3 : 3 < s₁ := by dsimp [s₁]; linarith
  have hs₁_hi : s₁ < s := by dsimp [s₁]; linarith
  have h1s₁ : (1 / 3 : ℝ) ≤ 1 - 2 / s₁ := by
    have : 2 / s₁ < 2 / 3 := div_lt_div_of_pos_left zero_lt_two (by linarith) hs₁_3
    linarith
  have hγ_exp : 0 < max (4 / (2 + s)) (6 / (6 + s)) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hL_atTop : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop hγ_exp).comp tendsto_natCast_atTop_atTop
  have hrp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ 2 * (p n)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * θ - β)) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (nrp_rpow_eq hnpos θ β).symm
  have hA₂_pos : 0 < A₂ := hpow.A₁_pos.trans_le hpow.A₁_le_A₂
  obtain ⟨_, hL_pow, htend_l2⟩ := powerLaw_l2_upper_and_tendsto hθ hβ hs hcond
  have hseq_rp : ∀ᶠ n : ℕ in atTop,
      0 < r n ∧ r n < 1 ∧ 0 < p n ∧ p n ≤ 1 ∧
        M * Real.log (n : ℝ) ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by
    filter_upwards [eventually_ge_atTop 2, eventually_mul_log_le_rpow_nat ha M] with n hn2 hlog
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hr_pos : 0 < r n := Real.rpow_pos_of_pos hnpos _
    have hr_lt1 : r n < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hθ)
    have hp_pos : 0 < p n := Real.rpow_pos_of_pos hnpos _
    have hp_le1 : p n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact ⟨hr_pos, hr_lt1, hp_pos, hp_le1, (nrp_rpow_eq hnpos θ β) ▸ hlog⟩
  have hmean_lo := (hdev r p M hM_M₀ hseq_rp).1
  let K_var : ℝ := γ * (1 + A₂ + A₂ ^ (1 / 3 : ℝ) + 1 + B₂ ^ 2)
  let D₂ : ℝ := K_var / δ₁ ^ 2
  have hK_pos : 0 < K_var := by positivity
  have hD₂ : 0 < D₂ := by positivity
  have hbound : ∀ᶠ n : ℕ in atTop,
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P ≤
        (D₂ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (2 - 2 / s) * (L n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2, hseq_rp, hmean_lo,
      hL_atTop.eventually (eventually_ge_atTop (max x₀ 1)),
      hrp_atTop.eventually (eventually_ge_atTop (max Z₀ 1)),
      eventually_rpow_exp_neg_rpow_le (inv_pos.mpr hγ) (k := 6) ha] with
        n hn2 ⟨hr0, hr1, hp0, hp1, hnrp⟩ ⟨hmean, _⟩ hLx hZ1 hexp6
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hL_x₀ : x₀ ≤ L n := (le_max_left _ _).trans hLx
    have hL_1 : 1 ≤ L n := (le_max_right _ _).trans hLx
    have hL_pos : 0 < L n := zero_lt_one.trans_le hL_1
    have hu_Z₀ : Z₀ ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_left _ _).trans hZ1
    have hu_1 : 1 ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_right _ _).trans hZ1
    have hexp6' : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤ 1 := by
      have heq_nrp : (n : ℝ) * (r n) ^ 2 * (p n) = (n : ℝ) ^ (1 - 2 * θ - β) :=
        nrp_rpow_eq hn_pos θ β
      have harg : -γ⁻¹ * (n : ℝ) * (r n) ^ 2 * (p n) = -γ⁻¹ * (n : ℝ) ^ (1 - 2 * θ - β) := by
        rw [← heq_nrp]; ring
      rw [harg, ← Real.rpow_natCast (n : ℝ) 6, Nat.cast_ofNat]
      exact hexp6
    exact powerLaw_l2_ratio_at_n hn_pos hs2 hA₂_pos hB₂ hδ₁ hγ h1s₁
      hr0.le hr1.le hp0.le hp1 hL_1 hu_1
      (hvar hn2 hX hr0 hr1 hp0 hp1 hM_γ hnrp hL_pos hs₁_lo hs₁_hi)
      (hpow.ccdf_bounds hL_x₀).2 (hL_pow n).1 (hL_pow n).2 hexp6' (hquant _ hu_Z₀).2 hmean
  refine ⟨⟨D₂, hD₂, hbound⟩, ?_⟩
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      (D₂ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (2 - 2 / s) * (L n) ^ 2) atTop (𝓝 0) := by
    have h1 := htend_l2.const_mul D₂
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards with n
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

end PowerLawAsymptotics

/-! ### 2. Exponential-Decay Asymptotic Deviations and `L²`-Convergence -/

section ExponentialAsymptotics

/-- High-probability connectivity and `Θ((log (n r_n^2 p_n))^(1/α))` deviation and expectation
bounds for exponential-decay edge weights (`\eqref{tau_n_exponential}`,
`max_wt_mst15.tex:241-246`). -/
theorem exponential_whp_deviation {ε₁ ε₂ A₁ A₂ x₀ α : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hexp : IsExponentialTail μW A₁ A₂ x₀ α) :
    ∃ M₀ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ),
      ∀ (r p : ℕ → ℝ) (M : ℝ), M₀ < M →
        (∀ᶠ n : ℕ in atTop, 0 < r n ∧ r n < 1 ∧ 0 < p n ∧ p n ≤ 1 ∧
          M * Real.log (n : ℝ) ≤ (n : ℝ) * (r n) ^ 2 * (p n)) →
        (∀ᶠ n : ℕ in atTop,
          δ₁ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
            ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ∧
          ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ≤
            δ₂ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) ∧
        Tendsto (fun n : ℕ ↦ (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
              maxTreeWeight (r n) ω / (n : ℝ) ∧
            maxTreeWeight (r n) ω / (n : ℝ) ≤
              δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)})
          atTop (𝓝 1) := by
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hα : 0 < α := hexp.α_pos
  obtain ⟨x₀', _, hreg⟩ := hexp.isTailRegular_general (by norm_num : (0 : ℝ) < 4)
  have hint : Integrable id μW := hreg.integrable_id hpos (by norm_num)
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, hlow⟩ := thm_mst_max_lower hε₁ hε₂
  obtain ⟨γ₂, hγ₂, γ₃, hγ₃, hup⟩ := thm_mst_max_upper hε₁ hε₂ (by norm_num) hpos hreg
  obtain ⟨B₁, hB₁, B₂, hB₂, Z₀, hZ₀_gt1, hquant⟩ := hexp.weightQuantile_bounds
  let δ₁ : ℝ := γ₁ * B₁ * (1 / 2 : ℝ) ^ (1 / α)
  let δ₂ : ℝ := γ₂ * B₂
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  let Z_req : ℝ := max Z₀ (max (Z₀ / γ₁) (γ₁⁻¹ ^ 2))
  let M₀ : ℝ := max γ₀ (max γ₂ (Z_req / Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM₀ : 0 < M₀ := lt_of_lt_of_le hγ₀ (le_max_left _ _)
  refine ⟨M₀, hM₀, δ₁, hδ₁, δ₂, hδ₂, ?_⟩
  intro r p M hM hseq
  have hM_γ₀ : γ₀ < M := (le_max_left _ _).trans_lt hM
  have hM_γ₂ : γ₂ < M := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hM
  have hM_Z : Z_req / Real.log 2 ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM.le
  have hM_pos : 0 < M := hM₀.trans hM
  have hev : ∀ᶠ n : ℕ in atTop,
      (δ₁ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
        ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ∧
      ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) ≤
        δ₂ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) ∧
      (1 - Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
        (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
              maxTreeWeight (r n) ω} ∧
       1 - ((n : ℝ) ^ 2 * (r n) ^ 2 * (p n)) ^ (-γ₃) ≤
        (brggMeasure n (p n) μX μW).real
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            maxTreeWeight (r n) ω ≤
              γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))} ∧
       {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤
              maxTreeWeight (r n) ω} ∩
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            maxTreeWeight (r n) ω ≤
              γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))} ⊆
          {ω : BRGGSample n | (brggGraph (r n) ω.1 ω.2.1).Connected ∧
            δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
              maxTreeWeight (r n) ω / (n : ℝ) ∧
            maxTreeWeight (r n) ω / (n : ℝ) ≤
              δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)}) := by
    filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, hr1, hp0, hp1, hnrp⟩ hn2
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
    have hZ_max : Z_req ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by
      have h1 : Z_req = (Z_req / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      exact h1.trans_le ((mul_le_mul hM_Z hlog_ge hlog2.le hM_pos.le).trans hnrp)
    have hu_ge_Z₀ : Z₀ ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_left _ _).trans hZ_max
    have hγu_ge_Z₀ : Z₀ ≤ γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) := by
      have h1 : Z₀ / γ₁ ≤ (n : ℝ) * (r n) ^ 2 * (p n) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hZ_max
      have h2 := (div_le_iff₀ hγ₁).mp h1
      linarith [show γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) = γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) by
        ring]
    have hu_sq : γ₁⁻¹ ^ 2 ≤ (n : ℝ) * (r n) ^ 2 * (p n) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hZ_max
    have hq_lo : δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
        γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by
      have hqb := (hquant _ hγu_ge_Z₀).1
      have hlog_u : 0 ≤ Real.log ((n : ℝ) * (r n) ^ 2 * (p n)) :=
        Real.log_nonneg (hZ₀_gt1.le.trans hu_ge_Z₀)
      have hhalf := half_log_le_log_mul hγ₁ hu_sq
      have hlog_eq : Real.log (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) =
          Real.log (γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n))) := by ring_nf
      rw [hlog_eq] at hqb
      have hrpow_le : (1 / 2 : ℝ) ^ (1 / α) *
            (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤
          (Real.log (γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)))) ^ (1 / α) := by
        rw [← Real.mul_rpow (by positivity) hlog_u]
        exact Real.rpow_le_rpow (by positivity) hhalf (by positivity)
      calc
        δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)
          = γ₁ * (B₁ * ((1 / 2 : ℝ) ^ (1 / α) *
              (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α))) := by dsimp [δ₁]; ring
        _ ≤ γ₁ * (B₁ * (Real.log (γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)))) ^ (1 / α)) := by gcongr
        _ ≤ γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) :=
            mul_le_mul_of_nonneg_left hqb hγ₁.le
    have hq_hi : γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) ≤
        δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) := by
      have hqb := (hquant _ hu_ge_Z₀).2
      calc
        γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))
          ≤ γ₂ * (B₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) :=
            mul_le_mul_of_nonneg_left hqb hγ₂.le
        _ = δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) := by dsimp [δ₂]; ring
    obtain ⟨hlow_dev, _, hlow_int⟩ := hlow hn2 hX hpos hr0 hr1 hp0 hp1 hM_γ₀ hnrp
    obtain ⟨hup_dev, hup_int⟩ := hup hn2 hX hr0 hr1 hp0 hp1 hM_γ₂ hnrp
    have hlow_e := hlow_int hint
    refine ⟨⟨?_, ?_⟩, hlow_dev, hup_dev, ?_⟩
    · calc
        δ₁ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)
          = (n : ℝ) * (δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) := by ring
        _ ≤ (n : ℝ) * (γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) :=
            mul_le_mul_of_nonneg_left hq_lo hn_pos.le
        _ = γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by ring
        _ ≤ ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW) := hlow_e
    · calc
        ∫ ω, maxTreeWeight (r n) ω ∂(brggMeasure n (p n) μX μW)
          ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) := hup_int
        _ = (n : ℝ) * (γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))) := by ring
        _ ≤ (n : ℝ) * (δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) :=
            mul_le_mul_of_nonneg_left hq_hi hn_pos.le
        _ = δ₂ * (n : ℝ) * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) := by ring
    · rintro ω ⟨⟨hconn, hlo⟩, ⟨_, hhi⟩⟩
      refine ⟨hconn, (le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩
      · calc
          δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) * (n : ℝ)
            = (n : ℝ) * (δ₁ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) := by ring
          _ ≤ (n : ℝ) * (γ₁ * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) :=
              mul_le_mul_of_nonneg_left hq_lo hn_pos.le
          _ = γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * (r n) ^ 2 * (p n)) := by ring
          _ ≤ maxTreeWeight (r n) ω := hlo
      · calc
          maxTreeWeight (r n) ω
            ≤ γ₂ * (n : ℝ) * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n)) := hhi
          _ = (n : ℝ) * (γ₂ * weightQuantile μW ((n : ℝ) * (r n) ^ 2 * (p n))) := by ring
          _ ≤ (n : ℝ) * (δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α)) :=
              mul_le_mul_of_nonneg_left hq_hi hn_pos.le
          _ = δ₂ * (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) * (n : ℝ) := by ring
  refine ⟨hev.mono fun _ h ↦ h.1, ?_⟩
  have hP_prob : ∀ n, IsProbabilityMeasure (brggMeasure n (p n) μX μW) := fun _ ↦ inferInstance
  have ha0 : Tendsto (fun n : ℕ ↦ Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(γ₁ * M))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (mul_pos hγ₁ hM_pos)).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨_, _, _, _, hnrp⟩ hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : γ₁ * M * Real.log (n : ℝ) ≤ γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) := by
      have := mul_le_mul_of_nonneg_left hnrp hγ₁.le
      linarith [show γ₁ * (M * Real.log (n : ℝ)) = γ₁ * M * Real.log (n : ℝ) by ring,
        show γ₁ * ((n : ℝ) * (r n) ^ 2 * (p n)) = γ₁ * (n : ℝ) * (r n) ^ 2 * (p n) by ring]
    calc
      Real.exp (-γ₁ * (n : ℝ) * (r n) ^ 2 * (p n))
        ≤ Real.exp (-(γ₁ * M) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (-(γ₁ * M)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  have hb0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 * (r n) ^ 2 * (p n)) ^ (-γ₃)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ ((M * Real.log 2) * (n : ℝ)) ^ (-γ₃)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ ↦ (M * Real.log 2) * (n : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hM_pos hlog2) tendsto_natCast_atTop_atTop
      have h1 := (tendsto_rpow_neg_atTop hγ₃).comp hmul
      simpa only [Function.comp_def] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
    · filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, _, hp0, _, _⟩ hn2
      positivity
    · filter_upwards [hseq, eventually_ge_atTop 2] with n ⟨hr0, _, hp0, _, hnrp⟩ hn2
      have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_cast
      have hle : (M * Real.log 2) * (n : ℝ) ≤ (n : ℝ) ^ 2 * (r n) ^ 2 * (p n) := by
        have h1 : M * Real.log 2 ≤ (n : ℝ) * (r n) ^ 2 * (p n) :=
          (mul_le_mul_of_nonneg_left hlog_ge hM_pos.le).trans hnrp
        calc
          (M * Real.log 2) * (n : ℝ) ≤ ((n : ℝ) * (r n) ^ 2 * (p n)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (n : ℝ) ^ 2 * (r n) ^ 2 * (p n) := by ring
      have hbase_pos : 0 < (M * Real.log 2) * (n : ℝ) :=
        mul_pos (mul_pos hM_pos hlog2) (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hbase_pos hle (neg_nonpos.mpr hγ₃.le)
  exact tendsto_prob_one_of_two_events hP_prob
    (fun n ↦ measurableSet_connected_and_ge n (r n) _)
    (fun n ↦ measurableSet_connected_and_le n (r n) _)
    (hev.mono fun _ h ↦ h.2.2.2) (hev.mono fun _ h ↦ h.2.1) (hev.mono fun _ h ↦ h.2.2.1)
    ha0 hb0

private lemma exponential_l2_ratio_at_n {n : ℕ} {μX : Measure Point2} {μW : Measure ℝ}
    {r_n p_n L_n α s₁ γ B₂ δ₁ : ℝ}
    (hn_pos : 0 < (n : ℝ)) (hn1 : 1 ≤ (n : ℝ)) (hα : 0 < α) (hB₂ : 0 < B₂) (hδ₁ : 0 < δ₁)
    (hγ : 0 < γ) (hr0 : 0 ≤ r_n) (hr1 : r_n ≤ 1) (hp0 : 0 ≤ p_n) (hp1 : p_n ≤ 1)
    (hL_1 : 1 ≤ L_n) (hu_1 : 1 ≤ (n : ℝ) * r_n ^ 2 * p_n)
    (hlog_u1 : 1 ≤ Real.log ((n : ℝ) * r_n ^ 2 * p_n))
    (hlogu_le : (Real.log ((n : ℝ) * r_n ^ 2 * p_n)) ^ (1 / α) ≤ (n : ℝ) * r_n ^ 2 * p_n)
    (hvar_n : Var[maxTreeWeight r_n; brggMeasure n p_n μX μW] ≤
      γ * (n : ℝ) *
        (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 *
            (L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
              (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁)) +
          (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) +
          (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2))
    (hkill1 : (n : ℝ) ^ 4 * ccdf μW L_n ≤ 1)
    (hkill2 : (n : ℝ) ^ 4 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ 1)
    (hexp6 : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) ≤ 1)
    (hq_le : weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n) ≤
      B₂ * (Real.log ((n : ℝ) * r_n ^ 2 * p_n)) ^ (1 / α))
    (hmean : δ₁ * (n : ℝ) * (Real.log ((n : ℝ) * r_n ^ 2 * p_n)) ^ (1 / α) ≤
      ∫ ω, maxTreeWeight r_n ω ∂(brggMeasure n p_n μX μW)) :
    let K_var : ℝ := γ * (4 + B₂ ^ 2)
    let P := brggMeasure n p_n μX μW
    let μτ := ∫ ω, maxTreeWeight r_n ω ∂P
    ∫ ω, (maxTreeWeight r_n ω / μτ - 1) ^ 2 ∂P ≤
      (K_var / δ₁ ^ 2 / (n : ℝ)) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 := by
  intro K_var P μτ
  have hL2_1 : 1 ≤ L_n ^ 2 := one_le_pow₀ hL_1
  have hu2_1 : 1 ≤ ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 := one_le_pow₀ hu_1
  have ht1 : (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n ≤ L_n ^ 2 := by
    have hr2_le1 : r_n ^ 2 ≤ 1 := (sq_le_one_iff₀ hr0).mpr hr1
    have hrp1 : r_n ^ 2 * p_n ≤ 1 :=
      (mul_le_mul hr2_le1 hp1 hp0 zero_le_one).trans_eq (one_mul 1)
    have h1 : (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n ≤ (n : ℝ) ^ 4 * ccdf μW L_n := by
      rw [show (n : ℝ) ^ 4 * r_n ^ 2 * p_n = (n : ℝ) ^ 4 * (r_n ^ 2 * p_n) by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hrp1 (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq (mul_one _))
        (ccdf_nonneg _ _)
    exact h1.trans (hkill1.trans hL2_1)
  have ht2 : (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ L_n ^ 2 := by
    have hn2_n4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    have h1 : (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤
        (n : ℝ) ^ 4 * (ccdf μW L_n) ^ (1 - 2 / s₁) :=
      mul_le_mul_of_nonneg_right hn2_n4 (Real.rpow_nonneg (ccdf_nonneg _ _) _)
    exact h1.trans (hkill2.trans hL2_1)
  have ht3 : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) ≤
      ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 :=
    hexp6.trans (hL2_1.trans (le_mul_of_one_le_left (zero_le_one.trans hL2_1) hu2_1))
  have ht4 : (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
      B₂ ^ 2 * (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) := by
    have hq_le' : weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n) ≤
        B₂ * ((n : ℝ) * r_n ^ 2 * p_n) :=
      hq_le.trans (mul_le_mul_of_nonneg_left hlogu_le hB₂.le)
    have h1 : (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
        (B₂ * ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 :=
      sq_le_sq' (by linarith [weightQuantile_nonneg μW ((n : ℝ) * r_n ^ 2 * p_n)]) hq_le'
    calc
      (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2
        ≤ B₂ ^ 2 * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 := by simpa only [mul_pow] using h1
      _ ≤ B₂ ^ 2 * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 :=
            le_mul_of_one_le_right (by positivity) hL2_1
      _ = B₂ ^ 2 * (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) := by ring
  have hcomb : ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 *
        (L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
          (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁)) +
      (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * r_n ^ 2 * p_n) +
      (weightQuantile μW ((n : ℝ) * r_n ^ 2 * p_n)) ^ 2 ≤
      (4 + B₂ ^ 2) * (((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) := by
    have hpar : L_n ^ 2 + (n : ℝ) ^ 4 * r_n ^ 2 * p_n * ccdf μW L_n +
        (n : ℝ) ^ 2 * (ccdf μW L_n) ^ (1 - 2 / s₁) ≤ 3 * L_n ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpar (sq_nonneg ((n : ℝ) * r_n ^ 2 * p_n))
    linarith only [hmul, ht3, ht4]
  have hvar_sim : Var[maxTreeWeight r_n; P] ≤
      K_var * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2 := by
    have hmul_c := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ γ * (n : ℝ))
    refine hvar_n.trans (hmul_c.trans_eq ?_)
    dsimp [K_var]; ring
  have hlog_pow1 : 1 ≤ (Real.log ((n : ℝ) * r_n ^ 2 * p_n)) ^ (1 / α) :=
    Real.one_le_rpow hlog_u1 (by positivity)
  have hmean_ge : δ₁ * (n : ℝ) ≤ μτ :=
    (le_mul_of_one_le_right (by positivity) hlog_pow1).trans hmean
  have hmean_pos : 0 < μτ := by
    have : 0 < δ₁ * (n : ℝ) := by positivity
    linarith
  have hmean_sq : (δ₁ * (n : ℝ)) ^ 2 ≤ μτ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmean_ge 2
  rw [integral_div_mean_sub_one_sq (measurable_maxTreeWeight n r_n).aemeasurable hmean_pos.ne']
  have hdiv_le : Var[maxTreeWeight r_n; P] / μτ ^ 2 ≤
      (K_var * (n : ℝ) * ((n : ℝ) * r_n ^ 2 * p_n) ^ 2 * L_n ^ 2) / (δ₁ * (n : ℝ)) ^ 2 :=
    div_le_div₀ (by positivity) hvar_sim (by positivity) hmean_sq
  refine hdiv_le.trans_eq ?_
  field_simp [hn_pos.ne', hδ₁.ne']

/-- Variance-ratio bound (`\eqref{l2_conv_expo}`) and `L²`-convergence `τ_n / 𝔼[τ_n] → 1` for
exponential-decay edge weights (`IsExponentialTail`) with `r_n = n^(-θ)`, `p_n = n^(-β)`,
`(1 / 2) * (1 / 2 - β) < θ < 1 / 2 - β`, and `1 / α < ζ` (`max_wt_mst15.tex:680-692`). -/
theorem exponential_l2_convergence {ε₁ ε₂ A₁ A₂ x₀ α θ β ζ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂)
    {μX : Measure Point2} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) (hexp : IsExponentialTail μW A₁ A₂ x₀ α)
    (hθ : 0 < θ) (hβ : 0 < β)
    (hθ_lo : (1 / 2) * (1 / 2 - β) < θ) (hθ_hi : θ < 1 / 2 - β)
    (hζ : 1 / α < ζ) :
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-θ)
    let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
    (∃ D₃ > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P ≤
        (D₃ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 *
          (Real.log (n : ℝ)) ^ (2 * ζ)) ∧
    Tendsto (fun n : ℕ ↦
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P) atTop (𝓝 0) := by
  intro r p
  let L : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ ζ
  have hα : 0 < α := hexp.α_pos
  have hA₂ : 0 < A₂ := hexp.A₂_pos
  have hζ_pos : 0 < ζ := (one_div_pos.mpr hα).trans hζ
  have ha : 0 < 1 - 2 * θ - β := by linarith
  obtain ⟨x₀', _, hreg⟩ := hexp.isTailRegular_general (by norm_num : (0 : ℝ) < 4)
  obtain ⟨γ, hγ, hvar⟩ := thm_var_est hε₁ hε₂ (by norm_num) hpos hreg
  obtain ⟨M₀, hM₀, δ₁, hδ₁, _, _, hdev⟩ := exponential_whp_deviation hε₁ hε₂ hX hpos hexp
  obtain ⟨_, _, B₂, hB₂, Z₀, hZ₀_gt1, hquant⟩ := hexp.weightQuantile_bounds
  let M : ℝ := max (γ + 1) (M₀ + 1)
  have hM_γ : γ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_M₀ : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let s₁ : ℝ := 7 / 2
  have hs₁_lo : 2 < s₁ := by dsimp [s₁]; norm_num
  have hs₁_hi : s₁ < (4 : ℝ) := by dsimp [s₁]; norm_num
  have h1s₁ : (0 : ℝ) < 1 - 2 / s₁ := by dsimp [s₁]; norm_num
  have hL_atTop : Tendsto L atTop atTop :=
    (tendsto_rpow_atTop hζ_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ 2 * (p n)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * θ - β)) atTop atTop :=
      (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact (nrp_rpow_eq hnpos θ β).symm
  have hseq_rp : ∀ᶠ n : ℕ in atTop,
      0 < r n ∧ r n < 1 ∧ 0 < p n ∧ p n ≤ 1 ∧
        M * Real.log (n : ℝ) ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by
    filter_upwards [eventually_ge_atTop 2, eventually_mul_log_le_rpow_nat ha M] with n hn2 hlog
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hr_pos : 0 < r n := Real.rpow_pos_of_pos hnpos _
    have hr_lt1 : r n < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hθ)
    have hp_pos : 0 < p n := Real.rpow_pos_of_pos hnpos _
    have hp_le1 : p n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact ⟨hr_pos, hr_lt1, hp_pos, hp_le1, (nrp_rpow_eq hnpos θ β) ▸ hlog⟩
  have hmean_lo := (hdev r p M hM_M₀ hseq_rp).1
  have hlog_kill : ∀ {c : ℝ}, 0 < c →
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 * Real.exp (-c * (Real.log (n : ℝ)) ^ (ζ * α)) ≤ 1 := by
    intro c hc
    have hδ_pos : 0 < ζ * α - 1 := by
      have := mul_lt_mul_of_pos_right hζ hα
      rw [one_div_mul_cancel hα.ne'] at this
      linarith
    have hlog_pow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (ζ * α - 1)) atTop atTop :=
      (tendsto_rpow_atTop hδ_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2, hlog_pow.eventually (eventually_ge_atTop (4 / c))]
      with n hn2 hge
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have h4_le : 4 * Real.log (n : ℝ) ≤ c * (Real.log (n : ℝ)) ^ (ζ * α) := by
      have hmul : (4 / c) * Real.log (n : ℝ) ≤
          (Real.log (n : ℝ)) ^ (ζ * α - 1) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hge hlog_pos.le
      have hrpow_mul : (Real.log (n : ℝ)) ^ (ζ * α - 1) * Real.log (n : ℝ) =
          (Real.log (n : ℝ)) ^ (ζ * α) := by
        nth_rw 2 [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlog_pos]; ring_nf
      rw [hrpow_mul] at hmul
      have hmul' := mul_le_mul_of_nonneg_left hmul hc.le
      rwa [← mul_assoc, mul_div_cancel₀ 4 hc.ne'] at hmul'
    have hpow : (n : ℝ) ^ 4 ≤ Real.exp (c * (Real.log (n : ℝ)) ^ (ζ * α)) := by
      rw [← Real.rpow_natCast (n : ℝ) 4, Real.rpow_def_of_pos hnpos, Nat.cast_ofNat,
        mul_comm (Real.log (n : ℝ)) 4]
      exact Real.exp_le_exp.mpr h4_le
    calc
      (n : ℝ) ^ 4 * Real.exp (-c * (Real.log (n : ℝ)) ^ (ζ * α))
        ≤ Real.exp (c * (Real.log (n : ℝ)) ^ (ζ * α)) *
            Real.exp (-c * (Real.log (n : ℝ)) ^ (ζ * α)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  let c_tail : ℝ := A₂ * (1 - 2 / s₁)
  have hc_tail : 0 < c_tail := mul_pos hA₂ h1s₁
  let K_var : ℝ := γ * (4 + B₂ ^ 2)
  let D₃ : ℝ := K_var / δ₁ ^ 2
  have hK_pos : 0 < K_var := by positivity
  have hD₃ : 0 < D₃ := by positivity
  have hlog_u_le : ∀ᶠ n : ℕ in atTop,
      (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) ≤ (n : ℝ) * (r n) ^ 2 * (p n) := by
    have hlim : Tendsto (fun n : ℕ ↦
        (Real.log ((n : ℝ) * (r n) ^ 2 * (p n))) ^ (1 / α) /
          ((n : ℝ) * (r n) ^ 2 * (p n)) ^ (1 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_log_div_rpow_atTop one_pos (one_div_pos.mpr hα)).comp hrp_atTop
    filter_upwards [hlim.eventually (eventually_lt_nhds zero_lt_one),
      hrp_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with n hlt hge1
    have hpos_u : 0 < (n : ℝ) * (r n) ^ 2 * (p n) := zero_lt_one.trans_le hge1
    rw [Real.rpow_one] at hlt
    exact (div_lt_one hpos_u).mp hlt |>.le
  have hbound : ∀ᶠ n : ℕ in atTop,
      let P := brggMeasure n (p n) μX μW
      let μτ := ∫ ω, maxTreeWeight (r n) ω ∂P
      ∫ ω, (maxTreeWeight (r n) ω / μτ - 1) ^ 2 ∂P ≤
        (D₃ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 *
          (Real.log (n : ℝ)) ^ (2 * ζ) := by
    filter_upwards [eventually_ge_atTop 3, hseq_rp, hmean_lo,
      hL_atTop.eventually (eventually_ge_atTop (max x₀ 1)),
      hrp_atTop.eventually (eventually_ge_atTop (max Z₀ (Real.exp 1))),
      eventually_rpow_exp_neg_rpow_le (inv_pos.mpr hγ) (k := 6) ha,
      hlog_kill hA₂, hlog_kill hc_tail, hlog_u_le] with
        n hn3 ⟨hr0, hr1, hp0, hp1, hnrp⟩ ⟨hmean, _⟩ hLx hZe hexp6 hkill1 hkill2 hlogu_le
    have hn2 : 2 ≤ n := by omega
    have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hL_x₀ : x₀ ≤ L n := (le_max_left _ _).trans hLx
    have hL_1 : 1 ≤ L n := (le_max_right _ _).trans hLx
    have hL_pos : 0 < L n := zero_lt_one.trans_le hL_1
    have hL_sq : (L n) ^ 2 = (Real.log (n : ℝ)) ^ (2 * ζ) := by
      dsimp [L]
      rw [← Real.rpow_natCast ((Real.log (n : ℝ)) ^ ζ) 2, ← Real.rpow_mul hlog_n_nn,
        Nat.cast_ofNat, mul_comm]
    have hL_α : (L n) ^ α = (Real.log (n : ℝ)) ^ (ζ * α) := by
      dsimp [L]; rw [← Real.rpow_mul hlog_n_nn]
    have hu_Z₀ : Z₀ ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_left _ _).trans hZe
    have hu_e : Real.exp 1 ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (le_max_right _ _).trans hZe
    have hu_1 : 1 ≤ (n : ℝ) * (r n) ^ 2 * (p n) := (Real.one_le_exp zero_le_one).trans hu_e
    have hu_pos : 0 < (n : ℝ) * (r n) ^ 2 * (p n) := zero_lt_one.trans_le hu_1
    have hlog_u1 : 1 ≤ Real.log ((n : ℝ) * (r n) ^ 2 * (p n)) := by
      rw [Real.le_log_iff_exp_le hu_pos]; exact hu_e
    have hccdf_L : ccdf μW (L n) ≤ Real.exp (-A₂ * (Real.log (n : ℝ)) ^ (ζ * α)) := by
      have h1 := (hexp.ccdf_bounds hL_x₀).2
      rwa [hL_α] at h1
    have hkill1' : (n : ℝ) ^ 4 * ccdf μW (L n) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hccdf_L (by positivity)).trans hkill1
    have hkill2' : (n : ℝ) ^ 4 * (ccdf μW (L n)) ^ (1 - 2 / s₁) ≤ 1 := by
      have hpow_le : (ccdf μW (L n)) ^ (1 - 2 / s₁) ≤
          Real.exp (-c_tail * (Real.log (n : ℝ)) ^ (ζ * α)) := by
        have h1 := Real.rpow_le_rpow (ccdf_nonneg _ _) hccdf_L h1s₁.le
        rwa [← Real.exp_mul, show -A₂ * (Real.log (n : ℝ)) ^ (ζ * α) * (1 - 2 / s₁) =
          -c_tail * (Real.log (n : ℝ)) ^ (ζ * α) by dsimp [c_tail]; ring] at h1
      exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hkill2
    have hexp6' : (n : ℝ) ^ 6 * Real.exp (-γ⁻¹ * (n : ℝ) * (r n) ^ 2 * (p n)) ≤ 1 := by
      have heq_nrp : (n : ℝ) * (r n) ^ 2 * (p n) = (n : ℝ) ^ (1 - 2 * θ - β) :=
        nrp_rpow_eq hn_pos θ β
      have harg : -γ⁻¹ * (n : ℝ) * (r n) ^ 2 * (p n) = -γ⁻¹ * (n : ℝ) ^ (1 - 2 * θ - β) := by
        rw [← heq_nrp]; ring
      rw [harg, ← Real.rpow_natCast (n : ℝ) 6, Nat.cast_ofNat]
      exact hexp6
    have hstep := exponential_l2_ratio_at_n hn_pos hn1 hα hB₂ hδ₁ hγ
      hr0.le hr1.le hp0.le hp1 hL_1 hu_1 hlog_u1 hlogu_le
      (hvar hn2 hX hr0 hr1 hp0 hp1 hM_γ hnrp hL_pos hs₁_lo hs₁_hi)
      hkill1' hkill2' hexp6' (hquant _ hu_Z₀).2 hmean
    dsimp only at hstep ⊢
    rwa [hL_sq] at hstep
  refine ⟨⟨D₃, hD₃, hbound⟩, ?_⟩
  obtain ⟨_, _, htend_l2⟩ := exponential_l2_upper_and_tendsto hθ hβ hζ_pos hθ_lo hθ_hi
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      (D₃ / (n : ℝ)) * ((n : ℝ) * (r n) ^ 2 * (p n)) ^ 2 *
        (Real.log (n : ℝ)) ^ (2 * ζ)) atTop (𝓝 0) := by
    have h1 := htend_l2.const_mul D₃
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards with n
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound

end ExponentialAsymptotics

end Papers.arxiv_2608_08529

end
