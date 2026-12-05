module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05915.BoundedLyapunovSpectrum
public import Papers.arxiv_2601_05915.UnboundedLegendre

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Main Lyapunov, Digit-Mean, and Rational-Approximation Spectra for the $p$-adic Schneider Map

Lyapunov spectrum $L_p(\alpha) = \dim_{\mathrm{H}}(J_p(\alpha))$, digit-mean spectrum,
rational-approximation spectrum, periodic and petalic fixed points of $T_p$, and boundary/formula
counterexamples under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_zero_of_lt_log`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_log`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_legendre`,
  `Papers.arxiv_2601_05915.tendsto_boundedLyapunovSpectrum`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_sInf_Ioi`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_iInf_variational`,
  `Papers.arxiv_2601_05915.continuousOn_lyapunovSpectrum`,
  `Papers.arxiv_2601_05915.analyticOnNhd_lyapunovSpectrum`,
  `Papers.arxiv_2601_05915.geomAmbientEquilibrium_legendreTemp_lyapunovLevelSet`,
  `Papers.arxiv_2601_05915.principal_lyapunov_spectrum_variational`.
- `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_closed_form`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_eq_piecewise_of_ge_log`,
  `Papers.arxiv_2601_05915.digitMeanLevelSet`,
  `Papers.arxiv_2601_05915.toReal_dimH_digitMeanLevelSet`,
  `Papers.arxiv_2601_05915.toReal_dimH_approxRateLevelSet_eq_closed_form`,
  `Papers.arxiv_2601_05915.dimH_approxRateLevelSet_eq_ofReal_closed_form`.
- `Papers.arxiv_2601_05915.hasLyapunovExp_of_isPeriodicPt`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_mul_log_nat`,
  `Papers.arxiv_2601_05915.lyapunovSpectrum_periodic_of_exists_iterDigitA_ne`,
  `Papers.arxiv_2601_05915.existsUnique_fixedPt_cylinder1`,
  `Papers.arxiv_2601_05915.schneiderMap_eq_self_iff_quadratic`.
- `Papers.arxiv_2601_05915.not_exists_pos_geomPressureReal_attains_at_log`,
  `Papers.arxiv_2601_05915.not_exists_variationalEquilibrium_supported_at_log`,
  `Papers.arxiv_2601_05915.tendsto_slope_lyapunovSpectrum_log_atTop`,
  `Papers.arxiv_2601_05915.not_exists_analyticAt_eqOn_lyapunovSpectrum_Ici`,
  `Papers.arxiv_2601_05915.paperApproxSpectrumExpr`,
  `Papers.arxiv_2601_05915.one_lt_paperApproxSpectrumExpr_add_sq`,
  `Papers.arxiv_2601_05915.paperApproxSpectrumExpr_ne_toReal_dimH_approxRateLevelSet`.

## Source correspondence
Sections 1 and 4 (`Lyapunov_scheinder.tex`) of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- **Theorem 1.1** (`\label{PrincipalSinCalculoExplicito}`, lines 521--526, 796--858):
  `lyapunovSpectrum_eq_zero_of_lt_log`, `lyapunovSpectrum_log`, `lyapunovSpectrum_eq_legendre`,
  `tendsto_boundedLyapunovSpectrum`, `lyapunovSpectrum_eq_sInf_Ioi`,
  `lyapunovSpectrum_eq_iInf_variational`, `continuousOn_lyapunovSpectrum`,
  `analyticOnNhd_lyapunovSpectrum`, `geomAmbientEquilibrium_legendreTemp_lyapunovLevelSet`,
  `principal_lyapunov_spectrum_variational`.
- **Theorem 1.2 & Corollary 1.3** (`\label{PrincipalTheorem}`,
  lines 528--541, 549--558, 859--866): `lyapunovSpectrum_eq_closed_form`,
  `lyapunovSpectrum_eq_piecewise_of_ge_log`, `digitMeanLevelSet`, `toReal_dimH_digitMeanLevelSet`,
  `toReal_dimH_approxRateLevelSet_eq_closed_form`,
  `dimH_approxRateLevelSet_eq_ofReal_closed_form`.
- **Example 2 & Remark 4.3** (`\label{PetalicNumbers}`, lines 869--887):
  `hasLyapunovExp_of_isPeriodicPt`, `lyapunovSpectrum_mul_log_nat`,
  `lyapunovSpectrum_periodic_of_exists_iterDigitA_ne`, `existsUnique_fixedPt_cylinder1`,
  `schneiderMap_eq_self_iff_quadratic`.

## Formalization Notes
In `arXiv:2601.05915`:
1. Theorem 1.1 claims analyticity, derivative root, and equilibrium support on
   $[\log p, \infty)$, which hold on $(\log p, \infty)$ while at $\alpha = \log p$ the infimum is
   unattained (`not_exists_pos_geomPressureReal_attains_at_log`), every $\nu_t$ gives $J_p(\log p)$
   measure `0`, and the right slope diverges to $+\infty$
   (`tendsto_slope_lyapunovSpectrum_log_atTop`, `not_exists_analyticAt_eqOn_lyapunovSpectrum_Ici`).
2. Corollary 1.3 (line 556) omits $\alpha$ before $\log_p(\alpha - \log p)$, so
   `paperApproxSpectrumExpr` exceeds `1` at $\alpha = \log p + p^2$
   (`one_lt_paperApproxSpectrumExpr_add_sq`,
   `paperApproxSpectrumExpr_ne_toReal_dimH_approxRateLevelSet`).
-/

public section

open Dynamics Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Domain Bounds, Legendre Transform, and Subsystem Approximation Limit -/

section DomainAndLegendreBounds
variable (p : ℕ) [hp : Fact p.Prime]

private lemma log_prime_pos_main : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)

private lemma log_sub_one_nonneg_main : 0 ≤ Real.log ((p : ℝ) - 1) :=
  Real.log_nonneg (by have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le; linarith)

/-- Below $\log p$, `lyapunovLevelSet p α` is empty. -/
theorem lyapunovLevelSet_eq_empty_of_lt_log {α : ℝ} (hα : α < Real.log p) :
    lyapunovLevelSet p α = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ (hx.2.log_le hx.1).not_gt hα

/-- Below $\log p$, `lyapunovSpectrum p α` vanishes. -/
theorem lyapunovSpectrum_eq_zero_of_lt_log {α : ℝ} (hα : α < Real.log p) :
    lyapunovSpectrum p α = 0 := by
  rw [lyapunovSpectrum_def, lyapunovLevelSet_eq_empty_of_lt_log p hα, dimH_empty,
    ENNReal.toReal_zero]

/-- Nonnegativity of `(geomPressureReal p t + t * α) / α` for $\alpha \ge \log p$, $t > 0$. -/
theorem nonneg_geomPressureReal_add_mul_div {α : ℝ} (hα : Real.log p ≤ α) {t : ℝ} (ht : 0 < t) :
    0 ≤ (geomPressureReal p t + t * α) / α :=
  div_nonneg ((log_sub_one_nonneg_main p).trans
    (log_sub_one_lt_geomPressureReal_add_mul p hα ht).le) ((log_prime_pos_main p).trans_le hα).le

/-- Upper bound $L_p(\alpha) \le (P(-t \log \psi) + t \alpha) / \alpha$ for
$\alpha \ge \log p$, $t > 0$. -/
theorem lyapunovSpectrum_le_geomPressureReal_add_mul_div {α : ℝ} (hα : Real.log p ≤ α)
    {t : ℝ} (ht : 0 < t) :
    lyapunovSpectrum p α ≤ (geomPressureReal p t + t * α) / α := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hα_pos : 0 < α := (log_prime_pos_main p).trans_le hα
  let _ := isProbabilityMeasure_geomAmbientEquilibrium p ht
  set s₀ := (geomPressureReal p t + t * α) / α
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hs_nn : 0 ≤ s₀ + ε := add_nonneg (nonneg_geomPressureReal_add_mul_div p hα ht) hε.le
  have hdim : dimH (lyapunovLevelSet p α) ≤ ENNReal.ofReal (s₀ + ε) := by
    refine dimH_le_of_prefix_wordCylinder_measure (S := lyapunovLevelSet p α)
      (fun _ hx ↦ hx.1) (geomAmbientEquilibrium p t) hs_nn fun x hx M ↦ ?_
    let u (m : ℕ) : ℝ := Real.log p * ((∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))
    have hu : Tendsto u atTop (𝓝 α) := hasLyapunovExp_iff_tendsto_sum_iterDigitA.mp hx.2
    have hgap : Tendsto (fun m : ℕ ↦
        (s₀ + ε) * (u m + Real.log p / (m : ℝ)) - (t * u m + geomPressureReal p t))
        atTop (𝓝 ((s₀ + ε) * (α + 0) - (t * α + geomPressureReal p t))) :=
      ((hu.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul
        (s₀ + ε)).sub ((hu.const_mul t).add tendsto_const_nhds)
    have hs₀α : s₀ * α = geomPressureReal p t + t * α := div_mul_cancel₀ _ hα_pos.ne'
    rw [show (s₀ + ε) * (α + 0) - (t * α + geomPressureReal p t) = ε * α by linarith] at hgap
    obtain ⟨m, hm_ineq, hm_ge⟩ := ((hgap.eventually (Ioi_mem_nhds (mul_pos hε hα_pos))).and
      (eventually_ge_atTop (max M 1))).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ((le_max_right M 1).trans hm_ge)
    refine ⟨m, (le_max_left M 1).trans hm_ge, ?_⟩
    set w := List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm ⟨x, hx.1⟩ i.1
    have hsum : (wordSumA w : ℝ) = ∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ) := by
      dsimp only [w]; rw [wordSumA_def, List.map_ofFn]
      simp only [Function.comp_def, codingHomeomorph_symm_apply_fst, List.sum_ofFn, Nat.cast_sum]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ (iterDigitA p k x : ℝ)) m
    have hS : (wordSumA w : ℝ) * Real.log p = (m : ℝ) * u m := by
      dsimp only [u]; rw [hsum]; field_simp [hm_pos.ne']
    rw [diam_wordCylinder, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0,
      geomAmbientEquilibrium_real_wordCylinder p ht w, show (w.length : ℝ) = m by simp [w],
      Real.rpow_def_of_pos hp0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hm_mul := mul_le_mul_of_nonneg_left (sub_pos.mp hm_ineq).le hm_pos.le
    have hm_div : (m : ℝ) * (Real.log p / (m : ℝ)) = Real.log p := mul_div_cancel₀ _ hm_pos.ne'
    push_cast; linear_combination hm_mul + (s₀ + ε) * (-hS + hm_div) + t * hS
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdim
  rwa [ENNReal.toReal_ofReal hs_nn, ← lyapunovSpectrum_def] at htr

/-- Legendre infimum upper bound across $\alpha \ge \log p$. -/
theorem lyapunovSpectrum_le_sInf_Ioi {α : ℝ} (hα : Real.log p ≤ α) :
    lyapunovSpectrum p α ≤
      sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α := by
  have hα_pos : 0 < α := (log_prime_pos_main p).trans_le hα
  rw [le_div_iff₀ hα_pos]
  exact le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) fun _ ⟨_, ht, heq⟩ ↦
    heq ▸ (le_div_iff₀ hα_pos).mp (lyapunovSpectrum_le_geomPressureReal_add_mul_div p hα ht)

/-- Exact left-endpoint value $L_p(\log p) = \frac{\log(p - 1)}{\log p}$. -/
theorem lyapunovSpectrum_log :
    lyapunovSpectrum p (Real.log p) = Real.log ((p : ℝ) - 1) / Real.log p :=
  le_antisymm ((lyapunovSpectrum_le_sInf_Ioi p le_rfl).trans_eq
      (by rw [sInf_Ioi_geomPressureReal_add_mul_at_log p]))
    ((boundedLyapunovSpectrum_log p le_rfl).symm.trans_le
      (boundedLyapunovSpectrum_le_lyapunovSpectrum p 1 (Real.log p)))

private lemma eventually_bounded_interior_aux (α : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ α < (n : ℝ) * Real.log p :=
  (eventually_ge_atTop 2).and ((Filter.Tendsto.atTop_mul_const (log_prime_pos_main p)
    tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop α))

private lemma tendsto_neg_deriv_boundedGeomPressure_pos_aux {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ -deriv (boundedGeomPressure p n) t) atTop
      (𝓝 (-deriv (geomPressureReal p) t)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  set r : ℝ := (p : ℝ) ^ (-t)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)
  have hrn : Tendsto (fun n : ℕ ↦ 1 - r ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hlim : Tendsto (fun n : ℕ ↦ Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1) -
        ((n : ℝ) * r ^ n) / (1 - r ^ n))) atTop (𝓝 (-deriv (geomPressureReal p) t)) := by
    simpa [deriv_geomPressureReal p ht] using (tendsto_const_nhds.sub
      ((tendsto_self_mul_const_pow_of_lt_one hr0 hr1).div hrn one_ne_zero)).const_mul (Real.log p)
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [deriv_boundedGeomPressure_eq_rat p hn ht.ne']
  have hmul1 : (p : ℝ) ^ (t * (n : ℝ)) * r ^ n = 1 := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0,
      show t * (n : ℝ) + -t * (n : ℝ) = 0 by ring, Real.rpow_zero]
  have hA1 : (p : ℝ) ^ (t * (n : ℝ)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_rpow hp1 (mul_pos ht (Nat.cast_pos.mpr hn)))).ne'
  have hR1 : 1 - r ^ n ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by omega))).ne'
  have hfrac : (n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1) = ((n : ℝ) * r ^ n) / (1 - r ^ n) := by
    rw [div_eq_div_iff hA1 hR1]; linear_combination -(n : ℝ) * hmul1
  rw [hfrac]; ring

private lemma tendsto_boundedLegendreTemp_aux {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦ boundedLegendreTemp p n α) atTop (𝓝 (legendreTemp p α)) := by
  set t₀ := legendreTemp p α; have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ := min (ε / 2) (t₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos ht₀)
  have ht_lo : 0 < t₀ - δ := by have := min_le_right (ε / 2) (t₀ / 2); linarith
  have ht_hi : 0 < t₀ + δ := by linarith
  have hmono := strictMonoOn_deriv_geomPressureReal p
  have hd0 := neg_deriv_geomPressureReal_legendreTemp p hα
  have h_hi : -deriv (geomPressureReal p) (t₀ + δ) < α := by
    linarith [hmono ht₀ ht_hi (by linarith)]
  have h_lo : α < -deriv (geomPressureReal p) (t₀ - δ) := by
    linarith [hmono ht_lo ht₀ (by linarith)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_bounded_interior_aux p α).and <|
    ((tendsto_neg_deriv_boundedGeomPressure_pos_aux p ht_hi).eventually (Iio_mem_nhds h_hi)).and
      ((tendsto_neg_deriv_boundedGeomPressure_pos_aux p ht_lo).eventually (Ioi_mem_nhds h_lo))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hn2, hnα⟩, hn_hi, hn_lo⟩ := hN n hn
  have hspec := (boundedLegendreTemp_spec p hn2 ⟨hα, hnα⟩).1
  have hanti := strictAnti_neg_deriv_boundedGeomPressure p hn2
  have hlt1 : t₀ - δ < boundedLegendreTemp p n α :=
    by_contra fun hle ↦ by have := hanti.antitone (not_lt.mp hle); linarith
  have hlt2 : boundedLegendreTemp p n α < t₀ + δ :=
    by_contra fun hge ↦ by have := hanti.antitone (not_lt.mp hge); linarith
  rw [Real.dist_eq, abs_lt]
  have := min_le_left (ε / 2) (t₀ / 2); exact ⟨by linarith, by linarith⟩

private lemma tendsto_boundedGeomPressure_temp_aux {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦ boundedGeomPressure p n (boundedLegendreTemp p n α)) atTop
      (𝓝 (geomPressureReal p (legendreTemp p α))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  set t₀ := legendreTemp p α; have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  let b (n : ℕ) : ℝ := boundedLegendreTemp p n α
  have htemp : Tendsto b atTop (𝓝 t₀) := tendsto_boundedLegendreTemp_aux p hα
  have h_half_lt : t₀ / 2 < t₀ := half_lt_self ht₀
  have htail : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-b n * (n : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (half_pos ht₀))))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg hp0.le _) ?_
    filter_upwards [htemp.eventually (Ioi_mem_nhds h_half_lt)] with n hn
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(t₀ / 2))) n, ← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hden : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ b n - 1) atTop (𝓝 ((p : ℝ) ^ t₀ - 1)) :=
    ((Real.continuous_const_rpow hp0.ne').continuousAt.tendsto.comp htemp).sub tendsto_const_nhds
  have hden_pos : 0 < (p : ℝ) ^ t₀ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₀)
  have hnum : Tendsto (fun n : ℕ ↦ 1 - (p : ℝ) ^ (-b n * (n : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htail
  have hlog_t : Tendsto (fun n : ℕ ↦ Real.log ((p : ℝ) - 1) +
      Real.log ((1 - (p : ℝ) ^ (-b n * (n : ℝ))) / ((p : ℝ) ^ b n - 1)))
      atTop (𝓝 (geomPressureReal p t₀)) := by
    have h1 := (tendsto_const_nhds (x := Real.log ((p : ℝ) - 1))).add
      ((Real.continuousAt_log (one_div_pos.mpr hden_pos).ne').tendsto.comp
        (hnum.div hden hden_pos.ne'))
    rwa [Real.log_div one_ne_zero hden_pos.ne', Real.log_one, zero_sub, ← sub_eq_add_neg,
      ← Real.log_div (sub_pos.mpr hp1).ne' hden_pos.ne', ← geomPressureReal_def] at h1
  refine hlog_t.congr' ?_
  filter_upwards [eventually_ge_atTop 1, htemp.eventually (Ioi_mem_nhds h_half_lt)] with n hn1 ht
  have ht' : 0 < b n := (half_pos ht₀).trans ht
  rw [boundedGeomPressure_eq_log_rat p hn1 ht'.ne']
  have hA_pos : 0 < (p : ℝ) ^ (b n * (n : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hpt1 : (p : ℝ) ^ b n - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hp1 ht')).ne'
  have hmul_inv : (p : ℝ) ^ (b n * (n : ℝ)) * (p : ℝ) ^ (-b n * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hp0, show b n * (n : ℝ) + -b n * (n : ℝ) = 0 by ring, Real.rpow_zero]
  congr 2; rw [div_eq_div_iff hpt1 (mul_ne_zero hA_pos.ne' hpt1)]
  linear_combination -((p : ℝ) ^ b n - 1) * hmul_inv

private lemma tendsto_boundedLegendreExpr_aux {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦
      boundedGeomPressure p n (boundedLegendreTemp p n α) / α + boundedLegendreTemp p n α)
      atTop (𝓝 ((geomPressureReal p (legendreTemp p α) + legendreTemp p α * α) / α)) := by
  have h1 := ((tendsto_boundedGeomPressure_temp_aux p hα).div_const α).add
    (tendsto_boundedLegendreTemp_aux p hα)
  rwa [add_div, mul_div_cancel_right₀ _ ((log_prime_pos_main p).trans hα).ne']

/-- Interior Legendre evaluation of `lyapunovSpectrum p α` for $\alpha > \log p$. -/
theorem lyapunovSpectrum_eq_legendre {α : ℝ} (hα : Real.log p < α) :
    lyapunovSpectrum p α =
      (geomPressureReal p (legendreTemp p α) + legendreTemp p α * α) / α := by
  refine le_antisymm
    (lyapunovSpectrum_le_geomPressureReal_add_mul_div p hα.le (legendreTemp_pos p hα))
    (le_of_tendsto (tendsto_boundedLegendreExpr_aux p hα) ?_)
  filter_upwards [eventually_bounded_interior_aux p α] with n ⟨hn2, hnα⟩
  rw [← boundedLyapunovSpectrum_eq_legendre p hn2 ⟨hα, hnα⟩]
  exact boundedLyapunovSpectrum_le_lyapunovSpectrum p n α

/-- Monotone compact-subsystem limit $\lim_{n \to \infty} L_{p,n}(\alpha) = L_p(\alpha)$. -/
theorem tendsto_boundedLyapunovSpectrum (α : ℝ) :
    Tendsto (fun n : ℕ ↦ boundedLyapunovSpectrum p n α) atTop (𝓝 (lyapunovSpectrum p α)) := by
  rcases lt_trichotomy α (Real.log p) with hlt | rfl | hgt
  · rw [lyapunovSpectrum_eq_zero_of_lt_log p hlt]
    exact tendsto_const_nhds.congr fun n ↦
      (boundedLyapunovSpectrum_eq_zero_of_notMem_Icc p fun hmem ↦ hlt.not_ge hmem.1).symm
  · rw [lyapunovSpectrum_log p]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
      (boundedLyapunovSpectrum_log p hn).symm)
  · rw [lyapunovSpectrum_eq_legendre p hgt]
    refine (tendsto_boundedLegendreExpr_aux p hgt).congr' ?_
    filter_upwards [eventually_bounded_interior_aux p α] with n ⟨hn2, hnα⟩
    exact (boundedLyapunovSpectrum_eq_legendre p hn2 ⟨hgt, hnα⟩).symm

/-- Guarded Legendre infimum formula across $\alpha \ge \log p$. -/
theorem lyapunovSpectrum_eq_sInf_Ioi {α : ℝ} (hα : Real.log p ≤ α) :
    lyapunovSpectrum p α =
      sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α := by
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [lyapunovSpectrum_log p, sInf_Ioi_geomPressureReal_add_mul_at_log p]
  · rw [lyapunovSpectrum_eq_legendre p hgt, sInf_Ioi_geomPressureReal_add_mul_of_gt p hgt]

/-- Extended-real variational Legendre duality across $t \in \mathbb{R}$, $\alpha \ge \log p$. -/
theorem mul_lyapunovSpectrum_eq_iInf_variational {α : ℝ} (hα : Real.log p ≤ α) :
    (((α * lyapunovSpectrum p α : ℝ)) : EReal) =
      ⨅ t : ℝ, (geomVariationalPressure p t + ((t * α : ℝ) : EReal)) := by
  have hα_pos : 0 < α := (log_prime_pos_main p).trans_le hα
  rw [show α * lyapunovSpectrum p α =
      sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) by
    rw [lyapunovSpectrum_eq_sInf_Ioi p hα, mul_div_cancel₀ _ hα_pos.ne']]
  set I := ⨅ s : ℝ, (geomVariationalPressure p s + ((s * α : ℝ) : EReal))
  have hle : ((sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) : ℝ) : EReal) ≤ I :=
    le_iInf fun t ↦ by
      by_cases ht : 0 < t
      · rw [geomVariationalPressure_of_pos p ht, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact csInf_le (bddBelow_image_Ioi_geomPressureReal_add_mul p hα) ⟨t, ht, rfl⟩
      · rw [geomVariationalPressure_of_nonpos p (le_of_not_gt ht), EReal.top_add_coe]
        exact le_top
  refine le_antisymm hle ?_
  have hle_t (t : ℝ) (ht : 0 < t) : I ≤ ((geomPressureReal p t + t * α : ℝ) : EReal) :=
    (iInf_le _ t).trans_eq (by rw [geomVariationalPressure_of_pos p ht, EReal.coe_add])
  have hI_coe : ((I.toReal : ℝ) : EReal) = I :=
    EReal.coe_toReal ((hle_t 1 zero_lt_one).trans_lt (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le hle).ne'
  rw [← hI_coe, EReal.coe_le_coe_iff]
  exact le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) fun _ ⟨t, ht, heq⟩ ↦
    heq ▸ EReal.coe_le_coe_iff.mp (hI_coe.symm ▸ hle_t t ht)

/-- Extended-real quotient form of variational Legendre duality for $\alpha \ge \log p$. -/
theorem lyapunovSpectrum_eq_iInf_variational {α : ℝ} (hα : Real.log p ≤ α) :
    (lyapunovSpectrum p α : EReal) =
      (⨅ t : ℝ, (geomVariationalPressure p t + ((t * α : ℝ) : EReal))) / (α : EReal) := by
  rw [← mul_lyapunovSpectrum_eq_iInf_variational p hα, ← EReal.coe_div,
    mul_div_cancel_left₀ _ ((log_prime_pos_main p).trans_le hα).ne']

end DomainAndLegendreBounds

/-! ### 2. Closed-Form Spectrum, Regularity, and Supported Equilibrium State -/

section MainSpectraAndRegularity
variable (p : ℕ) [hp : Fact p.Prime]

/-- Explicit closed-form formula for `lyapunovSpectrum p α` on $(\log p, \infty)$. -/
theorem lyapunovSpectrum_eq_closed_form {α : ℝ} (hα : Real.log p < α) :
    lyapunovSpectrum p α =
      (Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
        α * Real.logb p α - α * Real.logb p (α - Real.log p)) / α := by
  have hα_pos : 0 < α := (log_prime_pos_main p).trans hα
  rw [lyapunovSpectrum_eq_legendre p hα, geomPressureReal_legendreTemp p hα,
    legendreTemp_eq_div_log, Real.log_div hα_pos.ne' (sub_pos.mpr hα).ne', Real.logb, Real.logb]
  ring

/-- Piecewise closed-form evaluation of `lyapunovSpectrum p α` across $[\log p, \infty)$. -/
theorem lyapunovSpectrum_eq_piecewise_of_ge_log {α : ℝ} (hα : Real.log p ≤ α) :
    lyapunovSpectrum p α =
      if α = Real.log p then Real.log ((p : ℝ) - 1) / Real.log p
      else (Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
        α * Real.logb p α - α * Real.logb p (α - Real.log p)) / α := by
  split_ifs with heq
  · rw [heq, lyapunovSpectrum_log p]
  · exact lyapunovSpectrum_eq_closed_form p (lt_of_le_of_ne hα (Ne.symm heq))

private lemma lyapunovSpectrum_eq_negMulLog_form {α : ℝ} (hα : Real.log p ≤ α) :
    lyapunovSpectrum p α =
      (Real.log ((p : ℝ) - 1) - Real.log (Real.log p) + α * (Real.log α / Real.log p) +
        Real.negMulLog (α - Real.log p) / Real.log p) / α := by
  have hlog : 0 < Real.log p := log_prime_pos_main p
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [lyapunovSpectrum_log p, sub_self, Real.negMulLog_zero, zero_div, add_zero,
      mul_div_cancel₀ _ hlog.ne', sub_add_cancel]
  · rw [lyapunovSpectrum_eq_closed_form p hgt, Real.logb, Real.logb, Real.negMulLog]
    field_simp [hlog.ne', (hlog.trans hgt).ne']; ring

/-- Continuity of `lyapunovSpectrum p` across the closed ray $[\log p, \infty)$. -/
theorem continuousOn_lyapunovSpectrum :
    ContinuousOn (lyapunovSpectrum p) (Set.Ici (Real.log p)) := by
  refine ContinuousOn.congr (f := fun α ↦
      (Real.log ((p : ℝ) - 1) - Real.log (Real.log p) + α * (Real.log α / Real.log p) +
        Real.negMulLog (α - Real.log p) / Real.log p) / α)
    (fun α (hα : Real.log p ≤ α) ↦ ?_) fun _ hα ↦ lyapunovSpectrum_eq_negMulLog_form p hα
  have hα_pos : 0 < α := (log_prime_pos_main p).trans_le hα
  have hc1 := continuousAt_id.mul ((Real.continuousAt_log hα_pos.ne').div_const (Real.log p))
  have hc2 : ContinuousAt (fun x : ℝ ↦ Real.negMulLog (x - Real.log p) / Real.log p) α :=
    (Real.continuous_negMulLog.comp (continuous_id.sub continuous_const)).continuousAt.div_const _
  exact (((continuousAt_const.add hc1).add hc2).div continuousAt_id
    hα_pos.ne').continuousWithinAt

/-- Right-continuity limit $\lim_{\alpha \to (\log p)^+} L_p(\alpha) = \log(p - 1) / \log p$. -/
theorem tendsto_lyapunovSpectrum_nhdsGT_log :
    Tendsto (lyapunovSpectrum p) (𝓝[>] (Real.log p))
      (𝓝 (Real.log ((p : ℝ) - 1) / Real.log p)) := by
  rw [← lyapunovSpectrum_log p]
  exact (continuousOn_lyapunovSpectrum p (Real.log p) (Set.mem_Ici.mpr le_rfl)).mono
    Set.Ioi_subset_Ici_self

/-- Real-analyticity of `lyapunovSpectrum p` on the open ray $(\log p, \infty)$. -/
theorem analyticOnNhd_lyapunovSpectrum :
    AnalyticOnNhd ℝ (lyapunovSpectrum p) (Set.Ioi (Real.log p)) := by
  intro α (hα : Real.log p < α)
  have hα_pos : 0 < α := (log_prime_pos_main p).trans hα
  have hls : AnalyticAt ℝ (fun x : ℝ ↦ Real.log (x - Real.log p)) α :=
    (analyticAt_id.sub analyticAt_const).log (sub_pos.mpr hα)
  have hF : AnalyticAt ℝ (fun x : ℝ ↦
      (Real.log ((p : ℝ) - 1) + Real.log (x - Real.log p) - Real.log (Real.log p) +
        x * (Real.log x * (Real.log p)⁻¹) -
        x * (Real.log (x - Real.log p) * (Real.log p)⁻¹)) * x⁻¹) α :=
    ((((analyticAt_const.add hls).sub analyticAt_const).add
      (analyticAt_id.mul ((analyticAt_id.log hα_pos).mul analyticAt_const))).sub
      (analyticAt_id.mul (hls.mul analyticAt_const))).mul (analyticAt_id.inv hα_pos.ne')
  refine hF.congr ?_
  filter_upwards [Ioi_mem_nhds hα] with x hx
  rw [lyapunovSpectrum_eq_closed_form p hx]; simp only [Real.logb, div_eq_mul_inv]

private lemma ae_hasLyapunovExp_geomEquilibriumMeasure_aux {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂geomEquilibriumMeasure p t,
      HasLyapunovExp p x.1 (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
  let _ := isProbabilityMeasure_geomEquilibriumMeasure p ht
  have hae := (ergodic_geomEquilibriumMeasure p ht).ae_tendsto_birkhoffAverage_integral
    (integrable_log_geomPotential_geomEquilibriumMeasure p ht)
  rw [integral_log_geomPotential_geomEquilibriumMeasure p ht] at hae
  refine hae.mono fun x hx ↦ ?_
  rw [hasLyapunovExp_def]
  exact hx.congr fun _ ↦ by
    simp only [birkhoffAverage, birkhoffSum, coe_iterate_schneiderRestrict]

private lemma log_mul_rpow_legendreTemp_div {α : ℝ} (hα : Real.log p < α) :
    Real.log p * ((p : ℝ) ^ legendreTemp p α / ((p : ℝ) ^ legendreTemp p α - 1)) = α := by
  rw [rpow_legendreTemp p hα]; field_simp [(log_prime_pos_main p).ne', (sub_pos.mpr hα).ne']; ring

/-- For $\alpha > \log p$, `geomAmbientEquilibrium p (legendreTemp p α)` gives full measure `1`
to `lyapunovLevelSet p α`. -/
theorem geomAmbientEquilibrium_legendreTemp_lyapunovLevelSet {α : ℝ} (hα : Real.log p < α) :
    geomAmbientEquilibrium p (legendreTemp p α) (lyapunovLevelSet p α) = 1 := by
  have h1 := geomAmbientEquilibrium_lyapunovLevelSet p (legendreTemp_pos p hα)
  rwa [log_mul_rpow_legendreTemp_div p hα] at h1

/-- For $\alpha > \log p$, `geomEquilibriumMeasure p (legendreTemp p α)` assigns measure `1`
to `{x : ↥((finiteExpansionSet p)ᶜ) | HasLyapunovExp p x.1 α}`. -/
theorem geomEquilibriumMeasure_legendreTemp_hasLyapunovExp {α : ℝ} (hα : Real.log p < α) :
    geomEquilibriumMeasure p (legendreTemp p α)
      {x : ↥((finiteExpansionSet p)ᶜ) | HasLyapunovExp p x.1 α} = 1 := by
  set t₀ := legendreTemp p α; have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  let _ := isProbabilityMeasure_geomEquilibriumMeasure p ht₀
  have hae := ae_hasLyapunovExp_geomEquilibriumMeasure_aux p ht₀
  rw [log_mul_rpow_legendreTemp_div p hα] at hae
  set S : Set ↥((finiteExpansionSet p)ᶜ) := {x | HasLyapunovExp p x.1 α}
  have hcompl : geomEquilibriumMeasure p t₀ Sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq measure_univ) ?_
  calc (1 : ℝ≥0∞)
      = geomEquilibriumMeasure p t₀ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ geomEquilibriumMeasure p t₀ S + geomEquilibriumMeasure p t₀ Sᶜ := measure_union_le S Sᶜ
    _ = geomEquilibriumMeasure p t₀ S := by rw [hcompl, add_zero]

/-- For $\alpha > \log p$, `geomEquilibriumMeasure p (legendreTemp p α)` is the unique variational
equilibrium state for $-t_\alpha \log \psi$ supported on `HasLyapunovExp p x.1 α`. -/
theorem existsUnique_variationalEquilibrium_legendreTemp_supported {α : ℝ}
    (hα : Real.log p < α) :
    ∃! μ : Measure ↥((finiteExpansionSet p)ᶜ),
      IsVariationalEquilibrium p
        (fun x ↦ -legendreTemp p α * Real.log (geomPotential p x.1)) μ ∧
      μ {x | HasLyapunovExp p x.1 α} = 1 :=
  ⟨geomEquilibriumMeasure p (legendreTemp p α),
    ⟨(isVariationalEquilibrium_geomEquilibriumMeasure_iff p (legendreTemp_pos p hα)).mpr rfl,
      geomEquilibriumMeasure_legendreTemp_hasLyapunovExp p hα⟩,
    fun _ ⟨hμ, _⟩ ↦
      (isVariationalEquilibrium_geomEquilibriumMeasure_iff p (legendreTemp_pos p hα)).mp hμ⟩

/-- Variational determination of $L_p$: analyticity on $(\log p, \infty)$, continuity on
$[\log p, \infty)$, Legendre infimum formula, and unique minimizer and equilibrium state on
$(\log p, \infty)$. -/
theorem principal_lyapunov_spectrum_variational :
    AnalyticOnNhd ℝ (lyapunovSpectrum p) (Set.Ioi (Real.log p)) ∧
    ContinuousOn (lyapunovSpectrum p) (Set.Ici (Real.log p)) ∧
    (∀ α ≥ Real.log p,
      lyapunovSpectrum p α =
        sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α) ∧
    (∀ α > Real.log p,
      0 < legendreTemp p α ∧
      -deriv (geomPressureReal p) (legendreTemp p α) = α ∧
      (∀ t > 0, -deriv (geomPressureReal p) t = α ↔ t = legendreTemp p α) ∧
      (∀ t > 0,
        (geomPressureReal p t + t * α) / α = lyapunovSpectrum p α ↔ t = legendreTemp p α) ∧
      ∃! μ : Measure ↥((finiteExpansionSet p)ᶜ),
        IsVariationalEquilibrium p
          (fun x ↦ -legendreTemp p α * Real.log (geomPotential p x.1)) μ ∧
        μ {x | HasLyapunovExp p x.1 α} = 1) := by
  refine ⟨analyticOnNhd_lyapunovSpectrum p, continuousOn_lyapunovSpectrum p,
    fun _ hα ↦ lyapunovSpectrum_eq_sInf_Ioi p hα, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := (log_prime_pos_main p).trans hα
  refine ⟨legendreTemp_pos p hα, neg_deriv_geomPressureReal_legendreTemp p hα,
    fun _ ht ↦ neg_deriv_geomPressureReal_eq_iff p hα ht, fun t ht ↦ ?_,
    existsUnique_variationalEquilibrium_legendreTemp_supported p hα⟩
  rw [lyapunovSpectrum_eq_legendre p hα, div_left_inj₀ hα_pos.ne']
  exact ⟨fun heq ↦ by_contra fun hne ↦
      (geomPressureReal_add_mul_gt_of_ne_legendreTemp p hα ht hne).ne' heq,
    fun h ↦ by rw [h]⟩

end MainSpectraAndRegularity

/-! ### 3. Digit-Mean and Rational-Approximation Hausdorff Dimension Spectra -/

section ArithmeticSpectra
variable (p : ℕ) [hp : Fact p.Prime]

/-- Points in $p\mathbb{Z}_p \setminus F$ whose valuation digits have asymptotic mean `a`. -/
def digitMeanLevelSet (a : ℝ) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x ∈ (finiteExpansionSet p)ᶜ |
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ)) atTop (𝓝 a)}

/-- Definitional unfolding of `digitMeanLevelSet p a`. -/
theorem digitMeanLevelSet_def (a : ℝ) :
    digitMeanLevelSet p a =
      {x ∈ (finiteExpansionSet p)ᶜ |
        Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))
          atTop (𝓝 a)} := by unfold digitMeanLevelSet; rfl

/-- Membership characterization for `digitMeanLevelSet p a`. -/
@[simp, grind =]
theorem mem_digitMeanLevelSet_iff {a : ℝ} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ digitMeanLevelSet p a ↔ x ∈ (finiteExpansionSet p)ᶜ ∧
      Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))
        atTop (𝓝 a) := by rw [digitMeanLevelSet_def]; rfl

/-- Exact identification `digitMeanLevelSet p a = lyapunovLevelSet p (a * Real.log p)`. -/
theorem digitMeanLevelSet_eq_lyapunovLevelSet (a : ℝ) :
    digitMeanLevelSet p a = lyapunovLevelSet p (a * Real.log p) := by
  have hlog : 0 < Real.log p := log_prime_pos_main p; ext x
  rw [mem_digitMeanLevelSet_iff, mem_lyapunovLevelSet_iff,
    hasLyapunovExp_iff_tendsto_sum_iterDigitA]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simpa [mul_comm] using h.const_mul (Real.log p),
    fun h ↦ ?_⟩
  have hdiv := h.div_const (Real.log p); rw [mul_div_cancel_right₀ _ hlog.ne'] at hdiv
  exact hdiv.congr fun m ↦ mul_div_cancel_left₀ _ hlog.ne'

/-- Below mean `1`, `digitMeanLevelSet p a` has Hausdorff dimension `0`. -/
theorem toReal_dimH_digitMeanLevelSet_of_lt_one {a : ℝ} (ha : a < 1) :
    (dimH (digitMeanLevelSet p a)).toReal = 0 := by
  have hlt : a * Real.log p < Real.log p := by have := log_prime_pos_main p; nlinarith
  rw [digitMeanLevelSet_eq_lyapunovLevelSet, ← lyapunovSpectrum_def,
    lyapunovSpectrum_eq_zero_of_lt_log p hlt]

/-- At digit mean `1`, `(dimH (digitMeanLevelSet p 1)).toReal = log(p - 1) / log p`. -/
theorem toReal_dimH_digitMeanLevelSet_one :
    (dimH (digitMeanLevelSet p 1)).toReal = Real.log ((p : ℝ) - 1) / Real.log p := by
  rw [digitMeanLevelSet_eq_lyapunovLevelSet, one_mul, ← lyapunovSpectrum_def,
    lyapunovSpectrum_log p]

/-- Closed-form Hausdorff dimension of `digitMeanLevelSet p a` for $1 < a$. -/
theorem toReal_dimH_digitMeanLevelSet_of_one_lt {a : ℝ} (ha : 1 < a) :
    (dimH (digitMeanLevelSet p a)).toReal =
      (a * Real.log a - (a - 1) * Real.log (a - 1) + Real.log ((p : ℝ) - 1)) /
        (a * Real.log p) := by
  have hlog : 0 < Real.log p := log_prime_pos_main p
  have ha0 : 0 < a := zero_lt_one.trans ha; have ha1 : 0 < a - 1 := sub_pos.mpr ha
  rw [digitMeanLevelSet_eq_lyapunovLevelSet, ← lyapunovSpectrum_def,
    lyapunovSpectrum_eq_closed_form p (by nlinarith : Real.log p < a * Real.log p),
    show a * Real.log p - Real.log p = (a - 1) * Real.log p by ring, Real.logb, Real.logb,
    Real.log_mul ha0.ne' hlog.ne', Real.log_mul ha1.ne' hlog.ne']
  field_simp [ha0.ne', hlog.ne']; ring

/-- Unified Hausdorff dimension formula for `digitMeanLevelSet p a` across $1 \le a$. -/
theorem toReal_dimH_digitMeanLevelSet {a : ℝ} (ha : 1 ≤ a) :
    (dimH (digitMeanLevelSet p a)).toReal =
      (a * Real.log a - (a - 1) * Real.log (a - 1) + Real.log ((p : ℝ) - 1)) /
        (a * Real.log p) :=
  ha.eq_or_lt.elim (fun h ↦ h ▸ by simp [toReal_dimH_digitMeanLevelSet_one p])
    (toReal_dimH_digitMeanLevelSet_of_one_lt p)

/-- Below $\log p$, `approxRateLevelSet p α` is empty. -/
theorem approxRateLevelSet_eq_empty_of_lt_log {α : ℝ} (hα : α < Real.log p) :
    approxRateLevelSet p α = ∅ := by
  rw [approxRateLevelSet_eq_lyapunovLevelSet, lyapunovLevelSet_eq_empty_of_lt_log p hα]

/-- Below $\log p$, `(dimH (approxRateLevelSet p α)).toReal = 0`. -/
theorem toReal_dimH_approxRateLevelSet_eq_zero_of_lt_log {α : ℝ} (hα : α < Real.log p) :
    (dimH (approxRateLevelSet p α)).toReal = 0 := by
  rw [toReal_dimH_approxRateLevelSet, lyapunovSpectrum_eq_zero_of_lt_log p hα]

/-- At $\alpha = \log p$, `(dimH (approxRateLevelSet p (Real.log p))).toReal` equals
`Real.log (p - 1) / Real.log p`. -/
theorem toReal_dimH_approxRateLevelSet_log :
    (dimH (approxRateLevelSet p (Real.log p))).toReal = Real.log ((p : ℝ) - 1) / Real.log p := by
  rw [toReal_dimH_approxRateLevelSet, lyapunovSpectrum_log p]

/-- Guarded Legendre infimum formula for `(dimH (approxRateLevelSet p α)).toReal` for
$\alpha \ge \log p$. -/
theorem toReal_dimH_approxRateLevelSet_eq_sInf_Ioi {α : ℝ} (hα : Real.log p ≤ α) :
    (dimH (approxRateLevelSet p α)).toReal =
      sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α := by
  rw [toReal_dimH_approxRateLevelSet, lyapunovSpectrum_eq_sInf_Ioi p hα]

/-- Repaired closed-form Hausdorff dimension of `approxRateLevelSet p α` for $\alpha > \log p$. -/
theorem toReal_dimH_approxRateLevelSet_eq_closed_form {α : ℝ} (hα : Real.log p < α) :
    (dimH (approxRateLevelSet p α)).toReal =
      (Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
        α * Real.logb p α - α * Real.logb p (α - Real.log p)) / α := by
  rw [toReal_dimH_approxRateLevelSet, lyapunovSpectrum_eq_closed_form p hα]

/-- `ENNReal`-valued Hausdorff dimension of `approxRateLevelSet p α` ($\alpha > \log p$). -/
theorem dimH_approxRateLevelSet_eq_ofReal_closed_form {α : ℝ} (hα : Real.log p < α) :
    dimH (approxRateLevelSet p α) =
      ENNReal.ofReal
        ((Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
          α * Real.logb p α - α * Real.logb p (α - Real.log p)) / α) := by
  rw [dimH_approxRateLevelSet, ← ofReal_lyapunovSpectrum, lyapunovSpectrum_eq_closed_form p hα]

end ArithmeticSpectra

/-! ### 4. Periodic Points of $T_p$ and Petalic Quadratic Fixed Points -/

section PeriodicAndPetalic
variable (p : ℕ) [hp : Fact p.Prime]

/-- Every nonzero periodic point of `schneiderMap p` of period $n \ge 1$ lies in
`(finiteExpansionSet p)ᶜ`. -/
theorem mem_compl_finiteExpansionSet_of_isPeriodicPt_ne_zero
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ}
    (hper : Function.IsPeriodicPt (schneiderMap p) n x) (hn : 1 ≤ n) (hx : x ≠ 0) :
    x ∈ (finiteExpansionSet p)ᶜ := by
  rw [mem_compl_finiteExpansionSet_iff]; intro k hk0
  have hzero : ∀ j : ℕ, (schneiderMap p)^[j] 0 = 0 := fun j ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, schneiderMap_zero]) j
  have hkn : (schneiderMap p)^[n * k] x = x := (hper.mul_const k).eq
  have hle : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  rw [show n * k = (n * k - k) + k by omega, Function.iterate_add_apply, hk0, hzero] at hkn
  exact hx hkn.symm

private lemma iterDigitA_periodic_mod {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ}
    (hper : Function.IsPeriodicPt (schneiderMap p) n x) (k : ℕ) :
    iterDigitA p k x = iterDigitA p (k % n) x := by
  conv_lhs => rw [← Nat.div_add_mod k n, add_comm]
  rw [iterDigitA_add, (hper.mul_const (k / n)).eq]

private lemma sum_range_mul_periodic {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ}
    (hper : Function.IsPeriodicPt (schneiderMap p) n x) (q : ℕ) :
    (∑ k ∈ Finset.range (n * q), (iterDigitA p k x : ℝ)) =
      (q : ℝ) * ∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_one_mul]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [iterDigitA_periodic_mod p hper (n * q + j), Nat.mul_add_mod,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]

/-- Every periodic point `x` of `schneiderMap p` of period $n \ge 1$ has Lyapunov exponent
$\log p \cdot \frac{1}{n} \sum_{k < n} a_{k+1}(x)$. -/
theorem hasLyapunovExp_of_isPeriodicPt {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ}
    (hper : Function.IsPeriodicPt (schneiderMap p) n x) (hn : 1 ≤ n) :
    HasLyapunovExp p x
      (Real.log p * ((∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ)) / (n : ℝ))) := by
  rw [hasLyapunovExp_iff_tendsto_sum_iterDigitA]
  set S : ℝ := ∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  suffices hmean : Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))
      atTop (𝓝 (S / (n : ℝ))) from hmean.const_mul (Real.log p)
  have hbnd : ∀ m : ℕ, 1 ≤ m →
      S / (n : ℝ) - S / (m : ℝ) ≤ (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ) ∧
        (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ) ≤ S / (n : ℝ) + S / (m : ℝ) := by
    intro m hm; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    set q := m / n; set r := m % n
    have hdiv : n * q + r = m := Nat.div_add_mod m n
    have hm_eq : (m : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    have hr_lt : r < n := Nat.mod_lt m hn
    set rem : ℝ := ∑ j ∈ Finset.range r, (iterDigitA p (n * q + j) x : ℝ)
    have hrem_nn : 0 ≤ rem := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hrem_le : rem ≤ S := by
      have hcongr : rem = ∑ j ∈ Finset.range r, (iterDigitA p j x : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [iterDigitA_periodic_mod p hper (n * q + j), Nat.mul_add_mod,
            Nat.mod_eq_of_lt ((Finset.mem_range.mp hj).trans hr_lt)]
      rw [hcongr]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr_lt.le)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hsplit : (∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) = (q : ℝ) * S + rem := by
      rw [← hdiv, Finset.sum_range_add, sum_range_mul_periodic p hper q]
    have hr_le : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr_lt.le
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    rw [hsplit]; refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hn_pos hm_pos, hm_eq]; nlinarith
    · rw [← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ hm_pos hn_pos, hm_eq]; nlinarith
  have hd0 : Tendsto (fun m : ℕ ↦ S / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hd0) (by simpa using tendsto_const_nhds.add hd0)
    ((eventually_ge_atTop 1).mono fun m hm ↦ (hbnd m hm).1)
    ((eventually_ge_atTop 1).mono fun m hm ↦ (hbnd m hm).2)

/-- Value of `lyapunovExp p x` at a periodic point of `schneiderMap p` of period $n \ge 1$. -/
theorem lyapunovExp_of_isPeriodicPt {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ}
    (hper : Function.IsPeriodicPt (schneiderMap p) n x) (hn : 1 ≤ n) :
    lyapunovExp p x =
      Real.log p * ((∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ)) / (n : ℝ)) :=
  (hasLyapunovExp_of_isPeriodicPt p hper hn).lyapunovExp_eq

/-- A fixed point `x` of `schneiderMap p` in `cylinder1 s` lies in `(finiteExpansionSet p)ᶜ`
and has Lyapunov exponent `s.1.1 * Real.log p`. -/
theorem hasLyapunovExp_of_fixedPt_cylinder1 {s : SchneiderSymbol p}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ cylinder1 s) (hfix : schneiderMap p x = x) :
    x ∈ (finiteExpansionSet p)ᶜ ∧ HasLyapunovExp p x ((s.1.1 : ℝ) * Real.log p) := by
  have hper : Function.IsPeriodicPt (schneiderMap p) 1 x := by simpa [Function.IsPeriodicPt]
  refine ⟨mem_compl_finiteExpansionSet_of_isPeriodicPt_ne_zero p hper le_rfl hx.1, ?_⟩
  simpa [Finset.sum_range_one, hx.2.1, mul_comm] using
    hasLyapunovExp_of_isPeriodicPt p hper le_rfl

/-- Logarithmic decomposition of `lyapunovSpectrum p (A * Real.log p)` for $A > 1$. -/
theorem lyapunovSpectrum_mul_log_of_one_lt {A : ℝ} (hA : 1 < A) :
    lyapunovSpectrum p (A * Real.log p) =
      (Real.log ((p : ℝ) - 1) + Real.log (A - 1)) / (A * Real.log p) +
        Real.log (1 + 1 / (A - 1)) / Real.log p := by
  have hlog : 0 < Real.log p := log_prime_pos_main p
  have hA0 : 0 < A := zero_lt_one.trans hA; have hA1 : 0 < A - 1 := sub_pos.mpr hA
  have h1 : 1 + 1 / (A - 1) = A / (A - 1) := by field_simp [hA1.ne']; ring
  rw [lyapunovSpectrum_def, ← digitMeanLevelSet_eq_lyapunovLevelSet,
    toReal_dimH_digitMeanLevelSet_of_one_lt p hA, h1, Real.log_div hA0.ne' hA1.ne']
  field_simp [hA0.ne', hlog.ne']; ring

/-- Evaluation of `lyapunovSpectrum p (a * Real.log p)` at integers $a \ge 1$. -/
theorem lyapunovSpectrum_mul_log_nat (a : ℕ) (ha : 1 ≤ a) :
    lyapunovSpectrum p ((a : ℝ) * Real.log p) =
      if a = 1 then Real.log ((p : ℝ) - 1) / Real.log p
      else (Real.log ((p : ℝ) - 1) + Real.log ((a : ℝ) - 1)) / ((a : ℝ) * Real.log p) +
        Real.log (1 + 1 / ((a : ℝ) - 1)) / Real.log p := by
  split_ifs with ha1
  · subst ha1; rw [Nat.cast_one, one_mul, lyapunovSpectrum_log p]
  · exact lyapunovSpectrum_mul_log_of_one_lt p
      (Nat.one_lt_cast.mpr (lt_of_le_of_ne ha (Ne.symm ha1)))

/-- Non-constant first-$n$ valuation digits yield digit mean $A > 1$ and the logarithmic
decomposition for `lyapunovSpectrum p (Real.log p * A)`. -/
theorem lyapunovSpectrum_periodic_of_exists_iterDigitA_ne
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} {n : ℕ} (hx : x ∈ (finiteExpansionSet p)ᶜ)
    (hn : 1 ≤ n) (hne : ∃ i < n, ∃ j < n, iterDigitA p i x ≠ iterDigitA p j x) :
    let A := (∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ)) / (n : ℝ)
    1 < A ∧
    lyapunovSpectrum p (Real.log p * A) =
      (Real.log ((p : ℝ) - 1) + Real.log (A - 1)) / (A * Real.log p) +
        Real.log (1 + 1 / (A - 1)) / Real.log p := by
  intro A; obtain ⟨i, hi, j, hj, hij⟩ := hne
  have hge1 (k : ℕ) : 1 ≤ iterDigitA p k x :=
    iterDigitA_def p k x ▸ one_le_digitA_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp hx k)
  have hex_gt1 : ∃ k ∈ Finset.range n, (1 : ℝ) < (iterDigitA p k x : ℝ) := by
    by_cases hi_eq : iterDigitA p i x = 1
    · exact ⟨j, Finset.mem_range.mpr hj, Nat.one_lt_cast.mpr
        (lt_of_le_of_ne (hge1 j) fun hj_eq ↦ hij (hi_eq.trans hj_eq))⟩
    · exact ⟨i, Finset.mem_range.mpr hi,
        Nat.one_lt_cast.mpr (lt_of_le_of_ne (hge1 i) (Ne.symm hi_eq))⟩
  have hsum_gt : (n : ℝ) < ∑ k ∈ Finset.range n, (iterDigitA p k x : ℝ) := by
    simpa using Finset.sum_lt_sum (fun k _ ↦ Nat.one_le_cast.mpr (hge1 k)) hex_gt1
  have hA : 1 < A := (one_lt_div (Nat.cast_pos.mpr hn)).mpr hsum_gt
  exact ⟨hA, by rw [mul_comm (Real.log p) A]; exact lyapunovSpectrum_mul_log_of_one_lt p hA⟩

/-- Every length-$1$ cylinder `cylinder1 s` contains a unique fixed point of `schneiderMap p`. -/
theorem existsUnique_fixedPt_cylinder1 (s : SchneiderSymbol p) :
    ∃! x : ↥(IsLocalRing.maximalIdeal ℤ_[p]), x ∈ cylinder1 s ∧ schneiderMap p x = x := by
  refine ⟨codingMap p (fun _ ↦ s),
    ⟨by simpa using iterate_codingMap_mem_cylinder1 (fun _ ↦ s) 0,
      by rw [schneiderMap_codingMap]; rfl⟩,
    fun x ⟨hx_cyl, hfix⟩ ↦ ?_⟩
  have hxF : x ∈ (finiteExpansionSet p)ᶜ := (hasLyapunovExp_of_fixedPt_cylinder1 p hx_cyl hfix).1
  have hiter : ∀ k : ℕ, (schneiderMap p)^[k] x = x := fun k ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) k
  have hsym : (codingHomeomorph p).symm ⟨x, hxF⟩ = fun _ ↦ s := funext fun k ↦ Prod.ext
    (Subtype.ext (by rw [codingHomeomorph_symm_apply_fst, iterDigitA_def, hiter k, hx_cyl.2.1]))
    (Subtype.ext (by rw [codingHomeomorph_symm_apply_snd, iterDigitB_def, hiter k, hx_cyl.2.2]))
  simpa [(codingHomeomorph p).apply_symm_apply ⟨x, hxF⟩] using
    congrArg (fun ω ↦ (codingHomeomorph p ω : ↥(IsLocalRing.maximalIdeal ℤ_[p]))) hsym

/-- Quadratic petalic characterization of nonzero fixed points of `schneiderMap p` in `ℤ_[p]`. -/
theorem schneiderMap_eq_self_iff_quadratic {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    schneiderMap p x = x ↔
      (x : ℤ_[p]) ^ 2 + (digitB x : ℤ_[p]) * (x : ℤ_[p]) - (p : ℤ_[p]) ^ digitA x = 0 := by
  have hx_coe : (x : ℤ_[p]) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
  have hfac : (x : ℤ_[p]) ^ 2 + (digitB x : ℤ_[p]) * (x : ℤ_[p]) - (p : ℤ_[p]) ^ digitA x =
      (x : ℤ_[p]) * ((x : ℤ_[p]) - (schneiderMap p x : ℤ_[p])) := by
    rw [← mul_digitB_add_schneiderMap_of_ne_zero hx]; ring
  rw [hfac, mul_eq_zero, or_iff_right hx_coe, sub_eq_zero]
  exact ⟨fun h ↦ congrArg Subtype.val h.symm, fun h ↦ Subtype.ext h.symm⟩

end PeriodicAndPetalic

/-! ### 5. Boundary Non-Attainment, Infinite Right Slope, and Formula Counterexamples -/

section BoundaryAndFormulaCounterexamples
variable (p : ℕ) [hp : Fact p.Prime]

/-- At $\alpha = \log p$, no $t > 0$ attains $L_p(\log p)$ in the Legendre expression. -/
theorem not_exists_pos_geomPressureReal_attains_at_log :
    ¬ ∃ t > 0, (geomPressureReal p t + t * Real.log p) / Real.log p =
        lyapunovSpectrum p (Real.log p) := by
  rintro ⟨t, ht, heq⟩
  rw [lyapunovSpectrum_log p, div_left_inj₀ (log_prime_pos_main p).ne'] at heq
  exact (log_sub_one_lt_geomPressureReal_add_mul p le_rfl ht).ne' heq

/-- At $\alpha = \log p$, no $t \in \mathbb{R}$ attains the variational infimum $\log(p - 1)$. -/
theorem not_exists_geomVariationalPressure_attains_at_log :
    ¬ ∃ t : ℝ, geomVariationalPressure p t + ((t * Real.log p : ℝ) : EReal) =
        ((Real.log ((p : ℝ) - 1) : ℝ) : EReal) := by
  rintro ⟨t, heq⟩
  by_cases ht : 0 < t
  · rw [geomVariationalPressure_of_pos p ht, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact (log_sub_one_lt_geomPressureReal_add_mul p le_rfl ht).ne' heq
  · rw [geomVariationalPressure_of_nonpos p (le_of_not_gt ht), EReal.top_add_coe] at heq
    exact EReal.top_ne_coe _ heq

/-- At $\alpha = \log p$, no $t > 0$ satisfies $-\frac{d}{dt} P(-t \log \psi) = \log p$. -/
theorem not_exists_pos_neg_deriv_geomPressureReal_eq_log :
    ¬ ∃ t > 0, -deriv (geomPressureReal p) t = Real.log p :=
  fun ⟨_, ht, heq⟩ ↦ (log_lt_neg_deriv_geomPressureReal p ht).ne' heq

/-- Every ambient equilibrium measure `geomAmbientEquilibrium p t` ($t > 0$) gives
`lyapunovLevelSet p (Real.log p)` measure `0`. -/
theorem geomAmbientEquilibrium_lyapunovLevelSet_log_eq_zero {t : ℝ} (ht : 0 < t) :
    geomAmbientEquilibrium p t (lyapunovLevelSet p (Real.log p)) = 0 := by
  set β := Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))
  have hlt : Real.log p < β := by
    have := log_lt_neg_deriv_geomPressureReal p ht
    rwa [deriv_geomPressureReal p ht, neg_mul, neg_neg] at this
  have hF : ∀ᵐ x ∂geomAmbientEquilibrium p t, x ∈ (finiteExpansionSet p)ᶜ := by
    rw [Filter.eventually_iff, mem_ae_iff, Set.ofPred_mem_eq, compl_compl]
    exact geomAmbientEquilibrium_finiteExpansionSet p t
  exact measure_mono_null (t := {x | x ∉ lyapunovLevelSet p β})
    (fun _ hx1 hx2 ↦ hlt.ne (hx1.2.lyapunovExp_eq.symm.trans hx2.2.lyapunovExp_eq))
    (ae_iff.mp (hF.and (ae_hasLyapunovExp_geomAmbientEquilibrium p ht)))

/-- Every equilibrium measure `geomEquilibriumMeasure p t` ($t > 0$) assigns measure `0` to
`HasLyapunovExp p x.1 (Real.log p)`. -/
theorem geomEquilibriumMeasure_hasLyapunovExp_log_eq_zero {t : ℝ} (ht : 0 < t) :
    geomEquilibriumMeasure p t
      {x : ↥((finiteExpansionSet p)ᶜ) | HasLyapunovExp p x.1 (Real.log p)} = 0 := by
  set β := Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))
  have hlt : Real.log p < β := by
    have := log_lt_neg_deriv_geomPressureReal p ht
    rwa [deriv_geomPressureReal p ht, neg_mul, neg_neg] at this
  exact measure_mono_null (t := {x | ¬HasLyapunovExp p x.1 β})
    (fun _ hx1 hx2 ↦ hlt.ne (hx1.lyapunovExp_eq.symm.trans hx2.lyapunovExp_eq))
    (ae_iff.mp (ae_hasLyapunovExp_geomEquilibriumMeasure_aux p ht))

/-- No $t \in \mathbb{R}$ admits a variational equilibrium state for $-t \log \psi$ assigning
measure `1` to $\lambda_p(x) = \log p$. -/
theorem not_exists_variationalEquilibrium_supported_at_log :
    ¬ ∃ t : ℝ, ∃ μ : Measure ↥((finiteExpansionSet p)ᶜ),
      IsVariationalEquilibrium p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ ∧
      μ {x | HasLyapunovExp p x.1 (Real.log p)} = 1 := by
  rintro ⟨t, μ, hμ, hfull⟩
  by_cases ht : 0 < t
  · rw [(isVariationalEquilibrium_geomEquilibriumMeasure_iff p ht).mp hμ,
      geomEquilibriumMeasure_hasLyapunovExp_log_eq_zero p ht] at hfull
    exact zero_ne_one hfull
  · have htop := geomVariationalPressure_of_nonpos p (le_of_not_gt ht)
    rw [geomVariationalPressure_def] at htop
    exact ((isVariationalEquilibrium_iff p).mp hμ).2.1 htop

/-- Infinite right-hand difference quotient of `lyapunovSpectrum p` at $\alpha = \log p$. -/
theorem tendsto_slope_lyapunovSpectrum_log_atTop :
    Tendsto (fun α : ℝ ↦
        (lyapunovSpectrum p α - lyapunovSpectrum p (Real.log p)) / (α - Real.log p))
      (𝓝[>] (Real.log p)) atTop := by
  have hlog : 0 < Real.log p := log_prime_pos_main p
  set C := Real.log (Real.log p) - Real.log ((p : ℝ) - 1)
  have hsub_gt : Tendsto (fun α : ℝ ↦ α - Real.log p) (𝓝[>] (Real.log p)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have hc : ContinuousAt (fun x : ℝ ↦ x - Real.log p) (Real.log p) :=
          continuousAt_id.sub continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ (hα : Real.log p < _) ↦ sub_pos.mpr hα)
  have hnum_top : Tendsto (fun α : ℝ ↦ -Real.log (α - Real.log p) + C)
      (𝓝[>] (Real.log p)) atTop :=
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub_gt)).atTop_add
      tendsto_const_nhds
  have hdiv_top : Tendsto
      (fun α : ℝ ↦ (-Real.log (α - Real.log p) + C) / (2 * (Real.log p) ^ 2))
      (𝓝[>] (Real.log p)) atTop :=
    (Filter.Tendsto.atTop_mul_const (inv_pos.mpr (by positivity)) hnum_top).congr fun _ ↦
      (div_eq_mul_inv _ _).symm
  refine tendsto_atTop_mono' (𝓝[>] (Real.log p)) ?_ hdiv_top
  filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : Real.log p < 2 * Real.log p)),
      hnum_top.eventually_gt_atTop 0]
    with α (hα : Real.log p < α) (hα_lt : α < 2 * Real.log p) hnum_pos
  have hu : 0 < α - Real.log p := sub_pos.mpr hα; have hα_pos : 0 < α := hlog.trans hα
  refine (div_le_div_of_nonneg_left hnum_pos.le (mul_pos hα_pos hlog) (by nlinarith)).trans ?_
  rw [lyapunovSpectrum_eq_closed_form p hα, lyapunovSpectrum_log p, Real.logb, Real.logb]
  have halg : ((Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
          α * (Real.log α / Real.log p) - α * (Real.log (α - Real.log p) / Real.log p)) / α -
          Real.log ((p : ℝ) - 1) / Real.log p) / (α - Real.log p) =
        (Real.log α - Real.log (Real.log p)) / ((α - Real.log p) * Real.log p) +
          (-Real.log (α - Real.log p) + C) / (α * Real.log p) := by
    dsimp only [C]; field_simp [hα_pos.ne', hlog.ne', hu.ne']; ring
  rw [halg]
  have hlog_ge : 0 ≤ (Real.log α - Real.log (Real.log p)) / ((α - Real.log p) * Real.log p) :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_log hlog hα.le)) (mul_pos hu hlog).le
  linarith

/-- Non-differentiability of `lyapunovSpectrum p` on $[\log p, \infty)$ at $\alpha = \log p$. -/
theorem not_differentiableWithinAt_lyapunovSpectrum_Ici_log :
    ¬ DifferentiableWithinAt ℝ (lyapunovSpectrum p) (Set.Ici (Real.log p)) (Real.log p) := by
  intro hd
  have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  rw [show Set.Ici (Real.log p) \ {Real.log p} = Set.Ioi (Real.log p) by
    ext x; simp [lt_iff_le_and_ne, eq_comm]] at hsl
  set d := derivWithin (lyapunovSpectrum p) (Set.Ici (Real.log p)) (Real.log p)
  have hsl' : Tendsto
      (fun α : ℝ ↦ (lyapunovSpectrum p α - lyapunovSpectrum p (Real.log p)) / (α - Real.log p))
      (𝓝[>] (Real.log p)) (𝓝 d) := hsl.congr fun _ ↦ by simp [slope_def_field]
  have htop :=
    (tendsto_slope_lyapunovSpectrum_log_atTop p).eventually (eventually_gt_atTop (d + 1))
  obtain ⟨_, h1, h2⟩ := ((hsl'.eventually (Iio_mem_nhds (lt_add_one d))).and htop).exists
  linarith

/-- No function analytic near $\log p$ agrees with `lyapunovSpectrum p` on $[\log p, \infty)$. -/
theorem not_exists_analyticAt_eqOn_lyapunovSpectrum_Ici :
    ¬ ∃ g : ℝ → ℝ,
      AnalyticAt ℝ g (Real.log p) ∧ Set.EqOn g (lyapunovSpectrum p) (Set.Ici (Real.log p)) := by
  rintro ⟨g, hg, heq⟩
  exact not_differentiableWithinAt_lyapunovSpectrum_Ici_log p
    (hg.differentiableAt.differentiableWithinAt.congr heq.symm
      (heq (Set.mem_Ici.mpr le_rfl)).symm)

/-- `lyapunovSpectrum p` is not real-analytic at $\log p$. -/
theorem not_analyticAt_lyapunovSpectrum_log :
    ¬ AnalyticAt ℝ (lyapunovSpectrum p) (Real.log p) :=
  fun hg ↦ not_exists_analyticAt_eqOn_lyapunovSpectrum_Ici p
    ⟨lyapunovSpectrum p, hg, Set.eqOn_refl _ _⟩

/-- Literal approximation expression omitting $\alpha$ before $\log_p(\alpha - \log p)$. -/
noncomputable def paperApproxSpectrumExpr (p : ℕ) (α : ℝ) : ℝ :=
  (Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
    α * Real.logb p α - Real.logb p (α - Real.log p)) / α

omit hp in
/-- Definitional unfolding of `paperApproxSpectrumExpr p α`. -/
theorem paperApproxSpectrumExpr_def (α : ℝ) :
    paperApproxSpectrumExpr p α =
      (Real.log ((p : ℝ) - 1) + Real.log (α - Real.log p) - Real.log (Real.log p) +
        α * Real.logb p α - Real.logb p (α - Real.log p)) / α := by
  unfold paperApproxSpectrumExpr; rfl

/-- Discrepancy between `paperApproxSpectrumExpr p α` and `(dimH (approxRateLevelSet p α)).toReal`
for $\alpha > \log p$. -/
theorem paperApproxSpectrumExpr_sub_toReal_dimH {α : ℝ} (hα : Real.log p < α) :
    paperApproxSpectrumExpr p α - (dimH (approxRateLevelSet p α)).toReal =
      ((α - 1) / α) * Real.logb p (α - Real.log p) := by
  have hα_pos : 0 < α := (log_prime_pos_main p).trans hα
  rw [paperApproxSpectrumExpr_def, toReal_dimH_approxRateLevelSet_eq_closed_form p hα]
  field_simp [hα_pos.ne']; ring

/-- For every prime $p$, `paperApproxSpectrumExpr p (Real.log p + (p : ℝ) ^ 2)` exceeds `1`. -/
theorem one_lt_paperApproxSpectrumExpr_add_sq :
    1 < paperApproxSpectrumExpr p (Real.log p + (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hlog : 0 < Real.log p := log_prime_pos_main p
  set α := Real.log p + (p : ℝ) ^ 2
  have hsub : α - Real.log p = (p : ℝ) ^ 2 := by dsimp only [α]; ring
  have hα_gt4 : 4 < α := by dsimp only [α]; nlinarith
  have hα_pos : 0 < α := by linarith
  have hlog_diff : 0 < Real.log ((p : ℝ) ^ 2) - Real.log (Real.log p) :=
    sub_pos.mpr (Real.log_lt_log hlog
      (by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < p); nlinarith))
  have hlogb_sq : Real.logb p ((p : ℝ) ^ 2) = 2 := by
    rw [Real.logb, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog.ne']
  have hlogb_gt2 : 2 < Real.logb p α := by
    rw [← hlogb_sq, Real.logb, Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by dsimp [α]; linarith)) hlog
  have hmul_gt : 2 * α < α * Real.logb p α := by nlinarith
  have hlog_p1 : 0 ≤ Real.log ((p : ℝ) - 1) := log_sub_one_nonneg_main p
  rw [paperApproxSpectrumExpr_def, hsub, hlogb_sq, one_lt_div hα_pos]; linarith

/-- At $\alpha = \log p + p^2$, `paperApproxSpectrumExpr p` disagrees with the true Hausdorff
dimension `(dimH (approxRateLevelSet p α)).toReal`. -/
theorem paperApproxSpectrumExpr_ne_toReal_dimH_approxRateLevelSet :
    paperApproxSpectrumExpr p (Real.log p + (p : ℝ) ^ 2) ≠
      (dimH (approxRateLevelSet p (Real.log p + (p : ℝ) ^ 2))).toReal := by
  have hgt := one_lt_paperApproxSpectrumExpr_add_sq p
  have hle : (dimH (approxRateLevelSet p (Real.log p + (p : ℝ) ^ 2))).toReal ≤ 1 := by
    rw [toReal_dimH_approxRateLevelSet]; exact lyapunovSpectrum_le_one p _
  linarith

end BoundaryAndFormulaCounterexamples

end Papers.arxiv_2601_05915
