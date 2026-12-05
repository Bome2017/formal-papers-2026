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

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2601_05915.BoundedLyapunovSpectrum
public import Papers.arxiv_2601_05915.UnboundedLegendre

/-!
# Weak-* Equilibrium Convergence, Tightness, and Wijsman Infimal Convergence for $T_p$

Subsystem-to-full-shift convergence of Legendre inverse temperatures $t_{\alpha, n} \to t_\alpha$,
Markov tightness bounds near $0 \in p\mathbb{Z}_p$, weak-* convergence and tightness of the
bounded-valuation equilibrium states $\nu_{\alpha, n}$ on $p\mathbb{Z}_p \setminus F$
(Theorem 4.1), and Wijsman infimal convergence of $P_n(-t \log \psi)$ to $P(-t \log \psi)$ with
the Legendre lower bound on $L_p(\alpha)$ under standard Lean axioms:
1. **Temperature and pressure limits ($\alpha > \log p$)**: derivative dominance, pointwise
   derivative limit, Legendre root convergence `tendsto_boundedLegendreTemp`, and pressure limit.
2. **Markov tightness bound near $0$**: valuation lower bound on $B(0, p^{-k}) \setminus \{0\}$,
   potential bound, and Markov tail bound `boundedGeomAmbientEquilibrium_real_ball_zero_le`.
3. **Weak-* convergence, tightness, and Theorem 4.1**: cylinder limits, weak-* convergence and
   `MapClusterPt` accumulation of `boundedSubsystemEquilibriumProbSeq` and
   `boundedAmbientEquilibriumProbSeq`, tightness on `↥((finiteExpansionSet p)ᶜ)`, and
   `topological_pressure_and_equilibrium_schneider`.
4. **Wijsman infimal convergence and Legendre lower bound**: `ConvergesInfimally`,
   `biInf_ball_boundedGeomPressure`, `convergesInfimally_boundedGeomPressure`,
   `tendsto_boundedLyapunovSpectrum_to_sInf`, and
   `sInf_Ioi_geomPressureReal_div_le_lyapunovSpectrum`.

## Main declarations
- `Papers.arxiv_2601_05915.deriv_geomPressureReal_lt_deriv_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.tendsto_neg_deriv_boundedGeomPressure_pos`,
  `Papers.arxiv_2601_05915.tendsto_boundedLegendreTemp`,
  `Papers.arxiv_2601_05915.tendsto_boundedGeomPressure_boundedLegendreTemp`.
- `Papers.arxiv_2601_05915.add_one_le_digitA_of_mem_ball_zero`,
  `Papers.arxiv_2601_05915.mul_log_le_log_geomPotential_of_mem_ball_zero`,
  `Papers.arxiv_2601_05915.boundedGeomAmbientEquilibrium_real_ball_zero_le`,
  `Papers.arxiv_2601_05915.one_sub_div_le_boundedGeomEquilibrium_real_compl_ball_zero`.
- `Papers.arxiv_2601_05915.boundedSubsystemEquilibriumProbSeq`,
  `Papers.arxiv_2601_05915.geomEquilibriumProb`,
  `Papers.arxiv_2601_05915.boundedAmbientEquilibriumProbSeq`,
  `Papers.arxiv_2601_05915.geomAmbientEquilibriumProb`,
  `Papers.arxiv_2601_05915.tendsto_boundedGeomAmbientEquilibrium_real_wordCylinder`,
  `Papers.arxiv_2601_05915.tendsto_boundedSubsystemEquilibriumProbSeq`,
  `Papers.arxiv_2601_05915.tendsto_boundedAmbientEquilibriumProbSeq`,
  `Papers.arxiv_2601_05915.mapClusterPt_geomEquilibriumProb`,
  `Papers.arxiv_2601_05915.mapClusterPt_geomAmbientEquilibriumProb`,
  `Papers.arxiv_2601_05915.isTightMeasureSet_range_boundedSubsystemEquilibriumSeq`,
  `Papers.arxiv_2601_05915.topological_pressure_and_equilibrium_schneider`.
- `Papers.arxiv_2601_05915.ConvergesInfimally`,
  `Papers.arxiv_2601_05915.biInf_ball_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.convergesInfimally_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.tendsto_boundedLyapunovSpectrum_to_sInf`,
  `Papers.arxiv_2601_05915.tendsto_iInf_boundedGeomPressure_div_to_sInf`,
  `Papers.arxiv_2601_05915.le_liminf_boundedLyapunovSpectrum`,
  `Papers.arxiv_2601_05915.sInf_Ioi_geomPressureReal_div_le_lyapunovSpectrum`.

## Source correspondence
Section 4 (`Lyapunov_scheinder.tex`, lines 761--815) of M. Alvarado and N. Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`).

## Formalization Notes
None.
-/

public section

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Subsystem Legendre Temperature and Pressure Convergence ($\alpha > \log p$) -/

section TemperatureAndPressureConvergence
variable (p : ℕ) [hp : Fact p.Prime]

/-- Strict derivative dominance $\frac{d}{dt} P(-t \log \psi) < \frac{d}{dt} P_n(-t \log \psi)$
for $1 \le n$ and $t > 0$. -/
theorem deriv_geomPressureReal_lt_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < t) :
    deriv (geomPressureReal p) t < deriv (boundedGeomPressure p n) t := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < (p : ℝ) ^ (t * (n : ℝ)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow hp1 (mul_pos ht hn_pos))
  rw [deriv_geomPressureReal p ht, deriv_boundedGeomPressure_eq_rat p hn ht.ne']
  linarith [mul_pos hlog (div_pos hn_pos hden)]

/-- Non-strict derivative inequality
$\frac{d}{dt} P(-t \log \psi) \le \frac{d}{dt} P_n(-t \log \psi)$ for $1 \le n$ and $t > 0$. -/
theorem deriv_geomPressureReal_le_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : 0 < t) :
    deriv (geomPressureReal p) t ≤ deriv (boundedGeomPressure p n) t :=
  (deriv_geomPressureReal_lt_deriv_boundedGeomPressure p hn ht).le

/-- Pointwise convergence $-\frac{d}{dt} P_n(-t \log \psi) \to -\frac{d}{dt} P(-t \log \psi)$
as $n \to \infty$ for every $t > 0$. -/
theorem tendsto_neg_deriv_boundedGeomPressure_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ -deriv (boundedGeomPressure p n) t) atTop
      (𝓝 (-deriv (geomPressureReal p) t)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  set c : ℝ := t * Real.log p
  have hc : 0 < c := mul_pos ht (Real.log_pos hp1)
  have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (2 / c ^ 2) / (n : ℝ)) atTop (𝓝 0))
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact div_nonneg hn_pos.le (sub_pos.mpr (Real.one_lt_rpow hp1 (mul_pos ht hn_pos))).le
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hn_pos.le) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hexp_eq : (p : ℝ) ^ (t * (n : ℝ)) = Real.exp (c * (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hp0]; congr 1; dsimp only [c]; ring
      have hquad : c ^ 2 * (n : ℝ) ^ 2 / 2 ≤ (p : ℝ) ^ (t * (n : ℝ)) - 1 := by
        rw [hexp_eq]; rw [mul_pow] at hsum
        nlinarith [mul_nonneg hc.le hn_pos.le]
      calc (n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1)
          ≤ (n : ℝ) / (c ^ 2 * (n : ℝ) ^ 2 / 2) :=
            div_le_div_of_nonneg_left hn_pos.le (by positivity) hquad
        _ = (2 / c ^ 2) / (n : ℝ) := by field_simp [hc.ne', hn_pos.ne']
  have hlim : Tendsto (fun n : ℕ ↦
      Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1) -
        (n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1)))
      atTop (𝓝 (-deriv (geomPressureReal p) t)) := by
    rw [deriv_geomPressureReal p ht, neg_mul, neg_neg]
    simpa [sub_zero] using (tendsto_const_nhds.sub hrem).const_mul (Real.log p)
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [deriv_boundedGeomPressure_eq_rat p hn ht.ne']; ring

/-- Convergence of the subsystem Legendre inverse temperatures $t_{\alpha, n} \to t_\alpha$ as
$n \to \infty$ for every $\alpha > \log p$. -/
theorem tendsto_boundedLegendreTemp {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦ boundedLegendreTemp p n α) atTop (𝓝 (legendreTemp p α)) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  set t₀ := legendreTemp p α
  have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (t₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos ht₀)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht_lo_pos : 0 < t₀ - δ := by linarith [min_le_right (ε / 2) (t₀ / 2)]
  have ht_hi_pos : 0 < t₀ + δ := by linarith
  have hα_eq := neg_deriv_geomPressureReal_legendreTemp p hα
  have hmono := strictMonoOn_deriv_geomPressureReal p
  have hhi_lt : -deriv (geomPressureReal p) (t₀ + δ) < α := by
    have hlt := hmono ht₀ ht_hi_pos (by linarith : t₀ < t₀ + δ); dsimp only [t₀] at hlt; linarith
  have hlo_gt : α < -deriv (geomPressureReal p) (t₀ - δ) := by
    have hlt := hmono ht_lo_pos ht₀ (by linarith : t₀ - δ < t₀); dsimp only [t₀] at hlt; linarith
  have hev_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.log p > α :=
    (Filter.Tendsto.atTop_mul_const hlog tendsto_natCast_atTop_atTop).eventually_gt_atTop α
  filter_upwards [eventually_ge_atTop 2, hev_n,
    (tendsto_neg_deriv_boundedGeomPressure_pos p ht_hi_pos).eventually (Iio_mem_nhds hhi_lt),
    (tendsto_neg_deriv_boundedGeomPressure_pos p ht_lo_pos).eventually (Ioi_mem_nhds hlo_gt)]
    with n hn2 hnα hnhi hnlo
  have hspec := (boundedLegendreTemp_spec p hn2 ⟨hα, hnα⟩).1
  have hanti := strictAnti_neg_deriv_boundedGeomPressure p hn2
  have hlt_hi : boundedLegendreTemp p n α < t₀ + δ := hanti.lt_iff_gt.mp (by linarith)
  have hgt_lo : t₀ - δ < boundedLegendreTemp p n α := hanti.lt_iff_gt.mp (by linarith)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Convergence of the subsystem pressures along the Legendre temperatures:
$P_n(-t_{\alpha, n} \log \psi) \to P(-t_\alpha \log \psi)$ as $n \to \infty$
for $\alpha > \log p$. -/
theorem tendsto_boundedGeomPressure_boundedLegendreTemp {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦ boundedGeomPressure p n (boundedLegendreTemp p n α))
      atTop (𝓝 (geomPressureReal p (legendreTemp p α))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp_sub : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  set t₀ := legendreTemp p α
  have ht₀ : 0 < t₀ := legendreTemp_pos p hα
  have ht_tend := tendsto_boundedLegendreTemp p hα
  have htail : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-boundedLegendreTemp p n α * (n : ℝ)))
      atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ ((p : ℝ) ^ (-(t₀ / 2))) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _)
        (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (half_pos ht₀)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun _ ↦ (Real.rpow_pos_of_pos hp0 _).le) ?_
    filter_upwards [ht_tend.eventually (Ioi_mem_nhds (half_lt_self ht₀))] with n hn_gt
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-(t₀ / 2))) n, ← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hsub1 : Tendsto (fun n : ℕ ↦ 1 - (p : ℝ) ^ (-boundedLegendreTemp p n α * (n : ℝ)))
      atTop (𝓝 1) := by simpa [sub_zero] using tendsto_const_nhds.sub htail
  have hden_pos : 0 < (p : ℝ) ^ t₀ - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 ht₀)
  have hden_tend : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ boundedLegendreTemp p n α - 1)
      atTop (𝓝 ((p : ℝ) ^ t₀ - 1)) :=
    ((Real.continuous_const_rpow hp0.ne').tendsto t₀ |>.comp ht_tend).sub tendsto_const_nhds
  have hquot : Tendsto (fun n : ℕ ↦
      (((p : ℝ) - 1) / ((p : ℝ) ^ boundedLegendreTemp p n α - 1)) *
        (1 - (p : ℝ) ^ (-boundedLegendreTemp p n α * (n : ℝ))))
      atTop (𝓝 (((p : ℝ) - 1) / ((p : ℝ) ^ t₀ - 1))) := by
    simpa [mul_one] using (tendsto_const_nhds.div hden_tend hden_pos.ne').mul hsub1
  have hlog_lim : Tendsto (fun n : ℕ ↦ Real.log (
      (((p : ℝ) - 1) / ((p : ℝ) ^ boundedLegendreTemp p n α - 1)) *
        (1 - (p : ℝ) ^ (-boundedLegendreTemp p n α * (n : ℝ)))))
      atTop (𝓝 (geomPressureReal p t₀)) := by
    rw [geomPressureReal_def]
    exact (Real.continuousAt_log (div_pos hp_sub hden_pos).ne').tendsto.comp hquot
  refine hlog_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    ht_tend.eventually (Ioi_mem_nhds (half_lt_self ht₀))] with n hn1 htn_gt
  set tn := boundedLegendreTemp p n α
  have htn0 : 0 < tn := (half_pos ht₀).trans htn_gt
  have hAn : 0 < (p : ℝ) ^ (tn * (n : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hBn : 0 < (p : ℝ) ^ tn - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 htn0)
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-tn * (n : ℝ)) := sub_pos.mpr <|
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (mul_neg_of_neg_of_pos (neg_lt_zero.mpr htn0)
      (Nat.cast_pos.mpr hn1))
  have hprod : (p : ℝ) ^ (tn * (n : ℝ)) * (1 - (p : ℝ) ^ (-tn * (n : ℝ))) =
      (p : ℝ) ^ (tn * (n : ℝ)) - 1 := by
    rw [mul_sub, mul_one, ← Real.rpow_add hp0,
      show tn * (n : ℝ) + -tn * (n : ℝ) = 0 by ring, Real.rpow_zero]
  have hrat_eq : ((p : ℝ) ^ (tn * (n : ℝ)) - 1) /
      ((p : ℝ) ^ (tn * (n : ℝ)) * ((p : ℝ) ^ tn - 1)) =
      (1 - (p : ℝ) ^ (-tn * (n : ℝ))) / ((p : ℝ) ^ tn - 1) := by
    rw [← hprod, mul_div_mul_left _ _ hAn.ne']
  rw [boundedGeomPressure_eq_log_rat p hn1 htn0.ne', hrat_eq,
    ← Real.log_mul hp_sub.ne' (div_pos hsub_pos hBn).ne', mul_div_left_comm, mul_comm]

end TemperatureAndPressureConvergence

/-! ### 2. Valuation Lower Bound and Markov Tightness Bound Near Zero -/

section MarkovTightnessBound
variable (p : ℕ) [hp : Fact p.Prime]

/-- Every nonzero point $x \in B(0, p^{-k}) \subseteq p\mathbb{Z}_p$ has first valuation digit
$a_1(x) \ge k + 1$. -/
theorem add_one_le_digitA_of_mem_ball_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0)
    {k : ℕ} (hball : x ∈ Metric.ball (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p]))
      ((p : ℝ) ^ (-(k : ℤ)))) :
    k + 1 ≤ digitA x := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  rw [ball_zpow_neg_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at hball
  have hnorm : ‖(x : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k + 1 : ℤ)) := hball
  rw [norm_coe_eq_zpow_neg_digitA hx] at hnorm
  have hexp := (zpow_le_zpow_iff_right₀ hp1).mp hnorm; omega

/-- Lower bound $(k + 1) \log p \le \log \psi(x)$ for $x \in (p\mathbb{Z}_p \setminus F) \cap
B(0, p^{-k})$. -/
theorem mul_log_le_log_geomPotential_of_mem_ball_zero {x : ↥((finiteExpansionSet p)ᶜ)} {k : ℕ}
    (hball : x.1 ∈ Metric.ball (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p])) ((p : ℝ) ^ (-(k : ℤ)))) :
    ((k + 1 : ℕ) : ℝ) * Real.log p ≤ Real.log (geomPotential p x.1) := by
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp.out.one_lt.le)
  have hdig := add_one_le_digitA_of_mem_ball_zero p
    (ne_zero_of_mem_compl_finiteExpansionSet x.2) hball
  rw [log_geomPotential]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdig) hlog

/-- Markov tail bound near $0$ for the bounded-valuation equilibrium state $\nu_{\alpha, n}$: for
$2 \le n$, $\alpha \in (\log p, n \log p)$, and $k \in \mathbb{N}$,
$\nu_{\alpha, n}(B(0, p^{-k})) \le \frac{\alpha}{(k + 1) \log p}$. -/
theorem boundedGeomAmbientEquilibrium_real_ball_zero_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) (k : ℕ) :
    (boundedGeomAmbientEquilibrium p n (boundedLegendreTemp p n α)).real
      (Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) ≤
      α / (((k + 1 : ℕ) : ℝ) * Real.log p) := by
  have hn1 : 1 ≤ n := by omega
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  set t₀ := boundedLegendreTemp p n α
  set ν := boundedGeomEquilibrium p n t₀
  have := isProbabilityMeasure_boundedGeomEquilibrium p hn1 t₀
  let g : ↥(boundedValSet p n \ finiteExpansionSet p) → ℝ :=
    fun y ↦ Real.log (geomPotential p y.1)
  have hg_cont : Continuous g := by
    let φ : BoundedSymbol p n → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
    have heq : g = fun y ↦ φ ((boundedCodingHomeomorph p n).symm y 0) := by
      ext y; simp [g, φ, iterDigitA_zero]
    rw [heq]
    exact (continuous_of_discreteTopology (f := φ)).comp
      ((continuous_apply 0).comp (boundedCodingHomeomorph p n).symm.continuous)
  have hg_int : Integrable g ν := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g)
  have hg_nn : 0 ≤ᵐ[ν] g := Eventually.of_forall fun y ↦ by
    dsimp only [g]; rw [log_geomPotential]; exact mul_nonneg (Nat.cast_nonneg _) hlog.le
  set M : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log p
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) hlog
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int M
  have hint_α : (∫ y, g y ∂ν) = α :=
    (integral_log_geomPotential_eq_neg_deriv p hn1 t₀).trans (boundedLegendreTemp_spec p hn hα).1
  rw [hint_α] at hmarkov
  have hsub : (Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) → _) ⁻¹'
      Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ))) ⊆ {y | M ≤ g y} :=
    fun y hy ↦ mul_log_le_log_geomPotential_of_mem_ball_zero p (x := ⟨y.1, y.2.2⟩) hy
  have hmeas_eq : (boundedGeomAmbientEquilibrium p n t₀).real
      (Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) =
      ν.real (Subtype.val ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) := by
    rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
      ← boundedGeomEquilibrium_def,
      map_measureReal_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
  rw [hmeas_eq, le_div_iff₀ hM_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hM_pos.le).trans hmarkov

/-- Complement mass lower bound away from $0$: for $2 \le n$, $\alpha \in (\log p, n \log p)$,
and $k \in \mathbb{N}$,
$1 - \frac{\alpha}{(k + 1) \log p} \le \nu_{\alpha, n}(p\mathbb{Z}_{p,n} \setminus B(0, p^{-k}))$.
-/
theorem one_sub_div_le_boundedGeomEquilibrium_real_compl_ball_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) (k : ℕ) :
    1 - α / (((k + 1 : ℕ) : ℝ) * Real.log p) ≤
      (boundedGeomEquilibrium p n (boundedLegendreTemp p n α)).real
        ((Subtype.val ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ))))ᶜ) := by
  have hn1 : 1 ≤ n := by omega
  set t₀ := boundedLegendreTemp p n α
  have := isProbabilityMeasure_boundedGeomEquilibrium p hn1 t₀
  have hB : MeasurableSet
      ((Subtype.val : ↥(boundedValSet p n \ finiteExpansionSet p) → _) ⁻¹'
        Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) :=
    Metric.isOpen_ball.measurableSet.preimage measurable_subtype_coe
  rw [probReal_compl_eq_one_sub hB]
  have hmap : (boundedGeomEquilibrium p n t₀).real
      (Subtype.val ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) =
      (boundedGeomAmbientEquilibrium p n t₀).real (Metric.ball 0 ((p : ℝ) ^ (-(k : ℤ)))) := by
    rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
      ← boundedGeomEquilibrium_def,
      map_measureReal_apply measurable_subtype_coe Metric.isOpen_ball.measurableSet]
  linarith [boundedGeomAmbientEquilibrium_real_ball_zero_le p hn hα k]

end MarkovTightnessBound

/-! ### 3. Weak-* Convergence, Tightness, and Complete Theorem 4.1 -/

section WeakStarAndTightness
variable (p : ℕ) [hp : Fact p.Prime]

/-- Totalized sequence of subsystem equilibrium measures pushed forward to
`↥((finiteExpansionSet p)ᶜ)` via `boundedIncl p (max n 1)`. -/
noncomputable def boundedSubsystemEquilibriumSeq (α : ℝ) (n : ℕ) :
    Measure ↥((finiteExpansionSet p)ᶜ) :=
  (boundedGeomEquilibrium p (max n 1) (boundedLegendreTemp p (max n 1) α)).map
    (boundedIncl p (max n 1))
lemma boundedSubsystemEquilibriumSeq_def (α : ℝ) (n : ℕ) :
    boundedSubsystemEquilibriumSeq p α n =
      (boundedGeomEquilibrium p (max n 1) (boundedLegendreTemp p (max n 1) α)).map
        (boundedIncl p (max n 1)) := by
  unfold boundedSubsystemEquilibriumSeq; rfl

/-- For $1 \le n$, `boundedSubsystemEquilibriumSeq p α n` is the pushforward of
`boundedGeomEquilibrium p n (boundedLegendreTemp p n α)` along `boundedIncl p n`. -/
@[simp]
theorem boundedSubsystemEquilibriumSeq_of_one_le (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    boundedSubsystemEquilibriumSeq p α n =
      (boundedGeomEquilibrium p n (boundedLegendreTemp p n α)).map (boundedIncl p n) := by
  rw [boundedSubsystemEquilibriumSeq_def, max_eq_left hn]

/-- Every measure `boundedSubsystemEquilibriumSeq p α n` is a Borel probability measure on
`↥((finiteExpansionSet p)ᶜ)`. -/
instance instIsProbabilityMeasureBoundedSubsystemEquilibriumSeq (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (boundedSubsystemEquilibriumSeq p α n) := by
  have := isProbabilityMeasure_boundedGeomEquilibrium p (le_max_right n 1)
    (boundedLegendreTemp p (max n 1) α)
  rw [boundedSubsystemEquilibriumSeq_def]
  exact ⟨by rw [Measure.map_apply (continuous_boundedIncl (max n 1)).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Sequence of subsystem equilibrium states $\nu_{\alpha, \max(n, 1)}$ viewed in
`ProbabilityMeasure ↥((finiteExpansionSet p)ᶜ)`. -/
noncomputable def boundedSubsystemEquilibriumProbSeq (α : ℝ) (n : ℕ) :
    ProbabilityMeasure ↥((finiteExpansionSet p)ᶜ) :=
  ⟨boundedSubsystemEquilibriumSeq p α n, inferInstance⟩
lemma boundedSubsystemEquilibriumProbSeq_def (α : ℝ) (n : ℕ) :
    boundedSubsystemEquilibriumProbSeq p α n =
      ⟨boundedSubsystemEquilibriumSeq p α n, inferInstance⟩ := by
  unfold boundedSubsystemEquilibriumProbSeq; rfl

/-- Underlying `Measure` coercion of `boundedSubsystemEquilibriumProbSeq p α n`. -/
@[simp]
theorem coe_boundedSubsystemEquilibriumProbSeq (α : ℝ) (n : ℕ) :
    (boundedSubsystemEquilibriumProbSeq p α n : Measure ↥((finiteExpansionSet p)ᶜ)) =
      boundedSubsystemEquilibriumSeq p α n := by
  rw [boundedSubsystemEquilibriumProbSeq_def]; rfl

/-- Equilibrium probability measure $\nu_t$ ($t > 0$) packaged in
`ProbabilityMeasure ↥((finiteExpansionSet p)ᶜ)`. -/
noncomputable def geomEquilibriumProb {t : ℝ} (ht : 0 < t) :
    ProbabilityMeasure ↥((finiteExpansionSet p)ᶜ) :=
  ⟨geomEquilibriumMeasure p t, isProbabilityMeasure_geomEquilibriumMeasure p ht⟩
lemma geomEquilibriumProb_def {t : ℝ} (ht : 0 < t) :
    geomEquilibriumProb p ht =
      ⟨geomEquilibriumMeasure p t, isProbabilityMeasure_geomEquilibriumMeasure p ht⟩ := by
  unfold geomEquilibriumProb; rfl

/-- Underlying `Measure` coercion of `geomEquilibriumProb p ht`. -/
@[simp]
theorem coe_geomEquilibriumProb {t : ℝ} (ht : 0 < t) :
    (geomEquilibriumProb p ht : Measure ↥((finiteExpansionSet p)ᶜ)) =
      geomEquilibriumMeasure p t := by
  rw [geomEquilibriumProb_def]; rfl

/-- Sequence of ambient subsystem equilibrium states $\nu_{\alpha, \max(n, 1)}$ viewed in
`ProbabilityMeasure ↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def boundedAmbientEquilibriumProbSeq (α : ℝ) (n : ℕ) :
    ProbabilityMeasure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨boundedGeomAmbientEquilibrium p (max n 1) (boundedLegendreTemp p (max n 1) α),
    isProbabilityMeasure_boundedGeomAmbientEquilibrium p (le_max_right n 1) _⟩
lemma boundedAmbientEquilibriumProbSeq_def (α : ℝ) (n : ℕ) :
    boundedAmbientEquilibriumProbSeq p α n =
      ⟨boundedGeomAmbientEquilibrium p (max n 1) (boundedLegendreTemp p (max n 1) α),
        isProbabilityMeasure_boundedGeomAmbientEquilibrium p (le_max_right n 1) _⟩ := by
  unfold boundedAmbientEquilibriumProbSeq; rfl

/-- Underlying `Measure` coercion of `boundedAmbientEquilibriumProbSeq p α n`. -/
@[simp]
theorem coe_boundedAmbientEquilibriumProbSeq (α : ℝ) (n : ℕ) :
    (boundedAmbientEquilibriumProbSeq p α n : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) =
      boundedGeomAmbientEquilibrium p (max n 1) (boundedLegendreTemp p (max n 1) α) := by
  rw [boundedAmbientEquilibriumProbSeq_def]; rfl

/-- `boundedAmbientEquilibriumProbSeq p α n` is the pushforward of
`boundedSubsystemEquilibriumProbSeq p α n` along `Subtype.val`. -/
theorem boundedAmbientEquilibriumProbSeq_eq_map (α : ℝ) (n : ℕ) :
    boundedAmbientEquilibriumProbSeq p α n =
      (boundedSubsystemEquilibriumProbSeq p α n).map Subtype.val := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_boundedAmbientEquilibriumProbSeq, ProbabilityMeasure.toMeasure_map,
    coe_boundedSubsystemEquilibriumProbSeq, boundedSubsystemEquilibriumSeq_def,
    Measure.map_map continuous_subtype_val.measurable
      (continuous_boundedIncl (max n 1)).measurable,
    boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
    ← boundedGeomEquilibrium_def]
  rfl

/-- Ambient equilibrium probability measure $\nu_t$ ($t > 0$) packaged in
`ProbabilityMeasure ↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def geomAmbientEquilibriumProb {t : ℝ} (ht : 0 < t) :
    ProbabilityMeasure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨geomAmbientEquilibrium p t, isProbabilityMeasure_geomAmbientEquilibrium p ht⟩
lemma geomAmbientEquilibriumProb_def {t : ℝ} (ht : 0 < t) :
    geomAmbientEquilibriumProb p ht =
      ⟨geomAmbientEquilibrium p t, isProbabilityMeasure_geomAmbientEquilibrium p ht⟩ := by
  unfold geomAmbientEquilibriumProb; rfl

/-- Underlying `Measure` coercion of `geomAmbientEquilibriumProb p ht`. -/
@[simp]
theorem coe_geomAmbientEquilibriumProb {t : ℝ} (ht : 0 < t) :
    (geomAmbientEquilibriumProb p ht : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) =
      geomAmbientEquilibrium p t := by
  rw [geomAmbientEquilibriumProb_def]; rfl

/-- `geomAmbientEquilibriumProb p ht` is the pushforward of `geomEquilibriumProb p ht` along
`Subtype.val`. -/
theorem geomAmbientEquilibriumProb_eq_map {t : ℝ} (ht : 0 < t) :
    geomAmbientEquilibriumProb p ht = (geomEquilibriumProb p ht).map Subtype.val := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_geomAmbientEquilibriumProb, ProbabilityMeasure.toMeasure_map,
    coe_geomEquilibriumProb, geomAmbientEquilibrium_def]

omit hp in
private lemma lift_word_to_boundedSymbol (w : List (SchneiderSymbol p)) {n : ℕ}
    (hw : ∀ s ∈ w, s.1.1 ≤ n) :
    ∃ w_b : List (BoundedSymbol p n), w_b.map toSchneiderSymbol = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons s u ih =>
    obtain ⟨u_b, hu_b⟩ := ih fun s' hs' ↦ hw s' (List.mem_cons_of_mem s hs')
    let b : BoundedSymbol p n := (⟨s.1.1, s.1.2, hw s List.mem_cons_self⟩, s.2)
    have hb : toSchneiderSymbol b = s := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    exact ⟨b :: u_b, by rw [List.map_cons, hb, hu_b]⟩

omit hp in
private lemma exists_cutoff_for_word (w : List (SchneiderSymbol p)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ s ∈ w, s.1.1 ≤ M := by
  induction w with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons s u ih =>
    obtain ⟨M, h1M, hMu⟩ := ih
    refine ⟨max s.1.1 M, h1M.trans (le_max_right _ _), fun s' hs' ↦ ?_⟩
    rcases List.mem_cons.mp hs' with rfl | hmem
    · exact le_max_left _ _
    · exact (hMu s' hmem).trans (le_max_right _ _)

/-- Cylinder convergence $\nu_{\alpha, n}(I_w) \to \nu_{t_\alpha}(I_w)$ as $n \to \infty$ for
$\alpha > \log p$ and every finite word `w : List (SchneiderSymbol p)`. -/
theorem tendsto_boundedGeomAmbientEquilibrium_real_wordCylinder {α : ℝ} (hα : Real.log p < α)
    (w : List (SchneiderSymbol p)) :
    Tendsto (fun n : ℕ ↦
        (boundedGeomAmbientEquilibrium p n (boundedLegendreTemp p n α)).real (wordCylinder w))
      atTop (𝓝 ((geomAmbientEquilibrium p (legendreTemp p α)).real (wordCylinder w))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [geomAmbientEquilibrium_real_wordCylinder p (legendreTemp_pos p hα) w]
  have ht_pow : Tendsto (fun n : ℕ ↦ (p : ℝ) ^ (-boundedLegendreTemp p n α * (wordSumA w : ℝ)))
      atTop (𝓝 ((p : ℝ) ^ (-legendreTemp p α * (wordSumA w : ℝ)))) :=
    (Real.continuous_const_rpow hp0.ne').tendsto _ |>.comp
      ((tendsto_boundedLegendreTemp p hα).neg.mul_const (wordSumA w : ℝ))
  have ht_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-(w.length : ℝ) * boundedGeomPressure p n (boundedLegendreTemp p n α)))
      atTop (𝓝 (Real.exp (-(w.length : ℝ) * geomPressureReal p (legendreTemp p α)))) :=
    (Real.continuous_exp.tendsto _).comp
      ((tendsto_boundedGeomPressure_boundedLegendreTemp p hα).const_mul (-(w.length : ℝ)))
  obtain ⟨M, h1M, hMw⟩ := exists_cutoff_for_word p w
  refine (ht_pow.mul ht_exp).congr' ((eventually_ge_atTop M).mono fun n hnM ↦ ?_)
  dsimp only
  obtain ⟨w_b, hw_b⟩ := lift_word_to_boundedSymbol p w fun s hs ↦ (hMw s hs).trans hnM
  rw [← hw_b, boundedGeomAmbientEquilibrium_real_wordCylinder p (h1M.trans hnM) _ w_b,
    List.length_map]

omit hp in
private def symPrefixSet (w : List (SchneiderSymbol p)) : Set (ℕ → SchneiderSymbol p) :=
  {ω | ∀ i : Fin w.length, ω i.1 = w.get i}

omit hp in
private lemma isOpen_symPrefixSet (w : List (SchneiderSymbol p)) : IsOpen (symPrefixSet p w) := by
  have heq : symPrefixSet p w =
      ⋂ i : Fin w.length, (fun ω : ℕ → SchneiderSymbol p ↦ ω i.1) ⁻¹' {w.get i} := by
    ext ω; simp [symPrefixSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.1)

omit hp in
private lemma isPiSystem_range_symPrefixSet : IsPiSystem (Set.range (symPrefixSet p)) := by
  rintro A ⟨w₁, rfl⟩ B ⟨w₂, rfl⟩ ⟨ω₀, hω₁, hω₂⟩
  rcases le_total w₁.length w₂.length with hle | hle
  · have hsub : symPrefixSet p w₂ ⊆ symPrefixSet p w₁ := fun ω hω i ↦ by
      rw [hω ⟨i.1, i.2.trans_le hle⟩, ← hω₂ ⟨i.1, i.2.trans_le hle⟩, hω₁ i]
    rw [Set.inter_eq_right.mpr hsub]; exact ⟨w₂, rfl⟩
  · have hsub : symPrefixSet p w₁ ⊆ symPrefixSet p w₂ := fun ω hω i ↦ by
      rw [hω ⟨i.1, i.2.trans_le hle⟩, ← hω₁ ⟨i.1, i.2.trans_le hle⟩, hω₂ i]
    rw [Set.inter_eq_left.mpr hsub]; exact ⟨w₁, rfl⟩

omit hp in
private lemma exists_symPrefixSet_nhds_subset {u : Set (ℕ → SchneiderSymbol p)} (hu : IsOpen u)
    {ω : ℕ → SchneiderSymbol p} (hω : ω ∈ u) :
    ∃ s ∈ Set.range (symPrefixSet p), s ∈ 𝓝 ω ∧ s ⊆ u := by
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hu ω hω
  let m : ℕ := I.sup id + 1
  let w : List (SchneiderSymbol p) := List.ofFn fun i : Fin m ↦ ω i.1
  refine ⟨symPrefixSet p w, ⟨w, rfl⟩, ?_, fun ω' hω' ↦ hsub fun k hk ↦ ?_⟩
  · exact (isOpen_symPrefixSet p w).mem_nhds fun i ↦ by
      simp only [w, List.get_eq_getElem, List.getElem_ofFn]
  · have hkm : k < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_coe.mp hk))
    have hk_eq : ω' k = ω k := by
      have hi := hω' ⟨k, by rw [List.length_ofFn]; exact hkm⟩
      simpa only [w, List.get_eq_getElem, List.getElem_ofFn] using hi
    rw [hk_eq]; exact (hV k hk).2

private lemma preimage_codingHomeomorph_symm_symPrefixSet (w : List (SchneiderSymbol p)) :
    (codingHomeomorph p).symm ⁻¹' symPrefixSet p w =
      (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) ⁻¹' wordCylinder w := by
  ext x
  simp only [Set.mem_preimage, symPrefixSet, Set.mem_ofPred_eq, wordCylinder_eq_iInter,
    Set.mem_iInter]
  constructor
  · intro h i
    have hcod := congrArg Subtype.val ((codingHomeomorph p).apply_symm_apply x)
    rw [coe_codingHomeomorph_apply] at hcod
    rw [← hcod, ← h i]; exact iterate_codingMap_mem_cylinder1 ((codingHomeomorph p).symm x) i.1
  · intro h i; have hi := h i
    exact Prod.ext (Subtype.ext (by rw [codingHomeomorph_symm_apply_fst, iterDigitA_def, hi.2.1]))
      (Subtype.ext (by rw [codingHomeomorph_symm_apply_snd, iterDigitB_def, hi.2.2]))

private noncomputable def geomSymProb {t : ℝ} (ht : 0 < t) :
    ProbabilityMeasure (ℕ → SchneiderSymbol p) :=
  ⟨geomSymMeasure p t, isProbabilityMeasure_geomSymMeasure p ht⟩

private lemma tendsto_symEquilibriumProbSeq {α : ℝ} (hα : Real.log p < α) :
    Tendsto (fun n : ℕ ↦
        (boundedSubsystemEquilibriumProbSeq p α n).map (codingHomeomorph p).symm)
      atTop (𝓝 (geomSymProb p (legendreTemp_pos p hα))) := by
  have ht₀ : 0 < legendreTemp p α := legendreTemp_pos p hα
  refine isPiSystem_range_symPrefixSet p |>.tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun _ ⟨w, hw⟩ ↦ hw ▸ (isOpen_symPrefixSet p w).measurableSet)
    (fun _ hu _ hω ↦ exists_symPrefixSet_nhds_subset p hu hω) ?_
  rintro _ ⟨w, rfl⟩; rw [← NNReal.tendsto_coe]
  have hlim_val : (geomSymProb p ht₀ (symPrefixSet p w) : ℝ) =
      (geomAmbientEquilibrium p (legendreTemp p α)).real (wordCylinder w) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, geomSymProb, ProbabilityMeasure.coe_mk,
      geomAmbientEquilibrium_def,
      map_measureReal_apply continuous_subtype_val.measurable (measurableSet_wordCylinder w),
      geomEquilibriumMeasure_def,
      map_measureReal_apply (codingHomeomorph p).toMeasurableEquiv.measurable
        ((measurableSet_wordCylinder w).preimage continuous_subtype_val.measurable)]
    congr 1; ext ω; have h1 := (codingHomeomorph p).left_inv ω
    simpa [h1] using Set.ext_iff.mp (preimage_codingHomeomorph_symm_symPrefixSet p w)
      (codingHomeomorph p ω)
  rw [hlim_val]
  refine (tendsto_boundedGeomAmbientEquilibrium_real_wordCylinder p hα w).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply (codingHomeomorph p).symm.continuous.measurable
      (isOpen_symPrefixSet p w).measurableSet,
    preimage_codingHomeomorph_symm_symPrefixSet,
    ← map_measureReal_apply continuous_subtype_val.measurable (measurableSet_wordCylinder w),
    ← ProbabilityMeasure.toMeasure_map (boundedSubsystemEquilibriumProbSeq p α n),
    ← boundedAmbientEquilibriumProbSeq_eq_map, coe_boundedAmbientEquilibriumProbSeq,
    max_eq_left hn1]

/-- **Weak-* convergence of subsystem equilibrium measures on $p\mathbb{Z}_p \setminus F$**:
for every $\alpha > \log p$, the sequence $\nu_{\alpha, n}$ converges weakly to
$\nu_{t_\alpha}$ in `ProbabilityMeasure ↥((finiteExpansionSet p)ᶜ)`. -/
theorem tendsto_boundedSubsystemEquilibriumProbSeq {α : ℝ} (hα : Real.log p < α) :
    Tendsto (boundedSubsystemEquilibriumProbSeq p α) atTop
      (𝓝 (geomEquilibriumProb p (legendreTemp_pos p hα))) := by
  have ht₀ : 0 < legendreTemp p α := legendreTemp_pos p hα
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_symEquilibriumProbSeq p hα) (codingHomeomorph p).continuous
  have hseq : (fun n : ℕ ↦
      ((boundedSubsystemEquilibriumProbSeq p α n).map (codingHomeomorph p).symm).map
        (codingHomeomorph p)) = boundedSubsystemEquilibriumProbSeq p α := by
    funext n; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (codingHomeomorph p).continuous.measurable
        (codingHomeomorph p).symm.continuous.measurable,
      show (codingHomeomorph p) ∘ (codingHomeomorph p).symm = id from
        funext (codingHomeomorph p).apply_symm_apply, Measure.map_id]
  have hlim : (geomSymProb p ht₀).map (codingHomeomorph p) = geomEquilibriumProb p ht₀ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, geomSymProb, ProbabilityMeasure.coe_mk,
      coe_geomEquilibriumProb, geomEquilibriumMeasure_def]; rfl
  rwa [hseq, hlim] at hpush

/-- **Weak-* convergence of ambient equilibrium measures on $p\mathbb{Z}_p$**: for
$\alpha > \log p$, `boundedAmbientEquilibriumProbSeq p α` converges weakly to
`geomAmbientEquilibriumProb p (legendreTemp_pos p hα)`. -/
theorem tendsto_boundedAmbientEquilibriumProbSeq {α : ℝ} (hα : Real.log p < α) :
    Tendsto (boundedAmbientEquilibriumProbSeq p α) atTop
      (𝓝 (geomAmbientEquilibriumProb p (legendreTemp_pos p hα))) := by
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_boundedSubsystemEquilibriumProbSeq p hα) continuous_subtype_val
  simpa only [← boundedAmbientEquilibriumProbSeq_eq_map,
    ← geomAmbientEquilibriumProb_eq_map] using hpush

/-- Weak-* accumulation statement on $p\mathbb{Z}_p \setminus F$: if $t_0 > 0$ and
$-\frac{d}{dt} P(-t \log \psi)|_{t = t_0} = \alpha$, then $\nu_{t_0}$ is a weak-* accumulation
point of `boundedSubsystemEquilibriumProbSeq p α`. -/
theorem mapClusterPt_geomEquilibriumProb {t₀ α : ℝ} (ht₀ : 0 < t₀)
    (hderiv : -deriv (geomPressureReal p) t₀ = α) :
    MapClusterPt (geomEquilibriumProb p ht₀) atTop (boundedSubsystemEquilibriumProbSeq p α) := by
  have hα : Real.log p < α := hderiv ▸ log_lt_neg_deriv_geomPressureReal p ht₀
  have ht_eq : t₀ = legendreTemp p α := (neg_deriv_geomPressureReal_eq_iff p hα ht₀).mp hderiv
  have hprob_eq : geomEquilibriumProb p ht₀ = geomEquilibriumProb p (legendreTemp_pos p hα) := by
    apply ProbabilityMeasure.toMeasure_injective; simp [ht_eq]
  rw [hprob_eq]; exact (tendsto_boundedSubsystemEquilibriumProbSeq p hα).mapClusterPt

/-- Weak-* accumulation statement on $p\mathbb{Z}_p$: if $t_0 > 0$ and
$-\frac{d}{dt} P(-t \log \psi)|_{t = t_0} = \alpha$, then `geomAmbientEquilibriumProb p ht₀` is a
weak-* accumulation point of `boundedAmbientEquilibriumProbSeq p α`. -/
theorem mapClusterPt_geomAmbientEquilibriumProb {t₀ α : ℝ} (ht₀ : 0 < t₀)
    (hderiv : -deriv (geomPressureReal p) t₀ = α) :
    MapClusterPt (geomAmbientEquilibriumProb p ht₀) atTop
      (boundedAmbientEquilibriumProbSeq p α) := by
  have hα : Real.log p < α := hderiv ▸ log_lt_neg_deriv_geomPressureReal p ht₀
  have ht_eq : t₀ = legendreTemp p α := (neg_deriv_geomPressureReal_eq_iff p hα ht₀).mp hderiv
  have hprob_eq : geomAmbientEquilibriumProb p ht₀ =
      geomAmbientEquilibriumProb p (legendreTemp_pos p hα) := by
    apply ProbabilityMeasure.toMeasure_injective; simp [ht_eq]
  rw [hprob_eq]; exact (tendsto_boundedAmbientEquilibriumProbSeq p hα).mapClusterPt

/-- **Tightness of the subsystem equilibrium sequence on $p\mathbb{Z}_p \setminus F$**:
for $\alpha > \log p$, the family `Set.range (boundedSubsystemEquilibriumSeq p α)` is tight on the
non-compact Polish space `↥((finiteExpansionSet p)ᶜ)`. -/
theorem isTightMeasureSet_range_boundedSubsystemEquilibriumSeq {α : ℝ} (hα : Real.log p < α) :
    IsTightMeasureSet (Set.range (boundedSubsystemEquilibriumSeq p α)) := by
  let _ := upgradeIsCompletelyMetrizable (ℕ → SchneiderSymbol p)
  let symSeq : ℕ → ProbabilityMeasure (ℕ → SchneiderSymbol p) :=
    fun n ↦ (boundedSubsystemEquilibriumProbSeq p α n).map (codingHomeomorph p).symm
  have hcomp_closure : IsCompact (closure (Set.range symSeq)) :=
    (tendsto_symEquilibriumProbSeq p hα).isCompact_insert_range.closure_of_subset
      (Set.subset_insert _ _)
  have htight_sym :
      IsTightMeasureSet {((μ : ProbabilityMeasure (ℕ → SchneiderSymbol p)) :
        Measure (ℕ → SchneiderSymbol p)) | μ ∈ Set.range symSeq} :=
    isTightMeasureSet_of_isCompact_closure hcomp_closure
  refine (htight_sym.map (codingHomeomorph p).continuous).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨((symSeq n : ProbabilityMeasure (ℕ → SchneiderSymbol p)) :
      Measure (ℕ → SchneiderSymbol p)), ⟨symSeq n, ⟨n, rfl⟩, rfl⟩, ?_⟩
  dsimp only [symSeq]
  rw [ProbabilityMeasure.toMeasure_map, coe_boundedSubsystemEquilibriumProbSeq,
    Measure.map_map (codingHomeomorph p).continuous.measurable
      (codingHomeomorph p).symm.continuous.measurable,
    show (codingHomeomorph p) ∘ (codingHomeomorph p).symm = id from
      funext (codingHomeomorph p).apply_symm_apply, Measure.map_id]

/-- Combined variational pressure evaluation, uniqueness of the equilibrium state $\nu_t$
($t > 0$), and weak-* accumulation of $\nu_{\alpha, n}$ at $\nu_{t_\alpha}$ on
$(T_p, p\mathbb{Z}_p \setminus F)$. -/
theorem topological_pressure_and_equilibrium_schneider :
    (∀ t : ℝ, geomVariationalPressure p t =
      if 0 < t then (geomPressureReal p t : EReal) else ⊤) ∧
    (∀ t : ℝ, 0 < t → ∃! μ : Measure ↥((finiteExpansionSet p)ᶜ),
      IsVariationalEquilibrium p (fun x ↦ -t * Real.log (geomPotential p x.1)) μ) ∧
    (∀ (t₀ α : ℝ) (ht₀ : 0 < t₀), -deriv (geomPressureReal p) t₀ = α →
      MapClusterPt (geomEquilibriumProb p ht₀) atTop
        (boundedSubsystemEquilibriumProbSeq p α)) :=
  ⟨geomVariationalPressure_eq p,
    fun _ ht ↦ existsUnique_variationalEquilibrium_geomPotential p ht,
    fun _ _ ht₀ hderiv ↦ mapClusterPt_geomEquilibriumProb p ht₀ hderiv⟩

end WeakStarAndTightness

/-! ### 4. Wijsman Infimal Convergence and Legendre Lower Bound -/

section WijsmanInfimalConvergence

/-- Wijsman infimal convergence of a sequence of functions `F : ℕ → ℝ → EReal` to
`f : ℝ → EReal`: for every $t \in \mathbb{R}$, both
$\liminf_{n \to \infty} \inf_{|s - t| < \beta} F_n(s)$ and
$\limsup_{n \to \infty} \inf_{|s - t| < \beta} F_n(s)$ converge to $f(t)$ as $\beta \to 0^+$. -/
def ConvergesInfimally (F : ℕ → ℝ → EReal) (f : ℝ → EReal) : Prop :=
  ∀ t : ℝ,
    Tendsto (fun β : ℝ ↦ Filter.liminf (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, F n s) atTop)
      (𝓝[>] 0) (𝓝 (f t)) ∧
    Tendsto (fun β : ℝ ↦ Filter.limsup (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, F n s) atTop)
      (𝓝[>] 0) (𝓝 (f t))

lemma convergesInfimally_def (F : ℕ → ℝ → EReal) (f : ℝ → EReal) :
    ConvergesInfimally F f =
      (∀ t : ℝ,
        Tendsto (fun β : ℝ ↦ Filter.liminf (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, F n s) atTop)
          (𝓝[>] 0) (𝓝 (f t)) ∧
        Tendsto (fun β : ℝ ↦ Filter.limsup (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, F n s) atTop)
          (𝓝[>] 0) (𝓝 (f t))) := by
  unfold ConvergesInfimally; rfl

variable (p : ℕ) [hp : Fact p.Prime]

/-- For $1 \le n$, `t ↦ boundedGeomPressure p n t` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) :
    StrictAnti (boundedGeomPressure p n) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  linarith [log_le_neg_deriv_boundedGeomPressure p hn t]

/-- Exact ball-infimum evaluation for `boundedGeomPressure p n`: for $1 \le n$,
$t \in \mathbb{R}$, and $\beta > 0$,
$\inf_{|s - t| < \beta} P_n(-s \log \psi) = P_n(-(t + \beta) \log \psi)$. -/
theorem biInf_ball_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    (⨅ s ∈ Metric.ball t β, (boundedGeomPressure p n s : EReal)) =
      (boundedGeomPressure p n (t + β) : EReal) := by
  have hlo : (boundedGeomPressure p n (t + β) : EReal) ≤
      ⨅ s ∈ Metric.ball t β, (boundedGeomPressure p n s : EReal) := by
    refine le_iInf₂ fun s hs ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact (strictAnti_boundedGeomPressure p hn (by linarith : s < t + β)).le
  refine le_antisymm ?_ hlo
  have hle_z : ∀ s ∈ Metric.ball t β,
      (⨅ u ∈ Metric.ball t β, (boundedGeomPressure p n u : EReal)) ≤
        (boundedGeomPressure p n s : EReal) := fun s hs ↦ iInf₂_le s hs
  have hhi_t := hle_z t (Metric.mem_ball_self hβ)
  generalize (⨅ u ∈ Metric.ball t β, (boundedGeomPressure p n u : EReal)) = z at hle_z hhi_t ⊢
  cases z using EReal.rec with
  | bot => exact bot_le
  | top => exact (EReal.coe_ne_top _ (top_le_iff.mp hhi_t)).elim
  | coe r =>
    rw [EReal.coe_le_coe_iff]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_boundedGeomPressure p hn).continuousAt ε hε
    let η : ℝ := min (β / 2) (δ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hβ) (half_pos hδ_pos)
    have hs_mem : t + β - η ∈ Metric.ball t β := by
      rw [Metric.mem_ball, Real.dist_eq, show t + β - η - t = β - η by ring, abs_lt]
      have hη_le : η ≤ β / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩
    have hs_dist : dist (t + β - η) (t + β) < δ := by
      rw [Real.dist_eq, show t + β - η - (t + β) = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hd := hδ hs_dist; rw [Real.dist_eq, abs_lt] at hd
    exact (EReal.coe_le_coe_iff.mp (hle_z (t + β - η) hs_mem)).trans (by linarith)

/-- Limit of ball infima as $n \to \infty$ for fixed $t \in \mathbb{R}$ and $\beta > 0$. -/
theorem tendsto_biInf_ball_boundedGeomPressure (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, (boundedGeomPressure p n s : EReal))
      atTop (𝓝 (geomVariationalPressure p (t + β))) :=
  (tendsto_boundedGeomPressure_ereal p (t + β)).congr'
    ((eventually_ge_atTop 1).mono fun _ hn ↦ (biInf_ball_boundedGeomPressure p hn t hβ).symm)

/-- For every $t \in \mathbb{R}$ and $\beta > 0$, the lower limit of ball infima equals
`geomVariationalPressure p (t + β)`. -/
theorem liminf_biInf_ball_boundedGeomPressure (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.liminf (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, (boundedGeomPressure p n s : EReal))
      atTop = geomVariationalPressure p (t + β) :=
  (tendsto_biInf_ball_boundedGeomPressure p t hβ).liminf_eq

/-- For every $t \in \mathbb{R}$ and $\beta > 0$, the upper limit of ball infima equals
`geomVariationalPressure p (t + β)`. -/
theorem limsup_biInf_ball_boundedGeomPressure (t : ℝ) {β : ℝ} (hβ : 0 < β) :
    Filter.limsup (fun n : ℕ ↦ ⨅ s ∈ Metric.ball t β, (boundedGeomPressure p n s : EReal))
      atTop = geomVariationalPressure p (t + β) :=
  (tendsto_biInf_ball_boundedGeomPressure p t hβ).limsup_eq

/-- Right-continuity $\lim_{\beta \to 0^+} P(-(t + \beta) \log \psi) = P(-t \log \psi)$ in `EReal`
at every $t \in \mathbb{R}$. -/
theorem tendsto_geomVariationalPressure_nhdsGT (t : ℝ) :
    Tendsto (fun β : ℝ ↦ geomVariationalPressure p (t + β))
      (𝓝[>] 0) (𝓝 (geomVariationalPressure p t)) := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [geomVariationalPressure_of_nonpos p ht_neg.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr ht_neg)] with β hβ
    exact (geomVariationalPressure_of_nonpos p (by linarith [hβ.2] : t + β ≤ 0)).symm
  · rw [geomVariationalPressure_of_nonpos p le_rfl]
    have hcoe : Tendsto (fun β : ℝ ↦ (geomPressureReal p β : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
      EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_geomPressureReal_nhdsGT_zero p)
    refine hcoe.congr' (eventually_mem_nhdsWithin.mono fun β (hβ : 0 < β) ↦ ?_)
    dsimp only; rw [zero_add, geomVariationalPressure_of_pos p hβ]
  · rw [geomVariationalPressure_of_pos p ht_pos]
    have hcont : ContinuousAt (geomPressureReal p) t :=
      (analyticOnNhd_geomPressureReal p t ht_pos).continuousAt
    have hshift : Tendsto (fun β : ℝ ↦ t + β) (𝓝[>] 0) (𝓝 t) := by
      have h0 : Tendsto (fun β : ℝ ↦ t + β) (𝓝[>] 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [add_zero] using h0
    have hreal : Tendsto (fun β : ℝ ↦ (geomPressureReal p (t + β) : EReal))
        (𝓝[>] 0) (𝓝 (geomPressureReal p t : EReal)) :=
      EReal.tendsto_coe.mpr (hcont.tendsto.comp hshift)
    refine hreal.congr' (eventually_mem_nhdsWithin.mono fun β (hβ : 0 < β) ↦ ?_)
    exact (geomVariationalPressure_of_pos p (add_pos ht_pos hβ)).symm

/-- **Wijsman infimal convergence of subsystem geometric pressures**: the sequence
$s \mapsto P_n(-s \log \psi)$ converges infimally to $s \mapsto P(-s \log \psi)$ on $\mathbb{R}$. -/
theorem convergesInfimally_boundedGeomPressure :
    ConvergesInfimally (fun n s ↦ (boundedGeomPressure p n s : EReal))
      (geomVariationalPressure p) := by
  intro t; have hlim := tendsto_geomVariationalPressure_nhdsGT p t
  exact ⟨hlim.congr' (eventually_mem_nhdsWithin.mono fun β (hβ : 0 < β) ↦
      (liminf_biInf_ball_boundedGeomPressure p t hβ).symm),
    hlim.congr' (eventually_mem_nhdsWithin.mono fun β (hβ : 0 < β) ↦
      (limsup_biInf_ball_boundedGeomPressure p t hβ).symm)⟩

/-- For every $\alpha \ge \log p$, the bounded-valuation Lyapunov spectra $L_{p, n}(\alpha)$
converge as $n \to \infty$ to $\frac{1}{\alpha} \inf_{t > 0} (P(-t \log \psi) + t \alpha)$. -/
theorem tendsto_boundedLyapunovSpectrum_to_sInf {α : ℝ} (hα : Real.log p ≤ α) :
    Tendsto (fun n : ℕ ↦ boundedLyapunovSpectrum p n α) atTop
      (𝓝 (sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α)) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  rcases hα.eq_or_lt with rfl | hα_gt
  · rw [sInf_Ioi_geomPressureReal_add_mul_at_log p]
    exact tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun _ hn ↦ (boundedLyapunovSpectrum_log p hn).symm)
  · have hα_pos : 0 < α := hlog.trans hα_gt
    rw [sInf_Ioi_geomPressureReal_add_mul_of_gt p hα_gt]
    have hlim : Tendsto (fun n : ℕ ↦
        boundedGeomPressure p n (boundedLegendreTemp p n α) / α + boundedLegendreTemp p n α)
        atTop (𝓝 ((geomPressureReal p (legendreTemp p α) + legendreTemp p α * α) / α)) := by
      have h1 := ((tendsto_boundedGeomPressure_boundedLegendreTemp p hα_gt).div_const α).add
        (tendsto_boundedLegendreTemp p hα_gt)
      rwa [add_div, mul_div_cancel_right₀ _ hα_pos.ne']
    have hev_n : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.log p > α :=
      (Filter.Tendsto.atTop_mul_const hlog tendsto_natCast_atTop_atTop).eventually_gt_atTop α
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hev_n] with n hn2 hnα
    exact (boundedLyapunovSpectrum_eq_legendre p hn2 ⟨hα_gt, hnα⟩).symm

/-- Convergence of the subsystem Legendre transforms
$\inf_{t \in \mathbb{R}} \frac{1}{\alpha} (P_n(-t \log \psi) + t \alpha)$ to
$\frac{1}{\alpha} \inf_{t > 0} (P(-t \log \psi) + t \alpha)$ for $\alpha \ge \log p$. -/
theorem tendsto_iInf_boundedGeomPressure_div_to_sInf {α : ℝ} (hα : Real.log p ≤ α) :
    Tendsto (fun n : ℕ ↦ ⨅ t : ℝ, (boundedGeomPressure p n t + t * α) / α) atTop
      (𝓝 (sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α)) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hev : ∀ᶠ n : ℕ in atTop, α ≤ (n : ℝ) * Real.log p :=
    ((Filter.Tendsto.atTop_mul_const hlog tendsto_natCast_atTop_atTop).eventually_gt_atTop
      α).mono fun _ hn ↦ hn.le
  refine (tendsto_boundedLyapunovSpectrum_to_sInf p hα).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hev] with n hn1 hnα
  exact boundedLyapunovSpectrum_eq_iInf p hn1 ⟨hα, hnα⟩

/-- Exact identification of $\frac{1}{\alpha} \inf_{t > 0} (P(-t \log \psi) + t \alpha)$ with
$\liminf_{n \to \infty} L_{p, n}(\alpha)$ for $\alpha \ge \log p$. -/
theorem le_liminf_boundedLyapunovSpectrum {α : ℝ} (hα : Real.log p ≤ α) :
    sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α =
      Filter.liminf (fun n : ℕ ↦ boundedLyapunovSpectrum p n α) atTop :=
  (tendsto_boundedLyapunovSpectrum_to_sInf p hα).liminf_eq.symm

/-- **Full-shift Legendre lower bound**: for every $\alpha \ge \log p$,
$\frac{1}{\alpha} \inf_{t > 0} (P(-t \log \psi) + t \alpha) \le L_p(\alpha)$. -/
theorem sInf_Ioi_geomPressureReal_div_le_lyapunovSpectrum {α : ℝ} (hα : Real.log p ≤ α) :
    sInf ((fun t : ℝ ↦ geomPressureReal p t + t * α) '' Set.Ioi 0) / α ≤
      lyapunovSpectrum p α :=
  le_of_tendsto' (tendsto_boundedLyapunovSpectrum_to_sInf p hα) fun n ↦
    boundedLyapunovSpectrum_le_lyapunovSpectrum p n α

end WijsmanInfimalConvergence

end Papers.arxiv_2601_05915
