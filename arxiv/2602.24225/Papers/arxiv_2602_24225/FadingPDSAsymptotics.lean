module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.FadingPDSSIC

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Finite-to-First-Order Asymptotic Reduction for PDS over Rayleigh Fading (Theorem 2)

This module formalizes the continuity and maximizer-existence properties of the finite-blocklength
PDS objectives (`pdsFiniteObj` and its repaired union-bound counterpart `pdsFiniteUnionObj`) on the
probability simplex $\Delta^{K-1}$, the sequential dominated-convergence limits along converging
power-split sequences, and **Theorem 2** of
Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.continuousOn_blockErrorBound_Ici`: continuity of the combined
  finite-blocklength error bound $\rho \mapsto \mathcal{E}(n, R, \rho)$ on $[0, \infty)$ for
  $n \ge 1$ and $R > 0$.
* `Papers.arxiv_2602_24225.continuousOn_pdsFiniteObj_probSimplex`,
  `Papers.arxiv_2602_24225.continuousOn_pdsFiniteUnionObj_probSimplex`,
  `Papers.arxiv_2602_24225.exists_isMaxOn_pdsFiniteObj`,
  `Papers.arxiv_2602_24225.exists_isMaxOn_pdsFiniteUnionObj`: continuity and attainment of the
  global maximum over $\Delta^{K-1}$ for both finite-blocklength PDS objectives.
* `Papers.arxiv_2602_24225.tendsto_pdsFiniteObj_seq`,
  `Papers.arxiv_2602_24225.tendsto_pdsFiniteUnionObj_seq`: sequential dominated-convergence
  limits of $G_n(\vec{\alpha}^{(n)})$ and $G_n^{\mathrm{union}}(\vec{\alpha}^{(n)})$ to the
  asymptotic prefix-threshold objective `pdsAsympPrefixObj`.
* `Papers.arxiv_2602_24225.tendsto_sSup_pdsFiniteObj`: **Theorem 2**, convergence of
  $\max_{\vec{\alpha} \in \Delta^{K-1}} G_n(\vec{\alpha})$ to
  $\max_{\vec{\alpha} \in \Delta^{K-1}} \sum_{i=1}^K \exp(-\max\{\tau_1,\dots,\tau_i\}/\sigma^2)
  d_i$.
* `Papers.arxiv_2602_24225.tendsto_sSup_pdsFiniteUnionObj`: finite-to-asymptotic limit for the
  repaired union-bound objective `pdsFiniteUnionObj`, attaining the same asymptotic maximum.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section III (`\label{PDS_results}`, lines 768--789): Theorem 2.
  - Appendix D (`\label{finitetofirstorderreduction_proof}`, lines 2594--2651): sequential
    dominated-convergence reduction and compactness argument.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Continuity of the finite-blocklength error bound and PDS objectives -/

section ContinuityAndExistence

private lemma continuousOn_awgnCapacity_Ici : ContinuousOn awgnCapacity (Ici (0 : ℝ)) := by
  have heq : awgnCapacity = fun ρ : ℝ ↦ Real.log (1 + ρ) / Real.log 2 := by
    ext ρ; rw [awgnCapacity_def, Real.logb]
  rw [heq]
  refine (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun ρ hρ ↦ ?_).div_const _
  exact (by linarith [mem_Ici.mp hρ] : (0 : ℝ) < 1 + ρ).ne'

private lemma continuousOn_awgnTotalVar_Ici : ContinuousOn awgnTotalVar (Ici (0 : ℝ)) := by
  have heq : awgnTotalVar = fun ρ : ℝ ↦
      (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ)) := by
    ext ρ; exact awgnTotalVar_def ρ
  rw [heq]
  refine continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.add continuousOn_id) fun ρ hρ ↦ ?_)
  exact (by linarith [mem_Ici.mp hρ] : (0 : ℝ) < 1 + ρ).ne'

private lemma continuousOn_expErrorBound_Ici (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (expErrorBound (n : ℝ) R) (Ici (0 : ℝ)) := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcont : ContinuousOn (fun ρ : ℝ ↦ Real.exp (-(n : ℝ) * gallagerExp R ρ)) (Ici (0 : ℝ)) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (continuousOn_gallagerExp_Ici R))
  exact hcont.congr fun ρ hρ ↦ expErrorBound_eq_exp hn_nn hR.le (mem_Ici.mp hρ)

private lemma continuousOn_normalErrorBound_Ici {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (normalErrorBound (n : ℝ) R) (Ici (0 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let num : ℝ → ℝ := fun ρ ↦
    Real.sqrt (n : ℝ) * (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))
  let f : ℝ → ℝ := fun ρ ↦
    min 1 (stdNormalCDF (num ρ / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt (n : ℝ))
  have hnum_cont : ContinuousOn num (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_awgnCapacity_Ici)).add
      continuousOn_const
  have hf_Ioi : ContinuousOn f (Ioi (0 : ℝ)) := by
    have harg : ContinuousOn (fun ρ : ℝ ↦ num ρ / Real.sqrt (awgnTotalVar ρ)) (Ioi (0 : ℝ)) := by
      refine (hnum_cont.mono Ioi_subset_Ici_self).div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_awgnTotalVar_Ici.mono
          Ioi_subset_Ici_self)) fun ρ hρ ↦ ?_
      exact (Real.sqrt_pos.mpr (awgnTotalVar_pos (mem_Ioi.mp hρ))).ne'
    have hsum : ContinuousOn (fun ρ : ℝ ↦
        stdNormalCDF (num ρ / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt (n : ℝ)) (Ioi (0 : ℝ)) :=
      (continuous_stdNormalCDF.comp_continuousOn harg).add continuousOn_const
    exact fun ρ hρ ↦ tendsto_const_nhds.min (hsum ρ hρ)
  have hnorm_Ioi : ContinuousOn (normalErrorBound (n : ℝ) R) (Ioi (0 : ℝ)) :=
    hf_Ioi.congr fun ρ hρ ↦ normalErrorBound_of_pos hn_pos (mem_Ioi.mp hρ)
  intro ρ hρ
  rcases eq_or_lt_of_le (mem_Ici.mp hρ) with rfl | hρ_pos
  · have hval0 : normalErrorBound (n : ℝ) R 0 = 1 := by
      simp [normalErrorBound_def]
    have hnum_lim : Tendsto num (𝓝[>] (0 : ℝ)) (𝓝 (num 0)) :=
      (hnum_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hnum0_pos : 0 < num 0 := by
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
        div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)) (by positivity)
      have h0 : num 0 = Real.sqrt (n : ℝ) * R + Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        simp [num, awgnCapacity_zero]
      rw [h0]
      linarith [mul_pos hsqrt_pos hR]
    have hvar_lim : Tendsto (fun ρ : ℝ ↦ Real.sqrt (awgnTotalVar ρ))
        (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Real.sqrt (awgnTotalVar 0) = 0 := by simp [awgnTotalVar_def]
        have hc := (Real.continuous_sqrt.comp_continuousOn continuousOn_awgnTotalVar_Ici) 0
          self_mem_Ici
        have hc' : Tendsto (fun ρ : ℝ ↦ Real.sqrt (awgnTotalVar ρ)) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
          simpa [ContinuousWithinAt, Function.comp_def, h0] using hc
        exact hc'.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      · exact eventually_nhdsWithin_of_forall fun x hx ↦
          Real.sqrt_pos.mpr (awgnTotalVar_pos (mem_Ioi.mp hx))
    have harg_top : Tendsto (fun ρ : ℝ ↦ num ρ / Real.sqrt (awgnTotalVar ρ))
        (𝓝[>] (0 : ℝ)) atTop := by
      have hinv : Tendsto (fun ρ : ℝ ↦ (Real.sqrt (awgnTotalVar ρ))⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hvar_lim
      refine (hnum_lim.pos_mul_atTop hnum0_pos hinv).congr fun x ↦ ?_
      exact (div_eq_mul_inv _ _).symm
    have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hsum : Tendsto (fun ρ : ℝ ↦
          stdNormalCDF (num ρ / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt (n : ℝ))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 + 2 / Real.sqrt (n : ℝ))) :=
        (tendsto_stdNormalCDF_atTop.comp harg_top).add tendsto_const_nhds
      have hmin := (tendsto_const_nhds (x := (1 : ℝ))).min hsum
      have hmin_eq : min (1 : ℝ) (1 + 2 / Real.sqrt (n : ℝ)) = 1 :=
        min_eq_left (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hsqrt_pos])
      rwa [hmin_eq] at hmin
    have hnorm_lim : Tendsto (normalErrorBound (n : ℝ) R) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      hf_lim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
        (normalErrorBound_of_pos hn_pos (mem_Ioi.mp hx)).symm)
    have hset : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hval0, hset, nhdsWithin_insert]
    exact Filter.Tendsto.sup (by rw [← hval0]; exact tendsto_pure_nhds _ 0) hnorm_lim
  · exact (hnorm_Ioi.continuousAt (Ioi_mem_nhds hρ_pos)).continuousWithinAt

/-- Continuity of the combined finite-blocklength error bound $\rho \mapsto \mathcal{E}(n, R, \rho)$
on $[0, \infty)$ for $n \ge 1$ and $R > 0$. -/
theorem continuousOn_blockErrorBound_Ici {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (blockErrorBound (n : ℝ) R) (Ici (0 : ℝ)) := by
  have heq : blockErrorBound (n : ℝ) R = fun ρ : ℝ ↦
      min (normalErrorBound (n : ℝ) R ρ) (expErrorBound (n : ℝ) R ρ) := by
    ext ρ; exact blockErrorBound_def (n : ℝ) R ρ
  rw [heq]
  exact fun ρ hρ ↦
    (continuousOn_normalErrorBound_Ici hn hR ρ hρ).min (continuousOn_expErrorBound_Ici n hR ρ hρ)

private lemma continuousOn_pdsSINR_probSimplex {K : ℕ} {P : ℝ} (hP : 0 < P) (j : Fin K)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun α : Fin K → ℝ ↦ pdsSINR P α j γ) (probSimplex K) := by
  have heq : (fun α : Fin K → ℝ ↦ pdsSINR P α j γ) =
      fun α ↦ (γ * α j * P) / (1 + γ * P * residualPower α j) := by
    ext α; exact pdsSINR_def P α j γ
  have hres_cont : Continuous (fun α : Fin K → ℝ ↦ residualPower α j) := by
    rw [show (fun α : Fin K → ℝ ↦ residualPower α j) =
        fun α ↦ ∑ k ∈ Finset.univ.filter (j < ·), α k by ext α; exact residualPower_def α j]
    fun_prop
  rw [heq]
  refine (((continuous_const.mul (continuous_apply j)).mul continuous_const).continuousOn).div
    (continuousOn_const.add (continuousOn_const.mul hres_cont.continuousOn)) fun α hα ↦ ?_
  have hres_nn : 0 ≤ residualPower α j := residualPower_nonneg (mem_probSimplex_iff.mp hα).1 j
  have hden_pos : 0 < 1 + γ * P * residualPower α j := by positivity
  exact hden_pos.ne'

private lemma continuousOn_blockErrorBound_pdsSINR {K : ℕ} {n : ℕ} (hn : 1 ≤ n) {R P : ℝ}
    (hR : 0 < R) (hP : 0 < P) (j : Fin K) {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun α : Fin K → ℝ ↦ blockErrorBound (n : ℝ) R (pdsSINR P α j γ))
      (probSimplex K) :=
  (continuousOn_blockErrorBound_Ici hn hR).comp (continuousOn_pdsSINR_probSimplex hP j hγ)
    fun _ hα ↦ pdsSINR_nonneg hP.le (mem_probSimplex_iff.mp hα).1 j hγ

private lemma norm_prod_one_sub_blockErrorBound_le_one {K : ℕ} (n : ℕ) (R P : ℝ)
    (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) :
    ‖∏ j ∈ Finset.univ.filter (· ≤ i),
      (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ))‖ ≤ 1 := by
  have hnn : 0 ≤ ∏ j ∈ Finset.univ.filter (· ≤ i),
      (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) :=
    Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _)
  rw [Real.norm_of_nonneg hnn]
  exact Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (blockErrorBound_le_one _ _ _))
    (fun j _ ↦ sub_le_self 1 (blockErrorBound_nonneg _ _ _))

private lemma norm_max_zero_one_sub_sum_blockErrorBound_le_one {K : ℕ} (n : ℕ) (R P : ℝ)
    (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) :
    ‖max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
      blockErrorBound (n : ℝ) R (pdsSINR P α j γ))‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (le_max_left 0 _)]
  exact max_le zero_le_one (sub_le_self 1
    (Finset.sum_nonneg fun j _ ↦ blockErrorBound_nonneg _ _ _))

private lemma measurable_prod_one_sub_blockErrorBound {K : ℕ} (n : ℕ) (R P : ℝ)
    (α : Fin K → ℝ) (i : Fin K) :
    Measurable fun γ : ℝ ↦ ∏ j ∈ Finset.univ.filter (· ≤ i),
      (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) :=
  Finset.measurable_prod _ fun j _ ↦
    measurable_const.sub ((measurable_blockErrorBound_right n R).comp (measurable_pdsSINR P α j))

private lemma measurable_max_zero_one_sub_sum_blockErrorBound {K : ℕ} (n : ℕ) (R P : ℝ)
    (α : Fin K → ℝ) (i : Fin K) :
    Measurable fun γ : ℝ ↦ max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
      blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) :=
  measurable_const.max (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    (measurable_blockErrorBound_right n R).comp (measurable_pdsSINR P α j)))

/-- Continuity of the product-form finite-blocklength PDS objective $G_n$ on
$\Delta^{K-1}$ for $n \ge 1$ and $R, P, \sigma^2 > 0$. -/
theorem continuousOn_pdsFiniteObj_probSimplex {K : ℕ} {n : ℕ} (hn : 1 ≤ n) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    ContinuousOn (pdsFiniteObj n R P σSq d) (probSimplex K) := by
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  have heq : pdsFiniteObj n R P σSq d = fun α : Fin K → ℝ ↦
      ∑ i : Fin K, (∫ γ, (∏ j ∈ Finset.univ.filter (· ≤ i),
        (1 - blockErrorBound (n : ℝ) R (pdsSINR P α j γ))) ∂expMeasure (1 / σSq)) * d i := by
    ext α; exact pdsFiniteObj_def n R P σSq d α
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.mul ?_ continuousOn_const
  intro α hα
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Filter.Eventually.of_forall fun α' ↦
      (measurable_prod_one_sub_blockErrorBound n R P α' i).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α' ↦ ae_of_all _ fun γ ↦
      norm_prod_one_sub_blockErrorBound_le_one n R P α' i γ
  · filter_upwards [ae_pos_expMeasure (1 / σSq)] with γ hγ
    have hcont : ContinuousOn (fun α' : Fin K → ℝ ↦ ∏ j ∈ Finset.univ.filter (· ≤ i),
        (1 - blockErrorBound (n : ℝ) R (pdsSINR P α' j γ))) (probSimplex K) :=
      continuousOn_finsetProd _ fun j _ ↦
        continuousOn_const.sub (continuousOn_blockErrorBound_pdsSINR hn hR hP j hγ.le)
    exact hcont α hα

/-- Continuity of the repaired union-bound finite-blocklength PDS objective
$G_n^{\mathrm{union}}$ on $\Delta^{K-1}$ for $n \ge 1$ and $R, P, \sigma^2 > 0$. -/
theorem continuousOn_pdsFiniteUnionObj_probSimplex {K : ℕ} {n : ℕ} (hn : 1 ≤ n) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    ContinuousOn (pdsFiniteUnionObj n R P σSq d) (probSimplex K) := by
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  have heq : pdsFiniteUnionObj n R P σSq d = fun α : Fin K → ℝ ↦
      ∑ i : Fin K, (∫ γ, max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
        blockErrorBound (n : ℝ) R (pdsSINR P α j γ)) ∂expMeasure (1 / σSq)) * d i := by
    ext α; exact pdsFiniteUnionObj_def n R P σSq d α
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.mul ?_ continuousOn_const
  intro α hα
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const (1 : ℝ)) ?_
  · exact Filter.Eventually.of_forall fun α' ↦
      (measurable_max_zero_one_sub_sum_blockErrorBound n R P α' i).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun α' ↦ ae_of_all _ fun γ ↦
      norm_max_zero_one_sub_sum_blockErrorBound_le_one n R P α' i γ
  · filter_upwards [ae_pos_expMeasure (1 / σSq)] with γ hγ
    have hsub : ContinuousOn (fun α' : Fin K → ℝ ↦
        1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
          blockErrorBound (n : ℝ) R (pdsSINR P α' j γ)) (probSimplex K) :=
      continuousOn_const.sub (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_blockErrorBound_pdsSINR hn hR hP j hγ.le)
    exact tendsto_const_nhds.max (hsub α hα)

/-- Existence of a global maximizer of $G_n$ on $\Delta^{K-1}$ (`main.tex:2628`). -/
theorem exists_isMaxOn_pdsFiniteObj {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    ∃ α ∈ probSimplex K, IsMaxOn (pdsFiniteObj n R P σSq d) (probSimplex K) α :=
  (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK)
    (continuousOn_pdsFiniteObj_probSimplex hn hR hP hσ d)

/-- Existence of a global maximizer of the repaired union-bound objective $G_n^{\mathrm{union}}$
on $\Delta^{K-1}$. -/
theorem exists_isMaxOn_pdsFiniteUnionObj {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n) {R P σSq : ℝ}
    (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    ∃ α ∈ probSimplex K, IsMaxOn (pdsFiniteUnionObj n R P σSq d) (probSimplex K) α :=
  (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK)
    (continuousOn_pdsFiniteUnionObj_probSimplex hn hR hP hσ d)

end ContinuityAndExistence

/-! ### 2. Threshold equivalence and sequential dominated-convergence limits -/

section SequentialLimits

private lemma lt_awgnCapacity_pdsSINR_iff {K : ℕ} {P R γ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hγ : 0 < γ) {α : Fin K → ℝ} (hα : α ∈ probSimplex K) (j : Fin K) :
    R < awgnCapacity (pdsSINR P α j γ) ↔ pdsThreshold P R α j < (γ : EReal) := by
  have hnn : ∀ k, 0 ≤ α k := (mem_probSimplex_iff.mp hα).1
  have hsinr_nn : 0 ≤ pdsSINR P α j γ := pdsSINR_nonneg hP.le hnn j hγ.le
  have hres_nn : 0 ≤ residualPower α j := residualPower_nonneg hnn j
  have hden_pos : 0 < 1 + γ * P * residualPower α j := by positivity
  have hc_pos : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have h1 : R < awgnCapacity (pdsSINR P α j γ) ↔
      (2 : ℝ) ^ R - 1 < γ * P * (α j - ((2 : ℝ) ^ R - 1) * residualPower α j) := by
    rw [awgnCapacity_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), pdsSINR_def]
    constructor <;> intro h
    · have h' : (2 : ℝ) ^ R - 1 < (γ * α j * P) / (1 + γ * P * residualPower α j) := by linarith
      have hmul := (lt_div_iff₀ hden_pos).mp h'
      linarith
    · have hmul : ((2 : ℝ) ^ R - 1) * (1 + γ * P * residualPower α j) < γ * α j * P := by
        linarith
      have hdiv := (lt_div_iff₀ hden_pos).mpr hmul
      linarith
  rw [h1, pdsThreshold_def]
  split_ifs with hm
  · rw [EReal.coe_lt_coe_iff, div_lt_iff₀ (mul_pos hP hm)]
    constructor <;> intro h <;> linarith
  · have hm_le : α j - ((2 : ℝ) ^ R - 1) * residualPower α j ≤ 0 := not_lt.mp hm
    have hprod_le : γ * P * (α j - ((2 : ℝ) ^ R - 1) * residualPower α j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hγ hP).le hm_le
    simp only [not_top_lt, iff_false, not_lt]
    linarith

private lemma awgnCapacity_pdsSINR_lt_iff {K : ℕ} {P R γ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hγ : 0 < γ) {α : Fin K → ℝ} (hα : α ∈ probSimplex K) (j : Fin K) :
    awgnCapacity (pdsSINR P α j γ) < R ↔ (γ : EReal) < pdsThreshold P R α j := by
  have hnn : ∀ k, 0 ≤ α k := (mem_probSimplex_iff.mp hα).1
  have hsinr_nn : 0 ≤ pdsSINR P α j γ := pdsSINR_nonneg hP.le hnn j hγ.le
  have hres_nn : 0 ≤ residualPower α j := residualPower_nonneg hnn j
  have hden_pos : 0 < 1 + γ * P * residualPower α j := by positivity
  have hc_pos : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have h1 : awgnCapacity (pdsSINR P α j γ) < R ↔
      γ * P * (α j - ((2 : ℝ) ^ R - 1) * residualPower α j) < (2 : ℝ) ^ R - 1 := by
    rw [awgnCapacity_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith), pdsSINR_def]
    constructor <;> intro h
    · have h' : (γ * α j * P) / (1 + γ * P * residualPower α j) < (2 : ℝ) ^ R - 1 := by linarith
      have hmul := (div_lt_iff₀ hden_pos).mp h'
      linarith
    · have hmul : γ * α j * P < ((2 : ℝ) ^ R - 1) * (1 + γ * P * residualPower α j) := by
        linarith
      have hdiv := (div_lt_iff₀ hden_pos).mpr hmul
      linarith
  rw [h1, pdsThreshold_def]
  split_ifs with hm
  · rw [EReal.coe_lt_coe_iff, lt_div_iff₀ (mul_pos hP hm)]
    constructor <;> intro h <;> linarith
  · have hm_le : α j - ((2 : ℝ) ^ R - 1) * residualPower α j ≤ 0 := not_lt.mp hm
    have hprod_le : γ * P * (α j - ((2 : ℝ) ^ R - 1) * residualPower α j) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hγ hP).le hm_le
    simp only [EReal.coe_lt_top, iff_true]
    linarith

private lemma ae_good_fadingGain {K : ℕ} (P R σSq : ℝ) (α : Fin K → ℝ) :
    ∀ᵐ (γ : ℝ) ∂expMeasure (1 / σSq), 0 < γ ∧ ∀ j : Fin K, pdsThreshold P R α j ≠ (γ : EReal) := by
  have hne : ∀ j : Fin K, ∀ᵐ (γ : ℝ) ∂expMeasure (1 / σSq),
      pdsThreshold P R α j ≠ (γ : EReal) := by
    intro j
    cases ht : pdsThreshold P R α j with
    | bot => exact ae_of_all _ fun _ ↦ EReal.bot_ne_coe _
    | top => exact ae_of_all _ fun _ ↦ EReal.top_ne_coe _
    | coe x =>
      have hmeas : (expMeasure (1 / σSq)) ({x} : Set ℝ) = 0 := measure_singleton x
      rw [ae_iff]
      convert hmeas using 2
      ext γ
      simp [eq_comm]
  exact (ae_pos_expMeasure (1 / σSq)).and (ae_all_iff.mpr hne)

private lemma tendsto_pdsSINR_seq {K : ℕ} {P γ : ℝ} (hP : 0 < P) (hγ : 0 ≤ γ)
    {α : Fin K → ℝ} {αSeq : ℕ → Fin K → ℝ} (hα : α ∈ probSimplex K)
    (hSeq : ∀ n, αSeq n ∈ probSimplex K) (hconv : Tendsto αSeq atTop (𝓝 α)) (j : Fin K) :
    Tendsto (fun n : ℕ ↦ pdsSINR P (αSeq n) j γ) atTop (𝓝 (pdsSINR P α j γ)) := by
  have hwithin : Tendsto αSeq atTop (𝓝[probSimplex K] α) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv (Eventually.of_forall hSeq)
  exact ((continuousOn_pdsSINR_probSimplex hP j hγ) α hα).tendsto.comp hwithin

private lemma tendsto_blockErrorBound_pdsSINR_seq {K : ℕ} {P R γ : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hγ : 0 < γ) {α : Fin K → ℝ} {αSeq : ℕ → Fin K → ℝ} (hα : α ∈ probSimplex K)
    (hSeq : ∀ n, αSeq n ∈ probSimplex K) (hconv : Tendsto αSeq atTop (𝓝 α)) (j : Fin K)
    (hne : pdsThreshold P R α j ≠ (γ : EReal)) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R (pdsSINR P (αSeq n) j γ)) atTop
      (𝓝 (if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1)) := by
  have hsinr_nn : 0 ≤ pdsSINR P α j γ :=
    pdsSINR_nonneg hP.le (mem_probSimplex_iff.mp hα).1 j hγ.le
  have hsinr_lim := tendsto_pdsSINR_seq hP hγ.le hα hSeq hconv j
  split_ifs with hlt
  · exact tendsto_blockErrorBound_seq_of_lt_capacity hR.le hsinr_nn
      ((lt_awgnCapacity_pdsSINR_iff hP hR hγ hα j).mpr hlt) hsinr_lim
  · have hgt : (γ : EReal) < pdsThreshold P R α j :=
      lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    exact tendsto_blockErrorBound_seq_of_gt_capacity hsinr_nn
      ((awgnCapacity_pdsSINR_lt_iff hP hR hγ hα j).mpr hgt) hsinr_lim

private lemma integral_indicator_prefixMaxThreshold {K : ℕ} {P R σSq : ℝ} (hP : 0 < P) (hR : 0 < R)
    (hσ : 0 < σSq) (α : Fin K → ℝ) (i : Fin K) :
    ∫ γ, ({γ : ℝ | prefixMaxThreshold P R α i < (γ : EReal)}).indicator (fun _ ↦ (1 : ℝ)) γ
        ∂expMeasure (1 / σSq) = erealExpNegDiv (prefixMaxThreshold P R α i) σSq := by
  have hnn : (0 : EReal) ≤ prefixMaxThreshold P R α i :=
    (pdsThreshold_nonneg hP hR α i).trans (le_prefixMaxThreshold_self P R α i)
  cases ht : prefixMaxThreshold P R α i with
  | bot =>
    rw [ht] at hnn
    exact absurd hnn (by simp)
  | top =>
    have hempty : {γ : ℝ | (⊤ : EReal) < (γ : EReal)} = ∅ := by
      ext γ; simp
    rw [hempty, indicator_empty, integral_zero, erealExpNegDiv_top]
  | coe x =>
    have hx_nn : 0 ≤ x := by
      rw [ht] at hnn
      exact EReal.coe_nonneg.mp hnn
    have hset : {γ : ℝ | (x : EReal) < (γ : EReal)} = Ioi x := by
      ext γ; simp [EReal.coe_lt_coe_iff]
    rw [hset, show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one measurableSet_Ioi,
      measureReal_Ioi_expMeasure (one_div_pos.mpr hσ) x,
      ite_eq_left_iff.mpr fun h ↦ absurd hx_nn h, erealExpNegDiv_coe]
    congr 1
    ring

private lemma prefixMaxThreshold_lt_iff {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) :
    prefixMaxThreshold P R α i < (γ : EReal) ↔
      ∀ j ∈ Finset.univ.filter (· ≤ i), pdsThreshold P R α j < (γ : EReal) := by
  set S := Finset.univ.filter (· ≤ i)
  have hS : S.Nonempty := ⟨i, by simp [S]⟩
  rw [prefixMaxThreshold_def]
  change S.sup' hS (pdsThreshold P R α) < (γ : EReal) ↔ _
  exact Finset.sup'_lt_iff hS

private lemma prod_indicator_eq_prefixMax {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K) (γ : ℝ) :
    ∏ j ∈ Finset.univ.filter (· ≤ i),
        (1 - if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1) =
      ({γ : ℝ | prefixMaxThreshold P R α i < (γ : EReal)}).indicator (fun _ ↦ (1 : ℝ)) γ := by
  have hiff := prefixMaxThreshold_lt_iff P R α i γ
  by_cases h : prefixMaxThreshold P R α i < (γ : EReal)
  · rw [indicator_of_mem h]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [hiff.mp h j hj]
  · rw [indicator_of_notMem h]
    rw [hiff] at h
    push Not at h
    obtain ⟨j₀, hj₀, hnot⟩ := h
    exact Finset.prod_eq_zero hj₀ (by simp [not_lt.mpr hnot])

private lemma max_one_sub_sum_indicator_eq_prefixMax {K : ℕ} (P R : ℝ) (α : Fin K → ℝ) (i : Fin K)
    (γ : ℝ) :
    max (0 : ℝ) (1 - ∑ j ∈ Finset.univ.filter (· ≤ i),
        (if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1)) =
      ({γ : ℝ | prefixMaxThreshold P R α i < (γ : EReal)}).indicator (fun _ ↦ (1 : ℝ)) γ := by
  have hiff := prefixMaxThreshold_lt_iff P R α i γ
  by_cases h : prefixMaxThreshold P R α i < (γ : EReal)
  · rw [indicator_of_mem h]
    have hzero : ∑ j ∈ Finset.univ.filter (· ≤ i),
        (if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hiff.mp h j hj]
    rw [hzero]; norm_num
  · rw [indicator_of_notMem h]
    rw [hiff] at h
    push Not at h
    obtain ⟨j₀, hj₀, hnot⟩ := h
    have hge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i),
        (if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1) := by
      calc (1 : ℝ) = if pdsThreshold P R α j₀ < (γ : EReal) then (0 : ℝ) else 1 := by
              simp [not_lt.mpr hnot]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j ↦ if pdsThreshold P R α j < (γ : EReal) then (0 : ℝ) else 1)
          (fun j _ ↦ by split_ifs <;> norm_num) hj₀
    exact max_eq_left (by linarith)

/-- Sequential dominated-convergence limit of $G_n(\vec{\alpha}^{(n)})$ along any convergent
sequence $\vec{\alpha}^{(n)} \to \vec{\alpha}$ in $\Delta^{K-1}$ (`\label{choosealkar}`,
Appendix D). -/
theorem tendsto_pdsFiniteObj_seq {K : ℕ} {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin K → ℝ) {α : Fin K → ℝ} {αSeq : ℕ → Fin K → ℝ} (hα : α ∈ probSimplex K)
    (hSeq : ∀ n, αSeq n ∈ probSimplex K) (hconv : Tendsto αSeq atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ pdsFiniteObj n R P σSq d (αSeq n)) atTop
      (𝓝 (pdsAsympPrefixObj P R σSq d α)) := by
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  simp only [pdsFiniteObj_def, pdsAsympPrefixObj_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ Tendsto.mul_const (d i) ?_
  rw [← integral_indicator_prefixMaxThreshold hP hR hσ α i]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_prod_one_sub_blockErrorBound n R P (αSeq n) i).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ ae_of_all _ fun γ ↦ norm_prod_one_sub_blockErrorBound_le_one n R P (αSeq n) i γ) ?_
  filter_upwards [ae_good_fadingGain P R σSq α] with γ ⟨hγ, hne⟩
  rw [← prod_indicator_eq_prefixMax P R α i γ]
  exact tendsto_finsetProd _ fun j _ ↦
    tendsto_const_nhds.sub (tendsto_blockErrorBound_pdsSINR_seq hP hR hγ hα hSeq hconv j (hne j))

/-- Sequential dominated-convergence limit of the repaired union-bound objective
$G_n^{\mathrm{union}}(\vec{\alpha}^{(n)})$ along any convergent sequence
$\vec{\alpha}^{(n)} \to \vec{\alpha}$ in $\Delta^{K-1}$, yielding the same asymptotic limit
`pdsAsympPrefixObj`. -/
theorem tendsto_pdsFiniteUnionObj_seq {K : ℕ} {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) (d : Fin K → ℝ) {α : Fin K → ℝ} {αSeq : ℕ → Fin K → ℝ}
    (hα : α ∈ probSimplex K) (hSeq : ∀ n, αSeq n ∈ probSimplex K)
    (hconv : Tendsto αSeq atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ pdsFiniteUnionObj n R P σSq d (αSeq n)) atTop
      (𝓝 (pdsAsympPrefixObj P R σSq d α)) := by
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  simp only [pdsFiniteUnionObj_def, pdsAsympPrefixObj_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ Tendsto.mul_const (d i) ?_
  rw [← integral_indicator_prefixMaxThreshold hP hR hσ α i]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦
      (measurable_max_zero_one_sub_sum_blockErrorBound n R P (αSeq n) i).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ ae_of_all _ fun γ ↦
      norm_max_zero_one_sub_sum_blockErrorBound_le_one n R P (αSeq n) i γ) ?_
  filter_upwards [ae_good_fadingGain P R σSq α] with γ ⟨hγ, hne⟩
  rw [← max_one_sub_sum_indicator_eq_prefixMax P R α i γ]
  exact tendsto_const_nhds.max (tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ ↦
    tendsto_blockErrorBound_pdsSINR_seq hP hR hγ hα hSeq hconv j (hne j)))

end SequentialLimits

/-! ### 3. Theorem 2 and union-bound counterpart -/

section Theorem2

private lemma isMaxOn_csSup_image_eq {β : Type*} {f : β → ℝ} {s : Set β} {y : β}
    (hy : y ∈ s) (hmax : IsMaxOn f s y) : sSup (f '' s) = f y :=
  IsLUB.csSup_eq ⟨by rintro _ ⟨z, hz, rfl⟩; exact isMaxOn_iff.mp hmax z hz,
    fun _ hb ↦ hb ⟨y, hy, rfl⟩⟩ ⟨f y, y, hy, rfl⟩

private lemma tendsto_subseq_of_seq_limit {K : ℕ} {F : ℕ → (Fin K → ℝ) → ℝ} {G : (Fin K → ℝ) → ℝ}
    (hseq : ∀ (α : Fin K → ℝ) (αSeq : ℕ → Fin K → ℝ), α ∈ probSimplex K →
      (∀ n, αSeq n ∈ probSimplex K) → Tendsto αSeq atTop (𝓝 α) →
      Tendsto (fun n ↦ F n (αSeq n)) atTop (𝓝 (G α)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {α : Fin K → ℝ} {αSub : ℕ → Fin K → ℝ}
    (hα : α ∈ probSimplex K) (hSub : ∀ m, αSub m ∈ probSimplex K)
    (hconv : Tendsto αSub atTop (𝓝 α)) :
    Tendsto (fun m : ℕ ↦ F (φ m) (αSub m)) atTop (𝓝 (G α)) := by
  classical
  let βSeq : ℕ → Fin K → ℝ := fun n ↦
    if h : ∃ m : ℕ, φ m = n then αSub h.choose else α
  have hβ_mem : ∀ n, βSeq n ∈ probSimplex K := fun n ↦ by
    dsimp [βSeq]; split_ifs with h
    · exact hSub h.choose
    · exact hα
  have hβ_eq : ∀ m, βSeq (φ m) = αSub m := fun m ↦ by
    have hex : ∃ k : ℕ, φ k = φ m := ⟨m, rfl⟩
    simp only [βSeq, hex, ↓reduceDIte]
    exact congrArg αSub (hφ.injective hex.choose_spec)
  have hβ_conv : Tendsto βSeq atTop (𝓝 α) := by
    rw [tendsto_nhds]
    intro U hU hαU
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hconv.eventually (hU.mem_nhds hαU))
    refine eventually_atTop.mpr ⟨φ M, fun n hn ↦ ?_⟩
    dsimp [βSeq]
    split_ifs with h
    · have hm : M ≤ h.choose := by
        by_contra hlt
        have hlt' : h.choose < M := not_le.mp hlt
        have := hφ hlt'
        omega
      exact hM h.choose hm
    · exact hαU
  have hlim := (hseq α βSeq hα hβ_mem hβ_conv).comp hφ.tendsto_atTop
  exact hlim.congr fun m ↦ by simp [Function.comp, hβ_eq m]

private lemma tendsto_sSup_probSimplex_of_seq {K : ℕ} {F : ℕ → (Fin K → ℝ) → ℝ}
    {G : (Fin K → ℝ) → ℝ}
    (hF_max : ∀ n : ℕ, 1 ≤ n → ∃ α ∈ probSimplex K, IsMaxOn (F n) (probSimplex K) α)
    (hG_max : ∃ α ∈ probSimplex K, IsMaxOn G (probSimplex K) α)
    (hseq : ∀ (α : Fin K → ℝ) (αSeq : ℕ → Fin K → ℝ), α ∈ probSimplex K →
      (∀ n, αSeq n ∈ probSimplex K) → Tendsto αSeq atTop (𝓝 α) →
      Tendsto (fun n ↦ F n (αSeq n)) atTop (𝓝 (G α))) :
    Tendsto (fun n : ℕ ↦ sSup (F n '' probSimplex K)) atTop (𝓝 (sSup (G '' probSimplex K))) := by
  obtain ⟨αStar, hαStar_mem, hαStar_max⟩ := hG_max
  have hG_sup : sSup (G '' probSimplex K) = G αStar :=
    isMaxOn_csSup_image_eq hαStar_mem hαStar_max
  rw [hG_sup, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hconst := hseq αStar (fun _ ↦ αStar) hαStar_mem (fun _ ↦ hαStar_mem) tendsto_const_nhds
    filter_upwards [Ici_mem_atTop 1, hconst.eventually (Ioi_mem_nhds ha)] with n hn hgt
    obtain ⟨αn, hαn_mem, hαn_max⟩ := hF_max n hn
    rw [isMaxOn_csSup_image_eq hαn_mem hαn_max]
    exact lt_of_lt_of_le hgt (isMaxOn_iff.mp hαn_max αStar hαStar_mem)
  · by_contra hnot
    have hfreq : ∃ᶠ n : ℕ in atTop, b ≤ sSup (F n '' probSimplex K) ∧ 1 ≤ n := by
      have hfreq1 : ∃ᶠ n : ℕ in atTop, b ≤ sSup (F n '' probSimplex K) := by
        simpa only [Filter.not_eventually, not_lt] using hnot
      exact hfreq1.and_eventually (Ici_mem_atTop 1)
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose αMax hαMax_mem hαMax_max using fun m ↦ hF_max (φ m) (hφ_prop m).2
    obtain ⟨αLim, hαLim_mem, ψ, hψ_mono, hψ_conv⟩ :=
      (isCompact_probSimplex K).tendsto_subseq hαMax_mem
    have hlim := tendsto_subseq_of_seq_limit hseq (hφ_mono.comp hψ_mono) hαLim_mem
      (fun k ↦ hαMax_mem (ψ k)) hψ_conv
    have hge : b ≤ G αLim := ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by
      have hsup := isMaxOn_csSup_image_eq (hαMax_mem (ψ k)) (hαMax_max (ψ k))
      dsimp only [Function.comp_apply]
      rw [← hsup]
      exact (hφ_prop (ψ k)).1)
    have hle : G αLim ≤ G αStar := isMaxOn_iff.mp hαStar_max αLim hαLim_mem
    linarith

/-- **Theorem 2** (`\label{finitetofirstorderreduction}`, `main.tex:774--788`):
For any constant rate $R > 0$,
$\lim_{n \to \infty} \max_{\vec{\alpha} \in \Delta^{K-1}} G_n(\vec{\alpha}) =
\max_{\vec{\alpha} \in \Delta^{K-1}} \sum_{i=1}^K
\exp(-\max\{\tau_1,\dots,\tau_i\}/\sigma^2)\,d_i$. -/
theorem tendsto_sSup_pdsFiniteObj {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Tendsto (fun n : ℕ ↦ sSup (pdsFiniteObj n R P σSq d '' probSimplex K)) atTop
      (𝓝 (sSup (pdsAsympPrefixObj P R σSq d '' probSimplex K))) :=
  tendsto_sSup_probSimplex_of_seq
    (fun _ hn ↦ exists_isMaxOn_pdsFiniteObj hK hn hR hP hσ d)
    (by
      obtain ⟨α, hα⟩ := exists_isFirstOrderOptPDSSplit hK hP hR hσ d
      exact ⟨α, hα.1, hα.2⟩)
    (fun _ _ hα hSeq hconv ↦ tendsto_pdsFiniteObj_seq hR hP hσ d hα hSeq hconv)

/-- Repaired union-bound version of **Theorem 2**:
$\max_{\vec{\alpha} \in \Delta^{K-1}} G_n^{\mathrm{union}}(\vec{\alpha})$ converges to the exact
same first-order asymptotic maximum
$\max_{\vec{\alpha} \in \Delta^{K-1}} \sum_{i=1}^K
\exp(-\max\{\tau_1,\dots,\tau_i\}/\sigma^2)\,d_i$ as $G_n$. -/
theorem tendsto_sSup_pdsFiniteUnionObj {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Tendsto (fun n : ℕ ↦ sSup (pdsFiniteUnionObj n R P σSq d '' probSimplex K)) atTop
      (𝓝 (sSup (pdsAsympPrefixObj P R σSq d '' probSimplex K))) :=
  tendsto_sSup_probSimplex_of_seq
    (fun _ hn ↦ exists_isMaxOn_pdsFiniteUnionObj hK hn hR hP hσ d)
    (by
      obtain ⟨α, hα⟩ := exists_isFirstOrderOptPDSSplit hK hP hR hσ d
      exact ⟨α, hα.1, hα.2⟩)
    (fun _ _ hα hSeq hconv ↦ tendsto_pdsFiniteUnionObj_seq hR hP hσ d hα hSeq hconv)

/-- Combining **Theorem 2** with **Corollary 1** (`sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj`):
for a decreasing positive importance vector $d$, the finite-blocklength PDS optimum converges to
the un-maxed asymptotic optimum. -/
theorem tendsto_sSup_pdsFiniteObj_asympObj {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ sSup (pdsFiniteObj n R P σSq d '' probSimplex K)) atTop
      (𝓝 (sSup (pdsAsympObj P R σSq d '' probSimplex K))) := by
  rw [← sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj hK hP hR hσ hd]
  exact tendsto_sSup_pdsFiniteObj hK hR hP hσ d

/-- Repaired union-bound counterpart of `tendsto_sSup_pdsFiniteObj_asympObj`: for a decreasing
positive importance vector $d$, the repaired union-bound optimum converges to the un-maxed
asymptotic optimum. -/
theorem tendsto_sSup_pdsFiniteUnionObj_asympObj {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R)
    (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : IsImportanceVec d) :
    Tendsto (fun n : ℕ ↦ sSup (pdsFiniteUnionObj n R P σSq d '' probSimplex K)) atTop
      (𝓝 (sSup (pdsAsympObj P R σSq d '' probSimplex K))) := by
  rw [← sSup_pdsAsympPrefixObj_eq_sSup_pdsAsympObj hK hP hR hσ hd]
  exact tendsto_sSup_pdsFiniteUnionObj hK hR hP hσ d

end Theorem2

end Papers.arxiv_2602_24225
