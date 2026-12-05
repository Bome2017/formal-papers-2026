module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajita Chandak, Kathryn Dullerud, "Global
   convergence analysis of mixtures of Exponential densities", arXiv:2606.28053 (v1),
   https://arxiv.org/abs/2606.28053v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Papers.arxiv_2606_28053.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Basic

/-!
# Sub-Exponential Orlicz Norms and Second-Moment Concentration

This module formalizes the $\psi_1$ exponential Orlicz norm bounds for exponential distributions,
finite convex mixtures, and the EM update kernel $g(x, \beta')$, together with the repaired
non-asymptotic second-moment concentration inequality for i.i.d. samples from the balanced
two-component exponential mixture $P_{\beta} = \frac{1}{2}\mathrm{Exp}(\beta) +
\frac{1}{2}\mathrm{Exp}(\beta/\alpha)$.

## Main declarations

* `lem_subexp_norm`: an exponential random variable $X \sim \mathrm{Exp}(\beta)$ ($\beta > 0$)
  belongs to $L^{\psi_1}$ with $\|X\|_{\psi_1} = 2\beta$.
* `lem_mono`, `cor_subexp_bond`: almost-everywhere monotonicity of $\|\cdot\|_{\psi_1}$ on
  nonnegative variables and the bounded-multiplier corollary
  $\|X h(X)\|_{\psi_1} \le C \|X\|_{\psi_1}$.
* `lem_subexp_mix`, `psiOrliczNorm_id_expMixMeasure_le`, `psiOrliczNorm_emKernel_expMixMeasure_le`:
  mixture $\psi_1$-norm bound $\|X\|_{\psi_1} \le \max_k \|X_k\|_{\psi_1}$
  (`\`+`label{lem:sub_exp-mix}`) and its specialization to `expMixMeasure α β` and `emKernel α β'`.
* `cMom`, `lem_moment_concentration`: repaired sub-Weibull($1/2$) second-moment concentration
  inequality with both the $\sqrt{\delta / n}$
  moderate-deviation term and the $\delta^2 / n$ large-deviation term.

## Source correspondence

* `main.tex` (`arXiv:2606.28053v1`):
  * `\label{lem:subexp-norm}`: `lem_subexp_norm`.
  * `\label{lem:mono}`: `lem_mono`.
  * `\label{cor:subexp-bond}`: `cor_subexp_bond`.
  * `\label{lem:sub_exp-mix}`: `lem_subexp_mix`, `psiOrliczNorm_id_expMixMeasure_le`,
    `psiOrliczNorm_emKernel_expMixMeasure_le`.
  * `\label{lem:moment_concentration}` (repaired): `cMom`, `lem_moment_concentration`.

## Formalization Notes

* `\label{lem:moment_concentration}` omitted the $\delta^2 / n$ large-deviation term required for
  squares of sub-exponential (sub-Weibull($1/2$)) random variables when $\delta > n^{1/3}$;
  `lem_moment_concentration` restores the sharp $\sqrt{\delta / n} + \delta^2 / n$ rate.
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28053

/-! ### Sub-Exponential Norms of Exponential Distributions and Mixtures -/

private lemma eOrliczPsiNorm_id_expMeasure_le_iff {β : ℝ} (hβ : 0 < β) {c : ℝ≥0} (hc : 0 < c) :
    eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) ≤ (c : ℝ≥0∞) ↔ 2 * β ≤ (c : ℝ) := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have hc' : (0 : ℝ) < c := hc
  let _ : IsProbabilityMeasure (expMeasure β⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [eOrliczPsiNorm_le_coe_iff zero_lt_one aestronglyMeasurable_id hc]
  have hae_eq :
      (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ)))) =ᵐ[expMeasure β⁻¹]
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure β⁻¹] with x hx
    congr 1
    rw [psiOrlicz_def, Real.rpow_one, id_eq, abs_of_pos hx, div_eq_inv_mul]
  rw [lintegral_congr_ae hae_eq]
  refine ⟨fun hint ↦ ?_, fun hle ↦ ?_⟩
  · have h_exp_lt_top :
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x)) ∂expMeasure β⁻¹ < ⊤ := by
      have h_le :
          (fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x))) ≤
            fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) + 1 := by
        intro x
        calc ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x))
            = ENNReal.ofReal ((Real.exp ((c : ℝ)⁻¹ * x) - 1) + 1) := by ring_nf
          _ ≤ ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) + ENNReal.ofReal 1 :=
              ENNReal.ofReal_add_le
          _ = ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) + 1 := by rw [ENNReal.ofReal_one]
      calc ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x)) ∂expMeasure β⁻¹
          ≤ ∫⁻ x : ℝ, (ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) + 1) ∂expMeasure β⁻¹ :=
            lintegral_mono h_le
        _ = (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((c : ℝ)⁻¹ * x) - 1) ∂expMeasure β⁻¹) +
              ∫⁻ _ : ℝ, 1 ∂expMeasure β⁻¹ :=
            lintegral_add_left (Measurable.ennreal_ofReal
              ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
                measurable_const)) _
        _ ≤ 1 + 1 := by
            rw [lintegral_const, measure_univ, mul_one]
            exact add_le_add_left hint 1
        _ < ⊤ := by norm_num
    have h_exp_int : Integrable (fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x)) (expMeasure β⁻¹) :=
      ⟨(Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr h_exp_lt_top⟩
    have hinv_lt : (c : ℝ)⁻¹ < β⁻¹ :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mp h_exp_int
    have hβ_lt_c : β < (c : ℝ) := (inv_lt_inv₀ hc' hβ).mp hinv_lt
    have hsub_int :
        Integrable (fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x) - 1) (expMeasure β⁻¹) :=
      h_exp_int.sub (integrable_const 1)
    have hnonneg : 0 ≤ᵐ[expMeasure β⁻¹] fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x) - 1 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure β⁻¹] with x hx
      have harg : 0 ≤ (c : ℝ)⁻¹ * x := mul_nonneg (inv_nonneg.mpr hc'.le) hx.le
      dsimp only [Pi.zero_apply]
      linarith [Real.one_le_exp harg]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnonneg, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hint
    rw [integral_sub h_exp_int (integrable_const 1), integral_const, probReal_univ,
      one_smul] at hint
    have hmgf : ∫ x : ℝ, Real.exp ((c : ℝ)⁻¹ * x) ∂expMeasure β⁻¹ = β⁻¹ / (β⁻¹ - (c : ℝ)⁻¹) := by
      simpa [mgf] using TauCeti.Probability.mgf_id_expMeasure hr hinv_lt
    rw [hmgf] at hint
    have hdiff_pos : 0 < (c : ℝ) - β := sub_pos.mpr hβ_lt_c
    have hden_ne : β⁻¹ - (c : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    have halg : β⁻¹ / (β⁻¹ - (c : ℝ)⁻¹) = (c : ℝ) / ((c : ℝ) - β) := by
      field_simp [hβ.ne', hc'.ne', hden_ne, hdiff_pos.ne']
    rw [halg, sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hdiff_pos] at hint
    linarith
  · have hβ_lt_c : β < (c : ℝ) := by linarith
    have hinv_lt : (c : ℝ)⁻¹ < β⁻¹ := (inv_lt_inv₀ hc' hβ).mpr hβ_lt_c
    have h_exp_int : Integrable (fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x)) (expMeasure β⁻¹) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr hinv_lt
    have hsub_int :
        Integrable (fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x) - 1) (expMeasure β⁻¹) :=
      h_exp_int.sub (integrable_const 1)
    have hnonneg : 0 ≤ᵐ[expMeasure β⁻¹] fun x : ℝ ↦ Real.exp ((c : ℝ)⁻¹ * x) - 1 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure β⁻¹] with x hx
      have harg : 0 ≤ (c : ℝ)⁻¹ * x := mul_nonneg (inv_nonneg.mpr hc'.le) hx.le
      dsimp only [Pi.zero_apply]
      linarith [Real.one_le_exp harg]
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int hnonneg, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one, integral_sub h_exp_int (integrable_const 1),
      integral_const, probReal_univ, one_smul]
    have hmgf : ∫ x : ℝ, Real.exp ((c : ℝ)⁻¹ * x) ∂expMeasure β⁻¹ = β⁻¹ / (β⁻¹ - (c : ℝ)⁻¹) := by
      simpa [mgf] using TauCeti.Probability.mgf_id_expMeasure hr hinv_lt
    rw [hmgf]
    have hdiff_pos : 0 < (c : ℝ) - β := sub_pos.mpr hβ_lt_c
    have hden_ne : β⁻¹ - (c : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    have halg : β⁻¹ / (β⁻¹ - (c : ℝ)⁻¹) = (c : ℝ) / ((c : ℝ) - β) := by
      field_simp [hβ.ne', hc'.ne', hden_ne, hdiff_pos.ne']
    rw [halg, sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hdiff_pos]
    linarith

/-- **Sub-exponential norm of an exponential distribution**:
for $\beta > 0$, the exponential distribution $\mathrm{Exp}(\beta)$ (`expMeasure β⁻¹`) belongs to
$L^{\psi_1}$ with $\|X\|_{\psi_1} = 2\beta$. -/
theorem lem_subexp_norm {β : ℝ} (hβ : 0 < β) :
    MemOrliczPsi 1 (id : ℝ → ℝ) (expMeasure β⁻¹) ∧
      psiOrliczNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) = 2 * β := by
  let c₀ : ℝ≥0 := ⟨2 * β, by positivity⟩
  have hc₀ : 0 < c₀ := NNReal.coe_pos.mp (by change 0 < 2 * β; positivity)
  have hle_c₀ : eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) ≤ (c₀ : ℝ≥0∞) :=
    (eOrliczPsiNorm_id_expMeasure_le_iff hβ hc₀).mpr le_rfl
  have hmem : MemOrliczPsi 1 (id : ℝ → ℝ) (expMeasure β⁻¹) :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hle_c₀
  refine ⟨hmem, ?_⟩
  have hge_c₀ : (c₀ : ℝ≥0∞) ≤ eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) := by
    rw [eOrliczPsiNorm_def]
    refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
    have hc_le : eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) ≤ (c : ℝ≥0∞) :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_one aestronglyMeasurable_id hc).mpr hint
    exact ENNReal.coe_le_coe.mpr
      (NNReal.coe_le_coe.mp ((eOrliczPsiNorm_id_expMeasure_le_iff hβ hc).mp hc_le))
  have heq : eOrliczPsiNorm 1 (id : ℝ → ℝ) (expMeasure β⁻¹) = (c₀ : ℝ≥0∞) :=
    le_antisymm hle_c₀ hge_c₀
  rw [psiOrliczNorm_def, heq, ENNReal.coe_toReal]
  rfl

/-- **Almost-everywhere monotonicity of $\|\cdot\|_{\psi_1}$**:
if $0 \le X \le Y$ $\mu$-almost everywhere and $Y \in L^{\psi_1}(\mu)$, then
$\|X\|_{\psi_1} \le \|Y\|_{\psi_1}$. -/
theorem lem_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX0 : 0 ≤ᵐ[μ] X) (hXY : X ≤ᵐ[μ] Y) (hY : MemOrliczPsi 1 Y μ) :
    psiOrliczNorm 1 X μ ≤ psiOrliczNorm 1 Y μ := by
  refine psiOrliczNorm_mono_ae zero_lt_one hY ?_
  filter_upwards [hX0, hXY] with ω h0 hle
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]
  exact hle

/-- **Bounded-multiplier corollary**:
if $X \ge 0$ $\mu$-a.e., $X \in L^{\psi_1}(\mu)$, and $0 \le h(X) \le C$ $\mu$-a.e. for $C \ge 0$,
then $\|X h(X)\|_{\psi_1} \le C \|X\|_{\psi_1}$. -/
theorem cor_subexp_bond {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {h : ℝ → ℝ} {C : ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX : MemOrliczPsi 1 X μ) (hC : 0 ≤ C)
    (hh : ∀ᵐ ω ∂μ, 0 ≤ h (X ω) ∧ h (X ω) ≤ C) :
    psiOrliczNorm 1 (fun ω ↦ X ω * h (X ω)) μ ≤ C * psiOrliczNorm 1 X μ := by
  have hCX_mem : MemOrliczPsi 1 (fun ω ↦ C * X ω) μ := by
    rw [memOrliczPsi_def, eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX
  have hprod0 : 0 ≤ᵐ[μ] fun ω ↦ X ω * h (X ω) := by
    filter_upwards [hX0, hh] with ω hx hω
    exact mul_nonneg hx hω.1
  have hle : (fun ω ↦ X ω * h (X ω)) ≤ᵐ[μ] fun ω ↦ C * X ω := by
    filter_upwards [hX0, hh] with ω hx hω
    calc X ω * h (X ω) ≤ X ω * C := mul_le_mul_of_nonneg_left hω.2 hx
      _ = C * X ω := mul_comm _ _
  calc psiOrliczNorm 1 (fun ω ↦ X ω * h (X ω)) μ
      ≤ psiOrliczNorm 1 (fun ω ↦ C * X ω) μ := lem_mono hprod0 hle hCX_mem
    _ = |C| * psiOrliczNorm 1 X μ := psiOrliczNorm_const_mul zero_lt_one C X μ
    _ = C * psiOrliczNorm 1 X μ := by rw [abs_of_nonneg hC]

private lemma lintegral_finset_sum_measure_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ k ∈ s, μ k) = ∑ k ∈ s, ∫⁻ x, f x ∂(μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

/-- **Sub-exponential norm of a finite mixture**:
for a finite convex mixture $\mu = \sum_{k \in \iota} w_k P_k$ of sub-exponential probability
measures, $X \sim \mu$ belongs to $L^{\psi_1}(\mu)$ with
$\|X\|_{\psi_1} \le \max_{k \in \iota} \|X_k\|_{\psi_1}$. -/
theorem lem_subexp_mix {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : Convexity.StdSimplex ℝ≥0 ι) (P : ι → Measure ℝ)
    (hmem : ∀ k, MemOrliczPsi 1 (id : ℝ → ℝ) (P k)) :
    let μ : Measure ℝ := ∑ k, (w.weights k : ℝ≥0∞) • P k
    MemOrliczPsi 1 (id : ℝ → ℝ) μ ∧
      psiOrliczNorm 1 (id : ℝ → ℝ) μ ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ psiOrliczNorm 1 (id : ℝ → ℝ) (P k)) := by
  dsimp only
  set μ : Measure ℝ := ∑ k, (w.weights k : ℝ≥0∞) • P k
  set M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ psiOrliczNorm 1 (id : ℝ → ℝ) (P k))
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    exact le_trans (psiOrliczNorm_nonneg 1 id (P k₀))
      (Finset.le_sup' (fun k ↦ psiOrliczNorm 1 (id : ℝ → ℝ) (P k)) (Finset.mem_univ k₀))
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hae_zero : (id : ℝ → ℝ) =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hset : {a : ℝ | ¬id a = (0 : ℝ → ℝ) a} = ({0} : Set ℝ)ᶜ := by
        ext x; simp
      rw [hset]
      simp only [μ, sum_apply, Finset.sum_eq_zero_iff, Finset.mem_univ,
        forall_true_left]
      intro k
      have hk_le : psiOrliczNorm 1 (id : ℝ → ℝ) (P k) ≤ 0 := by
        rw [hM0]
        exact Finset.le_sup' (fun j ↦ psiOrliczNorm 1 (id : ℝ → ℝ) (P j)) (Finset.mem_univ k)
      have hk_eq : psiOrliczNorm 1 (id : ℝ → ℝ) (P k) = 0 :=
        le_antisymm hk_le (psiOrliczNorm_nonneg 1 id (P k))
      have he_zero : eOrliczPsiNorm 1 (id : ℝ → ℝ) (P k) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hk_eq).resolve_right (hmem k)
      have hae_k : (id : ℝ → ℝ) =ᵐ[P k] 0 :=
        (eOrliczPsiNorm_eq_zero_iff zero_lt_one aestronglyMeasurable_id).mp he_zero
      rw [Filter.EventuallyEq, ae_iff, hset] at hae_k
      simp [smul_apply, hae_k]
    have heμ : eOrliczPsiNorm 1 (id : ℝ → ℝ) μ = 0 :=
      (eOrliczPsiNorm_eq_zero_iff zero_lt_one aestronglyMeasurable_id).mpr hae_zero
    refine ⟨?_, ?_⟩
    · rw [memOrliczPsi_def, heμ]
      exact ENNReal.zero_ne_top
    · rw [psiOrliczNorm_def, heμ, ENNReal.toReal_zero]
      exact hM_nonneg
  · set c : ℝ≥0 := ⟨M, hM_nonneg⟩
    have hc : 0 < c := NNReal.coe_pos.mp hM_pos
    have hlint_le :
        ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂μ ≤ 1 := by
      have hsum :
          ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂μ =
            ∑ k : ι, (w.weights k : ℝ≥0∞) *
              ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂(P k) := by
        simp only [μ, lintegral_finset_sum_measure_aux, lintegral_smul_measure, smul_eq_mul]
      rw [hsum]
      have hcomp : ∀ k : ι,
          ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂(P k) ≤ 1 := by
        intro k
        set sk : ℝ := psiOrliczNorm 1 (id : ℝ → ℝ) (P k)
        have hsk_le : sk ≤ (c : ℝ) :=
          Finset.le_sup' (fun j ↦ psiOrliczNorm 1 (id : ℝ → ℝ) (P j)) (Finset.mem_univ k)
        rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 id (P k)) with hsk0 | hsk_pos
        · have he_zero : eOrliczPsiNorm 1 (id : ℝ → ℝ) (P k) = 0 :=
            ((ENNReal.toReal_eq_zero_iff _).mp hsk0.symm).resolve_right (hmem k)
          have hae_k : (id : ℝ → ℝ) =ᵐ[P k] 0 :=
            (eOrliczPsiNorm_eq_zero_iff zero_lt_one aestronglyMeasurable_id).mp he_zero
          have hae_g :
              (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ)))) =ᵐ[P k] 0 := by
            filter_upwards [hae_k] with x hx
            have hx0 : x = 0 := hx
            simp [hx0, psiOrlicz_zero zero_lt_one]
          rw [lintegral_congr_ae hae_g]
          simp
        · calc ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂(P k)
              ≤ ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / sk)) ∂(P k) := by
                refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
                exact psiOrlicz_mono zero_lt_one (div_nonneg (abs_nonneg _) hM_nonneg)
                  (div_le_div_of_nonneg_left (abs_nonneg _) hsk_pos hsk_le)
            _ ≤ 1 := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one
                aestronglyMeasurable_id (hmem k) hsk_pos
      calc ∑ k : ι, (w.weights k : ℝ≥0∞) *
              ∫⁻ x : ℝ, ENNReal.ofReal (psiOrlicz 1 (|id x| / (c : ℝ))) ∂(P k)
          ≤ ∑ k : ι, (w.weights k : ℝ≥0∞) * 1 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcomp k) zero_le
        _ = ∑ k : ι, (w.weights k : ℝ≥0∞) := by simp
        _ = ((∑ k : ι, w.weights k : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ = 1 := by
            have htot := w.total
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
            exact_mod_cast htot
    have hnorm_le : eOrliczPsiNorm 1 (id : ℝ → ℝ) μ ≤ (c : ℝ≥0∞) :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_one aestronglyMeasurable_id hc).mpr hlint_le
    refine ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top hnorm_le, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hnorm_le).trans_eq (ENNReal.coe_toReal (r := c))

/-- For $\alpha > 1$ and $\beta > 0$, `expMixMeasure α β` belongs to $L^{\psi_1}$ with
$\|X\|_{\psi_1} \le 2\beta$. -/
theorem psiOrliczNorm_id_expMixMeasure_le {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    MemOrliczPsi 1 (id : ℝ → ℝ) (expMixMeasure α β) ∧
      psiOrliczNorm 1 (id : ℝ → ℝ) (expMixMeasure α β) ≤ 2 * β := by
  have hβα : 0 < β / α := div_pos hβ (by linarith)
  let P : Bool → Measure ℝ := fun z ↦ if z then expMeasure β⁻¹ else expMeasure (β / α)⁻¹
  have hmem : ∀ z : Bool, MemOrliczPsi 1 (id : ℝ → ℝ) (P z) := by
    intro z
    cases z
    · simpa [P] using (lem_subexp_norm hβα).1
    · simpa [P] using (lem_subexp_norm hβ).1
  have hmix : (∑ z : Bool, (balancedSimplex.weights z : ℝ≥0∞) • P z) = expMixMeasure α β := by
    rw [Fintype.sum_bool, expMixMeasure_eq (by linarith) hβ]
    simp only [P, balancedSimplex_weights, ↓reduceIte, Bool.false_eq_true, div_eq_mul_inv]
    norm_num
  have hres := lem_subexp_mix balancedSimplex P hmem
  rw [hmix] at hres
  refine ⟨hres.1, hres.2.trans ?_⟩
  apply Finset.sup'_le
  intro z _
  cases z
  · simp only [P, Bool.false_eq_true, ↓reduceIte, (lem_subexp_norm hβα).2]
    have hdiv_le : β / α ≤ β := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  · simp only [P, ↓reduceIte, (lem_subexp_norm hβ).2, le_rfl]

/-- For $\alpha > 1$, $\beta > 0$, and $\beta' > 0$, the EM update kernel
$g(x, \beta') = \alpha x - (\alpha - 1) x (1 + \alpha e^{(1-\alpha)x/\beta'})^{-1}$ satisfies
$\|g(X, \beta')\|_{\psi_1} \le 2\alpha\beta$ under `expMixMeasure α β`. -/
theorem psiOrliczNorm_emKernel_expMixMeasure_le {α β β' : ℝ}
    (hα : 1 < α) (hβ : 0 < β) (hβ' : 0 < β') :
    MemOrliczPsi 1 (emKernel α β') (expMixMeasure α β) ∧
      psiOrliczNorm 1 (emKernel α β') (expMixMeasure α β) ≤ 2 * α * β := by
  have hid := psiOrliczNorm_id_expMixMeasure_le hα hβ
  have hae_abs :
      ∀ᵐ x ∂expMixMeasure α β, |emKernel α β' x| ≤ |(α * id x : ℝ)| := by
    filter_upwards [ae_pos_expMixMeasure α β] with x hx
    have hb := emKernel_bounds hα hβ' hx.le
    have hg_pos : 0 < emKernel α β' x := lt_of_lt_of_le hx hb.1
    rw [id_eq, abs_of_pos hg_pos, abs_of_pos (mul_pos (by linarith) hx)]
    exact hb.2
  have hmem_g : MemOrliczPsi 1 (emKernel α β') (expMixMeasure α β) := by
    rw [memOrliczPsi_iff_lt_top]
    refine lt_of_le_of_lt (eOrliczPsiNorm_mono_ae zero_lt_one hae_abs) ?_
    rw [eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memOrliczPsi_iff_lt_top.mp hid.1)
  refine ⟨hmem_g, ?_⟩
  let h : ℝ → ℝ := fun x ↦ α - (α - 1) * bayesResponsibility α β' x
  have hfn : emKernel α β' = fun x ↦ id x * h (id x) := by
    ext x
    rw [emKernel_def, id_eq]
    dsimp [h]
    ring
  have hae_id0 : 0 ≤ᵐ[expMixMeasure α β] (id : ℝ → ℝ) := by
    filter_upwards [ae_pos_expMixMeasure α β] with x hx
    exact hx.le
  have hae_h : ∀ᵐ x ∂expMixMeasure α β, 0 ≤ h (id x) ∧ h (id x) ≤ α := by
    filter_upwards [ae_pos_expMixMeasure α β] with x hx
    have hb := emKernel_bounds hα hβ' hx.le
    have hmul : id x * h (id x) = emKernel α β' x := by
      rw [emKernel_def, id_eq]
      dsimp [h]
      ring
    refine ⟨?_, ?_⟩
    · have hpos : 0 < id x * h (id x) := hmul ▸ lt_of_lt_of_le hx hb.1
      exact nonneg_of_mul_nonneg_right hpos.le hx
    · have hle : id x * h (id x) ≤ id x * α := by
        rw [hmul, id_eq, mul_comm]
        exact hb.2
      exact le_of_mul_le_mul_left hle hx
  rw [hfn]
  calc psiOrliczNorm 1 (fun x ↦ id x * h (id x)) (expMixMeasure α β)
      ≤ α * psiOrliczNorm 1 (id : ℝ → ℝ) (expMixMeasure α β) :=
        cor_subexp_bond hae_id0 hid.1 (by linarith) hae_h
    _ ≤ α * (2 * β) := mul_le_mul_of_nonneg_left hid.2 (by linarith)
    _ = 2 * α * β := by ring

/-! ### Truncated Second-Moment MGF and Chernoff Helpers -/

private lemma exp_le_one_add_sq_exp_max (s : ℝ) :
    Real.exp s ≤ 1 + s + s ^ 2 * Real.exp (max s 0) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, Real.exp_zero, mul_one]
    set u : ℝ := -s
    have hu : 0 ≤ u := neg_nonneg.mpr hs
    have h1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
      nlinarith
    have hpos_poly : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg u]
    have hprod : 1 ≤ (1 - u + u ^ 2) * (1 + u + u ^ 2 / 2) := by
      nlinarith [sq_nonneg u]
    have hinv : Real.exp (-u) ≤ 1 - u + u ^ 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
      nlinarith
    have hneg : -u = s := neg_neg s
    rw [hneg] at hinv
    have hsq : u ^ 2 = s ^ 2 := by dsimp [u]; ring
    linarith
  · rw [max_eq_left hs.le]
    rcases le_or_gt s 1 with hs1 | hs1
    · have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
      have hbound : Real.exp s ≤ 1 + s + s ^ 2 := by
        have h := Real.exp_bound (x := s) (by rw [abs_of_pos hs]; exact hs1) (by norm_num : 0 < 2)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one,
          zero_add] at h
        have h2 : |Real.exp s - (1 + s)| ≤ s ^ 2 := by
          refine h.trans ?_
          rw [abs_of_pos hs]
          nlinarith [sq_nonneg s]
        linarith [(abs_le.mp h2).2]
      nlinarith [sq_nonneg s]
    · have hsq : 1 ≤ s ^ 2 := by nlinarith
      have hexp_pos : 0 ≤ Real.exp s := Real.exp_nonneg s
      nlinarith

private lemma integral_exp_half_div_expMixMeasure_le {α β : ℝ} (hα : 1 < α) (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ Real.exp (x / (2 * β))) (expMixMeasure α β) ∧
      ∫ x : ℝ, Real.exp (x / (2 * β)) ∂expMixMeasure α β ≤ 2 := by
  have hr1 : 0 < β⁻¹ := inv_pos.mpr hβ
  have hr0 : 0 < α * β⁻¹ := mul_pos (by linarith) hr1
  have ht1 : (2 * β)⁻¹ < β⁻¹ := (inv_lt_inv₀ (by positivity) hβ).mpr (by linarith)
  have ht0 : (2 * β)⁻¹ < α * β⁻¹ := by
    have : β⁻¹ < α * β⁻¹ := lt_mul_of_one_lt_left hr1 hα
    linarith
  have hfn : (fun x : ℝ ↦ Real.exp (x / (2 * β))) = fun x : ℝ ↦ Real.exp ((2 * β)⁻¹ * x) := by
    ext x; rw [div_eq_inv_mul]
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (x / (2 * β))) (expMeasure β⁻¹) := by
    rw [hfn]; exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr1).mpr ht1
  have hint0 : Integrable (fun x : ℝ ↦ Real.exp (x / (2 * β))) (expMeasure (α * β⁻¹)) := by
    rw [hfn]; exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr0).mpr ht0
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hint_mix : Integrable (fun x : ℝ ↦ Real.exp (x / (2 * β))) (expMixMeasure α β) := by
    rw [expMixMeasure_eq (by linarith) hβ]
    exact (hint1.smul_measure hhalf_ne).add_measure (hint0.smul_measure hhalf_ne)
  refine ⟨hint_mix, ?_⟩
  rw [expMixMeasure_eq (by linarith) hβ,
    integral_add_measure (hint1.smul_measure hhalf_ne) (hint0.smul_measure hhalf_ne),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  have hmgf1 : ∫ x : ℝ, Real.exp (x / (2 * β)) ∂expMeasure β⁻¹ = 2 := by
    rw [hfn]
    have h := TauCeti.Probability.mgf_id_expMeasure hr1 ht1
    simp only [mgf, id_eq] at h
    rw [h]
    field_simp [hβ.ne']
    ring
  have hmgf0 : ∫ x : ℝ, Real.exp (x / (2 * β)) ∂expMeasure (α * β⁻¹) ≤ 2 := by
    rw [hfn]
    have h := TauCeti.Probability.mgf_id_expMeasure hr0 ht0
    simp only [mgf, id_eq] at h
    rw [h]
    have hden_pos : 0 < α * β⁻¹ - (2 * β)⁻¹ := sub_pos.mpr ht0
    have halg : (α * β⁻¹) / (α * β⁻¹ - (2 * β)⁻¹) = (2 * α) / (2 * α - 1) := by
      field_simp [hβ.ne', hden_pos.ne']
    rw [halg, div_le_iff₀ (by linarith)]
    linarith
  linarith

private lemma tail_sq_integral_expMixMeasure_le {α β L : ℝ} (hα : 1 < α) (hβ : 0 < β) (hL : 0 < L) :
    0 ≤ ∫ x : ℝ, x ^ 2 * (Set.Ioi L).indicator 1 x ∂expMixMeasure α β ∧
      ∫ x : ℝ, x ^ 2 * (Set.Ioi L).indicator 1 x ∂expMixMeasure α β ≤
        128 * β ^ 2 * Real.exp (-L / (4 * β)) := by
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (expMixMeasure α β) := by
    have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α β z :=
      fun z _ ↦ expMixRates_pos (by linarith) hβ z
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    exact TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 2
  have hmeas_ind : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Ioi L).indicator 1 x) :=
    (measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Ioi)
  have hint_tail :
      Integrable (fun x : ℝ ↦ x ^ 2 * (Set.Ioi L).indicator 1 x) (expMixMeasure α β) := by
    refine hint_sq.mono' hmeas_ind.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
    by_cases hx : L < x
    · simp [hx]
    · simp [hx, sq_nonneg x]
  have hexp_half := integral_exp_half_div_expMixMeasure_le hα hβ
  refine ⟨integral_nonneg fun x ↦ by
    by_cases hx : L < x <;> simp [hx, sq_nonneg x], ?_⟩
  have hpt :
      (fun x : ℝ ↦ x ^ 2 * (Set.Ioi L).indicator 1 x) ≤
        fun x : ℝ ↦ 64 * β ^ 2 * Real.exp (-L / (4 * β)) * Real.exp (x / (2 * β)) := by
    intro x
    by_cases hx : L < x
    · simp only [Set.indicator_of_mem (s := Set.Ioi L) hx, Pi.one_apply, mul_one]
      have hx0 : 0 < x := hL.trans hx
      have ht0 : 0 ≤ x / (8 * β) := by positivity
      have hlin : x / (8 * β) ≤ Real.exp (x / (8 * β)) := by
        linarith [Real.add_one_le_exp (x / (8 * β))]
      have hsq1 : (x / (8 * β)) ^ 2 ≤ (Real.exp (x / (8 * β))) ^ 2 :=
        pow_le_pow_left₀ ht0 hlin 2
      have hsq2 : x ^ 2 ≤ 64 * β ^ 2 * Real.exp (x / (4 * β)) := by
        have h64 : (x / (8 * β)) ^ 2 = x ^ 2 / (64 * β ^ 2) := by ring
        have hexp_dbl : (Real.exp (x / (8 * β))) ^ 2 = Real.exp (x / (4 * β)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        rw [h64, hexp_dbl, div_le_iff₀ (by positivity)] at hsq1
        linarith
      have htail1 : 1 ≤ Real.exp ((x - L) / (4 * β)) :=
        Real.one_le_exp (div_nonneg (sub_nonneg.mpr hx.le) (by positivity))
      have hexp_split :
          Real.exp (-L / (4 * β)) * Real.exp (x / (2 * β)) =
            Real.exp (x / (4 * β)) * Real.exp ((x - L) / (4 * β)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hβ.ne']
        ring
      rw [mul_assoc, hexp_split]
      have hpos_exp : 0 ≤ Real.exp (x / (4 * β)) := Real.exp_nonneg _
      nlinarith
    · simp only [Set.indicator_of_notMem (s := Set.Ioi L) hx, mul_zero]
      positivity
  calc ∫ x : ℝ, x ^ 2 * (Set.Ioi L).indicator 1 x ∂expMixMeasure α β
      ≤ ∫ x : ℝ, 64 * β ^ 2 * Real.exp (-L / (4 * β)) * Real.exp (x / (2 * β))
          ∂expMixMeasure α β :=
        integral_mono hint_tail (hexp_half.1.const_mul _) hpt
    _ = 64 * β ^ 2 * Real.exp (-L / (4 * β)) *
          ∫ x : ℝ, Real.exp (x / (2 * β)) ∂expMixMeasure α β :=
        integral_const_mul _ _
    _ ≤ 64 * β ^ 2 * Real.exp (-L / (4 * β)) * 2 :=
        mul_le_mul_of_nonneg_left hexp_half.2 (by positivity)
    _ = 128 * β ^ 2 * Real.exp (-L / (4 * β)) := by ring

private lemma mgf_trunc_sq_centered_le {α β L : ℝ} (hα : 1 < α) (hβ : 0 < β) (hL : 2 * β ≤ L)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : HasLaw X (expMixMeasure α β) P) :
    let mL : ℝ := ∫ x : ℝ, x ^ 2 * (Set.Iic L).indicator 1 x ∂expMixMeasure α β
    let Z : Ω → ℝ := fun ω ↦ (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) - mL
    (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Z ω)) P) ∧
      (∀ t : ℝ, |t| ≤ (4 * β * L)⁻¹ →
        mgf Z P t ≤ Real.exp (600000 * β ^ 4 * t ^ 2)) := by
  dsimp only
  set mL : ℝ := ∫ x : ℝ, x ^ 2 * (Set.Iic L).indicator 1 x ∂expMixMeasure α β
  set Z : Ω → ℝ := fun ω ↦ (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) - mL
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hmeas_trunc : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x) :=
    (measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Iic)
  have hint_sq_mix : Integrable (fun x : ℝ ↦ x ^ 2) (expMixMeasure α β) := by
    have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α β z :=
      fun z _ ↦ expMixRates_pos (by linarith) hβ z
    rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
    intro z _
    exact TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 2
  have hint_trunc_mix :
      Integrable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x) (expMixMeasure α β) := by
    refine hint_sq_mix.mono' hmeas_trunc.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
    by_cases hx : x ≤ L
    · simp [hx]
    · simp [hx, sq_nonneg x]
  have hmL_nonneg : 0 ≤ mL := integral_nonneg fun x ↦ by
    by_cases hx : x ≤ L <;> simp [hx, sq_nonneg x]
  have hmL_le : mL ≤ 2 * β ^ 2 := by
    have hmL_le_sq : mL ≤ ∫ x : ℝ, x ^ 2 ∂expMixMeasure α β := by
      refine integral_mono hint_trunc_mix hint_sq_mix fun x ↦ ?_
      by_cases hx : x ≤ L
      · simp [hx]
      · simp [hx, sq_nonneg x]
    rw [integral_sq_expMixMeasure (by linarith) hβ] at hmL_le_sq
    have hα_inv : α⁻¹ ^ 2 ≤ 1 := by
      have h1 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
      have h2 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.le
      nlinarith
    nlinarith [sq_nonneg β]
  have hae_X_pos : ∀ᵐ ω ∂P, 0 < X ω := by
    have h_ae : ∀ᵐ x ∂P.map X, 0 < x := by
      rw [hX.map_eq]
      exact ae_pos_expMixMeasure α β
    exact ae_of_ae_map hX.aemeasurable h_ae
  have hY_bdd : ∀ᵐ ω ∂P, 0 ≤ (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) ∧
      (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) ≤ L ^ 2 := by
    filter_upwards [hae_X_pos] with ω hx_pos
    by_cases hx : X ω ≤ L
    · simp only [Set.indicator_of_mem (s := Set.Iic L) hx, Pi.one_apply, mul_one]
      exact ⟨sq_nonneg _, pow_le_pow_left₀ hx_pos.le hx 2⟩
    · simp only [Set.indicator_of_notMem (s := Set.Iic L) hx, mul_zero]
      exact ⟨le_rfl, sq_nonneg L⟩
  have hZ_bdd : ∀ᵐ ω ∂P, |Z ω| ≤ L ^ 2 + 2 * β ^ 2 := by
    filter_upwards [hY_bdd] with ω h1
    dsimp [Z]
    rw [abs_le]
    constructor <;> linarith
  have hZ_meas : AEStronglyMeasurable Z P :=
    ((hmeas_trunc.comp_aemeasurable hX.aemeasurable).sub aemeasurable_const).aestronglyMeasurable
  have hint_exp : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Z ω)) P := by
    intro t
    refine Integrable.of_bound
      ((Real.measurable_exp.comp_aemeasurable
        (aemeasurable_const.mul hZ_meas.aemeasurable)).aestronglyMeasurable)
      (Real.exp (|t| * (L ^ 2 + 2 * β ^ 2))) ?_
    filter_upwards [hZ_bdd] with ω hbdd
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * Z ω ≤ |t * Z ω| := le_abs_self _
      _ = |t| * |Z ω| := abs_mul t (Z ω)
      _ ≤ |t| * (L ^ 2 + 2 * β ^ 2) := mul_le_mul_of_nonneg_left hbdd (abs_nonneg t)
  refine ⟨hint_exp, fun t ht ↦ ?_⟩
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZ_meas (L ^ 2 + 2 * β ^ 2)
      (hZ_bdd.mono fun ω hbdd ↦ by rw [Real.norm_eq_abs]; exact hbdd)
  have hZ_mean : ∫ ω : Ω, Z ω ∂P = 0 := by
    dsimp [Z]
    have hY_int :
        Integrable (fun ω ↦ (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω)) P :=
      hX.integrable_comp hint_trunc_mix
    rw [integral_sub hY_int (integrable_const mL), integral_const, probReal_univ, one_smul,
      ← Function.comp_def (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x),
      hX.integral_comp hint_trunc_mix.aestronglyMeasurable, sub_self]
  have hexp_half := integral_exp_half_div_expMixMeasure_le hα hβ
  have hint_exp_X : Integrable (fun ω ↦ Real.exp (X ω / (2 * β))) P :=
    hX.integrable_comp hexp_half.1
  have h_quad_int4 :
      Integrable (fun ω ↦ (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))) P := by
    refine (hint_exp_X.const_mul (2 * (L ^ 2 + 2 * β ^ 2) ^ 2)).mono'
      ((hZ_meas.aemeasurable.pow_const 2).mul
        (aemeasurable_const.mul
          ((Real.measurable_exp.comp (measurable_id.div_const (4 * β))).comp_aemeasurable
            hX.aemeasurable))).aestronglyMeasurable ?_
    filter_upwards [hae_X_pos, hZ_bdd] with ω hx hbdd
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (mul_pos zero_lt_two (Real.exp_pos _))]
    have hZsq : (Z ω) ^ 2 ≤ (L ^ 2 + 2 * β ^ 2) ^ 2 := by
      calc (Z ω) ^ 2 = |Z ω| ^ 2 := (sq_abs _).symm
        _ ≤ (L ^ 2 + 2 * β ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbdd 2
    have hexp_le : Real.exp (X ω / (4 * β)) ≤ Real.exp (X ω / (2 * β)) :=
      Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith)
    calc (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))
        ≤ (L ^ 2 + 2 * β ^ 2) ^ 2 * (2 * Real.exp (X ω / (2 * β))) :=
          mul_le_mul hZsq (by linarith) (by positivity) (sq_nonneg _)
      _ = 2 * (L ^ 2 + 2 * β ^ 2) ^ 2 * Real.exp (X ω / (2 * β)) := by ring
  have h_quad_bound :
      ∫ ω : Ω, (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))) ∂P ≤ 600000 * β ^ 4 := by
    have hpt_quad :
        ∀ᵐ ω ∂P, (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))) ≤
          300000 * β ^ 4 * Real.exp (X ω / (2 * β)) := by
      filter_upwards [hae_X_pos, hY_bdd] with ω hx hY
      have hY0 := hY.1
      have hY_le_X2 : (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) ≤ (X ω) ^ 2 := by
        by_cases hxL : X ω ≤ L
        · simp [hxL]
        · simp [hxL, sq_nonneg (X ω)]
      have hZ2 : (Z ω) ^ 2 ≤ 2 * (X ω) ^ 4 + 8 * β ^ 4 := by
        dsimp [Z]
        have h1 : ((X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω)) ^ 2 ≤ ((X ω) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hY0 hY_le_X2 2
        nlinarith [sq_nonneg ((X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) + mL)]
      have ht4 : (X ω / (16 * β)) ^ 4 ≤ Real.exp (X ω / (4 * β)) := by
        have hlin : X ω / (16 * β) ≤ Real.exp (X ω / (16 * β)) := by
          linarith [Real.add_one_le_exp (X ω / (16 * β))]
        calc (X ω / (16 * β)) ^ 4
            ≤ (Real.exp (X ω / (16 * β))) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hlin 4
          _ = Real.exp ((4 : ℕ) * (X ω / (16 * β))) := (Real.exp_nat_mul _ 4).symm
          _ = Real.exp (X ω / (4 * β)) := by congr 1; push_cast; ring
      have hX4 : (X ω) ^ 4 ≤ 65536 * β ^ 4 * Real.exp (X ω / (4 * β)) := by
        have hpow : (X ω / (16 * β)) ^ 4 = (X ω) ^ 4 / (65536 * β ^ 4) := by ring
        rw [hpow, div_le_iff₀ (by positivity)] at ht4
        linarith
      have hexp_ge1 : 1 ≤ Real.exp (X ω / (4 * β)) :=
        Real.one_le_exp (by positivity)
      have hZ2_exp : (Z ω) ^ 2 ≤ 150000 * β ^ 4 * Real.exp (X ω / (4 * β)) := by
        nlinarith [pow_pos hβ 4]
      have hexp_sq :
          Real.exp (X ω / (4 * β)) * Real.exp (X ω / (4 * β)) = Real.exp (X ω / (2 * β)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))
          ≤ (150000 * β ^ 4 * Real.exp (X ω / (4 * β))) * (2 * Real.exp (X ω / (4 * β))) :=
            mul_le_mul_of_nonneg_right hZ2_exp (by positivity)
        _ = 300000 * β ^ 4 * (Real.exp (X ω / (4 * β)) * Real.exp (X ω / (4 * β))) := by ring
        _ = 300000 * β ^ 4 * Real.exp (X ω / (2 * β)) := by rw [hexp_sq]
    have hexp_X_int : ∫ ω : Ω, Real.exp (X ω / (2 * β)) ∂P ≤ 2 := by
      rw [← Function.comp_def (fun x : ℝ ↦ Real.exp (x / (2 * β))),
        hX.integral_comp hexp_half.1.aestronglyMeasurable]
      exact hexp_half.2
    calc ∫ ω : Ω, (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))) ∂P
        ≤ ∫ ω : Ω, 300000 * β ^ 4 * Real.exp (X ω / (2 * β)) ∂P :=
          integral_mono_ae h_quad_int4 (hint_exp_X.const_mul _) hpt_quad
      _ = 300000 * β ^ 4 * ∫ ω : Ω, Real.exp (X ω / (2 * β)) ∂P :=
          integral_const_mul _ _
      _ ≤ 300000 * β ^ 4 * 2 :=
          mul_le_mul_of_nonneg_left hexp_X_int (by positivity)
      _ = 600000 * β ^ 4 := by ring
  have hae_point4 :
      ∀ᵐ ω ∂P, Real.exp (t * Z ω) ≤
        1 + t * Z ω + t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))) := by
    filter_upwards [hae_X_pos, hY_bdd] with ω hx hY
    have h1 := exp_le_one_add_sq_exp_max (t * Z ω)
    have hmax_le : max (t * Z ω) 0 ≤ 1 / 4 + X ω / (4 * β) := by
      refine max_le ?_ (by positivity)
      rcases le_or_gt 0 t with ht0 | ht0
      · have ht_le : t ≤ (4 * β * L)⁻¹ := by
          rwa [abs_of_nonneg ht0] at ht
        have hZ_le : Z ω ≤ (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) := by
          dsimp [Z]; linarith
        have hY_le : (X ω) ^ 2 * (Set.Iic L).indicator 1 (X ω) ≤ L * X ω := by
          by_cases hxL : X ω ≤ L
          · simp only [Set.indicator_of_mem (s := Set.Iic L) hxL, Pi.one_apply, mul_one]
            nlinarith
          · simp only [Set.indicator_of_notMem (s := Set.Iic L) hxL, mul_zero]
            exact mul_nonneg hL_pos.le hx.le
        calc t * Z ω ≤ t * (L * X ω) := mul_le_mul_of_nonneg_left (hZ_le.trans hY_le) ht0
          _ ≤ (4 * β * L)⁻¹ * (L * X ω) :=
              mul_le_mul_of_nonneg_right ht_le (mul_nonneg hL_pos.le hx.le)
          _ = X ω / (4 * β) := by field_simp [hβ.ne', hL_pos.ne']
          _ ≤ 1 / 4 + X ω / (4 * β) := by linarith
      · have ht_le : -t ≤ (4 * β * L)⁻¹ := by
          rw [abs_of_neg ht0] at ht
          exact ht
        have hY_nonneg := hY.1
        have hZ_ge : -mL ≤ Z ω := by dsimp [Z]; linarith
        calc t * Z ω = (-t) * (-Z ω) := by ring
          _ ≤ (-t) * mL := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ (4 * β * L)⁻¹ * (2 * β ^ 2) :=
              mul_le_mul ht_le hmL_le hmL_nonneg (by positivity)
          _ = β / (2 * L) := by field_simp [hβ.ne', hL_pos.ne']; ring
          _ ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
          _ ≤ 1 / 4 + X ω / (4 * β) := by
              linarith [div_nonneg hx.le (by positivity : (0 : ℝ) ≤ 4 * β)]
    have hexp_max : Real.exp (max (t * Z ω) 0) ≤ 2 * Real.exp (X ω / (4 * β)) := by
      calc Real.exp (max (t * Z ω) 0)
          ≤ Real.exp (1 / 4 + X ω / (4 * β)) := Real.exp_le_exp.mpr hmax_le
        _ = Real.exp (1 / 4) * Real.exp (X ω / (4 * β)) := Real.exp_add _ _
        _ ≤ 2 * Real.exp (X ω / (4 * β)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            have h4 : (Real.exp (1 / 4)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
              rw [← Real.exp_nat_mul]
              norm_num
              linarith [Real.exp_one_lt_d9]
            exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) zero_le_two (by norm_num)).mp h4
    have hsq_term : (t * Z ω) ^ 2 * Real.exp (max (t * Z ω) 0) ≤
        t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))) := by
      have hnonneg : 0 ≤ (t * Z ω) ^ 2 := sq_nonneg _
      calc (t * Z ω) ^ 2 * Real.exp (max (t * Z ω) 0)
          ≤ (t * Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))) :=
            mul_le_mul_of_nonneg_left hexp_max hnonneg
        _ = t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))) := by ring
    linarith
  have h1_int : Integrable (fun ω : Ω ↦ 1 + t * Z ω) P :=
    (integrable_const (1 : ℝ)).add (hZ_int.const_mul t)
  have hrhs_int :
      Integrable
        (fun ω ↦ 1 + t * Z ω + t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))))) P :=
    h1_int.add (h_quad_int4.const_mul (t ^ 2))
  calc mgf Z P t = ∫ ω : Ω, Real.exp (t * Z ω) ∂P := rfl
    _ ≤ ∫ ω : Ω, (1 + t * Z ω + t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))))) ∂P :=
        integral_mono_ae (hint_exp t) hrhs_int hae_point4
    _ = (∫ ω : Ω, (1 + t * Z ω) ∂P) +
          ∫ ω : Ω, t ^ 2 * ((Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β)))) ∂P :=
        integral_add h1_int (h_quad_int4.const_mul (t ^ 2))
    _ = 1 + t * (∫ ω : Ω, Z ω ∂P) +
          t ^ 2 * (∫ ω : Ω, (Z ω) ^ 2 * (2 * Real.exp (X ω / (4 * β))) ∂P) := by
        rw [integral_add (integrable_const (1 : ℝ)) (hZ_int.const_mul t),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ 1 + 600000 * β ^ 4 * t ^ 2 := by
        rw [hZ_mean, mul_zero, add_zero]
        nlinarith [sq_nonneg t]
    _ ≤ Real.exp (600000 * β ^ 4 * t ^ 2) := by
        linarith [Real.add_one_le_exp (600000 * β ^ 4 * t ^ 2)]

private lemma measureReal_abs_sum_ge_le_of_mgf_bound {n : ℕ} {V₀ B₀ u : ℝ}
    (hV₀ : 0 < V₀) (hB₀ : 0 < B₀) (hu : 0 < u)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hmeas : ∀ i : Fin n, AEMeasurable (Z i) P)
    (hint_exp : ∀ i : Fin n, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Z i ω)) P)
    (hmgf : ∀ i : Fin n, ∀ t : ℝ, |t| ≤ B₀⁻¹ → mgf (Z i) P t ≤ Real.exp (V₀ * t ^ 2)) :
    P.real {ω | u ≤ |∑ i : Fin n, Z i ω|} ≤
      2 * Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) := by
  have hone_sided :
      ∀ W : Fin n → Ω → ℝ, iIndepFun W P → (∀ i, AEMeasurable (W i) P) →
        (∀ i t, Integrable (fun ω ↦ Real.exp (t * W i ω)) P) →
        (∀ i t, |t| ≤ B₀⁻¹ → mgf (W i) P t ≤ Real.exp (V₀ * t ^ 2)) →
        P.real {ω | u ≤ ∑ i : Fin n, W i ω} ≤
          Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) := by
    intro W hW_ind hW_meas hW_int hW_mgf
    set V : ℝ := (n : ℝ) * V₀
    set D : ℝ := V + B₀ * u
    have hV : 0 ≤ V := by positivity
    have hD : 0 < D := by dsimp [D]; positivity
    set θ : ℝ := u / (2 * D)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_le : |θ| ≤ B₀⁻¹ := by
      rw [abs_of_pos hθ_pos]
      calc θ ≤ (2 * B₀)⁻¹ := by
            dsimp [θ]
            rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            dsimp [D]
            nlinarith [hV, mul_pos hB₀ hu]
        _ ≤ B₀⁻¹ := by
            rw [← one_div, ← one_div, div_le_div_iff₀ (by positivity) hB₀]
            linarith
    have hsum_int : Integrable (fun ω ↦ Real.exp (θ * ∑ i : Fin n, W i ω)) P :=
      ProbabilityTheory.iIndepFun.integrable_exp_mul_sum_of_aemeasurable hW_ind (s := Finset.univ)
        (fun i _ ↦ hW_meas i) (fun i _ ↦ hW_int i θ)
    have hsum_mgf : mgf (fun ω ↦ ∑ i : Fin n, W i ω) P θ ≤ Real.exp (V * θ ^ 2) := by
      rw [ProbabilityTheory.iIndepFun.mgf_sum_of_aemeasurable hW_ind (fun i _ ↦ hW_meas i)]
      calc ∏ i : Fin n, mgf (W i) P θ
          ≤ ∏ _i : Fin n, Real.exp (V₀ * θ ^ 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ hW_mgf i θ hθ_le)
        _ = Real.exp (V * θ ^ 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1
            dsimp [V]
            ring
    have hexp_alg : -θ * u + V * θ ^ 2 ≤ -u ^ 2 / (4 * D) := by
      dsimp [θ, D, V]
      field_simp [hD.ne']
      nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (mul_nonneg hB₀.le hu.le)]
    calc P.real {ω | u ≤ ∑ i : Fin n, W i ω}
        ≤ Real.exp (-θ * u) * mgf (fun ω ↦ ∑ i : Fin n, W i ω) P θ :=
          measure_ge_le_exp_mul_mgf u hθ_pos.le hsum_int
      _ ≤ Real.exp (-θ * u) * Real.exp (V * θ ^ 2) := by gcongr
      _ = Real.exp (-θ * u + V * θ ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-u ^ 2 / (4 * D)) := Real.exp_le_exp.mpr hexp_alg
  have hup := hone_sided Z hindep hmeas hint_exp hmgf
  have hneg_ind : iIndepFun (fun i ω ↦ -Z i ω) P :=
    hindep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hneg_meas : ∀ i : Fin n, AEMeasurable (fun ω ↦ -Z i ω) P :=
    fun i ↦ (hmeas i).neg
  have hneg_int : ∀ i : Fin n, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * -Z i ω)) P := by
    intro i t
    have hfn : (fun ω ↦ Real.exp (t * -Z i ω)) = fun ω ↦ Real.exp ((-t) * Z i ω) := by
      ext ω; congr 1; ring
    rw [hfn]
    exact hint_exp i (-t)
  have hneg_mgf : ∀ i : Fin n, ∀ t : ℝ, |t| ≤ B₀⁻¹ →
      mgf (fun ω ↦ -Z i ω) P t ≤ Real.exp (V₀ * t ^ 2) := by
    intro i t ht
    have hfn : (fun ω ↦ -Z i ω) = -(Z i) := rfl
    rw [hfn, mgf_neg]
    calc mgf (Z i) P (-t) ≤ Real.exp (V₀ * (-t) ^ 2) := hmgf i (-t) (by simpa using ht)
      _ = Real.exp (V₀ * t ^ 2) := by ring_nf
  have hlow_raw := hone_sided (fun i ω ↦ -Z i ω) hneg_ind hneg_meas hneg_int hneg_mgf
  have hlow : P.real {ω | u ≤ -∑ i : Fin n, Z i ω} ≤
      Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) := by
    have hset : {ω | u ≤ -∑ i : Fin n, Z i ω} = {ω | u ≤ ∑ i : Fin n, -Z i ω} := by
      ext ω; simp [Finset.sum_neg_distrib]
    rwa [hset]
  have hsub :
      {ω | u ≤ |∑ i : Fin n, Z i ω|} ⊆
        {ω | u ≤ ∑ i : Fin n, Z i ω} ∪ {ω | u ≤ -∑ i : Fin n, Z i ω} := by
    intro ω hω
    rcases le_or_gt 0 (∑ i : Fin n, Z i ω) with hs | hs
    · exact Or.inl (by simpa [abs_of_nonneg hs] using hω)
    · exact Or.inr (by simpa [abs_of_neg hs] using hω)
  calc P.real {ω | u ≤ |∑ i : Fin n, Z i ω|}
      ≤ P.real ({ω | u ≤ ∑ i : Fin n, Z i ω} ∪ {ω | u ≤ -∑ i : Fin n, Z i ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | u ≤ ∑ i : Fin n, Z i ω} + P.real {ω | u ≤ -∑ i : Fin n, Z i ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) +
          Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) :=
        add_le_add hup hlow
    _ = 2 * Real.exp (-u ^ 2 / (4 * ((n : ℝ) * V₀ + B₀ * u))) := by ring

private lemma truncLevel_properties {n : ℕ} (hn : 1 ≤ n) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 1 / 2 < δ) :
    let L : ℝ := if Real.log n ≤ 2 * δ then β * (4 * δ + 2) else β * (2 * Real.log n + 2)
    let w : ℝ := 8192 * β ^ 2 * (Real.sqrt (δ / n) + δ ^ 2 / n)
    2 * β ≤ L ∧
      (n : ℝ) * Real.exp (-L / β) ≤ (1 / 2 : ℝ) * Real.exp (-δ) ∧
      128 * β ^ 2 * Real.exp (-L / (4 * β)) ≤ w ∧
      2 * Real.exp (-((n : ℝ) * w) ^ 2 /
        (4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w)))) ≤
        (1 / 2 : ℝ) * Real.exp (-δ) := by
  dsimp only
  set L : ℝ := if Real.log n ≤ 2 * δ then β * (4 * δ + 2) else β * (2 * Real.log n + 2)
  set w : ℝ := 8192 * β ^ 2 * (Real.sqrt (δ / n) + δ ^ 2 / n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  have hw_pos : 0 < w := by dsimp [w]; positivity
  have hL_ge_2β : 2 * β ≤ L := by
    dsimp [L]
    split_ifs with hreg
    · nlinarith
    · have hlogn_pos : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      nlinarith
  have hL_tail_exp : (n : ℝ) * Real.exp (-L / β) ≤ (1 / 2 : ℝ) * Real.exp (-δ) := by
    have hlog_bound : Real.log n + Real.log 2 + δ ≤ L / β := by
      dsimp [L]
      split_ifs with hreg
      · have : β * (4 * δ + 2) / β = 4 * δ + 2 := by field_simp [hβ.ne']
        rw [this]
        linarith
      · push Not at hreg
        have : β * (2 * Real.log n + 2) / β = 2 * Real.log n + 2 := by field_simp [hβ.ne']
        rw [this]
        linarith
    calc (n : ℝ) * Real.exp (-L / β)
        = Real.exp (Real.log n) * Real.exp (-L / β) := by rw [Real.exp_log hn_pos]
      _ = Real.exp (Real.log n - L / β) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-Real.log 2 - δ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-Real.log 2) * Real.exp (-δ) := by
          rw [sub_eq_add_neg, Real.exp_add]
      _ = (1 / 2 : ℝ) * Real.exp (-δ) := by
          rw [Real.exp_neg, Real.exp_log zero_lt_two]; ring
  have hbias_le : 128 * β ^ 2 * Real.exp (-L / (4 * β)) ≤ w := by
    dsimp [L]
    split_ifs with hreg
    · have hexp_n : (n : ℝ) ≤ Real.exp (2 * δ) := by
        rw [← Real.log_le_iff_le_exp hn_pos]
        exact hreg
      have hsqrt_ge : (1 / 2 : ℝ) * Real.exp (-δ) ≤ Real.sqrt (δ / n) := by
        have h1 : ((1 / 2 : ℝ) * Real.exp (-δ)) ^ 2 ≤ δ / n := by
          rw [le_div_iff₀ hn_pos]
          have hexp_sq : (Real.exp (-δ)) ^ 2 * Real.exp (2 * δ) = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            have : -δ + -δ + 2 * δ = 0 := by ring
            rw [this, Real.exp_zero]
          calc ((1 / 2 : ℝ) * Real.exp (-δ)) ^ 2 * (n : ℝ)
              ≤ (1 / 4 : ℝ) * ((Real.exp (-δ)) ^ 2 * Real.exp (2 * δ)) := by
                nlinarith [sq_nonneg (Real.exp (-δ))]
            _ = 1 / 4 := by rw [hexp_sq]; ring
            _ ≤ δ := by linarith
        calc (1 / 2 : ℝ) * Real.exp (-δ)
            = Real.sqrt (((1 / 2 : ℝ) * Real.exp (-δ)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (δ / n) := Real.sqrt_le_sqrt h1
      have hexpL : Real.exp (-(β * (4 * δ + 2)) / (4 * β)) ≤ Real.exp (-δ) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
      calc 128 * β ^ 2 * Real.exp (-(β * (4 * δ + 2)) / (4 * β))
          ≤ 128 * β ^ 2 * Real.exp (-δ) := mul_le_mul_of_nonneg_left hexpL (by positivity)
        _ = (128 * β ^ 2) * (2 * ((1 / 2 : ℝ) * Real.exp (-δ))) := by ring
        _ ≤ (128 * β ^ 2) * (2 * Real.sqrt (δ / n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_ge zero_le_two)
              (by positivity)
        _ = (256 * β ^ 2) * Real.sqrt (δ / n) := by ring
        _ ≤ (8192 * β ^ 2) * Real.sqrt (δ / n) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)
        _ ≤ w := by dsimp [w]; nlinarith [div_nonneg (sq_nonneg δ) hn_pos.le]
    · push Not at hreg
      have hexpL : Real.exp (-(β * (2 * Real.log n + 2)) / (4 * β)) ≤
          Real.sqrt 2 * Real.sqrt (δ / n) := by
        have h1 : Real.exp (-(β * (2 * Real.log n + 2)) / (4 * β)) ≤
            Real.exp (-(1 / 2 : ℝ) * Real.log n) := by
          refine Real.exp_le_exp.mpr ?_
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have h2 : (Real.exp (-(1 / 2 : ℝ) * Real.log n)) ^ 2 ≤ 2 * (δ / n) := by
          rw [← Real.exp_nat_mul]
          have hexp_log : Real.exp ((2 : ℕ) * (-(1 / 2 : ℝ) * Real.log n)) = (n : ℝ)⁻¹ := by
            have : (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log n) = -Real.log n := by push_cast; ring
            rw [this, Real.exp_neg, Real.exp_log hn_pos]
          rw [hexp_log, inv_eq_one_div, mul_div_assoc', div_le_div_iff₀ hn_pos hn_pos]
          nlinarith
        calc Real.exp (-(β * (2 * Real.log n + 2)) / (4 * β))
            ≤ Real.exp (-(1 / 2 : ℝ) * Real.log n) := h1
          _ = Real.sqrt ((Real.exp (-(1 / 2 : ℝ) * Real.log n)) ^ 2) :=
              (Real.sqrt_sq (Real.exp_nonneg _)).symm
          _ ≤ Real.sqrt (2 * (δ / n)) := Real.sqrt_le_sqrt h2
          _ = Real.sqrt 2 * Real.sqrt (δ / n) := Real.sqrt_mul zero_le_two _
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
      have hsq_nonneg : 0 ≤ Real.sqrt (δ / n) := Real.sqrt_nonneg _
      calc 128 * β ^ 2 * Real.exp (-(β * (2 * Real.log n + 2)) / (4 * β))
          ≤ 128 * β ^ 2 * (Real.sqrt 2 * Real.sqrt (δ / n)) :=
            mul_le_mul_of_nonneg_left hexpL (by positivity)
        _ ≤ 128 * β ^ 2 * (2 * Real.sqrt (δ / n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt2 hsq_nonneg)
              (by positivity)
        _ = (256 * β ^ 2) * Real.sqrt (δ / n) := by ring
        _ ≤ (8192 * β ^ 2) * Real.sqrt (δ / n) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hsq_nonneg
        _ ≤ w := by dsimp [w]; nlinarith [div_nonneg (sq_nonneg δ) hn_pos.le]
  have hexp_chernoff :
      2 * Real.exp (-((n : ℝ) * w) ^ 2 /
        (4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w)))) ≤
        (1 / 2 : ℝ) * Real.exp (-δ) := by
    have hnw_eq : (n : ℝ) * w = 8192 * β ^ 2 * ((n : ℝ) * Real.sqrt (δ / n) + δ ^ 2) := by
      dsimp [w]
      field_simp [hn_pos.ne']
    have hpart1 :
        (δ + 2) * (4 * ((n : ℝ) * (600000 * β ^ 4))) ≤ (1 / 2 : ℝ) * ((n : ℝ) * w) ^ 2 := by
      have hsq_w : (n : ℝ) * (8192 ^ 2 * β ^ 4 * δ) ≤ ((n : ℝ) * w) ^ 2 := by
        have h1 : 8192 * β ^ 2 * Real.sqrt (δ / n) ≤ w := by
          dsimp [w]
          nlinarith [sq_nonneg β, div_nonneg (sq_nonneg δ) hn_pos.le]
        have h2 : (8192 * β ^ 2 * Real.sqrt (δ / n)) ^ 2 ≤ w ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have hsqrt_sq : (Real.sqrt (δ / n)) ^ 2 = δ / n :=
          Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le)
        calc (n : ℝ) * (8192 ^ 2 * β ^ 4 * δ)
            = (n : ℝ) ^ 2 * (8192 ^ 2 * β ^ 4 * (δ / n)) := by
              field_simp [hn_pos.ne']
          _ = (n : ℝ) ^ 2 * (8192 * β ^ 2 * Real.sqrt (δ / n)) ^ 2 := by
              rw [mul_pow, mul_pow, hsqrt_sq]
              ring
          _ ≤ (n : ℝ) ^ 2 * w ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ))
          _ = ((n : ℝ) * w) ^ 2 := by ring
      have hcoeff : (δ + 2) * (4 * 600000) ≤ (1 / 2 : ℝ) * (8192 ^ 2 * δ) := by
        norm_num
        linarith
      calc (δ + 2) * (4 * ((n : ℝ) * (600000 * β ^ 4)))
          = ((n : ℝ) * β ^ 4) * ((δ + 2) * (4 * 600000)) := by ring
        _ ≤ ((n : ℝ) * β ^ 4) * ((1 / 2 : ℝ) * (8192 ^ 2 * δ)) :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = (1 / 2 : ℝ) * ((n : ℝ) * (8192 ^ 2 * β ^ 4 * δ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * w) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_w (by positivity)
    have hL_bound : 16 * (δ + 2) * β * L ≤ (1 / 2 : ℝ) * ((n : ℝ) * w) := by
      dsimp [L]
      split_ifs with hreg
      · have hδ_poly : 16 * ((δ + 2) * (4 * δ + 2)) ≤ (1 / 2 : ℝ) * 8192 * δ ^ 2 := by nlinarith
        have hsum_ge : δ ^ 2 ≤ (n : ℝ) * Real.sqrt (δ / n) + δ ^ 2 := by
          linarith [mul_nonneg hn_pos.le (Real.sqrt_nonneg (δ / n))]
        calc 16 * (δ + 2) * β * (β * (4 * δ + 2))
            = β ^ 2 * (16 * ((δ + 2) * (4 * δ + 2))) := by ring
          _ ≤ β ^ 2 * ((1 / 2 : ℝ) * 8192 * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hδ_poly (sq_nonneg β)
          _ ≤ β ^ 2 * ((1 / 2 : ℝ) * 8192 * ((n : ℝ) * Real.sqrt (δ / n) + δ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_ge (by positivity)) (sq_nonneg β)
          _ = (1 / 2 : ℝ) * ((n : ℝ) * w) := by rw [hnw_eq]; ring
      · push Not at hreg
        have hlogn_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h4 : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))]
          rw [Real.log_rpow hn_pos] at h4
          linarith
        have hsqrt_δ : Real.sqrt δ ≤ Real.sqrt (Real.log n) :=
          Real.sqrt_le_sqrt (by linarith)
        have hlogn_32 : Real.sqrt (Real.log n) * Real.log n ≤ 8 * Real.sqrt n := by
          have h1 : Real.sqrt (Real.log n) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
            calc Real.sqrt (Real.log n)
                ≤ Real.sqrt (4 * (n : ℝ) ^ (1 / 4 : ℝ)) := Real.sqrt_le_sqrt hlogn_le
              _ = Real.sqrt 4 * Real.sqrt ((n : ℝ) ^ (1 / 4 : ℝ)) :=
                  Real.sqrt_mul (by norm_num) _
              _ = 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
                  have h4 : Real.sqrt 4 = 2 := by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                  rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
                  norm_num
          have hrpow : (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n := by
            rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
          calc Real.sqrt (Real.log n) * Real.log n
              ≤ (2 * (n : ℝ) ^ (1 / 8 : ℝ)) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul h1 hlogn_le (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
            _ = 8 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
            _ ≤ 8 * Real.sqrt n := by linarith
        have hδ_logn : δ * Real.log n ≤ 8 * (n : ℝ) * Real.sqrt (δ / n) := by
          have hδ_sq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt (by linarith)).symm
          have hsqrt_prod : (n : ℝ) * Real.sqrt (δ / n) = Real.sqrt δ * Real.sqrt n := by
            rw [Real.sqrt_div (by linarith)]
            have hnsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            calc (n : ℝ) * (Real.sqrt δ / Real.sqrt n)
                = (Real.sqrt n * Real.sqrt n) * (Real.sqrt δ / Real.sqrt n) := by rw [hnsq]
              _ = Real.sqrt δ * Real.sqrt n := by
                  field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          calc δ * Real.log n
              = Real.sqrt δ * (Real.sqrt δ * Real.log n) := by
                conv_lhs => rw [hδ_sq]
                ring
            _ ≤ Real.sqrt δ * (Real.sqrt (Real.log n) * Real.log n) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hsqrt_δ (Real.log_nonneg (by exact_mod_cast hn)))
                  (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt δ * (8 * Real.sqrt n) :=
                mul_le_mul_of_nonneg_left hlogn_32 (Real.sqrt_nonneg _)
            _ = 8 * (Real.sqrt δ * Real.sqrt n) := by ring
            _ = 8 * (n : ℝ) * Real.sqrt (δ / n) := by rw [← hsqrt_prod]; ring
        have hlogn_ge : 1 ≤ Real.log n := by linarith
        have hpoly : 16 * ((δ + 2) * (2 * Real.log n + 2)) ≤ 320 * (δ * Real.log n) := by nlinarith
        have hsum_ge :
            320 * (δ * Real.log n) ≤
              (1 / 2 : ℝ) * 8192 * ((n : ℝ) * Real.sqrt (δ / n) + δ ^ 2) := by
          linarith [sq_nonneg δ]
        calc 16 * (δ + 2) * β * (β * (2 * Real.log n + 2))
            = β ^ 2 * (16 * ((δ + 2) * (2 * Real.log n + 2))) := by ring
          _ ≤ β ^ 2 * (320 * (δ * Real.log n)) :=
              mul_le_mul_of_nonneg_left hpoly (sq_nonneg β)
          _ ≤ β ^ 2 * ((1 / 2 : ℝ) * 8192 * ((n : ℝ) * Real.sqrt (δ / n) + δ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg β)
          _ = (1 / 2 : ℝ) * ((n : ℝ) * w) := by rw [hnw_eq]; ring
    have hpart2 :
        (δ + 2) * (4 * ((4 * β * L) * ((n : ℝ) * w))) ≤ (1 / 2 : ℝ) * ((n : ℝ) * w) ^ 2 := by
      calc (δ + 2) * (4 * ((4 * β * L) * ((n : ℝ) * w)))
          = (16 * (δ + 2) * β * L) * ((n : ℝ) * w) := by ring
        _ ≤ ((1 / 2 : ℝ) * ((n : ℝ) * w)) * ((n : ℝ) * w) :=
            mul_le_mul_of_nonneg_right hL_bound (by positivity)
        _ = (1 / 2 : ℝ) * ((n : ℝ) * w) ^ 2 := by ring
    have hquad_ge :
        (δ + 2) * (4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w))) ≤
          ((n : ℝ) * w) ^ 2 := by
      linarith
    have hden_pos :
        0 < 4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w)) := by
      positivity
    have hexp_le :
        -((n : ℝ) * w) ^ 2 /
          (4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w))) ≤ -(δ + 2) := by
      rw [div_le_iff₀ hden_pos]
      linarith
    have hexp2 : (2 : ℝ) * Real.exp (-2) ≤ 1 / 2 := by
      have h1 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
      have h2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [show (-2 : ℝ) = -(((2 : ℕ) : ℝ) * 1) by norm_num, Real.exp_neg, Real.exp_nat_mul]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    calc 2 * Real.exp (-((n : ℝ) * w) ^ 2 /
            (4 * ((n : ℝ) * (600000 * β ^ 4) + (4 * β * L) * ((n : ℝ) * w))))
        ≤ 2 * Real.exp (-(δ + 2)) := by gcongr
      _ = (2 * Real.exp (-2)) * Real.exp (-δ) := by
          rw [show -(δ + 2) = -2 + -δ by ring, Real.exp_add]
          ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-δ) :=
          mul_le_mul_of_nonneg_right hexp2 (Real.exp_nonneg _)
  exact ⟨hL_ge_2β, hL_tail_exp, hbias_le, hexp_chernoff⟩

/-! ### Repaired Second-Moment Concentration Inequality -/

/-- Universal constant $C_{\mathrm{mom}} = 16384$ in the repaired second-moment concentration
inequality `lem_moment_concentration`. -/
def cMom : ℝ := 16384

/-- Definitional expansion of `cMom`. -/
lemma cMom_def : cMom = 16384 := by rw [cMom]

/-- **Repaired second-moment concentration inequality**:
for $n \ge 1$, $\beta > 0$, $\alpha > 1$, $\delta > 0$, and an i.i.d. sample
$(X_1, \dots, X_n) \sim P_\beta^{\otimes n}$,
$$P\!\left(\left|\frac{1}{n}\sum_{i=1}^n X_i^2 - \int x^2 \, dP_\beta(x)\right| >
  C_{\mathrm{mom}} \beta^2 \max\{1, \alpha^{-2}\} \left(\sqrt{\frac{\delta}{n}} +
  \frac{\delta^2}{n}\right)\right) \le 2 e^{-\delta}.$$ -/
theorem lem_moment_concentration {n : ℕ} (hn : 1 ≤ n) {β α δ : ℝ}
    (hβ : 0 < β) (hα : 1 < α) (hδ : 0 < δ)
    {Ω : Type*} [MeasurableSpace Ω] {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsExpMixSample α β n X P) :
    P.real {ω | cMom * β ^ 2 * max 1 (α⁻¹ ^ 2) * (Real.sqrt (δ / n) + δ ^ 2 / n) <
        |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - ∫ x, x ^ 2 ∂expMixMeasure α β|} ≤
      2 * Real.exp (-δ) := by
  have hmax_eq : max 1 (α⁻¹ ^ 2) = 1 := by
    refine max_eq_left ?_
    have h1 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα.le
    nlinarith
  rw [hmax_eq, mul_one, cMom_def]
  set u : ℝ := 16384 * β ^ 2 * (Real.sqrt (δ / n) + δ ^ 2 / n)
  rcases le_or_gt δ (Real.log 2) with hδ_small | hδ_large
  · have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-δ) := by
      have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log zero_lt_two] at h1
      linarith
    have hprob_le : P.real {ω | u < |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) -
        ∫ x, x ^ 2 ∂expMixMeasure α β|} ≤ 1 := by
      rw [← probReal_univ (μ := P)]
      exact measureReal_mono (Set.subset_univ _)
    linarith
  · have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
      rw [← Real.exp_lt_exp]
      have h4 : (Real.exp (1 / 2)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      rw [Real.exp_log zero_lt_two]
      nlinarith [Real.exp_pos (1 / 2)]
    have hδ_gt : (1 / 2 : ℝ) < δ := hlog2_gt.trans hδ_large
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu_half : u / 2 = 8192 * β ^ 2 * (Real.sqrt (δ / n) + δ ^ 2 / n) := by
      dsimp [u]; ring
    set L : ℝ := if Real.log n ≤ 2 * δ then β * (4 * δ + 2) else β * (2 * Real.log n + 2)
    obtain ⟨hL_ge_2β, hL_tail_exp, htrunc_aux, hexp_chernoff⟩ :=
      truncLevel_properties hn hβ hδ_gt
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge_2β
    have htail_sq := tail_sq_integral_expMixMeasure_le hα hβ hL_pos
    have hbias_le :
        ∫ x : ℝ, x ^ 2 * (Set.Ioi L).indicator 1 x ∂expMixMeasure α β ≤ u / 2 := by
      rw [hu_half]
      exact htail_sq.2.trans htrunc_aux
    set mL : ℝ := ∫ x : ℝ, x ^ 2 * (Set.Iic L).indicator 1 x ∂expMixMeasure α β
    set bL : ℝ := ∫ x : ℝ, x ^ 2 * (Set.Ioi L).indicator 1 x ∂expMixMeasure α β
    have hm₂_split : ∫ x : ℝ, x ^ 2 ∂expMixMeasure α β = mL + bL := by
      have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (expMixMeasure α β) := by
        have hr : ∀ z, 0 < balancedSimplex.weights z → 0 < expMixRates α β z :=
          fun z _ ↦ expMixRates_pos (by linarith) hβ z
        rw [expMixMeasure_def, TauCeti.Probability.integrable_hyperexponentialMeasure_iff hr]
        intro z _
        exact TauCeti.Probability.integrable_pow_expMeasure (hr z (by simp)) 2
      have hmeas_iic : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x) :=
        (measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Iic)
      have hmeas_ioi : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Ioi L).indicator 1 x) :=
        (measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Ioi)
      have hint_iic :
          Integrable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x) (expMixMeasure α β) := by
        refine hint_sq.mono' hmeas_iic.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
        by_cases hx : x ≤ L <;> simp [hx, sq_nonneg x]
      have hint_ioi :
          Integrable (fun x : ℝ ↦ x ^ 2 * (Set.Ioi L).indicator 1 x) (expMixMeasure α β) := by
        refine hint_sq.mono' hmeas_ioi.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x)]
        by_cases hx : L < x <;> simp [hx, sq_nonneg x]
      have hfn :
          (fun x : ℝ ↦ x ^ 2) =
            fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x +
              x ^ 2 * (Set.Ioi L).indicator 1 x := by
        ext x
        by_cases hx : x ≤ L
        · have hx' : ¬ L < x := not_lt.mpr hx
          simp [hx, hx']
        · have hx' : L < x := lt_of_not_ge hx
          simp [hx, hx']
      rw [hfn, integral_add hint_iic hint_ioi]
    set Z : Fin n → Ω → ℝ :=
      fun i ω ↦ (X i ω) ^ 2 * (Set.Iic L).indicator 1 (X i ω) - mL
    have hZ_indep : iIndepFun Z P := by
      have hmeas_g : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x - mL) :=
        ((measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Iic)).sub
          measurable_const
      exact hsamp.indep.comp (fun _ x ↦ x ^ 2 * (Set.Iic L).indicator 1 x - mL)
        (fun _ ↦ hmeas_g)
    have hZ_meas : ∀ i : Fin n, AEMeasurable (Z i) P := by
      intro i
      have hmeas_g : Measurable (fun x : ℝ ↦ x ^ 2 * (Set.Iic L).indicator 1 x - mL) :=
        ((measurable_id.pow_const 2).mul (measurable_const.indicator measurableSet_Iic)).sub
          measurable_const
      exact hmeas_g.comp_aemeasurable (hsamp.hasLaw i).aemeasurable
    have hmgf_all :
        ∀ i : Fin n, (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Z i ω)) P) ∧
          (∀ t : ℝ, |t| ≤ (4 * β * L)⁻¹ → mgf (Z i) P t ≤ Real.exp (600000 * β ^ 4 * t ^ 2)) :=
      fun i ↦ mgf_trunc_sq_centered_le hα hβ hL_ge_2β (hsamp.hasLaw i)
    have hchernoff := measureReal_abs_sum_ge_le_of_mgf_bound
      (V₀ := 600000 * β ^ 4) (B₀ := 4 * β * L) (u := (n : ℝ) * (u / 2))
      (by positivity) (by positivity) (by dsimp [u]; positivity)
      hZ_indep hZ_meas (fun i ↦ (hmgf_all i).1) (fun i ↦ (hmgf_all i).2)
    have hchernoff_bound :
        P.real {ω | (n : ℝ) * (u / 2) ≤ |∑ i : Fin n, Z i ω|} ≤ (1 / 2 : ℝ) * Real.exp (-δ) := by
      refine hchernoff.trans ?_
      rw [hu_half]
      exact hexp_chernoff
    set E_tail : Set Ω := ⋃ i : Fin n, {ω | L < X i ω}
    have hE_tail : P.real E_tail ≤ (1 / 2 : ℝ) * Real.exp (-δ) := by
      have hi_tail : ∀ i : Fin n, P.real {ω | L < X i ω} ≤ Real.exp (-L / β) := by
        intro i
        have hmap : P.real {ω | L < X i ω} = (expMixMeasure α β).real (Set.Ioi L) := by
          have hpre : {ω | L < X i ω} = X i ⁻¹' Set.Ioi L := rfl
          rw [hpre, ← (hsamp.hasLaw i).map_eq,
            map_measureReal_apply_of_aemeasurable (hsamp.hasLaw i).aemeasurable measurableSet_Ioi]
        rw [hmap, expMixMeasure_eq (by linarith) hβ]
        have hr1 : 0 < β⁻¹ := inv_pos.mpr hβ
        have hr0 : 0 < α * β⁻¹ := mul_pos (by linarith) hr1
        let _ : IsProbabilityMeasure (expMeasure β⁻¹) :=
          ProbabilityTheory.isProbabilityMeasure_expMeasure hr1
        let _ : IsProbabilityMeasure (expMeasure (α * β⁻¹)) :=
          ProbabilityTheory.isProbabilityMeasure_expMeasure hr0
        have hadd :
            ((1 / 2 : ℝ≥0∞) • expMeasure β⁻¹ + (1 / 2 : ℝ≥0∞) • expMeasure (α * β⁻¹)).real
              (Set.Ioi L) =
              ((1 / 2 : ℝ≥0∞) • expMeasure β⁻¹).real (Set.Ioi L) +
                ((1 / 2 : ℝ≥0∞) • expMeasure (α * β⁻¹)).real (Set.Ioi L) := by
          simp only [measureReal_def, add_apply]
          exact ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
            (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        rw [hadd]
        simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]
        have hm1 : ((expMeasure β⁻¹) (Set.Ioi L)).toReal = Real.exp (-L / β) := by
          have h := TauCeti.Probability.measureReal_Ioi_expMeasure hr1 L
          split_ifs at h with hL_nonneg
          · rw [← measureReal_def, h]
            ring_nf
          · exact absurd hL_pos.le hL_nonneg
        have hm0 : ((expMeasure (α * β⁻¹)) (Set.Ioi L)).toReal = Real.exp (-(α * β⁻¹ * L)) := by
          have h := TauCeti.Probability.measureReal_Ioi_expMeasure hr0 L
          split_ifs at h with hL_nonneg
          · rw [← measureReal_def, h]
          · exact absurd hL_pos.le hL_nonneg
        rw [hm1, hm0]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        have hexp_cmp : Real.exp (-(α * β⁻¹ * L)) ≤ Real.exp (-L / β) := by
          refine Real.exp_le_exp.mpr ?_
          have hmul : 1 * β⁻¹ * L ≤ α * β⁻¹ * L :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hα.le (inv_nonneg.mpr hβ.le)) hL_pos.le
          linarith [show -L / β = -(1 * β⁻¹ * L) by ring]
        linarith
      calc P.real E_tail
          ≤ ∑ i : Fin n, P.real {ω | L < X i ω} := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin n, Real.exp (-L / β) := Finset.sum_le_sum fun i _ ↦ hi_tail i
        _ = (n : ℝ) * Real.exp (-L / β) := by simp
        _ ≤ (1 / 2 : ℝ) * Real.exp (-δ) := hL_tail_exp
    have hsubset :
        {ω | u < |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - ∫ x, x ^ 2 ∂expMixMeasure α β|} ⊆
          E_tail ∪ {ω | (n : ℝ) * (u / 2) ≤ |∑ i : Fin n, Z i ω|} := by
      intro ω hω
      by_cases htail_ω : ω ∈ E_tail
      · exact Or.inl htail_ω
      · right
        simp only [E_tail, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at htail_ω
        have hsum_eq :
            (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2 - mL =
              (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω := by
          have hZ_sum : ∑ i : Fin n, Z i ω = (∑ i : Fin n, (X i ω) ^ 2) - (n : ℝ) * mL := by
            have h1 : ∀ i : Fin n, Z i ω = (X i ω) ^ 2 - mL := by
              intro i
              dsimp [Z]
              simp [Set.indicator_of_mem (s := Set.Iic L) (htail_ω i)]
            simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
          rw [hZ_sum]
          field_simp [hn_pos.ne']
        have hdiff_le :
            |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - ∫ x, x ^ 2 ∂expMixMeasure α β| ≤
              |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| + u / 2 := by
          rw [hm₂_split]
          have hrew :
              ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) - (mL + bL) =
                ((n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω) - bL := by
            linarith [hsum_eq]
          rw [hrew]
          calc |((n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω) - bL|
              ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| + |bL| := abs_sub _ _
            _ = |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| + bL := by rw [abs_of_nonneg htail_sq.1]
            _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| + u / 2 := by linarith
        have hmean_gt : u / 2 < |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω| := by
          have hω' : u < |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) -
              ∫ x, x ^ 2 ∂expMixMeasure α β| := hω
          linarith
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul] at hmean_gt
        have hgoal : (n : ℝ) * (u / 2) ≤ |∑ i : Fin n, Z i ω| := by
          rw [← le_div_iff₀' hn_pos]
          linarith
        exact hgoal
    calc P.real {ω | u < |((n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω) ^ 2) -
            ∫ x, x ^ 2 ∂expMixMeasure α β|}
        ≤ P.real (E_tail ∪ {ω | (n : ℝ) * (u / 2) ≤ |∑ i : Fin n, Z i ω|}) :=
          measureReal_mono hsubset
      _ ≤ P.real E_tail + P.real {ω | (n : ℝ) * (u / 2) ≤ |∑ i : Fin n, Z i ω|} :=
          measureReal_union_le _ _
      _ ≤ (1 / 2 : ℝ) * Real.exp (-δ) + (1 / 2 : ℝ) * Real.exp (-δ) :=
          add_le_add hE_tail hchernoff_bound
      _ = Real.exp (-δ) := by ring
      _ ≤ 2 * Real.exp (-δ) := by linarith [Real.exp_pos (-δ)]

end Papers.arxiv_2606_28053
