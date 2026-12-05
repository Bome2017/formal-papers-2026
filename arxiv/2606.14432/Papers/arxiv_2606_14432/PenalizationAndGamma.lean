module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Cyril Aubin-Frankowski, Giacomo
   Enrico Sodini, Ulisse Stefanelli, "The Brezis-Ekeland-Nayroles principle in metric spaces:
   time-continuous setting", arXiv:2606.14432, https://arxiv.org/abs/2606.14432v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14432.Minimization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5 (Part 3): Properness Sufficiency, Penalization Convergence, and `Γ`-Convergence

This module formalizes the sufficiency criteria and quadratic-flow non-vacuity for properness
`(5.1)` (Remark 5.4), subsequential convergence of minimizers of `𝓖_δ` as `δ → 0⁺` to a `ψ`-curve
of maximal slope (Proposition 5.6, `\label{prop:pen2}`), and `Γ`-convergence `𝓖_δ → 𝓖` (Section 5
closing remark), following Section 5 (`\label{sec:minimization}`) of Aubin-Frankowski, Sodini,
and Stefanelli (`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».functionalG_const_lt_top_of_mem_domLocalSlope`,
  `Papers.«arxiv-2606.14432».functionalH_const_lt_top_of_mem_domLocalSlope`,
  `Papers.«arxiv-2606.14432».functionalG_lt_top_of_memLp_localSlope`,
  `Papers.«arxiv-2606.14432».functionalH_lt_top_of_memLp_localSlope`,
  `Papers.«arxiv-2606.14432».exists_isMinOn_functionalG_quadraticIci`, and
  `Papers.«arxiv-2606.14432».exists_isMinOn_functionalH_quadraticIci`:
  sufficiency of `u⁰ ∈ D(|∂φ|)` and `|∂φ|(u) ∈ L^{p'}(0, T)` for properness `(5.1)`, together
  with joint non-vacuity instantiation on the quadratic flow `φ(u) = λ u² / 2` on `[0, ∞)`
  (Remark 5.4).
* `Papers.«arxiv-2606.14432».tendsto_minimizer_functionalGDelta`,
  `Papers.«arxiv-2606.14432».functionalG_le_liminf_functionalGDelta`, and
  `Papers.«arxiv-2606.14432».tendsto_functionalGDelta_pointwise`:
  subsequential convergence of minimizers of `𝓖_δ` as `δ → 0⁺` to a `ψ`-curve of maximal slope
  (Proposition 5.6, `\label{prop:pen2}`) and `Γ`-convergence `𝓖_δ → 𝓖` (Section 5 closing
  remark).

## Source correspondence

* `AFSS26.tex`, Section 5 (`\label{sec:minimization}`),
  Remark 5.4 (equations `(5.4)`–`(5.5)`, lines 1072–1105):
  `functionalG_const_lt_top_of_mem_domLocalSlope`,
  `functionalH_const_lt_top_of_mem_domLocalSlope`, `functionalG_lt_top_of_memLp_localSlope`,
  `functionalH_lt_top_of_memLp_localSlope`, `exists_isMinOn_functionalG_quadraticIci`,
  `exists_isMinOn_functionalH_quadraticIci`.
* Proposition 5.6 (`\label{prop:pen2}`, lines 1127–1169):
  `tendsto_minimizer_functionalGDelta`.
* Section 5 closing `Γ`-convergence remark (lines 1171–1172):
  `functionalG_le_liminf_functionalGDelta`, `tendsto_functionalGDelta_pointwise`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Remark 5.4: Sufficiency of Properness and Joint Non-Vacuity -/

section PropernessSufficiency

private lemma memACp_const' {U : Type*} [PseudoMetricSpace U] (p T : ℝ) (u₀ : U) :
    MemACp p T (fun _ : ℝ ↦ u₀) :=
  (memACp_iff p T _).2 ⟨0, MeasureTheory.MemLp.zero, fun _ _ _ _ _ ↦ by simp⟩

private lemma metricDerivative_const' {U : Type*} [PseudoMetricSpace U] (u₀ : U) (r : ℝ) :
    TauCeti.metricDerivative (fun _ : ℝ ↦ u₀) r = 0 := by
  refine TauCeti.metricDerivative_eq_of_tendsto ?_
  have hconst : (fun s : ℝ ↦ edist u₀ u₀ / edist s r) = fun _ ↦ (0 : ℝ≥0∞) := by ext s; simp
  rw [hconst]; exact tendsto_const_nhds

/-- Constant trajectory `( |∂φ|(u⁰), u⁰ )` belongs to `K(u⁰)` and yields finite `𝓖` whenever
`u⁰ ∈ D(|∂φ|)` (Remark 5.4). -/
theorem functionalG_const_lt_top_of_mem_domLocalSlope {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀_sl : u₀ ∈ domLocalSlope φ) :
    let α_const : ℝ → ℝ := fun _ ↦ (localSlope φ u₀).toReal
    let u_const : ℝ → U := fun _ ↦ u₀
    (α_const, u_const) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalG q μ₀ ψ φ T α_const u_const =
        ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) ∧
      functionalG q μ₀ ψ φ T α_const u_const < ⊤ := by
  intro α_const u_const
  have : IsFiniteMeasure (timeMeasure T) := inferInstance
  have hu₀_dom : u₀ ∈ effectiveDomain φ := domLocalSlope_subset_effectiveDomain φ hu₀_sl
  have hadm : (α_const, u_const) ∈ admissibleTrajectories p p' T u₀ :=
    ⟨memLp_const (localSlope φ u₀).toReal, memACp_const' p T u₀, rfl⟩
  have hE_zero : functionalEMeas q μ₀ φ T α_const u_const = 0 := by
    rw [functionalEMeas_def]
    have hpt : ∀ r : ℝ, reducedE q μ₀ φ (α_const r) (u_const r) = 0 := fun r ↦ by
      rw [reducedE_eq_zero_iff_localSlope_le hφ (zero_lt_one.trans hq) hμ₀ hA20]
      exact ⟨ENNReal.toReal_nonneg,
        (ENNReal.ofReal_toReal ((mem_domLocalSlope_iff φ u₀).1 hu₀_sl).ne).ge⟩
    simp only [hpt, lintegral_zero]
  have hφ0 := eReal_coe_eq_self ((mem_effectiveDomain_iff φ u₀).1 hu₀_dom) (hφ.ne_bot _)
  have hF_eq : functionalF ψ φ T α_const u_const =
      ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) := by
    rw [functionalF_def]
    have hdiff : φ (u_const T) - φ (u_const 0) = 0 := by
      dsimp [u_const]; rw [hφ0, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    have hmd : (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u_const r)) = 0 := by
      simp only [u_const, metricDerivative_const', extPsi_zero hψ, lintegral_zero]
    have hstar : (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_const r))) =
        ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) := by
      have hconst : (fun r ↦ ENNReal.ofReal (psiStar ψ (α_const r))) =
          fun _ ↦ ENNReal.ofReal (psiStar ψ (localSlope φ u₀).toReal) := rfl
      rw [hconst, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
        ← ENNReal.ofReal_mul hT.le]
    rw [hdiff, hmd, hstar, EReal.coe_ennreal_zero, zero_add, zero_add]
  have hG_eq : functionalG q μ₀ ψ φ T α_const u_const =
      ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) := by
    rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_zero, hF_eq]
  refine ⟨hadm, hG_eq, ?_⟩
  rw [hG_eq, lt_top_iff_ne_top, ne_eq, EReal.coe_ennreal_eq_top_iff]
  exact ENNReal.ofReal_ne_top

/-- Constant trajectory `( |∂φ|(u⁰), u⁰ )` belongs to `K(u⁰)` and yields finite `𝓗` whenever
`u⁰ ∈ D(|∂φ|)` (Remark 5.4). -/
theorem functionalH_const_lt_top_of_mem_domLocalSlope {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀_sl : u₀ ∈ domLocalSlope φ) :
    let α_const : ℝ → ℝ := fun _ ↦ (localSlope φ u₀).toReal
    let u_const : ℝ → U := fun _ ↦ u₀
    (α_const, u_const) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalH q μ₀ ψ φ T α_const u_const =
        ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) ∧
      functionalH q μ₀ ψ φ T α_const u_const < ⊤ := by
  intro α_const u_const
  obtain ⟨hadm, hG_eq, hG_lt⟩ := functionalG_const_lt_top_of_mem_domLocalSlope
    hφ hψ hq hμ₀ hA20 hT hu₀_sl
  have hE_zero : functionalEMeas q μ₀ φ T α_const u_const = 0 := by
    by_contra hnz
    rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hG_lt
    exact lt_irrefl ⊤ hG_lt
  have hF_eq : functionalF ψ φ T α_const u_const =
      ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) := by
    rwa [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_zero] at hG_eq
  have hH_eq : functionalH q μ₀ ψ φ T α_const u_const =
      ((ENNReal.ofReal (T * psiStar ψ (localSlope φ u₀).toReal) : ℝ≥0∞) : EReal) := by
    rw [functionalH_def, hF_eq, hE_zero, EReal.coe_ennreal_zero, add_zero,
      max_eq_left (EReal.coe_ennreal_nonneg _)]
  exact ⟨hadm, hH_eq, hH_eq ▸ hG_eq ▸ hG_lt⟩

private lemma functionalF_localSlope_upper_bound {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (hu_acp : MemACp p T u) (hu_init : u 0 = u₀)
    (hae_dom_sl : ∀ᵐ r ∂timeMeasure T, u r ∈ domLocalSlope φ)
    (hsl_lp : MemLp (fun r ↦ (localSlope φ (u r)).toReal) (ENNReal.ofReal p') (timeMeasure T)) :
    let α_sl : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
    (α_sl, u) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalEMeas q μ₀ φ T α_sl u = 0 ∧
      φ (u T) ≠ ⊤ ∧
      Integrable (fun r ↦ 1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p')
        (timeMeasure T) ∧
      functionalF ψ φ T α_sl u ≤
        (((φ (u T)).toReal - (φ u₀).toReal +
          psiUpperConst p p' c_ψ *
            ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') :
          ℝ) : EReal) := by
  intro α_sl
  have : IsFiniteMeasure (timeMeasure T) := inferInstance
  have hadm : (α_sl, u) ∈ admissibleTrajectories p p' T u₀ := ⟨hsl_lp, hu_acp, hu_init⟩
  have hmeas_E := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
    hsl_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hE_zero : functionalEMeas q μ₀ φ T α_sl u = 0 := by
    rw [functionalEMeas_eq_zero_iff hmeas_E]
    filter_upwards [hae_dom_sl] with r hr
    rw [reducedE_eq_zero_iff_localSlope_le hφ (zero_lt_one.trans hq) hμ₀ hA20 (α_sl r) (u r)]
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal ((mem_domLocalSlope_iff φ (u r)).1 hr).ne).ge⟩
  have hI_psi_fin := lintegral_extPsi_metricDerivative_ne_top hψ hT hu_acp
  have hI_star_fin := lintegral_ofReal_psiStar_ne_top hψ hsl_lp
  have hae_md_fin := ae_metricDerivative_lt_top hψ.one_lt_p.le hT hu_acp
  have hm_ext := aemeasurable_extPsi_metricDerivative hψ hT hu_acp
  have hprod_le : ∀ᵐ r ∂timeMeasure T,
      localSlope φ (u r) * TauCeti.metricDerivative u r ≤
        extPsi ψ (TauCeti.metricDerivative u r) + ENNReal.ofReal (psiStar ψ (α_sl r)) := by
    filter_upwards [hae_dom_sl, hae_md_fin] with r hr hmd
    have hsl_lt : localSlope φ (u r) < ∞ := (mem_domLocalSlope_iff φ (u r)).1 hr
    calc localSlope φ (u r) * TauCeti.metricDerivative u r
        = ENNReal.ofReal (α_sl r * (TauCeti.metricDerivative u r).toReal) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hsl_lt.ne,
            ENNReal.ofReal_toReal hmd.ne]
      _ ≤ ENNReal.ofReal (ψ (TauCeti.metricDerivative u r).toReal + psiStar ψ (α_sl r)) :=
          ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact fenchel_young_psi hψ _ _)
      _ = extPsi ψ (TauCeti.metricDerivative u r) + ENNReal.ofReal (psiStar ψ (α_sl r)) := by
          rw [ENNReal.ofReal_add (hψ.nonneg _) (psiStar_nonneg hψ _),
            extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hmd.ne]
  have hI_prod_le : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≤
      (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)) +
        ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_sl r)) := by
    rw [← lintegral_add_left' hm_ext]; exact lintegral_mono_ae hprod_le
  have hI_prod_fin : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hI_psi_fin, hI_star_fin⟩) hI_prod_le
  obtain ⟨hdom, _, _, _, _⟩ := memW11_comp_of_isStrongUpperGradient_enorm hφ.ne_bot
    (isStrongUpperGradient_localSlope_of_eq_muSlope hφ hq hμ₀ hA20)
    hψ.one_lt_p hT hu_acp (hu_init.symm ▸ hu₀) hI_prod_fin
  have hφT_top : φ (u T) ≠ ⊤ := (mem_effectiveDomain_iff φ (u T)).1 (hdom T ⟨hT.le, le_rfl⟩)
  have hint_sum : Integrable
      (fun r ↦ 1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') (timeMeasure T) :=
    ((integrable_const (1 : ℝ)).add
      (integrable_abs_rpow_of_memLp (zero_lt_one.trans hψ.one_lt_p)
        (hu_acp.memLp_metricDerivative hψ.one_lt_p.le hT.le))).add
      (integrable_abs_rpow_of_memLp (zero_lt_one.trans hψ.one_lt_p') hsl_lp)
  have hlint_sum_le :
      (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)) +
        (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_sl r))) ≤
      ENNReal.ofReal (psiUpperConst p p' c_ψ *
        ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p')) := by
    rw [← lintegral_add_left' hm_ext, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_sum.const_mul _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (psiUpperConst_pos hψ.c_pos).le (by positivity))]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_md_fin] with r hr
    rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne,
      ← ENNReal.ofReal_add (hψ.nonneg _) (psiStar_nonneg hψ _)]
    exact ENNReal.ofReal_le_ofReal (psi_add_psiStar_le hψ _ _)
  refine ⟨hadm, hE_zero, hφT_top, hint_sum, ?_⟩
  have hφ0 : φ (u 0) = ((φ u₀).toReal : EReal) := by
    rw [hu_init]; exact eReal_coe_eq_self ((mem_effectiveDomain_iff φ u₀).1 hu₀) (hφ.ne_bot _)
  have hφT : φ (u T) = ((φ (u T)).toReal : EReal) := eReal_coe_eq_self hφT_top (hφ.ne_bot _)
  rw [functionalF_def]
  conv_lhs => rw [hφT, hφ0]
  rw [← EReal.coe_sub, ← EReal.coe_ennreal_toReal hI_psi_fin,
    ← EReal.coe_ennreal_toReal hI_star_fin, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have htoReal_le :
      (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
        (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_sl r))).toReal ≤
      psiUpperConst p p' c_ψ *
        ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') := by
    rw [← ENNReal.toReal_add hI_psi_fin hI_star_fin,
      ← ENNReal.toReal_ofReal (mul_nonneg (psiUpperConst_pos hψ.c_pos).le
        (integral_nonneg fun _ ↦ by positivity))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_sum_le
  dsimp only [α_sl] at htoReal_le ⊢
  linarith

/-- Any `u ∈ AC^p([0, T]; U)` with `u(0) = u⁰` and `|∂φ|(u) ∈ L^{p'}(0, T)` produces a finite
value of `𝓖` bounded by `(5.4)` (Remark 5.4). -/
theorem functionalG_lt_top_of_memLp_localSlope {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (hu_acp : MemACp p T u) (hu_init : u 0 = u₀)
    (hae_dom_sl : ∀ᵐ r ∂timeMeasure T, u r ∈ domLocalSlope φ)
    (hsl_lp : MemLp (fun r ↦ (localSlope φ (u r)).toReal) (ENNReal.ofReal p') (timeMeasure T)) :
    let α_sl : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
    (α_sl, u) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalG q μ₀ ψ φ T α_sl u ≤
        (((φ (u T)).toReal - (φ u₀).toReal +
          psiUpperConst p p' c_ψ *
            ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') :
          ℝ) : EReal) ∧
      functionalG q μ₀ ψ φ T α_sl u < ⊤ := by
  intro α_sl
  obtain ⟨hadm, hE_zero, _, _, hF_le⟩ := functionalF_localSlope_upper_bound
    hφ hψ hq hμ₀ hA20 hT hu₀ hu_acp hu_init hae_dom_sl hsl_lp
  rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_zero]
  exact ⟨hadm, hF_le, hF_le.trans_lt (EReal.coe_lt_top _)⟩

/-- Any `u ∈ AC^p([0, T]; U)` with `u(0) = u⁰` and `|∂φ|(u) ∈ L^{p'}(0, T)` produces a finite
value of `𝓗` bounded by `(5.5)` (Remark 5.4). -/
theorem functionalH_lt_top_of_memLp_localSlope {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ) (hu_acp : MemACp p T u) (hu_init : u 0 = u₀)
    (hae_dom_sl : ∀ᵐ r ∂timeMeasure T, u r ∈ domLocalSlope φ)
    (hsl_lp : MemLp (fun r ↦ (localSlope φ (u r)).toReal) (ENNReal.ofReal p') (timeMeasure T)) :
    let α_sl : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
    (α_sl, u) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalH q μ₀ ψ φ T α_sl u ≤
        (((φ (u T)).toReal +
          psiUpperConst p p' c_ψ *
            ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') :
          ℝ) : EReal) ∧
      functionalH q μ₀ ψ φ T α_sl u < ⊤ := by
  intro α_sl
  obtain ⟨hadm, hE_zero, hφT_top, _, hF_le⟩ := functionalF_localSlope_upper_bound
    hφ hψ hq hμ₀ hA20 hT hu₀ hu_acp hu_init hae_dom_sl hsl_lp
  have hφu₀_nn : 0 ≤ (φ u₀).toReal := EReal.coe_le_coe_iff.1
    ((eReal_coe_eq_self ((mem_effectiveDomain_iff φ u₀).1 hu₀) (hφ.ne_bot _)) ▸ hφ.nonneg _)
  have hφuT_nn : 0 ≤ (φ (u T)).toReal :=
    EReal.coe_le_coe_iff.1 ((eReal_coe_eq_self hφT_top (hφ.ne_bot _)) ▸ hφ.nonneg _)
  have hH_le : functionalH q μ₀ ψ φ T α_sl u ≤
      (((φ (u T)).toReal +
        psiUpperConst p p' c_ψ *
          ∫ r in Ioo 0 T, (1 + |(TauCeti.metricDerivative u r).toReal| ^ p + |α_sl r| ^ p') :
        ℝ) : EReal) := by
    rw [functionalH_def, hE_zero, EReal.coe_ennreal_zero, add_zero]
    refine max_le (hF_le.trans (EReal.coe_le_coe_iff.2 (by linarith))) ?_
    rw [EReal.coe_nonneg]
    exact add_nonneg hφuT_nn (mul_nonneg (psiUpperConst_pos hψ.c_pos).le
      (integral_nonneg fun _ ↦ by positivity))
  exact ⟨hadm, hH_le, hH_le.trans_lt (EReal.coe_lt_top _)⟩

/-- Joint non-vacuity of Proposition 5.3 for `𝓖`: on `[0, ∞)` with `φ(u) = λ u² / 2` (`λ > 0`)
and `ψ(t) = t² / 2`, `𝓖` admits a minimizer on `K(u⁰)` from every initial point `u⁰ ∈ [0, ∞)`. -/
theorem exists_isMinOn_functionalG_quadraticIci {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (u₀ : Ici (0 : ℝ)) :
    let φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)
    ∃ pair ∈ admissibleTrajectories 2 2 T u₀,
      IsMinOn (Function.uncurry (functionalG 2 0 (powerDissipation 2) φ T))
        (admissibleTrajectories 2 2 T u₀) pair := by
  intro φ
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hφ : IsDrivingEnergy φ := isDrivingEnergy_quadraticIci hlam
  have hψ := isDissipationPotential_powerDissipation Real.HolderConjugate.two_two
  have hA20 : localSlope φ = muSlope 2 0 φ := localSlope_quadraticIci_eq_muSlope hlam
  have hu₀_dom : u₀ ∈ effectiveDomain φ := (mem_effectiveDomain_iff φ u₀).2 (EReal.coe_ne_top _)
  have hu₀_sl : u₀ ∈ domLocalSlope φ := by
    rw [mem_domLocalSlope_iff, localSlope_quadraticIci hlam u₀]; exact ENNReal.ofReal_lt_top
  obtain ⟨hadm, _, hG_lt⟩ := functionalG_const_lt_top_of_mem_domLocalSlope
    hφ hψ one_lt_two le_rfl hA20 hT hu₀_sl
  exact exists_isMinOn_functionalG hφ hψ one_lt_two le_rfl hA20 hT hu₀_dom ⟨_, hadm, hG_lt⟩

/-- Joint non-vacuity of Proposition 5.3 for `𝓗`: on `[0, ∞)` with `φ(u) = λ u² / 2` (`λ > 0`)
and `ψ(t) = t² / 2`, `𝓗` admits a minimizer on `K(u⁰)` from every initial point `u⁰ ∈ [0, ∞)`. -/
theorem exists_isMinOn_functionalH_quadraticIci {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (u₀ : Ici (0 : ℝ)) :
    let φ : Ici (0 : ℝ) → EReal := fun w ↦ (((lam * (w : ℝ) ^ 2 / 2 : ℝ)) : EReal)
    ∃ pair ∈ admissibleTrajectories 2 2 T u₀,
      IsMinOn (Function.uncurry (functionalH 2 0 (powerDissipation 2) φ T))
        (admissibleTrajectories 2 2 T u₀) pair := by
  intro φ
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hφ : IsDrivingEnergy φ := isDrivingEnergy_quadraticIci hlam
  have hψ := isDissipationPotential_powerDissipation Real.HolderConjugate.two_two
  have hA20 : localSlope φ = muSlope 2 0 φ := localSlope_quadraticIci_eq_muSlope hlam
  have hu₀_dom : u₀ ∈ effectiveDomain φ := (mem_effectiveDomain_iff φ u₀).2 (EReal.coe_ne_top _)
  have hu₀_sl : u₀ ∈ domLocalSlope φ := by
    rw [mem_domLocalSlope_iff, localSlope_quadraticIci hlam u₀]; exact ENNReal.ofReal_lt_top
  obtain ⟨hadm, _, hH_lt⟩ := functionalH_const_lt_top_of_mem_domLocalSlope
    hφ hψ one_lt_two le_rfl hA20 hT hu₀_sl
  exact exists_isMinOn_functionalH hφ hψ one_lt_two le_rfl hT hu₀_dom ⟨_, hadm, hH_lt⟩

end PropernessSufficiency

/-! ### Proposition 5.6 and Section 5 Closing Remark: Penalization and `Γ`-Convergence -/

section PenalizationAndGammaConvergence

private lemma functionalEMeas_le_of_functionalGDelta_le {U : Type*} [MetricSpace U]
    {q μ₀ T δ C : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {α : ℝ → ℝ} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hδ : 0 < δ) (hu₀ : u₀ ∈ effectiveDomain φ) (hu_init : u 0 = u₀)
    (hGδ : functionalGDelta q μ₀ ψ φ T δ α u ≤ (C : EReal)) :
    functionalF ψ φ T α u ≤ (C : EReal) ∧
      functionalEMeas q μ₀ φ T α u ≤ ENNReal.ofReal (δ * max (C + (φ u₀).toReal) 0) := by
  have hF_le : functionalF ψ φ T α u ≤ (C : EReal) :=
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans hGδ
  have hF_ge : ((-(φ u₀).toReal : ℝ) : EReal) ≤ functionalF ψ φ T α u := by
    have h1 := functionalF_ge_neg_toReal ψ hφ T α (hu_init.symm ▸ hu₀)
    rwa [hu_init] at h1
  let B_E : ℝ := max (C + (φ u₀).toReal) 0
  have hprod_le : ((ENNReal.ofReal (1 / δ) *
      functionalEMeas q μ₀ φ T α u : ℝ≥0∞) : EReal) ≤ (B_E : EReal) := by
    have h1 := hGδ
    rw [functionalGDelta_def] at h1
    have h2 := (add_le_add_left hF_ge _).trans h1
    cases hX : ((ENNReal.ofReal (1 / δ) * functionalEMeas q μ₀ φ T α u : ℝ≥0∞) : EReal) with
    | bot => exact bot_le
    | top => rw [hX, EReal.coe_add_top] at h2; exact absurd h2 (not_le_of_gt (EReal.coe_lt_top C))
    | coe r =>
      rw [hX, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      rw [EReal.coe_le_coe_iff]
      exact (by linarith : r ≤ C + (φ u₀).toReal).trans (le_max_left _ 0)
  have hmul := mul_le_mul_left (ennreal_le_ofReal_of_coe_ereal_le hprod_le) (ENNReal.ofReal δ)
  rw [mul_right_comm, ← ENNReal.ofReal_mul (one_div_nonneg.2 hδ.le), one_div_mul_cancel hδ.ne',
    ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (le_max_right _ 0), mul_comm B_E δ] at hmul
  exact ⟨hF_le, hmul⟩

/-- Subsequential convergence of minimizers of the penalized functionals `𝓖_δ` as `δ → 0⁺` to
a `ψ`-curve of maximal slope whenever `inf_{K(u⁰)} 𝓖_δ → 0` (Proposition 5.6,
`\label{prop:pen2}`). -/
theorem tendsto_minimizer_functionalGDelta {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {α_seq : ℕ → ℝ → ℝ} {u_seq : ℕ → ℝ → U}
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hmin : ∀ j, IsMinOn (Function.uncurry (functionalGDelta q μ₀ ψ φ T (δ_seq j)))
      (admissibleTrajectories p p' T u₀) (α_seq j, u_seq j))
    (hinf : Tendsto (fun j ↦ ⨅ pair ∈ admissibleTrajectories p p' T u₀,
      functionalGDelta q μ₀ ψ φ T (δ_seq j) pair.1 pair.2) atTop (𝓝 0)) :
    ∃ (α : ℝ → ℝ) (u : ℝ → U) (η : ℝ → ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧
      TendstoWeakLp p' T (fun k ↦ α_seq (σ k)) α ∧
      (∀ᵐ t ∂timeMeasure T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t))) ∧
      TendstoWeakLp p T (fun k r ↦ (TauCeti.metricDerivative (u_seq (σ k)) r).toReal) η ∧
      IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have hval_eq : ∀ j, functionalGDelta q μ₀ ψ φ T (δ_seq j) (α_seq j) (u_seq j) =
      ⨅ pair ∈ admissibleTrajectories p p' T u₀,
        functionalGDelta q μ₀ ψ φ T (δ_seq j) pair.1 pair.2 := fun j ↦
    le_antisymm (le_iInf₂ fun pair hpair ↦ hmin j hpair)
      (iInf₂_le (α_seq j, u_seq j) (hadm_seq j))
  have hGδ_lim : Tendsto
      (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) (α_seq j) (u_seq j)) atTop (𝓝 0) := by
    simpa only [hval_eq] using hinf
  have hev_lt1 : ∀ᶠ j in atTop,
      functionalGDelta q μ₀ ψ φ T (δ_seq j) (α_seq j) (u_seq j) < (1 : EReal) :=
    hGδ_lim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.2 zero_lt_one))
  have hev_δ1 : ∀ᶠ j in atTop, δ_seq j ≤ 1 := hδ_lim.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev_lt1.and hev_δ1)
  let α' : ℕ → ℝ → ℝ := fun j ↦ α_seq (j + N₀)
  let u' : ℕ → ℝ → U := fun j ↦ u_seq (j + N₀)
  let δ' : ℕ → ℝ := fun j ↦ δ_seq (j + N₀)
  let B_E : ℝ := max (1 + (φ u₀).toReal) 0
  have hBE_nn : 0 ≤ B_E := le_max_right _ 0
  have hFE_j : ∀ j, functionalF ψ φ T (α' j) (u' j) ≤ (1 : EReal) ∧
      functionalEMeas q μ₀ φ T (α' j) (u' j) ≤ ENNReal.ofReal (δ' j * B_E) := fun j ↦
    functionalEMeas_le_of_functionalGDelta_le hφ (hδ_pos (j + N₀)) hu₀
      (hadm_seq (j + N₀)).2.2 (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).1.le
  have hE_le_BE : ∀ j, functionalEMeas q μ₀ φ T (α' j) (u' j) ≤ ENNReal.ofReal B_E := fun j ↦
    (hFE_j j).2.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hBE_nn
      (hN₀ (j + N₀) (Nat.le_add_left N₀ j)).2))
  obtain ⟨α, u, η, ρ', hρ', hα_sub, hη_sub, hu_acp, hu_init, hu_ae_sub, hu_T_sub⟩ :=
    exists_subseq_ae_convergent_of_functionalF_and_functionalEMeas_le
      hφ hψ (zero_lt_one.trans hq) hμ₀ hT hu₀ hBE_nn (fun j ↦ hadm_seq (j + N₀))
      (fun j ↦ (hFE_j j).1) hE_le_BE
  let σ : ℕ → ℕ := fun k ↦ ρ' k + N₀
  have hσ : StrictMono σ := fun _ _ hab ↦ Nat.add_lt_add_right (hρ' hab) N₀
  have hE_zero : functionalEMeas q μ₀ φ T α u = 0 := by
    have hE_le := functionalEMeas_le_liminf hφ hψ.holderConjugate (zero_lt_one.trans hq) hμ₀ hT
      hα_sub
      (fun k ↦ aemeasurable_of_continuousOn_timeMeasure
        ((hadm_seq (σ k)).2.1.continuousOn hψ.one_lt_p.le hT.le))
      (aemeasurable_of_continuousOn_timeMeasure (hu_acp.continuousOn hψ.one_lt_p.le hT.le))
      hu_ae_sub (tendstoWeakLp_one_of_tendstoWeakLp hη_sub)
      (fun k s t hs hst ht ↦ (hadm_seq (σ k)).2.1.dist_le_integral_metricDerivative
        hψ.one_lt_p.le hT.le hs hst ht)
    have hE_lim : Tendsto (fun k ↦ functionalEMeas q μ₀ φ T (α_seq (σ k)) (u_seq (σ k)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ zero_le) (fun k ↦ (hFE_j (ρ' k)).2)
      have hmul_lim : Tendsto (fun k ↦ δ' (ρ' k) * B_E) atTop (𝓝 (0 * B_E)) :=
        ((hδ_lim.comp (tendsto_add_atTop_nat N₀)).comp hρ'.tendsto_atTop).mul tendsto_const_nhds
      rw [zero_mul] at hmul_lim
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul_lim
    rw [hE_lim.liminf_eq, nonpos_iff_eq_zero] at hE_le
    exact hE_le
  have hF_le_zero : functionalF ψ φ T α u ≤ 0 := by
    have hF_le := functionalF_le_liminf_aux hφ hψ hT (fun k ↦ hadm_seq (σ k)) hα_sub
      hu_ae_sub hu_init hu_acp hu_T_sub
    have hF_le_Gδ : ∀ k, functionalF ψ φ T (α_seq (σ k)) (u_seq (σ k)) ≤
        functionalGDelta q μ₀ ψ φ T (δ_seq (σ k)) (α_seq (σ k)) (u_seq (σ k)) := fun k ↦
      le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    exact hF_le.trans ((liminf_le_liminf (Eventually.of_forall hF_le_Gδ)).trans_eq
      (hGδ_lim.comp hσ.tendsto_atTop).liminf_eq)
  have hadm_lim : (α, u) ∈ admissibleTrajectories p p' T u₀ :=
    ⟨hα_sub.memLp_limit, hu_acp, hu_init⟩
  have hG_zero : functionalG q μ₀ ψ φ T α u = 0 := by
    rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_zero]
    exact le_antisymm hF_le_zero
      ((functionalF_localSlope_nonneg hφ hψ hq hμ₀ hA20 hT hu₀ hadm_lim hE_zero).trans
        (functionalF_localSlope_le_of_functionalEMeas_eq_zero hφ hψ hq hμ₀ hA20 hT
          hadm_lim hE_zero).2)
  have hcurve : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u := by
    refine ((brezisEkelandNayroles_equiv hφ hψ hq hμ₀ hA20 hT hu₀ u).out 2 1).mp ?_
    refine ⟨α, hadm_lim, hG_zero, fun pair hpair ↦ ?_⟩
    dsimp only [Function.uncurry_apply_pair]; rw [hG_zero]
    exact functionalG_nonneg_of_mem_admissibleTrajectories hφ hψ hq hμ₀ hA20 hT hu₀ hpair
  exact ⟨α, u, η, σ, hσ, hα_sub, hu_ae_sub, hη_sub, hcurve⟩

/-- `Γ`-`liminf` inequality for `𝓖_δ → 𝓖` as `δ → 0⁺` in the Corollary 5.2 convergence topology
(Section 5 closing remark). -/
theorem functionalG_le_liminf_functionalGDelta {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j) (hδ_lim : Tendsto δ_seq atTop (𝓝 0))
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hα : TendstoWeakLp p' T α_seq α)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hu_init : u 0 = u₀) (hu_acp : MemACp p T u)
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r)
    (hu_T : Tendsto (fun j ↦ u_seq j T) atTop (𝓝 (u T))) :
    functionalG q μ₀ ψ φ T α u ≤
      liminf (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) (α_seq j) (u_seq j)) atTop := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  set L : EReal :=
    liminf (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) (α_seq j) (u_seq j)) atTop
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]; exact le_top
  · refine le_of_forall_lt_coe_le hL fun C hlt ↦ ?_
    obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hlt))
    let B_E : ℝ := max (C + (φ u₀).toReal) 0
    have hFE_σ : ∀ k, functionalF ψ φ T (α_seq (σ k)) (u_seq (σ k)) ≤ (C : EReal) ∧
        functionalEMeas q μ₀ φ T (α_seq (σ k)) (u_seq (σ k)) ≤
          ENNReal.ofReal (δ_seq (σ k) * B_E) := fun k ↦
      functionalEMeas_le_of_functionalGDelta_le hφ (hδ_pos (σ k)) hu₀
        (hadm_seq (σ k)).2.2 (hσ_lt k).le
    have hE0 : functionalEMeas q μ₀ φ T α u = 0 := by
      have hE_le := functionalEMeas_le_liminf hφ hψ.holderConjugate hq hμ₀ hT
        (hα.comp_subseq hσ)
        (fun k ↦ aemeasurable_of_continuousOn_timeMeasure
          ((hadm_seq (σ k)).2.1.continuousOn hψ.one_lt_p.le hT.le))
        (aemeasurable_of_continuousOn_timeMeasure (hu_acp.continuousOn hψ.one_lt_p.le hT.le))
        (hu_ae.mono fun _ ht ↦ ht.comp hσ.tendsto_atTop) (hη.comp_subseq hσ)
        (fun k s t hs hst ht ↦ hdist (σ k) hs hst ht)
      have hE_lim : Tendsto
          (fun k ↦ functionalEMeas q μ₀ φ T (α_seq (σ k)) (u_seq (σ k))) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun _ ↦ zero_le) (fun k ↦ (hFE_σ k).2)
        have hmul_lim : Tendsto (fun k ↦ δ_seq (σ k) * B_E) atTop (𝓝 (0 * B_E)) :=
          (hδ_lim.comp hσ.tendsto_atTop).mul tendsto_const_nhds
        rw [zero_mul] at hmul_lim
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul_lim
      rw [hE_lim.liminf_eq, nonpos_iff_eq_zero] at hE_le
      exact hE_le
    rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE0]
    exact (functionalF_le_liminf_aux hφ hψ hT (fun k ↦ hadm_seq (σ k)) (hα.comp_subseq hσ)
      (hu_ae.mono fun _ ht ↦ ht.comp hσ.tendsto_atTop) hu_init hu_acp
      (hu_T.comp hσ.tendsto_atTop)).trans
      (liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ (hFE_σ k).1))

/-- Pointwise convergence `𝓖_δ(α, u) → 𝓖(α, u)` as `δ → 0⁺` for every trajectory `(α, u)` with
`u(0) ∈ D(φ)`, providing the constant recovery sequence for `Γ`-convergence (Section 5 closing
remark). -/
theorem tendsto_functionalGDelta_pointwise {U : Type*} [MetricSpace U] {q μ₀ T : ℝ}
    {ψ : ℝ → ℝ} {φ : U → EReal} (hφ : IsDrivingEnergy φ) {α : ℝ → ℝ} {u : ℝ → U}
    (hu₀ : u 0 ∈ effectiveDomain φ)
    {δ_seq : ℕ → ℝ} (hδ_pos : ∀ j, 0 < δ_seq j) (hδ_lim : Tendsto δ_seq atTop (𝓝 0)) :
    Tendsto (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) α u) atTop
      (𝓝 (functionalG q μ₀ ψ φ T α u)) := by
  by_cases hz : functionalEMeas q μ₀ φ T α u = 0
  · have hconst : (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) α u) =
        fun _ ↦ functionalG q μ₀ ψ φ T α u := funext fun j ↦ by
      rw [functionalGDelta_def, functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hz,
        hz, mul_zero, EReal.coe_ennreal_zero, add_zero]
    rw [hconst]; exact tendsto_const_nhds
  · rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hz]
    have hF_bot : functionalF ψ φ T α u ≠ ⊥ := ne_bot_of_gt
      ((EReal.bot_lt_coe _).trans_le (functionalF_ge_neg_toReal ψ hφ T α hu₀))
    have hmul_top : Tendsto
        (fun j ↦ ENNReal.ofReal (1 / δ_seq j) * functionalEMeas q μ₀ φ T α u) atTop (𝓝 ∞) := by
      rcases eq_or_ne (functionalEMeas q μ₀ φ T α u) ∞ with hE_top | hE_fin
      · have hconst : (fun j ↦ ENNReal.ofReal (1 / δ_seq j) * functionalEMeas q μ₀ φ T α u) =
            fun _ ↦ ∞ := funext fun j ↦ by
          rw [hE_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (one_div_pos.2 (hδ_pos j))).ne']
        rw [hconst]; exact tendsto_const_nhds
      · have hE_pos : 0 < (functionalEMeas q μ₀ φ T α u).toReal := ENNReal.toReal_pos hz hE_fin
        rw [ENNReal.tendsto_nhds_top_iff_nnreal]
        intro B
        have hpos : 0 < ((B : ℝ) + 1) / (functionalEMeas q μ₀ φ T α u).toReal := by positivity
        refine (hδ_lim.eventually (gt_mem_nhds (one_div_pos.2 hpos))).mono fun j hj ↦ ?_
        have h1 : ((B : ℝ) + 1) / (functionalEMeas q μ₀ φ T α u).toReal < 1 / δ_seq j := by
          rw [lt_div_iff₀ (hδ_pos j)]; linarith [(lt_div_iff₀ hpos).1 hj]
        have hprod_gt : (B : ℝ) < (1 / δ_seq j) * (functionalEMeas q μ₀ φ T α u).toReal := by
          have := (div_lt_iff₀ hE_pos).1 h1; linarith
        conv_rhs =>
          rw [← ENNReal.ofReal_toReal hE_fin,
            ← ENNReal.ofReal_mul (one_div_nonneg.2 (hδ_pos j).le)]
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_nonneg B |>.trans_lt hprod_gt)).2 hprod_gt
    have hcoe_top : Tendsto
        (fun j ↦ ((ENNReal.ofReal (1 / δ_seq j) *
          functionalEMeas q μ₀ φ T α u : ℝ≥0∞) : EReal)) atTop (𝓝 ⊤) :=
      EReal.tendsto_coe_ennreal.2 hmul_top
    by_cases hF_top : functionalF ψ φ T α u = ⊤
    · have hconst : (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) α u) = fun _ ↦ ⊤ :=
        funext fun j ↦ by
          rw [functionalGDelta_def, hF_top, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      rw [hconst]; exact tendsto_const_nhds
    · have hF_coe := eReal_coe_eq_self hF_top hF_bot
      have hsum_lim := (EReal.continuousAt_add_coe_top (functionalF ψ φ T α u).toReal).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hcoe_top)
      rw [EReal.coe_add_top] at hsum_lim
      have heq_fn : (fun j ↦ functionalGDelta q μ₀ ψ φ T (δ_seq j) α u) =
          (fun p : EReal × EReal ↦ p.1 + p.2) ∘
            (fun j ↦ ((((functionalF ψ φ T α u).toReal : ℝ) : EReal),
              ((ENNReal.ofReal (1 / δ_seq j) *
                functionalEMeas q μ₀ φ T α u : ℝ≥0∞) : EReal))) := by
        ext j
        dsimp [Function.comp_def]
        rw [functionalGDelta_def]
        exact congrArg (· + _) hF_coe
      rw [heq_fn]
      exact hsum_lim

end PenalizationAndGammaConvergence

end Papers.arxiv_2606_14432

end
