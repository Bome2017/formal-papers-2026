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

public import Papers.arxiv_2606_14432.ActionErrorLSC

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 5 (Part 2): Lower Semicontinuity and Existence of Minimizers for `𝓖` and `𝓗`

This module formalizes the lower semicontinuity of `𝓕`, `𝓖`, and `𝓗` along admissible sequences
(Corollary 5.2, `\label{prop:FFlsc}`, equation `(5.2)`) and the existence of minimizers for `𝓖`
and `𝓗` on `K(u⁰)` together with the almost-everywhere identification `α = |∂φ|(u)` (Proposition
5.3, `\label{prop:min}`), following Section 5 (`\label{sec:minimization}`) of Aubin-Frankowski,
Sodini, and Stefanelli (`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».functionalF_le_liminf_of_functionalEMeas_eq_zero`,
  `Papers.«arxiv-2606.14432».functionalG_le_liminf`, and
  `Papers.«arxiv-2606.14432».functionalH_le_liminf`:
  lower semicontinuity of `𝓕`, `𝓖`, and `𝓗` along admissible sequences (Corollary 5.2,
  `\label{prop:FFlsc}`, equation `(5.2)`).
* `Papers.«arxiv-2606.14432».exists_isMinOn_functionalG`,
  `Papers.«arxiv-2606.14432».ae_eq_localSlope_of_isMinOn_functionalG`, and
  `Papers.«arxiv-2606.14432».exists_isMinOn_functionalH`:
  existence of minimizers of `𝓖` and `𝓗` on `K(u⁰)` whenever finite values exist, and
  almost-everywhere identification `α = |∂φ|(u)` for minimizers of `𝓖` (Proposition 5.3,
  `\label{prop:min}`).

## Source correspondence

* `AFSS26.tex`, Section 5 (`\label{sec:minimization}`),
  Corollary 5.2 (`\label{prop:FFlsc}`, equation `(5.2)` / `\label{eq:lscdopo}`, lines 965–996):
  `functionalF_le_liminf_of_functionalEMeas_eq_zero`, `functionalG_le_liminf`,
  `functionalH_le_liminf`.
* Proposition 5.3 (`\label{prop:min}`, equations `(5.1)` and `(5.3)`, lines 1003–1070):
  `exists_isMinOn_functionalG`, `ae_eq_localSlope_of_isMinOn_functionalG`,
  `exists_isMinOn_functionalH`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### Auxiliary Weak-`L¹` and Coercivity Helpers -/

section Helpers

private lemma isFiniteMeasure_timeMeasure'' (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩


private lemma tendsto_toWeakSpace_of_eq_one {T : ℝ} {q : ℝ≥0∞} (hq : q = 1)
    [inst : Fact (1 ≤ q)] {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    {hf : ∀ j, MemLp (f j) q (timeMeasure T)} {hf₀ : MemLp f₀ q (timeMeasure T)}
    (hlim : ∀ g : Lp ℝ ⊤ (timeMeasure T),
      Tendsto (fun j ↦ ∫ x, f j x * (g : ℝ → ℝ) x ∂timeMeasure T) atTop
        (𝓝 (∫ x, f₀ x * (g : ℝ → ℝ) x ∂timeMeasure T))) :
    Tendsto (fun j ↦ toWeakSpace ℝ _ ((hf j).toLp (f j))) atTop
      (𝓝 (toWeakSpace ℝ _ (hf₀.toLp f₀))) := by
  subst hq
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro Λ
  let g : Lp ℝ ⊤ (timeMeasure T) := (MeasureTheory.Lp.dualOneEquiv ℝ (timeMeasure T)).symm Λ
  have heq_j : ∀ j, Λ ((hf j).toLp (f j)) = ∫ x, f j x * (g : ℝ → ℝ) x ∂timeMeasure T := fun j ↦ by
    rw [← MeasureTheory.Lp.integral_dualOneEquiv_symm_mul Λ ((hf j).toLp (f j))]
    refine integral_congr_ae (((hf j).coeFn_toLp).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, mul_comm]
  have heq_0 : Λ (hf₀.toLp f₀) = ∫ x, f₀ x * (g : ℝ → ℝ) x ∂timeMeasure T := by
    rw [← MeasureTheory.Lp.integral_dualOneEquiv_symm_mul Λ (hf₀.toLp f₀)]
    refine integral_congr_ae (hf₀.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, mul_comm]
  simpa only [heq_j, heq_0] using hlim g

/-- Weak convergence in `Lʳ(0, T)` implies weak convergence in `L¹(0, T)`. -/
lemma tendstoWeakLp_one_of_tendstoWeakLp {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) :
    TendstoWeakLp 1 T f f₀ := by
  rcases eq_or_lt_of_le h.one_le with rfl | hr
  · exact h
  · have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
    have hr_enn : ENNReal.ofReal 1 ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hr.le
    have hf1 : ∀ j, MemLp (f j) (ENNReal.ofReal 1) (timeMeasure T) := fun j ↦
      (h.memLp_seq j).mono_exponent hr_enn
    have hf₀1 : MemLp f₀ (ENNReal.ofReal 1) (timeMeasure T) := h.memLp_limit.mono_exponent hr_enn
    let _ : Fact (1 ≤ ENNReal.ofReal 1) := ⟨by simp⟩
    rw [tendstoWeakLp_iff_of_one_le le_rfl]
    refine ⟨hf1, hf₀1, tendsto_toWeakSpace_of_eq_one ENNReal.ofReal_one fun g ↦ ?_⟩
    have hrr' : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
    have hg_r' : MemLp (g : ℝ → ℝ) (ENNReal.ofReal (r / (r - 1))) (timeMeasure T) :=
      (Lp.memLp g).mono_exponent le_top
    exact h.tendsto_integral_mul_of_strong hrr' (fun _ ↦ hg_r') hg_r' (by simp)

/-- A curve continuous on `[0, T]` is `timeMeasure T`-a.e. measurable. -/
lemma aemeasurable_of_continuousOn_timeMeasure {U : Type*} [TopologicalSpace U]
    [MeasurableSpace U] [BorelSpace U] {T : ℝ} {u : ℝ → U}
    (hu : ContinuousOn u (Icc 0 T)) :
    AEMeasurable u (timeMeasure T) :=
  (hu.aemeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)

private lemma Icc_subset_closure_Ioo_of_ae {T : ℝ} (hT : 0 < T) {S : Set ℝ}
    (hS : ∀ᵐ t ∂timeMeasure T, t ∈ S) :
    Icc 0 T ⊆ closure (Ioo 0 T ∩ S) := by
  have hS' : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T ∩ S := (ae_restrict_mem measurableSet_Ioo).and hS
  have hIoo : Ioo 0 T ⊆ closure (Ioo 0 T ∩ S) := fun t ht ↦ by
    rw [_root_.mem_closure_iff]
    intro O hO htO; by_contra! hempty
    have hpos : 0 < volume (O ∩ Ioo 0 T) :=
      (hO.inter isOpen_Ioo).measure_pos volume ⟨t, htO, ht⟩
    have hsub : O ∩ Ioo 0 T ⊆ Ioo 0 T ∩ (Ioo 0 T ∩ S)ᶜ := fun s hs ↦
      ⟨hs.2, fun hsS ↦ Set.notMem_empty s (hempty ▸ ⟨hs.1, hsS⟩)⟩
    have hzero : volume (Ioo 0 T ∩ (Ioo 0 T ∩ S)ᶜ) = 0 := by
      have h1 : timeMeasure T (Ioo 0 T ∩ S)ᶜ = 0 := ae_iff.1 hS'
      rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h1
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans_eq hzero) zero_le)
  simpa only [closure_Ioo hT.ne, closure_closure] using closure_mono hIoo

private lemma continuousOn_ae_eq_imp_eq {U : Type*} [TopologicalSpace U] [T2Space U] {T : ℝ}
    (hT : 0 < T) {u v : ℝ → U} (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hae : u =ᵐ[timeMeasure T] v) :
    ∀ t ∈ Icc 0 T, u t = v t := by
  have hS_dense := Icc_subset_closure_Ioo_of_ae hT (S := {t | u t = v t}) hae
  intro t ht
  obtain ⟨t_seq, htS, ht_lim⟩ := mem_closure_iff_seq_limit.1 (hS_dense ht)
  have ht_nhds : Tendsto t_seq atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (htS n).1)
  have h1 : Tendsto (fun n ↦ u (t_seq n)) atTop (𝓝 (u t)) := (hu t ht).tendsto.comp ht_nhds
  have h2 : Tendsto (fun n ↦ v (t_seq n)) atTop (𝓝 (v t)) := (hv t ht).tendsto.comp ht_nhds
  have heq : (fun n ↦ u (t_seq n)) = fun n ↦ v (t_seq n) := funext fun n ↦ (htS n).2
  rw [heq] at h1; exact tendsto_nhds_unique h1 h2

/-- Uniform lower bound `-(φ (u 0)).toReal ≤ functionalF ψ φ T α u` when
`u 0 ∈ effectiveDomain φ`. -/
lemma functionalF_ge_neg_toReal {U : Type*} [PseudoMetricSpace U] (ψ : ℝ → ℝ)
    {φ : U → EReal} (hφ : IsDrivingEnergy φ) (T : ℝ) (α : ℝ → ℝ) {u : ℝ → U}
    (hu0 : u 0 ∈ effectiveDomain φ) :
    ((-(φ (u 0)).toReal : ℝ) : EReal) ≤ functionalF ψ φ T α u := by
  have hφ0 := eReal_coe_eq_self ((mem_effectiveDomain_iff φ (u 0)).1 hu0) (hφ.ne_bot _)
  have h1 : ((-(φ (u 0)).toReal : ℝ) : EReal) ≤ φ (u T) - φ (u 0) := by
    rw [hφ0, sub_eq_add_neg, ← EReal.coe_neg]; exact le_add_of_nonneg_left (hφ.nonneg _)
  rw [functionalF_def]
  exact h1.trans ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
    (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))

/-- The metric derivative of a `p`-absolutely continuous curve is finite `timeMeasure T`-a.e. -/
lemma ae_metricDerivative_lt_top {U : Type*} [PseudoMetricSpace U] {p T : ℝ}
    (hp : 1 ≤ p) (hT : 0 < T) {u : ℝ → U} (hu : MemACp p T u) :
    ∀ᵐ r ∂timeMeasure T, TauCeti.metricDerivative u r < ∞ := by
  rw [timeMeasure_eq_restrict_uIoc hT.le]
  have hAC := hu.absolutelyContinuousOnInterval hp hT.le
  exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne

/-- Composition of `extPsi ψ` with the metric derivative of `u` is `timeMeasure T`-a.e.
measurable. -/
lemma aemeasurable_extPsi_metricDerivative {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    {u : ℝ → U} (hu : MemACp p T u) :
    AEMeasurable (fun r ↦ extPsi ψ (TauCeti.metricDerivative u r)) (timeMeasure T) :=
  (continuous_extPsi hψ).measurable.comp_aemeasurable ((timeMeasure_eq_restrict_uIoc hT.le).symm ▸
    (hu.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le).aemeasurable_metricDerivative)

private lemma lintegral_rpow_enorm_lt_top_of_memLp {r T : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) (timeMeasure T)) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂timeMeasure T < ∞ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hr_real : 0 < (ENNReal.ofReal r).toReal := ENNReal.toReal_pos hr0 ENNReal.ofReal_ne_top
  have h1 := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' hr0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable] at h1
  have h2 := ENNReal.rpow_lt_top_of_nonneg hr_real.le h1.ne
  rwa [← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr_real, ENNReal.toReal_ofReal hr.le] at h2

/-- Integrability of `|f| ^ r` on `(0, T)` from `MemLp f (ENNReal.ofReal r) (timeMeasure T)`. -/
lemma integrable_abs_rpow_of_memLp {r T : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal r) (timeMeasure T)) :
    Integrable (fun x ↦ |f x| ^ r) (timeMeasure T) := by
  refine ⟨((continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).measurable.comp_aemeasurable
    hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  convert lintegral_rpow_enorm_lt_top_of_memLp hr hf using 3 with x
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

private lemma lintegral_linear_rpow_enorm_lt_top {r C₁ C₂ T : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal r) (timeMeasure T)) :
    ∫⁻ x, (ENNReal.ofReal C₁ * ‖f x‖ₑ ^ r + ENNReal.ofReal C₂) ∂timeMeasure T < ∞ := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  have hm_pow : AEMeasurable (fun x ↦ ‖f x‖ₑ ^ r) (timeMeasure T) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).measurable.comp_aemeasurable
        hf.aestronglyMeasurable.aemeasurable)).congr (Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le])
  rw [lintegral_add_left' (hm_pow.const_mul _), lintegral_const_mul'' _ hm_pow, lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_rpow_enorm_lt_top_of_memLp hr hf),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩

/-- Finiteness of `∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r))` for
`α ∈ L^{p'}(0, T)`. -/
lemma lintegral_ofReal_psiStar_ne_top {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsDissipationPotential p p' c_ψ ψ) {α : ℝ → ℝ}
    (hα : MemLp α (ENNReal.ofReal p') (timeMeasure T)) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≠ ∞ := by
  have hp'_pos : 0 < p' := zero_lt_one.trans hψ.one_lt_p'
  let C₁ : ℝ := (p' * (c_ψ * p) ^ (p' - 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_pos hψ.holderConjugate.symm.pos
    (Real.rpow_pos_of_pos (mul_pos hψ.c_pos hψ.holderConjugate.pos) (p' - 1))).le
  refine (lt_of_le_of_lt (lintegral_mono fun r ↦ ?_)
    (lintegral_linear_rpow_enorm_lt_top (C₁ := C₁) (C₂ := c_ψ⁻¹) hp'_pos hα)).ne
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'_pos.le,
    ← ENNReal.ofReal_mul hC₁_nn, ← ENNReal.ofReal_add (by positivity) (inv_nonneg.2 hψ.c_pos.le)]
  exact ENNReal.ofReal_le_ofReal (psiStar_le_rpow hψ _)

/-- Finiteness of `∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)` for
`u ∈ AC^p([0, T]; U)`. -/
lemma lintegral_extPsi_metricDerivative_ne_top {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    {u : ℝ → U} (hu : MemACp p T u) :
    ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ := by
  have hp_pos : 0 < p := zero_lt_one.trans hψ.one_lt_p
  let C₁ : ℝ := (p * (c_ψ * p') ^ (p - 1))⁻¹
  have hC₁_nn : 0 ≤ C₁ := inv_nonneg.2 (mul_pos hψ.holderConjugate.pos
    (Real.rpow_pos_of_pos (mul_pos hψ.c_pos hψ.holderConjugate.symm.pos) (p - 1))).le
  refine (lt_of_le_of_lt (lintegral_mono_ae ((ae_metricDerivative_lt_top hψ.one_lt_p.le hT hu).mono
    fun r hr ↦ ?_)) (lintegral_linear_rpow_enorm_lt_top (C₁ := C₁) (C₂ := c_ψ⁻¹) hp_pos
      (hu.memLp_metricDerivative hψ.one_lt_p.le hT.le))).ne
  rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, ← ENNReal.ofReal_mul hC₁_nn,
    ← ENNReal.ofReal_add (by positivity) (inv_nonneg.2 hψ.c_pos.le)]
  exact ENNReal.ofReal_le_ofReal (psi_le_rpow hψ _)

private lemma lintegral_rpow_le_of_coercive_lintegral {c_ψ T B : ℝ} (hc : 0 < c_ψ) (hT : 0 < T)
    (hB : 0 ≤ B) {f : ℝ → ℝ} {g : ℝ → ℝ≥0∞} (hg_meas : AEMeasurable g (timeMeasure T))
    (hpt : ∀ᵐ r ∂timeMeasure T, ENNReal.ofReal (f r) ≤
      ENNReal.ofReal c_ψ⁻¹ * g r + ENNReal.ofReal c_ψ⁻¹ * ENNReal.ofReal c_ψ⁻¹)
    (hI : ∫⁻ r in Ioo 0 T, g r ≤ ENNReal.ofReal B) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (f r) ≤ ENNReal.ofReal (c_ψ⁻¹ * (B + T * c_ψ⁻¹)) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  have hc_nn : 0 ≤ c_ψ⁻¹ := inv_nonneg.2 hc.le
  calc ∫⁻ r in Ioo 0 T, ENNReal.ofReal (f r)
      ≤ ∫⁻ r in Ioo 0 T,
          (ENNReal.ofReal c_ψ⁻¹ * g r + ENNReal.ofReal c_ψ⁻¹ * ENNReal.ofReal c_ψ⁻¹) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal c_ψ⁻¹ * (∫⁻ r in Ioo 0 T, g r) +
          ENNReal.ofReal c_ψ⁻¹ * (ENNReal.ofReal c_ψ⁻¹ * timeMeasure T univ) := by
        rw [lintegral_add_left' (hg_meas.const_mul _), lintegral_const_mul'' _ hg_meas,
          lintegral_const, mul_assoc]
    _ ≤ ENNReal.ofReal c_ψ⁻¹ * ENNReal.ofReal B +
          ENNReal.ofReal c_ψ⁻¹ * (ENNReal.ofReal c_ψ⁻¹ * ENNReal.ofReal T) := by
        rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; gcongr
    _ = ENNReal.ofReal (c_ψ⁻¹ * (B + T * c_ψ⁻¹)) := by
        rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul hc_nn,
          ← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

private lemma lintegral_rpow_le_of_lintegral_psi_le {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T B : ℝ} {ψ : ℝ → ℝ} {u : ℝ → U}
    (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T) (hB : 0 ≤ B)
    (hu_acp : MemACp p T u)
    (hI : ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≤ ENNReal.ofReal B) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (|(TauCeti.metricDerivative u r).toReal| ^ p) ≤
      ENNReal.ofReal (c_ψ⁻¹ * (B + T * c_ψ⁻¹)) := by
  have hc_nn : 0 ≤ c_ψ⁻¹ := inv_nonneg.2 hψ.c_pos.le
  refine lintegral_rpow_le_of_coercive_lintegral hψ.c_pos hT hB
    (aemeasurable_extPsi_metricDerivative hψ hT hu_acp) ?_ hI
  filter_upwards [ae_metricDerivative_lt_top hψ.one_lt_p.le hT hu_acp] with r hr
  rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne, ← mul_add,
    ← ENNReal.ofReal_add (hψ.nonneg _) hc_nn, ← ENNReal.ofReal_mul hc_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul :=
    mul_le_mul_of_nonneg_left (psi_ge_rpow hψ (TauCeti.metricDerivative u r).toReal) hc_nn
  rw [mul_sub, inv_mul_cancel_left₀ hψ.c_pos.ne'] at hmul; linarith

private lemma lintegral_rpow_le_of_lintegral_psiStar_le {p p' c_ψ T B : ℝ} {ψ : ℝ → ℝ}
    {α : ℝ → ℝ} (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T) (hB : 0 ≤ B)
    (hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T))
    (hI : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≤ ENNReal.ofReal B) :
    ∫⁻ r in Ioo 0 T, ENNReal.ofReal (|α r| ^ p') ≤
      ENNReal.ofReal (c_ψ⁻¹ * (B + T * c_ψ⁻¹)) := by
  have hc_nn : 0 ≤ c_ψ⁻¹ := inv_nonneg.2 hψ.c_pos.le
  refine lintegral_rpow_le_of_coercive_lintegral hψ.c_pos hT hB
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_psiStar hψ).measurable.comp_aemeasurable
        hα_lp.aestronglyMeasurable.aemeasurable)) (Eventually.of_forall fun r ↦ ?_) hI
  dsimp only [Function.comp_apply]
  rw [← mul_add, ← ENNReal.ofReal_add (psiStar_nonneg hψ _) hc_nn, ← ENNReal.ofReal_mul hc_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul := mul_le_mul_of_nonneg_left (psiStar_ge_rpow hψ (α r)) hc_nn
  rw [mul_sub, inv_mul_cancel_left₀ hψ.c_pos.ne'] at hmul; linarith

private lemma functionalF_le_coe_bounds {U : Type*} [PseudoMetricSpace U]
    {p p' c_ψ T C : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    {α : ℝ → ℝ} {u : ℝ → U}
    (hα_lp : MemLp α (ENNReal.ofReal p') (timeMeasure T)) (hu_acp : MemACp p T u)
    (hu0 : u 0 ∈ effectiveDomain φ)
    (hF : functionalF ψ φ T α u ≤ (C : EReal)) :
    φ (u T) ≠ ⊤ ∧
      (φ (u T)).toReal +
        (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
        (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r))).toReal ≤
          C + (φ (u 0)).toReal ∧
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (|(TauCeti.metricDerivative u r).toReal| ^ p)) ≤
        ENNReal.ofReal (c_ψ⁻¹ * (max (C + (φ (u 0)).toReal) 0 + T * c_ψ⁻¹)) ∧
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (|α r| ^ p')) ≤
        ENNReal.ofReal (c_ψ⁻¹ * (max (C + (φ (u 0)).toReal) 0 + T * c_ψ⁻¹)) := by
  have hφ0 := eReal_coe_eq_self ((mem_effectiveDomain_iff φ (u 0)).1 hu0) (hφ.ne_bot _)
  have hdiff_bot : φ (u T) - φ (u 0) ≠ ⊥ := by
    rw [hφ0, sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot _, EReal.coe_ne_bot _⟩
  have hφT_top : φ (u T) ≠ ⊤ := fun htop ↦ by
    rw [functionalF_def, htop, hφ0, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hF
    exact not_le_of_gt (EReal.coe_lt_top C) hF
  have hI_psi : ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ := fun htop ↦ by
    rw [functionalF_def, htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot hdiff_bot,
      EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at hF
    exact not_le_of_gt (EReal.coe_lt_top C) hF
  have hI_star : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) ≠ ∞ := fun htop ↦ by
    rw [functionalF_def, htop, EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot
        (EReal.add_ne_bot_iff.2 ⟨hdiff_bot, EReal.coe_ennreal_ne_bot _⟩)] at hF
    exact not_le_of_gt (EReal.coe_lt_top C) hF
  have hφT := eReal_coe_eq_self hφT_top (hφ.ne_bot _)
  have hφT_nn : 0 ≤ (φ (u T)).toReal := EReal.coe_le_coe_iff.1 (hφT ▸ hφ.nonneg _)
  rw [functionalF_def, hφT, hφ0, ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hI_psi,
    ← EReal.coe_ennreal_toReal hI_star, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hF
  have hsum_le : (φ (u T)).toReal +
      (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal +
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r))).toReal ≤ C + (φ (u 0)).toReal := by
    linarith
  set B : ℝ := max (C + (φ (u 0)).toReal) 0
  have hI_psi_le : (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)) ≤
      ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hI_psi]
    refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ C + (φ (u 0)).toReal).trans (le_max_left _ 0))
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)))]
  have hI_star_le : (∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r))) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hI_star]
    refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ C + (φ (u 0)).toReal).trans (le_max_left _ 0))
    linarith [ENNReal.toReal_nonneg (a := ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r))]
  exact ⟨hφT_top, hsum_le,
    lintegral_rpow_le_of_lintegral_psi_le hψ hT (le_max_right _ 0) hu_acp hI_psi_le,
    lintegral_rpow_le_of_lintegral_psiStar_le hψ hT (le_max_right _ 0) hα_lp hI_star_le⟩

end Helpers

/-! ### Corollary 5.2: Lower Semicontinuity of `𝓕`, `𝓖`, and `𝓗` -/

section GlobalFunctionalsLSC

private lemma le_liminf_comp_of_strictMono {α : Type*} [CompleteLinearOrder α] {u : ℕ → α}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    liminf u atTop ≤ liminf (fun k ↦ u (σ k)) atTop := by
  rw [le_liminf_iff]
  intro y hy
  exact hσ.tendsto_atTop.eventually (eventually_lt_of_lt_liminf hy)

private lemma lintegral_extPsi_le_liminf_of_ae_tendsto {U : Type*} [MetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hu_seq_acp : ∀ j, MemACp p T (u_seq j)) (hu_acp : MemACp p T u)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t))) :
    ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≤
      liminf (fun j ↦ ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative (u_seq j) r)) atTop := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_timeMeasure'' T
  set L : ℝ≥0∞ :=
    liminf (fun j ↦ ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative (u_seq j) r)) atTop
  rcases eq_or_ne L ∞ with hL | hL
  · rw [hL]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : L < L + (ε : ℝ≥0∞) := ENNReal.lt_add_right hL (ENNReal.coe_ne_zero.2 hε.ne')
    obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hlt))
    have hsum_fin : L + (ε : ℝ≥0∞) ≠ ∞ := ENNReal.add_ne_top.2 ⟨hL, ENNReal.coe_ne_top⟩
    let C : ℝ := (L + (ε : ℝ≥0∞)).toReal
    have hC_eq : ENNReal.ofReal C = L + (ε : ℝ≥0∞) := ENNReal.ofReal_toReal hsum_fin
    obtain ⟨ξ, τ, hτ, hξ_weak⟩ := exists_subseq_tendstoWeakLp_of_lintegral_rpow_le hψ.one_lt_p
      (fun k ↦ ((hu_seq_acp (σ k)).memLp_metricDerivative hψ.one_lt_p.le
        hT.le).aestronglyMeasurable)
      ⟨c_ψ⁻¹ * (C + T * c_ψ⁻¹), fun k ↦ lintegral_rpow_le_of_lintegral_psi_le hψ hT
        ENNReal.toReal_nonneg (hu_seq_acp (σ k)) (hC_eq ▸ (hσ_lt k).le)⟩
    let ρ : ℕ → ℕ := σ ∘ τ
    have hρ : StrictMono ρ := hσ.comp hτ
    have hS_closure := Icc_subset_closure_Ioo_of_ae hT
      (S := {t | Tendsto (fun k ↦ u_seq (ρ k) t) atTop (𝓝 (u t))})
      (hu_ae.mono fun _ ht ↦ ht.comp hρ.tendsto_atTop)
    have hξ_int : IntervalIntegrable ξ volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1
        (hξ_weak.memLp_limit.integrable (by simpa using ENNReal.ofReal_le_ofReal hψ.one_lt_p.le))
    let Prim : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, ξ r
    have hPrim_cont : ContinuousOn Prim (Icc 0 T) := uIcc_of_le hT.le ▸
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hξ_int
        left_mem_uIcc).continuousOn
    have hPrim_sub : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
        Prim b - Prim a = ∫ r in a..b, ξ r := fun {a b} ha hb ↦ by
      have ha_u : a ∈ uIcc 0 T := uIcc_of_le hT.le ▸ ha
      have hb_u : b ∈ uIcc 0 T := uIcc_of_le hT.le ▸ hb
      dsimp only [Prim]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hξ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_u))
        (hξ_int.mono_set (uIcc_subset_uIcc ha_u hb_u))]
    have hu_cont : ContinuousOn u (Icc 0 T) := hu_acp.continuousOn hψ.one_lt_p.le hT.le
    have hbd_u : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ T → dist (u a) (u b) ≤ ∫ r in a..b, ξ r := by
      intro a b ha hab hb
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ha_mem : a ∈ Icc 0 T := ⟨ha, hab.trans hb⟩
        have hb_mem : b ∈ Icc 0 T := ⟨ha.trans hab, hb⟩
        obtain ⟨a_seq, haS, ha_lim⟩ := mem_closure_iff_seq_limit.1 (hS_closure ha_mem)
        obtain ⟨b_seq, hbS, hb_lim⟩ := mem_closure_iff_seq_limit.1 (hS_closure hb_mem)
        have hev_lt : ∀ᶠ n in atTop, a_seq n < b_seq n := ha_lim.eventually_lt hb_lim hlt
        have ha_icc : ∀ n, a_seq n ∈ Icc 0 T := fun n ↦ Ioo_subset_Icc_self (haS n).1
        have hb_icc : ∀ n, b_seq n ∈ Icc 0 T := fun n ↦ Ioo_subset_Icc_self (hbS n).1
        have ha_nhds : Tendsto a_seq atTop (𝓝[Icc 0 T] a) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
            (Eventually.of_forall ha_icc)
        have hb_nhds : Tendsto b_seq atTop (𝓝[Icc 0 T] b) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
            (Eventually.of_forall hb_icc)
        have hlhs : Tendsto (fun n ↦ dist (u (a_seq n)) (u (b_seq n))) atTop
            (𝓝 (dist (u a) (u b))) :=
          ((hu_cont a ha_mem).tendsto.comp ha_nhds).dist ((hu_cont b hb_mem).tendsto.comp hb_nhds)
        have hrhs : Tendsto (fun n ↦ ∫ r in (a_seq n)..(b_seq n), ξ r) atTop
            (𝓝 (∫ r in a..b, ξ r)) := by
          have hsub_lim : Tendsto (fun n ↦ Prim (b_seq n) - Prim (a_seq n)) atTop
              (𝓝 (Prim b - Prim a)) :=
            ((hPrim_cont b hb_mem).tendsto.comp hb_nhds).sub
              ((hPrim_cont a ha_mem).tendsto.comp ha_nhds)
          simpa only [fun n ↦ hPrim_sub (ha_icc n) (hb_icc n), hPrim_sub ha_mem hb_mem] using
            hsub_lim
        refine le_of_tendsto_of_tendsto hlhs hrhs (hev_lt.mono fun n hn ↦ ?_)
        exact le_of_tendsto_of_tendsto ((haS n).2.dist (hbS n).2)
          (hξ_weak.tendsto_intervalIntegral (ha_icc n).1 hn.le (hb_icc n).2)
          (Eventually.of_forall fun m ↦
            (hu_seq_acp (ρ m)).dist_le_integral_metricDerivative hψ.one_lt_p.le hT.le
              (ha_icc n).1 hn.le (hb_icc n).2)
    have hae_md_le := ae_metricDerivative_le hψ.one_lt_p.le hT.le hξ_weak.memLp_limit hbd_u
    have h1 : ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) ≤
        ∫⁻ r in Ioo 0 T, ENNReal.ofReal (ψ (ξ r)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_metricDerivative_lt_top hψ.one_lt_p.le hT hu_acp, hae_md_le] with r hr hle
      rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
      exact ENNReal.ofReal_le_ofReal
        ((monotoneOn_psi_Ici hψ) ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hle) hle)
    have h2 : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (ψ (ξ r)) ≤
        liminf (fun m ↦ ∫⁻ r in Ioo 0 T,
          ENNReal.ofReal (ψ (TauCeti.metricDerivative (u_seq (ρ m)) r).toReal)) atTop :=
      hξ_weak.lintegral_ofReal_le_liminf hψ.contDiff.continuous hψ.convexOn
    have h3 : ∀ m, (∫⁻ r in Ioo 0 T,
          ENNReal.ofReal (ψ (TauCeti.metricDerivative (u_seq (ρ m)) r).toReal)) ≤
        ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative (u_seq (ρ m)) r) := fun m ↦
      lintegral_mono fun r ↦ by
        by_cases htop : TauCeti.metricDerivative (u_seq (ρ m)) r = ∞ <;> simp [extPsi_def, htop]
    have h4 : liminf (fun m ↦ ∫⁻ r in Ioo 0 T,
          extPsi ψ (TauCeti.metricDerivative (u_seq (ρ m)) r)) atTop ≤ L + (ε : ℝ≥0∞) :=
      liminf_le_of_frequently_le (Frequently.of_forall fun m ↦ (hσ_lt (τ m)).le)
    exact h1.trans (h2.trans ((liminf_le_liminf (Eventually.of_forall h3)).trans h4))

/-- Characterization of `x ≤ L` in `EReal` (`L ≠ ⊤`) via real upper bounds strictly above `L`. -/
lemma le_of_forall_lt_coe_le {x L : EReal} (hL : L ≠ ⊤)
    (h : ∀ C : ℝ, L < (C : EReal) → x ≤ (C : EReal)) :
    x ≤ L := by
  cases hL_val : L with
  | top => exact absurd hL_val hL
  | bot =>
    rw [le_bot_iff]
    cases hx : x with
    | bot => rfl
    | top =>
      have h1 := h 0 (hL_val ▸ EReal.bot_lt_coe 0); rw [hx] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top 0))
    | coe r =>
      have h1 := h (r - 1) (hL_val ▸ EReal.bot_lt_coe _)
      rw [hx, EReal.coe_le_coe_iff] at h1; linarith
  | coe r =>
    by_contra! hgt
    cases hx : x with
    | bot => rw [hx] at hgt; exact not_lt_of_ge bot_le hgt
    | top =>
      have h1 := h (r + 1) (hL_val ▸ EReal.coe_lt_coe_iff.2 (by linarith))
      rw [hx] at h1
      exact not_le_of_gt (EReal.coe_lt_top _) h1
    | coe s =>
      rw [hx, EReal.coe_lt_coe_iff] at hgt
      have h1 := h ((r + s) / 2) (hL_val ▸ EReal.coe_lt_coe_iff.2 (by linarith))
      rw [hx, EReal.coe_le_coe_iff] at h1; linarith

/-- Transfer a real upper bound in `EReal` on a coerced `ℝ≥0∞` to `b ≤ ENNReal.ofReal C`. -/
lemma ennreal_le_ofReal_of_coe_ereal_le {b : ℝ≥0∞} {C : ℝ}
    (h : ((b : ℝ≥0∞) : EReal) ≤ (C : EReal)) :
    b ≤ ENNReal.ofReal C := by
  have hb_fin : b ≠ ∞ := by rintro rfl; simp at h
  rw [← EReal.coe_ennreal_toReal hb_fin, EReal.coe_le_coe_iff] at h
  rw [← ENNReal.ofReal_toReal hb_fin]; exact ENNReal.ofReal_le_ofReal h

private lemma ereal_add_coe_ennreal_le_liminf {a₀ : EReal} {a : ℕ → EReal}
    {b₀ : ℝ≥0∞} {b : ℕ → ℝ≥0∞}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_le : a₀ ≤ liminf a atTop) (hb_le : b₀ ≤ liminf b atTop) :
    a₀ + (b₀ : EReal) ≤ liminf (fun k ↦ a k + (b k : EReal)) atTop := by
  set L : EReal := liminf (fun k ↦ a k + (b k : EReal)) atTop
  have hL_nn : 0 ≤ L := le_liminf_of_le (h := Eventually.of_forall fun k ↦
    add_nonneg (ha_nn k) (EReal.coe_ennreal_nonneg _))
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]; exact le_top
  · refine le_of_forall_lt_coe_le hL fun C hlt ↦ ?_
    obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hlt))
    have ha_sub : a₀ ≤ liminf (fun k ↦ a (σ k)) atTop :=
      ha_le.trans (le_liminf_comp_of_strictMono hσ)
    have hb_sub : b₀ ≤ liminf (fun k ↦ b (σ k)) atTop :=
      hb_le.trans (le_liminf_comp_of_strictMono hσ)
    have ha_ub : ∀ k, a (σ k) ≤ (C : EReal) := fun k ↦
      (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans (hσ_lt k).le
    have hb_ub : ∀ k, b (σ k) ≤ ENNReal.ofReal C := fun k ↦
      ennreal_le_ofReal_of_coe_ereal_le ((le_add_of_nonneg_left (ha_nn (σ k))).trans (hσ_lt k).le)
    have hb0_fin : b₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hb_sub.trans (liminf_le_of_frequently_le (Frequently.of_forall hb_ub)))
    have ha0_top : a₀ ≠ ⊤ := fun htop ↦ by
      rw [htop] at ha_sub
      obtain ⟨k, hk⟩ := (eventually_lt_of_lt_liminf ((EReal.coe_lt_top C).trans_le ha_sub)).exists
      exact (hk.trans_le (ha_ub k)).false
    rcases eq_or_ne a₀ ⊥ with ha0_bot | ha0_bot
    · rw [ha0_bot, EReal.bot_add]; exact bot_le
    · have ha_fin : ∀ k, a (σ k) ≠ ⊤ := fun k htop ↦ by
        have h1 := ha_ub k; rw [htop] at h1; exact not_le_of_gt (EReal.coe_lt_top C) h1
      have hsum_k : ∀ k, (a (σ k)).toReal + (b (σ k)).toReal ≤ C := fun k ↦ by
        have hlt_k := hσ_lt k
        rw [eReal_coe_eq_self (ha_fin k) (ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (ha_nn _))),
          ← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb_ub k)),
          ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt_k
        exact hlt_k.le
      have hev_a : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, a₀.toReal - δ ≤ (a (σ k)).toReal :=
        fun δ hδ ↦ by
          have hlt_d : ((a₀.toReal - δ : ℝ) : EReal) < a₀ := by
            conv_rhs => rw [eReal_coe_eq_self ha0_top ha0_bot]
            rw [EReal.coe_lt_coe_iff]; linarith
          refine (eventually_lt_of_lt_liminf (hlt_d.trans_le ha_sub)).mono fun k hk ↦ ?_
          conv_rhs at hk =>
            rw [eReal_coe_eq_self (ha_fin k)
              (ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (ha_nn _)))]
          exact (EReal.coe_lt_coe_iff.1 hk).le
      have hev_b : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, b₀.toReal - δ ≤ (b (σ k)).toReal :=
        fun δ hδ ↦ by
          rcases eq_or_lt_of_le ENNReal.toReal_nonneg with h0 | hpos
          · exact Eventually.of_forall fun k ↦ by linarith [ENNReal.toReal_nonneg (a := b (σ k))]
          · have hm_lt : ENNReal.ofReal (b₀.toReal - δ) < b₀ := by
              conv_rhs => rw [← ENNReal.ofReal_toReal hb0_fin]
              exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
            refine (eventually_lt_of_lt_liminf (hm_lt.trans_le hb_sub)).mono fun k hk ↦ ?_
            have hfin_k := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb_ub k)
            conv_rhs at hk => rw [← ENNReal.ofReal_toReal hfin_k]
            by_contra! hlt_k
            exact not_le_of_gt hk (ENNReal.ofReal_le_ofReal hlt_k.le)
      have hreal : a₀.toReal + b₀.toReal ≤ C := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨k, hka, hkb⟩ := ((hev_a (δ / 2) (by positivity)).and
          (hev_b (δ / 2) (by positivity))).exists
        linarith [hsum_k k]
      rw [eReal_coe_eq_self ha0_top ha0_bot, ← EReal.coe_ennreal_toReal hb0_fin, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact hreal

private lemma ereal_sub_add_add (x y z w : EReal) :
    x - y + z + w = (x + z + w) - y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm x (-y) z, add_right_comm (x + z) (-y) w]

/-- Lower semicontinuity of `functionalF` along sequences of admissible trajectories. -/
lemma functionalF_le_liminf_aux {U : Type*} [MetricSpace U]
    {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hα : TendstoWeakLp p' T α_seq α)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hu_init : u 0 = u₀) (hu_acp : MemACp p T u)
    (hu_T : Tendsto (fun j ↦ u_seq j T) atTop (𝓝 (u T))) :
    functionalF ψ φ T α u ≤ liminf (fun j ↦ functionalF ψ φ T (α_seq j) (u_seq j)) atTop := by
  let S : ℕ → EReal := fun j ↦ φ (u_seq j T) +
    ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative (u_seq j) r) : ℝ≥0∞) : EReal) +
    ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_seq j r)) : ℝ≥0∞) : EReal)
  let S₀ : EReal := φ (u T) +
    ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
    ((∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) : ℝ≥0∞) : EReal)
  have h12 := ereal_add_coe_ennreal_le_liminf (fun _ ↦ hφ.nonneg _)
    ((hφ.lowerSemicontinuous.le_liminf (u T)).trans (liminf_le_liminf_of_le hu_T))
    (lintegral_extPsi_le_liminf_of_ae_tendsto hψ hT (fun j ↦ (hadm_seq j).2.1) hu_acp hu_ae)
  have hS0_le : S₀ ≤ liminf S atTop := ereal_add_coe_ennreal_le_liminf
    (fun _ ↦ add_nonneg (hφ.nonneg _) (EReal.coe_ennreal_nonneg _)) h12
    (hα.lintegral_ofReal_le_liminf (continuous_psiStar hψ) (convexOn_psiStar hψ))
  have hF_eq : ∀ j, functionalF ψ φ T (α_seq j) (u_seq j) = S j - φ u₀ := fun j ↦ by
    have hj0 : u_seq j 0 = u₀ := (hadm_seq j).2.2
    rw [functionalF_def, hj0]; exact ereal_sub_add_add _ _ _ _
  have hF0_eq : functionalF ψ φ T α u = S₀ - φ u₀ := by
    rw [functionalF_def, hu_init]; exact ereal_sub_add_add _ _ _ _
  rw [hF0_eq]; simp_rw [hF_eq]
  by_cases hφ0_top : φ u₀ = ⊤
  · rw [hφ0_top, EReal.sub_top]; exact bot_le
  · rw [eReal_coe_eq_self hφ0_top (hφ.ne_bot _), le_liminf_iff]
    intro y hy
    have hS_nn : ∀ j, 0 ≤ S j := fun j ↦
      add_nonneg (add_nonneg (hφ.nonneg _) (EReal.coe_ennreal_nonneg _))
        (EReal.coe_ennreal_nonneg _)
    have hy' : y + ((φ u₀).toReal : EReal) < S₀ := by
      cases y with
      | bot =>
        rw [EReal.bot_add]
        exact (EReal.bot_lt_coe 0).trans_le
          (add_nonneg (add_nonneg (hφ.nonneg _) (EReal.coe_ennreal_nonneg _))
            (EReal.coe_ennreal_nonneg _))
      | top => exact absurd hy (not_lt_of_ge le_top)
      | coe r =>
        cases hS : S₀ with
        | bot =>
          have hS0_nn : 0 ≤ S₀ :=
            add_nonneg (add_nonneg (hφ.nonneg _) (EReal.coe_ennreal_nonneg _))
              (EReal.coe_ennreal_nonneg _)
          rw [hS] at hS0_nn; exact absurd hS0_nn (not_le_of_gt (EReal.bot_lt_coe 0))
        | top => exact EReal.coe_lt_top _
        | coe s =>
          rw [hS, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hy
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
    refine (eventually_lt_of_lt_liminf (hy'.trans_le hS0_le)
      ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩).mono fun j hj ↦ ?_
    cases y with
    | bot =>
      rw [bot_lt_iff_ne_bot, sub_eq_add_neg, ← EReal.coe_neg]
      exact EReal.add_ne_bot_iff.2
        ⟨ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le (hS_nn j)), EReal.coe_ne_bot _⟩
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe r =>
      have hSj_nn := hS_nn j
      cases hSj : S j with
      | bot => rw [hSj] at hSj_nn; exact absurd hSj_nn (not_le_of_gt (EReal.bot_lt_coe 0))
      | top => rw [EReal.top_sub_coe]; exact EReal.coe_lt_top _
      | coe s =>
        rw [hSj, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hj
        rw [← EReal.coe_sub, EReal.coe_lt_coe_iff]; linarith

/-- Lower semicontinuity of `𝓕` along admissible sequences with vanishing action-error functional
`𝓔` (Corollary 5.2, `\label{prop:FFlsc}`, equation `(5.2)`). -/
theorem functionalF_le_liminf_of_functionalEMeas_eq_zero {U : Type*} [MetricSpace U]
    [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T)
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hα : TendstoWeakLp p' T α_seq α)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hu_init : u 0 = u₀) (hu_acp : MemACp p T u)
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r)
    (hu_T : Tendsto (fun j ↦ u_seq j T) atTop (𝓝 (u T)))
    (hE_seq : ∀ j, functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) = 0) :
    functionalEMeas q μ₀ φ T α u = 0 ∧
      (α, u) ∈ admissibleTrajectories p p' T u₀ ∧
      functionalF ψ φ T α u ≤ liminf (fun j ↦ functionalF ψ φ T (α_seq j) (u_seq j)) atTop := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have hE_le := functionalEMeas_le_liminf hφ hψ.holderConjugate hq hμ₀ hT hα
    (fun j ↦ aemeasurable_of_continuousOn_timeMeasure
      ((hadm_seq j).2.1.continuousOn hψ.one_lt_p.le hT.le))
    (aemeasurable_of_continuousOn_timeMeasure (hu_acp.continuousOn hψ.one_lt_p.le hT.le))
    hu_ae hη hdist
  have hlim_E : liminf (fun j ↦ functionalEMeas q μ₀ φ T (α_seq j) (u_seq j)) atTop = 0 := by
    simp only [hE_seq, liminf_const]
  rw [hlim_E, nonpos_iff_eq_zero] at hE_le
  exact ⟨hE_le, ⟨hα.memLp_limit, hu_acp, hu_init⟩,
    functionalF_le_liminf_aux hφ hψ hT hadm_seq hα hu_ae hu_init hu_acp hu_T⟩

/-- Lower semicontinuity of the constrained functional `𝓖` along admissible sequences
(Corollary 5.2, `\label{prop:FFlsc}`). -/
theorem functionalG_le_liminf {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T)
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hα : TendstoWeakLp p' T α_seq α)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hu_init : u 0 = u₀) (hu_acp : MemACp p T u)
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r)
    (hu_T : Tendsto (fun j ↦ u_seq j T) atTop (𝓝 (u T))) :
    functionalG q μ₀ ψ φ T α u ≤
      liminf (fun j ↦ functionalG q μ₀ ψ φ T (α_seq j) (u_seq j)) atTop := by
  set L : EReal := liminf (fun j ↦ functionalG q μ₀ ψ φ T (α_seq j) (u_seq j)) atTop
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]; exact le_top
  · refine le_of_forall_lt_coe_le hL fun C hlt ↦ ?_
    obtain ⟨σ, hσ, hσ_lt⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hlt))
    have hE_σ : ∀ k, functionalEMeas q μ₀ φ T (α_seq (σ k)) (u_seq (σ k)) = 0 := fun k ↦ by
      by_contra hnz
      have hk := hσ_lt k
      rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hk
      exact not_lt_of_gt (EReal.coe_lt_top C) hk
    obtain ⟨hE0, _, hF_le⟩ := functionalF_le_liminf_of_functionalEMeas_eq_zero hφ hψ hq hμ₀ hT
      (fun k ↦ hadm_seq (σ k)) (hα.comp_subseq hσ)
      (hu_ae.mono fun _ ht ↦ ht.comp hσ.tendsto_atTop) hu_init hu_acp
      (hη.comp_subseq hσ) (fun k s t hs hst ht ↦ hdist (σ k) hs hst ht)
      (hu_T.comp hσ.tendsto_atTop) hE_σ
    rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE0]
    exact hF_le.trans (liminf_le_of_frequently_le (Frequently.of_forall fun k ↦ by
      have hk := (hσ_lt k).le
      rwa [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ (hE_σ k)] at hk))

/-- Lower semicontinuity of the unconstrained functional `𝓗` along admissible sequences
(Corollary 5.2, `\label{prop:FFlsc}`). -/
theorem functionalH_le_liminf {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    {α_seq : ℕ → ℝ → ℝ} {α : ℝ → ℝ} {u_seq : ℕ → ℝ → U} {u : ℝ → U}
    {η_seq : ℕ → ℝ → ℝ} {η : ℝ → ℝ}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T)
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hα : TendstoWeakLp p' T α_seq α)
    (hu_ae : ∀ᵐ t ∂timeMeasure T, Tendsto (fun j ↦ u_seq j t) atTop (𝓝 (u t)))
    (hu_init : u 0 = u₀) (hu_acp : MemACp p T u)
    (hη : TendstoWeakLp 1 T η_seq η)
    (hdist : ∀ j ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      dist (u_seq j s) (u_seq j t) ≤ ∫ r in s..t, η_seq j r)
    (hu_T : Tendsto (fun j ↦ u_seq j T) atTop (𝓝 (u T))) :
    functionalH q μ₀ ψ φ T α u ≤
      liminf (fun j ↦ functionalH q μ₀ ψ φ T (α_seq j) (u_seq j)) atTop := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have hF_le := functionalF_le_liminf_aux hφ hψ hT hadm_seq hα hu_ae hu_init hu_acp hu_T
  have hM_le : max (functionalF ψ φ T α u) 0 ≤
      liminf (fun j ↦ max (functionalF ψ φ T (α_seq j) (u_seq j)) 0) atTop :=
    max_le (hF_le.trans (liminf_le_liminf (Eventually.of_forall fun _ ↦ le_max_left _ 0)))
      (le_liminf_of_le (h := Eventually.of_forall fun _ ↦ le_max_right _ 0))
  have hE_le := functionalEMeas_le_liminf hφ hψ.holderConjugate hq hμ₀ hT hα
    (fun j ↦ aemeasurable_of_continuousOn_timeMeasure
      ((hadm_seq j).2.1.continuousOn hψ.one_lt_p.le hT.le))
    (aemeasurable_of_continuousOn_timeMeasure (hu_acp.continuousOn hψ.one_lt_p.le hT.le))
    hu_ae hη hdist
  simpa only [functionalH_def] using
    ereal_add_coe_ennreal_le_liminf (fun _ ↦ le_max_right _ 0) hM_le hE_le

end GlobalFunctionalsLSC

/-! ### Proposition 5.3: Existence of Minimizers for `𝓖` and `𝓗` -/

section Minimization

/-- Compactness extraction for sequences in `K(u⁰)` with uniform upper bounds on `functionalF`
and `functionalEMeas`. -/
lemma exists_subseq_ae_convergent_of_functionalF_and_functionalEMeas_le {U : Type*}
    [MetricSpace U] [CompleteSpace U] [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T C B_E : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 0 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ) (hBE : 0 ≤ B_E)
    {α_seq : ℕ → ℝ → ℝ} {u_seq : ℕ → ℝ → U}
    (hadm_seq : ∀ j, (α_seq j, u_seq j) ∈ admissibleTrajectories p p' T u₀)
    (hF_le : ∀ j, functionalF ψ φ T (α_seq j) (u_seq j) ≤ (C : EReal))
    (hE_le : ∀ j, functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) ≤ ENNReal.ofReal B_E) :
    ∃ (α : ℝ → ℝ) (u : ℝ → U) (η : ℝ → ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧
      TendstoWeakLp p' T (fun k ↦ α_seq (σ k)) α ∧
      TendstoWeakLp p T (fun k r ↦ (TauCeti.metricDerivative (u_seq (σ k)) r).toReal) η ∧
      MemACp p T u ∧
      u 0 = u₀ ∧
      (∀ᵐ t ∂timeMeasure T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t))) ∧
      Tendsto (fun k ↦ u_seq (σ k) T) atTop (𝓝 (u T)) := by
  let _ : MeasurableSpace U := borel U
  have _ : BorelSpace U := ⟨rfl⟩
  have hbds : ∀ j,
      φ (u_seq j T) ≠ ⊤ ∧
      (φ (u_seq j T)).toReal ≤ C + (φ u₀).toReal ∧
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (|(TauCeti.metricDerivative (u_seq j) r).toReal| ^ p)) ≤
        ENNReal.ofReal (c_ψ⁻¹ * (max (C + (φ u₀).toReal) 0 + T * c_ψ⁻¹)) ∧
      (∫⁻ r in Ioo 0 T, ENNReal.ofReal (|α_seq j r| ^ p')) ≤
        ENNReal.ofReal (c_ψ⁻¹ * (max (C + (φ u₀).toReal) 0 + T * c_ψ⁻¹)) := fun j ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := functionalF_le_coe_bounds hφ hψ hT (hadm_seq j).1 (hadm_seq j).2.1
      ((hadm_seq j).2.2.symm ▸ hu₀) (hF_le j)
    rw [(hadm_seq j).2.2] at h2 h3 h4
    refine ⟨h1, ?_, h3, h4⟩
    linarith [ENNReal.toReal_nonneg (a :=
      ∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative (u_seq j) r)),
      ENNReal.toReal_nonneg (a := ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_seq j r)))]
  obtain ⟨α, σ₁, hσ₁, hα_weak⟩ := exists_subseq_tendstoWeakLp_of_lintegral_rpow_le hψ.one_lt_p'
    (fun j ↦ (hadm_seq j).1.aestronglyMeasurable)
    ⟨c_ψ⁻¹ * (max (C + (φ u₀).toReal) 0 + T * c_ψ⁻¹), fun j ↦ (hbds j).2.2.2⟩
  obtain ⟨η, σ₂, hσ₂, hη_weak⟩ := exists_subseq_tendstoWeakLp_of_lintegral_rpow_le hψ.one_lt_p
    (fun k ↦ ((hadm_seq (σ₁ k)).2.1.memLp_metricDerivative hψ.one_lt_p.le
      hT.le).aestronglyMeasurable)
    ⟨c_ψ⁻¹ * (max (C + (φ u₀).toReal) 0 + T * c_ψ⁻¹), fun k ↦ (hbds (σ₁ k)).2.2.1⟩
  let τ : ℕ → ℕ := σ₁ ∘ σ₂
  have hτ : StrictMono τ := hσ₁.comp hσ₂
  obtain ⟨M_α, hM_α0, hM_α⟩ := (hα_weak.comp_subseq hσ₂).isBounded_eLpNorm
  obtain ⟨M_η, hM_η0, hM_η⟩ := hη_weak.exists_intervalIntegral_le
  have hexp : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one (zero_lt_one.trans hψ.one_lt_p)).2
    hψ.one_lt_p.le)
  let M_u : ℝ := T ^ (1 - 1 / p) * M_η
  have hdist_u₀ : ∀ m, ∀ t ∈ Icc 0 T, dist (u_seq (τ m) t) u₀ ≤ M_u := fun m t ht ↦ by
    rw [← (hadm_seq (τ m)).2.2, dist_comm]
    have h1 := ((hadm_seq (τ m)).2.1.dist_le_integral_metricDerivative hψ.one_lt_p.le hT.le
      le_rfl ht.1 ht.2).trans (hM_η m le_rfl ht.1 ht.2)
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hexp) hM_η0)
  have hφ_int : (⨆ m, ∫⁻ t in Ioo 0 T, (φ (u_seq (τ m) t)).toENNReal) < ∞ :=
    lt_of_le_of_lt (iSup_le fun m ↦ lintegral_toENNReal_le_of_functionalEMeas_le hφ
      hψ.holderConjugate hq hμ₀ hT hBE hM_α0 (by positivity) (hadm_seq (τ m)).1 (hM_α m)
      (aemeasurable_of_continuousOn_timeMeasure
        ((hadm_seq (τ m)).2.1.continuousOn hψ.one_lt_p.le hT.le))
      (hdist_u₀ m) (hE_le (τ m))) ENNReal.ofReal_lt_top
  have hpre0 : IsCompact (closure (range fun m ↦ u_seq (τ m) 0)) :=
    isCompact_singleton.of_isClosed_subset isClosed_closure
      (isClosed_singleton.closure_subset_iff.2 (by rintro _ ⟨m, rfl⟩; exact (hadm_seq (τ m)).2.2))
  obtain ⟨u, σ₃, hσ₃, hu_acp, _, hu_ae, hu_0⟩ := exists_subseq_tendsto_ae_of_lintegral_le
    hψ.one_lt_p hT hφ ⟨le_rfl, hT.le⟩ (fun m ↦ (hadm_seq (τ m)).2.1) hη_weak hpre0 hφ_int
  let ρ₁ : ℕ → ℕ := τ ∘ σ₃
  have hρ₁ : StrictMono ρ₁ := hτ.comp hσ₃
  have hu_init : u 0 = u₀ := by
    have heq : (fun k ↦ (α_seq (τ (σ₃ k)), u_seq (τ (σ₃ k))).2 0) = fun _ ↦ u₀ :=
      funext fun k ↦ (hadm_seq (ρ₁ k)).2.2
    rw [heq] at hu_0
    exact tendsto_nhds_unique hu_0 tendsto_const_nhds
  have hpreT : IsCompact (closure (range fun k ↦ u_seq (ρ₁ k) T)) := by
    let B_T : ℝ := C + (φ u₀).toReal
    have hsub : closure (range fun k ↦ u_seq (ρ₁ k) T) ⊆ {w : U | φ w ≤ (B_T : EReal)} := by
      rw [(hφ.isCompact_sublevel B_T).isClosed.closure_subset_iff]
      rintro _ ⟨k, rfl⟩
      change φ (u_seq (ρ₁ k) T) ≤ (B_T : EReal)
      obtain ⟨hφT_top, hφT_le, _, _⟩ := hbds (ρ₁ k)
      rw [eReal_coe_eq_self hφT_top (hφ.ne_bot _), EReal.coe_le_coe_iff]
      exact hφT_le
    exact (hφ.isCompact_sublevel B_T).of_isClosed_subset isClosed_closure hsub
  have hφ_int₁ : (⨆ k, ∫⁻ t in Ioo 0 T, (φ (u_seq (ρ₁ k) t)).toENNReal) < ∞ :=
    lt_of_le_of_lt (iSup_le fun k ↦ le_iSup (fun m ↦ ∫⁻ t in Ioo 0 T,
      (φ (u_seq (τ m) t)).toENNReal) (σ₃ k)) hφ_int
  obtain ⟨u_T, σ₄, hσ₄, huT_acp, _, huT_ae, hu_T_lim⟩ := exists_subseq_tendsto_ae_of_lintegral_le
    hψ.one_lt_p hT hφ ⟨hT.le, le_rfl⟩ (fun k ↦ (hadm_seq (ρ₁ k)).2.1)
    (hη_weak.comp_subseq hσ₃) hpreT hφ_int₁
  have hu_eq_uT : u T = u_T T := by
    have hae_eq : u =ᵐ[timeMeasure T] u_T := by
      filter_upwards [hu_ae, huT_ae] with t ht1 ht2
      exact tendsto_nhds_unique (ht1.comp hσ₄.tendsto_atTop) ht2
    exact continuousOn_ae_eq_imp_eq hT (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
      (huT_acp.continuousOn hψ.one_lt_p.le hT.le) hae_eq T ⟨hT.le, le_rfl⟩
  dsimp only at hα_weak hη_weak
  exact ⟨α, u, η, ρ₁ ∘ σ₄, hρ₁.comp hσ₄,
    ((hα_weak.comp_subseq hσ₂).comp_subseq hσ₃).comp_subseq hσ₄,
    (hη_weak.comp_subseq hσ₃).comp_subseq hσ₄, hu_acp, hu_init,
    hu_ae.mono fun _ ht ↦ ht.comp hσ₄.tendsto_atTop, hu_eq_uT ▸ hu_T_lim⟩

private lemma exists_minimizing_seq_of_nonneg_iInf {α : Type*} {S : Set α} {f : α → EReal}
    (hf_nn : ∀ x ∈ S, 0 ≤ f x) (hex : ∃ x ∈ S, f x < ⊤) :
    ∃ x_seq : ℕ → α, (∀ j, x_seq j ∈ S) ∧
      (∀ j, f (x_seq j) ≤ (((⨅ x ∈ S, f x).toReal + 1 : ℝ) : EReal)) ∧
      (∀ {ρ : ℕ → ℕ}, StrictMono ρ →
        liminf (fun k ↦ f (x_seq (ρ k))) atTop ≤ ⨅ x ∈ S, f x) := by
  let m : EReal := ⨅ x ∈ S, f x
  have hm_nn : 0 ≤ m := le_iInf₂ hf_nn
  obtain ⟨x₀, hx₀, hx₀_lt⟩ := hex
  have hm_top : m < ⊤ := (iInf₂_le x₀ hx₀).trans_lt hx₀_lt
  have hm_bot : m ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hm_nn)
  have hm_coe := eReal_coe_eq_self hm_top.ne hm_bot
  have hseq_ex : ∀ j : ℕ, ∃ x ∈ S, f x < ((m.toReal + 1 / ((j : ℝ) + 1) : ℝ) : EReal) :=
    fun j ↦ by
      have hlt : m < ((m.toReal + 1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
        conv_lhs => rw [hm_coe]
        rw [EReal.coe_lt_coe_iff]; linarith [show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity]
      obtain ⟨x, hlt'⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hx, hlt''⟩ := iInf_lt_iff.1 hlt'
      exact ⟨x, hx, hlt''⟩
  choose x_seq hx_mem hfx_lt using hseq_ex
  refine ⟨x_seq, hx_mem, fun j ↦ ?_, fun {ρ} hρ ↦ ?_⟩
  · have h1 : 1 / ((j : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
    exact (hfx_lt j).le.trans (EReal.coe_le_coe_iff.2 (by linarith))
  · refine le_of_forall_lt_coe_le hm_top.ne fun B hB ↦ ?_
    change m < (B : EReal) at hB
    rw [hm_coe, EReal.coe_lt_coe_iff] at hB
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (B - m.toReal))
    refine liminf_le_of_frequently_le ((eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩).frequently)
    have hρk_ge : (K : ℝ) ≤ (ρ k : ℝ) := Nat.cast_le.2 (hk.trans (hρ.id_le k))
    have h1 : 1 < (K : ℝ) * (B - m.toReal) := (div_lt_iff₀ (by linarith)).1 hK
    have hinv_le : 1 / ((ρ k : ℝ) + 1) ≤ B - m.toReal := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) < B - m.toReal by linarith]
    exact (hfx_lt (ρ k)).le.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- Existence of a minimizer of `𝓖` on `K(u⁰)` whenever `𝓖` takes at least one finite value on
`K(u⁰)` (Proposition 5.3, `\label{prop:min}`). -/
theorem exists_isMinOn_functionalG {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    (hex : ∃ pair ∈ admissibleTrajectories p p' T u₀, functionalG q μ₀ ψ φ T pair.1 pair.2 < ⊤) :
    ∃ pair ∈ admissibleTrajectories p p' T u₀,
      IsMinOn (Function.uncurry (functionalG q μ₀ ψ φ T))
        (admissibleTrajectories p p' T u₀) pair := by
  obtain ⟨pair_seq, hadm_seq, hG_le, hlim_le_m⟩ := exists_minimizing_seq_of_nonneg_iInf
    (fun _ hp ↦ functionalG_nonneg_of_mem_admissibleTrajectories hφ hψ hq hμ₀ hA20 hT hu₀ hp) hex
  let α_seq : ℕ → ℝ → ℝ := fun j ↦ (pair_seq j).1
  let u_seq : ℕ → ℝ → U := fun j ↦ (pair_seq j).2
  have hE_seq : ∀ j, functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) = 0 := fun j ↦ by
    by_contra hnz
    have hk := hG_le j
    rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hk
    exact not_le_of_gt (EReal.coe_lt_top _) hk
  have hF_seq : ∀ j, functionalF ψ φ T (α_seq j) (u_seq j) ≤
      (((⨅ pair ∈ admissibleTrajectories p p' T u₀,
        functionalG q μ₀ ψ φ T pair.1 pair.2).toReal + 1 : ℝ) : EReal) := fun j ↦ by
    have h1 := hG_le j
    rwa [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ (hE_seq j)] at h1
  obtain ⟨α, u, η, ρ, hρ, hα_sub, hη_sub, hu_acp, hu_init, hu_ae_sub, hu_T_sub⟩ :=
    exists_subseq_ae_convergent_of_functionalF_and_functionalEMeas_le
      hφ hψ (zero_lt_one.trans hq) hμ₀ hT hu₀ le_rfl hadm_seq hF_seq
      (fun j ↦ by rw [hE_seq j]; exact zero_le)
  have hG_ρ_le := functionalG_le_liminf hφ hψ (zero_lt_one.trans hq) hμ₀ hT (fun k ↦ hadm_seq (ρ k))
    hα_sub hu_ae_sub hu_init hu_acp (tendstoWeakLp_one_of_tendstoWeakLp hη_sub)
    (fun k s t hs hst ht ↦ (hadm_seq (ρ k)).2.1.dist_le_integral_metricDerivative
      hψ.one_lt_p.le hT.le hs hst ht)
    hu_T_sub
  refine ⟨(α, u), ⟨hα_sub.memLp_limit, hu_acp, hu_init⟩, fun pair hpair ↦ ?_⟩
  dsimp only [Function.uncurry_apply_pair]
  exact hG_ρ_le.trans ((hlim_le_m hρ).trans (iInf₂_le pair hpair))

/-- Almost-everywhere identification `α = |∂φ|(u)` for any minimizer `(α, u)` of `𝓖` on `K(u⁰)`
(Proposition 5.3, `\label{prop:min}`, equation `(5.3)`). -/
theorem ae_eq_localSlope_of_isMinOn_functionalG {U : Type*} [MetricSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    {pair : (ℝ → ℝ) × (ℝ → U)}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hA20 : localSlope φ = muSlope q μ₀ φ) (hT : 0 < T)
    (hu₀ : u₀ ∈ effectiveDomain φ)
    (hadm : pair ∈ admissibleTrajectories p p' T u₀)
    (hfin : functionalG q μ₀ ψ φ T pair.1 pair.2 < ⊤)
    (hmin : IsMinOn (Function.uncurry (functionalG q μ₀ ψ φ T))
      (admissibleTrajectories p p' T u₀) pair) :
    pair.1 =ᵐ[timeMeasure T] fun r ↦ (localSlope φ (pair.2 r)).toReal := by
  rcases pair with ⟨α, u⟩
  obtain ⟨hα_lp, hu_acp, hu_init⟩ := hadm
  dsimp only at hu_init
  have hE : functionalEMeas q μ₀ φ T α u = 0 := by
    by_contra hnz
    rw [functionalG_of_functionalEMeas_ne_zero _ _ _ _ _ _ _ hnz] at hfin
    exact lt_irrefl ⊤ hfin
  have hmeas_E := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
    hα_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hae_slope :=
    ae_localSlope_le_of_functionalEMeas_eq_zero hφ (zero_lt_one.trans hq) hμ₀ hA20 hmeas_E hE
  let α_sl : ℝ → ℝ := fun r ↦ (localSlope φ (u r)).toReal
  have hae_sl_le : ∀ᵐ r ∂timeMeasure T, 0 ≤ α_sl r ∧ α_sl r ≤ α r := by
    filter_upwards [hae_slope] with r ⟨hα_nn, hsl_le⟩
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsl_le).trans_eq (ENNReal.toReal_ofReal hα_nn)⟩
  have hmeas_sl : AEStronglyMeasurable α_sl (timeMeasure T) := by
    let _ : MeasurableSpace U := borel U
    have _ : BorelSpace U := ⟨rfl⟩
    exact (ENNReal.measurable_toReal.comp_aemeasurable
      ((lowerSemicontinuous_localSlope_of_eq_muSlope hφ hμ₀ hA20).measurable.comp_aemeasurable
        (aemeasurable_of_continuousOn_timeMeasure
          (hu_acp.continuousOn hψ.one_lt_p.le hT.le)))).aestronglyMeasurable
  have hsl_lp : MemLp α_sl (ENNReal.ofReal p') (timeMeasure T) := by
    refine hα_lp.mono' hmeas_sl ?_
    filter_upwards [hae_sl_le] with r ⟨hsl_nn, hsl_le⟩
    rw [Real.norm_of_nonneg hsl_nn]; exact hsl_le
  have hmeas_E_sl := aemeasurable_reducedE_comp μ₀ hφ (zero_lt_one.trans hq)
    hsl_lp.aestronglyMeasurable (hu_acp.continuousOn hψ.one_lt_p.le hT.le)
  have hE_sl : functionalEMeas q μ₀ φ T α_sl u = 0 := by
    rw [functionalEMeas_eq_zero_iff hmeas_E_sl]
    filter_upwards [hae_slope] with r ⟨_, hsl_le⟩
    rw [reducedE_eq_zero_iff_localSlope_le hφ (zero_lt_one.trans hq) hμ₀ hA20 (α_sl r) (u r)]
    exact ⟨ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (hsl_le.trans_lt ENNReal.ofReal_lt_top).ne).ge⟩
  have hadm_sl : (α_sl, u) ∈ admissibleTrajectories p p' T u₀ := ⟨hsl_lp, hu_acp, hu_init⟩
  have hG_le_sl : functionalG q μ₀ ψ φ T α u ≤ functionalG q μ₀ ψ φ T α_sl u := hmin hadm_sl
  rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE,
    functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE_sl] at hG_le_sl
  have hF_eq : functionalF ψ φ T α_sl u = functionalF ψ φ T α u :=
    le_antisymm (functionalF_localSlope_le_of_functionalEMeas_eq_zero hφ hψ hq hμ₀ hA20 hT
      ⟨hα_lp, hu_acp, hu_init⟩ hE).2 hG_le_sl
  have hF_fin : functionalF ψ φ T α u ≤ ((functionalF ψ φ T α u).toReal : EReal) := by
    have hF_top : functionalF ψ φ T α u ≠ ⊤ := by
      rw [functionalG_of_functionalEMeas_eq_zero _ _ _ _ _ _ _ hE] at hfin
      exact hfin.ne
    have hF_bot : functionalF ψ φ T α u ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le
      (functionalF_ge_neg_toReal ψ hφ T α (show u 0 ∈ effectiveDomain φ from hu_init.symm ▸ hu₀)))
    exact (EReal.coe_toReal hF_top hF_bot).ge
  obtain ⟨hφT_top, _, _, _⟩ := functionalF_le_coe_bounds hφ hψ hT hα_lp hu_acp
    (show u 0 ∈ effectiveDomain φ from hu_init.symm ▸ hu₀) hF_fin
  have hI_psi := lintegral_extPsi_metricDerivative_ne_top hψ hT hu_acp
  have hI_star_α := lintegral_ofReal_psiStar_ne_top hψ hα_lp
  have hpt_le : ∀ᵐ r ∂timeMeasure T,
      ENNReal.ofReal (psiStar ψ (α_sl r)) ≤ ENNReal.ofReal (psiStar ψ (α r)) := by
    filter_upwards [hae_sl_le] with r ⟨hsl_nn, hsl_le⟩
    exact ENNReal.ofReal_le_ofReal
      ((strictMonoOn_psiStar_Ici hψ).monotoneOn hsl_nn (hsl_nn.trans hsl_le) hsl_le)
  have hI_star_sl : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_sl r)) ≠ ∞ :=
    ne_top_of_le_ne_top hI_star_α (lintegral_mono_ae hpt_le)
  let B : ℝ := (φ (u T)).toReal - (φ (u 0)).toReal +
    (∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r)).toReal
  have hbase_eq : φ (u T) - φ (u 0) +
      ((∫⁻ r in Ioo 0 T, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) =
      (B : EReal) := by
    rw [eReal_coe_eq_self hφT_top (hφ.ne_bot _),
      eReal_coe_eq_self ((mem_effectiveDomain_iff φ (u 0)).1 (hu_init.symm ▸ hu₀)) (hφ.ne_bot _),
      ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hI_psi, ← EReal.coe_add]
  have hlint_eq : ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α_sl r)) =
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal (psiStar ψ (α r)) := by
    rw [functionalF_def, functionalF_def, hbase_eq, ← EReal.coe_ennreal_toReal hI_star_sl,
      ← EReal.coe_ennreal_toReal hI_star_α, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hF_eq
    exact (ENNReal.toReal_eq_toReal_iff' hI_star_sl hI_star_α).1 (by linarith)
  have hmeas_α : AEMeasurable (fun r ↦ ENNReal.ofReal (psiStar ψ (α r))) (timeMeasure T) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_psiStar hψ).measurable.comp_aemeasurable hα_lp.aestronglyMeasurable.aemeasurable)
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hpt_le hI_star_sl hmeas_α hlint_eq.ge,
    hae_sl_le] with r hr_eq ⟨hsl_nn, hsl_le⟩
  have hpsi_eq := (ENNReal.ofReal_eq_ofReal_iff (psiStar_nonneg hψ _) (psiStar_nonneg hψ _)).1 hr_eq
  exact ((strictMonoOn_psiStar_Ici hψ).injOn hsl_nn (hsl_nn.trans hsl_le) hpsi_eq).symm

/-- Existence of a minimizer of `𝓗` on `K(u⁰)` whenever `𝓗` takes at least one finite value on
`K(u⁰)` (Proposition 5.3, `\label{prop:min}`). -/
theorem exists_isMinOn_functionalH {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {p p' c_ψ q μ₀ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U}
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hq : 1 < q)
    (hμ₀ : 0 ≤ μ₀) (hT : 0 < T) (hu₀ : u₀ ∈ effectiveDomain φ)
    (hex : ∃ pair ∈ admissibleTrajectories p p' T u₀, functionalH q μ₀ ψ φ T pair.1 pair.2 < ⊤) :
    ∃ pair ∈ admissibleTrajectories p p' T u₀,
      IsMinOn (Function.uncurry (functionalH q μ₀ ψ φ T))
        (admissibleTrajectories p p' T u₀) pair := by
  obtain ⟨pair_seq, hadm_seq, hH_le, hlim_le_m⟩ := exists_minimizing_seq_of_nonneg_iInf
    (fun pair _ ↦ functionalH_nonneg q μ₀ ψ φ T pair.1 pair.2) hex
  let α_seq : ℕ → ℝ → ℝ := fun j ↦ (pair_seq j).1
  let u_seq : ℕ → ℝ → U := fun j ↦ (pair_seq j).2
  set C : ℝ := (⨅ pair ∈ admissibleTrajectories p p' T u₀,
    functionalH q μ₀ ψ φ T pair.1 pair.2).toReal + 1
  have hm_nn : 0 ≤ ⨅ pair ∈ admissibleTrajectories p p' T u₀,
      functionalH q μ₀ ψ φ T pair.1 pair.2 :=
    le_iInf₂ fun pair _ ↦ functionalH_nonneg q μ₀ ψ φ T pair.1 pair.2
  obtain ⟨p₀, hp₀, hp₀_lt⟩ := hex
  have hm_top : (⨅ pair ∈ admissibleTrajectories p p' T u₀,
      functionalH q μ₀ ψ φ T pair.1 pair.2) < ⊤ :=
    (iInf₂_le p₀ hp₀).trans_lt hp₀_lt
  have hm_bot : (⨅ pair ∈ admissibleTrajectories p p' T u₀,
      functionalH q μ₀ ψ φ T pair.1 pair.2) ≠ ⊥ :=
    ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hm_nn)
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ (⨅ pair ∈ admissibleTrajectories p p' T u₀,
        functionalH q μ₀ ψ φ T pair.1 pair.2).toReal :=
      EReal.coe_le_coe_iff.1 ((eReal_coe_eq_self hm_top.ne hm_bot) ▸ hm_nn)
    dsimp [C]; positivity
  have hF_seq : ∀ j, functionalF ψ φ T (α_seq j) (u_seq j) ≤ (C : EReal) := fun j ↦
    (le_max_left _ 0).trans ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans (hH_le j))
  have hE_seq : ∀ j, functionalEMeas q μ₀ φ T (α_seq j) (u_seq j) ≤ ENNReal.ofReal C := fun j ↦
    ennreal_le_ofReal_of_coe_ereal_le ((le_add_of_nonneg_left (le_max_right _ 0)).trans (hH_le j))
  obtain ⟨α, u, η, ρ, hρ, hα_sub, hη_sub, hu_acp, hu_init, hu_ae_sub, hu_T_sub⟩ :=
    exists_subseq_ae_convergent_of_functionalF_and_functionalEMeas_le
      hφ hψ (zero_lt_one.trans hq) hμ₀ hT hu₀ hC_nn hadm_seq hF_seq hE_seq
  have hH_ρ_le := functionalH_le_liminf hφ hψ (zero_lt_one.trans hq) hμ₀ hT (fun k ↦ hadm_seq (ρ k))
    hα_sub hu_ae_sub hu_init hu_acp (tendstoWeakLp_one_of_tendstoWeakLp hη_sub)
    (fun k s t hs hst ht ↦ (hadm_seq (ρ k)).2.1.dist_le_integral_metricDerivative
      hψ.one_lt_p.le hT.le hs hst ht)
    hu_T_sub
  refine ⟨(α, u), ⟨hα_sub.memLp_limit, hu_acp, hu_init⟩, fun pair hpair ↦ ?_⟩
  dsimp only [Function.uncurry_apply_pair]
  exact hH_ρ_le.trans ((hlim_le_m hρ).trans (iInf₂_le pair hpair))

end Minimization


end Papers.arxiv_2606_14432
