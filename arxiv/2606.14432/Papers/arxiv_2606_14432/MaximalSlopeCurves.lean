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

public import Papers.arxiv_2606_14432.Dissipation
public import Papers.arxiv_2606_14432.Slopes
public import TauCeti.Analysis.GradientFlow.MaximalSlope.Basic

import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Section 2: Curves of Maximal Slope and Compactness Tools

This module formalizes function-level weak `Lʳ(0, T)` convergence, general `ψ`-curves of maximal
slope, their equivalence with homogeneous `(p, p')`-curves of maximal slope for the `p`-power
dissipation potential, and the metric Ascoli-Arzelà and metric Aubin-Lions compactness lemmas from
Section 2 (`\label{sec:setting}`) of Aubin-Frankowski, Sodini, and Stefanelli
(`arXiv:2606.14432`), proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2606.14432».TendstoWeakLp`: function-level weak convergence in `Lʳ(0, T)`,
  together with subsequence extraction, Hölder interval-integral bounds, weak closure of
  nonnegativity, weak lower semicontinuity of convex integral functionals, and weak-strong
  duality pairing convergence.
* `Papers.«arxiv-2606.14432».IsCurveOfMaximalSlopePsi`: general `ψ`-curves of maximal slope in
  `AC^p([0, T]; U)`, `W^{1,1}(0, T)` representative equivalence, almost-everywhere slope
  finiteness, `L^{p'}(0, T)` regularity of the local slope, and the real Bochner interval-integral
  energy-dissipation identity.
* `Papers.«arxiv-2606.14432».isCurveOfMaximalSlopePsi_powerDissipation_iff`: equivalence between
  `IsCurveOfMaximalSlopePsi` for `powerDissipation p` and `TauCeti.IsCurveOfMaximalSlope` for a
  strong upper gradient `localSlope φ`.
* `Papers.«arxiv-2606.14432».exists_subseq_tendsto_everywhere_of_sup_le` and
  `Papers.«arxiv-2606.14432».exists_subseq_tendsto_ae_of_lintegral_le`: compactness tools for
  sequences in `AC^p([0, T]; U)` with weakly convergent metric derivatives under uniform or
  time-integrated energy bounds.

## Source correspondence

* Weak `L^p(0, T)` convergence of scalar fields on `(0, T)` (Section 2, `\label{sec:setting}`):
  `TendstoWeakLp`, `exists_subseq_tendstoWeakLp_of_memLp_bound`,
  `exists_subseq_tendstoWeakLp_of_lintegral_rpow_le`.
* Definition 2.1 (`\label{def:curve}`, lines 481-496) and homogeneous `(p, p')` comparison
  (lines 493-495): `IsCurveOfMaximalSlopePsi`, `existsUnique_w1p_intervalRepresentativeL_iff`,
  `IsCurveOfMaximalSlopePsi.ae_mem_domLocalSlope`,
  `IsCurveOfMaximalSlopePsi.memLp_localSlope`,
  `IsCurveOfMaximalSlopePsi.ede_toReal_eq`,
  `isCurveOfMaximalSlopePsi_powerDissipation_iff`.
* Lemma 2.2 (`\label{lemma:compactness}`, lines 500-535):
  `exists_subseq_tendsto_everywhere_of_sup_le` (part `(a)`) and
  `exists_subseq_tendsto_ae_of_lintegral_le` (part `(b)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14432

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Function-Level Weak `Lʳ(0, T)` Convergence -/

section WeakLp

private lemma isFiniteMeasure_time (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  inferInstance

/-- Function-level weak convergence `f j ⇀ f₀` in `Lʳ(0, T)`, bundling `1 ≤ r` and the
almost-everywhere `LpOpenInterval r T` representatives. -/
def TendstoWeakLp (r T : ℝ) (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ) : Prop :=
  ∃ hr : 1 ≤ r,
    let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
    ∃ (F : ℕ → LpOpenInterval r T) (F₀ : LpOpenInterval r T),
      (∀ j, (F j : ℝ → ℝ) =ᵐ[timeMeasure T] f j) ∧
      ((F₀ : ℝ → ℝ) =ᵐ[timeMeasure T] f₀) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ _ (F j)) atTop (𝓝 (toWeakSpace ℝ _ F₀))

/-- Defining formula for `TendstoWeakLp`. -/
theorem tendstoWeakLp_def (r T : ℝ) (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ) :
    TendstoWeakLp r T f f₀ ↔
      ∃ hr : 1 ≤ r,
        let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
        ∃ (F : ℕ → LpOpenInterval r T) (F₀ : LpOpenInterval r T),
          (∀ j, (F j : ℝ → ℝ) =ᵐ[timeMeasure T] f j) ∧
          ((F₀ : ℝ → ℝ) =ᵐ[timeMeasure T] f₀) ∧
          Tendsto (fun j ↦ toWeakSpace ℝ _ (F j)) atTop (𝓝 (toWeakSpace ℝ _ F₀)) :=
  Iff.rfl

/-- Characterization of `TendstoWeakLp` when `1 ≤ r` via `MemLp` witnesses and `MemLp.toLp`. -/
theorem tendstoWeakLp_iff_of_one_le {r T : ℝ} (hr : 1 ≤ r) {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} :
    TendstoWeakLp r T f f₀ ↔
      ∃ (hf : ∀ j, MemLp (f j) (ENNReal.ofReal r) (timeMeasure T))
        (hf₀ : MemLp f₀ (ENNReal.ofReal r) (timeMeasure T)),
        let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
        Tendsto (fun j ↦ toWeakSpace ℝ _ ((hf j).toLp (f j))) atTop
          (𝓝 (toWeakSpace ℝ _ (hf₀.toLp f₀))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  constructor
  · rintro ⟨_, F, F₀, hF, hF₀, hlim⟩
    have hf : ∀ j, MemLp (f j) (ENNReal.ofReal r) (timeMeasure T) :=
      fun j ↦ (Lp.memLp (F j)).ae_eq (hF j)
    have hf₀ : MemLp f₀ (ENNReal.ofReal r) (timeMeasure T) :=
      (Lp.memLp F₀).ae_eq hF₀
    have hFeq : ∀ j, (hf j).toLp (f j) = F j := fun j ↦
      Lp.ext (((hf j).coeFn_toLp).trans (hF j).symm)
    have hF₀eq : hf₀.toLp f₀ = F₀ := Lp.ext (hf₀.coeFn_toLp.trans hF₀.symm)
    refine ⟨hf, hf₀, ?_⟩
    simpa only [hFeq, hF₀eq] using hlim
  · rintro ⟨hf, hf₀, hlim⟩
    exact ⟨hr, fun j ↦ (hf j).toLp (f j), hf₀.toLp f₀,
      fun j ↦ (hf j).coeFn_toLp, hf₀.coeFn_toLp, hlim⟩

namespace TendstoWeakLp

/-- Exponent lower bound `1 ≤ r` from `TendstoWeakLp r T f f₀`. -/
theorem one_le {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} (h : TendstoWeakLp r T f f₀) :
    1 ≤ r :=
  h.1

/-- Each member of a `TendstoWeakLp` sequence belongs to `Lʳ(0, T)`. -/
theorem memLp_seq {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) (j : ℕ) :
    MemLp (f j) (ENNReal.ofReal r) (timeMeasure T) := by
  rcases h with ⟨_, F, _, hF, _, _⟩
  exact (Lp.memLp (F j)).ae_eq (hF j)

/-- The weak limit of a `TendstoWeakLp` sequence belongs to `Lʳ(0, T)`. -/
theorem memLp_limit {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) :
    MemLp f₀ (ENNReal.ofReal r) (timeMeasure T) := by
  rcases h with ⟨_, _, F₀, _, hF₀, _⟩
  exact (Lp.memLp F₀).ae_eq hF₀

/-- `TendstoWeakLp` is invariant under almost-everywhere modifications of the sequence and limit. -/
theorem congr {r T : ℝ} {f g : ℕ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀)
    (hfg : ∀ j, f j =ᵐ[timeMeasure T] g j) (hfg₀ : f₀ =ᵐ[timeMeasure T] g₀) :
    TendstoWeakLp r T g g₀ := by
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  exact ⟨hr, F, F₀, fun j ↦ (hF j).trans (hfg j), hF₀.trans hfg₀, hlim⟩

/-- Precomposition of `TendstoWeakLp` with any index map tending to infinity. -/
theorem comp_tendsto {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoWeakLp r T (fun k ↦ f (σ k)) f₀ := by
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  exact ⟨hr, fun k ↦ F (σ k), F₀, fun k ↦ hF (σ k), hF₀, hlim.comp hσ⟩

/-- Subsequence stability of `TendstoWeakLp`. -/
theorem comp_subseq {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoWeakLp r T (fun k ↦ f (σ k)) f₀ :=
  h.comp_tendsto hσ.tendsto_atTop

/-- Uniform `Lʳ(0, T)` norm bound for any weakly convergent sequence in `Lʳ(0, T)`. -/
theorem isBounded_eLpNorm {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j, eLpNorm (f j) (ENNReal.ofReal r) (timeMeasure T) ≤ ENNReal.ofReal M := by
  rcases h with ⟨hr, F, F₀, hF, _, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  obtain ⟨C, hC⟩ :=
    (Filter.Tendsto.isBounded_range_of_toWeakSpace hlim).exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun j ↦ ?_⟩
  have hnorm : ‖F j‖ ≤ max C 0 := (hC _ (mem_range_self j)).trans (le_max_left C 0)
  rw [← eLpNorm_congr_ae (hF j), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (F j)),
    ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- Uniform Hölder bound on `∫ x in s..t, |f j x|` for `0 ≤ s ≤ t ≤ T` along a `TendstoWeakLp`
sequence. -/
theorem exists_intervalIntegral_abs_le {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ x in s..t, |f j x| ≤ (t - s) ^ (1 - 1 / r) * M := by
  have hr : 1 ≤ r := h.one_le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hr_enn : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  obtain ⟨M, hM0, hM⟩ := h.isBounded_eLpNorm
  refine ⟨M, hM0, fun j s t hs hst ht ↦ ?_⟩
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
  have hm_sub : MemLp (f j) (ENNReal.ofReal r) (volume.restrict (Ioo s t)) := by
    have hm0 : MemLp (f j) (ENNReal.ofReal r) (volume.restrict (Ioo 0 T)) := h.memLp_seq j
    simpa only [Measure.restrict_restrict_of_subset hsub] using hm0.restrict (Ioo s t)
  have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp⟩
  have h_int := hm_sub.integral_norm_le_mul_eLpNorm hr_enn
  have h_eq : (∫ x in s..t, |f j x|) = ∫ x, ‖f j x‖ ∂volume.restrict (Ioo s t) := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    simp [Real.norm_eq_abs]
  have h_meas :
      ((volume.restrict (Ioo s t)) univ ^ (1 - 1 / (ENNReal.ofReal r).toReal)).toReal =
        (t - s) ^ (1 - 1 / r) := by
    have hexp : 0 ≤ 1 - 1 / r := sub_nonneg.2 (div_le_one hr_pos |>.2 hr)
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal hr_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hst) hexp,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.2 hst) _)]
  have h_norm : (eLpNorm (f j) (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤ M := by
    have hle : eLpNorm (f j) (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ≤ ENNReal.ofReal M :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hM j)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM0)
  rw [h_eq]
  refine h_int.trans ?_
  rw [h_meas]
  exact mul_le_mul_of_nonneg_left h_norm (Real.rpow_nonneg (sub_nonneg.2 hst) _)

/-- Uniform Hölder bound on `∫ x in s..t, f j x` for `0 ≤ s ≤ t ≤ T` along a `TendstoWeakLp`
sequence. -/
theorem exists_intervalIntegral_le {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ x in s..t, f j x ≤ (t - s) ^ (1 - 1 / r) * M := by
  obtain ⟨M, hM0, hM⟩ := h.exists_intervalIntegral_abs_le
  refine ⟨M, hM0, fun j s t hs hst ht ↦ ?_⟩
  have hsub : Ioc s t ⊆ Ioc 0 T := Ioc_subset_Ioc hs ht
  have hint_T : Integrable (f j) (timeMeasure T) := by
    have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_time T
    exact (h.memLp_seq j).integrable (by simpa using ENNReal.ofReal_le_ofReal h.one_le)
  have hint_st : IntervalIntegrable (f j) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1 hint_T).mono_set hsub
  exact (intervalIntegral.integral_mono_on hst hint_st hint_st.abs
    fun x _ ↦ le_abs_self (f j x)).trans (hM j hs hst ht)

/-- Weak sequential closure of almost-everywhere nonnegativity in `Lʳ(0, T)`. -/
theorem ae_nonneg_limit {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) (hf : ∀ j, 0 ≤ᵐ[timeMeasure T] f j) :
    0 ≤ᵐ[timeMeasure T] f₀ := by
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have hF_nn : ∀ j, 0 ≤ F j := fun j ↦
    (Lp.coeFn_nonneg (F j)).1 ((hf j).trans_eq (hF j).symm)
  have hF₀_nn : 0 ≤ F₀ := nonneg_of_tendsto_weak_Lp hF_nn hlim
  exact ((Lp.coeFn_nonneg F₀).2 hF₀_nn).trans_eq hF₀

/-- Convergence of set integrals over `S` with respect to `timeMeasure T` under `TendstoWeakLp`. -/
theorem tendsto_setIntegral {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) {S : Set ℝ} (hS : MeasurableSet S) :
    Tendsto (fun j ↦ ∫ x in S, f j x ∂timeMeasure T) atTop
      (𝓝 (∫ x in S, f₀ x ∂timeMeasure T)) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_time T
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have h1 := tendsto_setIntegral_of_weak_Lp hS hlim
  have heq_j : ∀ j, (∫ x in S, (F j : ℝ → ℝ) x ∂timeMeasure T) =
      ∫ x in S, f j x ∂timeMeasure T :=
    fun j ↦ setIntegral_congr_ae hS ((hF j).mono fun _ hx _ ↦ hx)
  have heq_0 : (∫ x in S, (F₀ : ℝ → ℝ) x ∂timeMeasure T) = ∫ x in S, f₀ x ∂timeMeasure T :=
    setIntegral_congr_ae hS (hF₀.mono fun _ hx _ ↦ hx)
  simpa only [heq_j, heq_0] using h1

/-- Convergence of interval integrals `∫ x in s..t, f j x → ∫ x in s..t, f₀ x` for
`0 ≤ s ≤ t ≤ T` under `TendstoWeakLp`. -/
theorem tendsto_intervalIntegral {r T s t : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Tendsto (fun j ↦ ∫ x in s..t, f j x) atTop (𝓝 (∫ x in s..t, f₀ x)) := by
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have h1 := tendsto_intervalIntegral_of_weak_Lp hs hst ht hlim
  have hsub : Ioo s t ⊆ Ioo 0 T := Ioo_subset_Ioo hs ht
  have heq_j : ∀ j, (∫ x in s..t, (F j : ℝ → ℝ) x) = ∫ x in s..t, f j x := fun j ↦ by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) (hF j))
  have heq_0 : (∫ x in s..t, (F₀ : ℝ → ℝ) x) = ∫ x in s..t, f₀ x := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hF₀)
  simpa only [heq_j, heq_0] using h1

/-- Weak lower semicontinuity of extended nonnegative convex integral functionals under
`TendstoWeakLp`. -/
theorem lintegral_ofReal_le_liminf {r T : ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) {Φ : ℝ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_conv : ConvexOn ℝ Set.univ Φ) :
    ∫⁻ x, ENNReal.ofReal (Φ (f₀ x)) ∂timeMeasure T ≤
      liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (Φ (f j x)) ∂timeMeasure T) atTop := by
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have h1 := lintegral_ofReal_le_liminf_of_weak_Lp hΦ_cont hΦ_conv hlim
  have heq_0 : (∫⁻ x, ENNReal.ofReal (Φ ((F₀ : ℝ → ℝ) x)) ∂timeMeasure T) =
      ∫⁻ x, ENNReal.ofReal (Φ (f₀ x)) ∂timeMeasure T :=
    lintegral_congr_ae (hF₀.mono fun _ hx ↦ by dsimp only; rw [hx])
  have heq_j : ∀ j, (∫⁻ x, ENNReal.ofReal (Φ ((F j : ℝ → ℝ) x)) ∂timeMeasure T) =
      ∫⁻ x, ENNReal.ofReal (Φ (f j x)) ∂timeMeasure T :=
    fun j ↦ lintegral_congr_ae ((hF j).mono fun _ hx ↦ by dsimp only; rw [hx])
  simpa only [heq_0, heq_j] using h1

/-- Function-level convergence of duality pairings `∫ f j * g j → ∫ f₀ * g₀` on `(0, T)` when
`f j ⇀ f₀` weakly in `Lʳ(0, T)` and `g j → g₀` strongly in `L^{r'}(0, T)` for Hölder conjugate
exponents `(r, r')`. -/
theorem tendsto_integral_mul_of_strong {r r' T : ℝ} {f g : ℕ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (h : TendstoWeakLp r T f f₀) (hrr' : r.HolderConjugate r')
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal r') (timeMeasure T))
    (hg₀ : MemLp g₀ (ENNReal.ofReal r') (timeMeasure T))
    (hstrong : Tendsto (fun j ↦ eLpNorm (g j - g₀) (ENNReal.ofReal r') (timeMeasure T))
      atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, f j x * g j x ∂timeMeasure T) atTop
      (𝓝 (∫ x, f₀ x * g₀ x ∂timeMeasure T)) := by
  have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_time T
  rcases h with ⟨hr, F, F₀, hF, hF₀, hlim⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  let _ : Fact (1 ≤ ENNReal.ofReal r') :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hrr'.symm.lt.le⟩
  let G : ℕ → LpOpenInterval r' T := fun j ↦ (hg j).toLp (g j)
  let G₀ : LpOpenInterval r' T := hg₀.toLp g₀
  have hG_lim : Tendsto G atTop (𝓝 G₀) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [G, G₀, Lp.edist_toLp_toLp] using hstrong
  have hpair := tendsto_integral_mul_of_weak_of_strong_Lp hrr'.symm hlim hG_lim
  have heq_j : ∀ j, (∫ x, (F j : ℝ → ℝ) x * (G j : ℝ → ℝ) x ∂timeMeasure T) =
      ∫ x, f j x * g j x ∂timeMeasure T := fun j ↦
    integral_congr_ae (((hF j).mul (hg j).coeFn_toLp).mono fun _ hx ↦ hx)
  have heq_0 : (∫ x, (F₀ : ℝ → ℝ) x * (G₀ : ℝ → ℝ) x ∂timeMeasure T) =
      ∫ x, f₀ x * g₀ x ∂timeMeasure T :=
    integral_congr_ae ((hF₀.mul hg₀.coeFn_toLp).mono fun _ hx ↦ hx)
  simpa only [heq_j, heq_0] using hpair

end TendstoWeakLp

/-- Weak sequential compactness at the function level: any sequence in `Lʳ(0, T)` (`1 < r`) with
uniformly bounded `eLpNorm` admits a `TendstoWeakLp` convergent subsequence. -/
theorem exists_subseq_tendstoWeakLp_of_memLp_bound {r T : ℝ} (hr : 1 < r) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal r) (timeMeasure T))
    (hbound : ∃ C : ℝ, ∀ j, eLpNorm (f j) (ENNReal.ofReal r) (timeMeasure T) ≤ ENNReal.ofReal C) :
    ∃ (f₀ : ℝ → ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧ TendstoWeakLp r T (fun k ↦ f (σ k)) f₀ := by
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr.le⟩
  obtain ⟨C, hC⟩ := hbound
  let F : ℕ → LpOpenInterval r T := fun j ↦ (hf j).toLp (f j)
  have hF_norm : ∀ j, ‖F j‖ ≤ max C 0 := fun j ↦ by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hC j).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0)))).trans_eq
      (ENNReal.toReal_ofReal (le_max_right C 0))
  obtain ⟨F₀, σ, hσ, hlim⟩ := exists_subseq_weak_Lp hr hF_norm
  exact ⟨(F₀ : ℝ → ℝ), σ, hσ,
    ⟨hr.le, fun k ↦ F (σ k), F₀, fun k ↦ (hf (σ k)).coeFn_toLp, EventuallyEq.rfl, hlim⟩⟩

/-- Weak sequential compactness from a uniform `r`-power Lebesgue integral bound on `(0, T)`
(`1 < r`). -/
theorem exists_subseq_tendstoWeakLp_of_lintegral_rpow_le {r T : ℝ} (hr : 1 < r) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, AEStronglyMeasurable (f j) (timeMeasure T))
    (hbound : ∃ C : ℝ, ∀ j,
      ∫⁻ x in Ioo 0 T, ENNReal.ofReal (|f j x| ^ r) ≤ ENNReal.ofReal C) :
    ∃ (f₀ : ℝ → ℝ) (σ : ℕ → ℕ),
      StrictMono σ ∧ TendstoWeakLp r T (fun k ↦ f (σ k)) f₀ := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
  have hr_real : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  obtain ⟨C, hC⟩ := hbound
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have h_enorm : ∀ j, ∫⁻ x, ‖f j x‖ₑ ^ r ∂timeMeasure T ≤ ENNReal.ofReal M := fun j ↦ by
    have heq : (∫⁻ x, ‖f j x‖ₑ ^ r ∂timeMeasure T) =
        ∫⁻ x in Ioo 0 T, ENNReal.ofReal (|f j x| ^ r) := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [heq]
    exact (hC j).trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  have h_elpn : ∀ j, eLpNorm (f j) (ENNReal.ofReal r) (timeMeasure T) ≤
      ENNReal.ofReal (M ^ (1 / r)) := fun j ↦ by
    rw [eLpNorm_eq_eLpNorm' hr0 ENNReal.ofReal_ne_top (hf j), eLpNorm'_eq_lintegral_eNorm,
      hr_real, ← ENNReal.ofReal_rpow_of_nonneg hM0 (one_div_nonneg.2 hr_pos.le)]
    exact ENNReal.rpow_le_rpow (h_enorm j) (one_div_nonneg.2 hr_pos.le)
  have h_memLp : ∀ j, MemLp (f j) (ENNReal.ofReal r) (timeMeasure T) := fun j ↦
    memLp_iff.2 (lt_of_le_of_lt (h_elpn j) ENNReal.ofReal_lt_top)
  exact exists_subseq_tendstoWeakLp_of_memLp_bound hr h_memLp ⟨M ^ (1 / r), h_elpn⟩

end WeakLp

/-! ### Curves of Maximal Slope -/

section MaximalSlope

/-- For `0 < T`, a real function `f : ℝ → ℝ` is absolutely continuous on `[0, T]` with classical
derivative in `L¹(0, T)` if and only if it is represented on `[0, T]` by a unique interval Sobolev
class in `W^{1,1}(0, T)`. -/
theorem existsUnique_w1p_intervalRepresentativeL_iff {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∃! w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = f t) ↔
      AbsolutelyContinuousOnInterval f 0 T ∧ MemLp (deriv f) 1 (timeMeasure T) := by
  constructor
  · rintro ⟨w, hw, -⟩
    let v : C(Icc 0 T, ℝ) := TauCeti.W1p.intervalRepresentativeL hT w
    have hv_range : v ∈ range (TauCeti.W1p.intervalRepresentativeL (p := (1 : ℝ≥0∞)) hT) :=
      ⟨w, rfl⟩
    obtain ⟨hac_proj, hmem_proj⟩ :=
      (TauCeti.W1p.mem_range_intervalRepresentativeL_iff (p := (1 : ℝ≥0∞)) hT v).1 hv_range
    have hac : AbsolutelyContinuousOnInterval f 0 T := by
      refine hac_proj.congr fun t ht ↦ ?_
      rw [uIcc_of_le hT.le] at ht
      simpa only [v, projIcc_of_mem hT.le ht] using hw ⟨t, ht⟩
    have hderiv_eq : deriv (fun t ↦ v (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] deriv f := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
      simpa only [v, projIcc_of_mem hT.le hs_icc] using hw ⟨s, hs_icc⟩
    exact ⟨hac, hmem_proj.ae_eq hderiv_eq⟩
  · rintro ⟨hac, hmem⟩
    exact TauCeti.W1p.existsUnique_intervalRepresentativeL_eq (p := (1 : ℝ≥0∞)) hT hac hmem

/-- Existence-form equivalence between `W^{1,1}(0, T)` interval representation on `[0, T]` and
absolute continuity on `[0, T]` with `L¹(0, T)` derivative (`0 < T`). -/
theorem exists_w1p_intervalRepresentativeL_iff {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    (∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = f t) ↔
      AbsolutelyContinuousOnInterval f 0 T ∧ MemLp (deriv f) 1 (timeMeasure T) := by
  refine ⟨fun ⟨w, hw⟩ ↦ (existsUnique_w1p_intervalRepresentativeL_iff hT f).1 ⟨w, hw, fun v hv ↦
    TauCeti.W1p.intervalRepresentativeL_injective hT
      (ContinuousMap.ext fun t ↦ (hv t).trans (hw t).symm)⟩,
    fun h ↦ ((existsUnique_w1p_intervalRepresentativeL_iff hT f).2 h).exists⟩

/-- A curve `u : ℝ → U` is a `ψ`-curve of maximal slope for the driving energy `φ : U → EReal`
from initial datum `u₀` on `[0, T]` with exponent `p` if `u ∈ AC^p([0, T]; U)`, `u 0 = u₀`,
`u` takes values in `effectiveDomain φ` on `[0, T]`, `(φ ∘ u).toReal ∈ W^{1,1}(0, T)`, and the
extended-real energy-dissipation identity holds for every `t ∈ [0, T]`. -/
def IsCurveOfMaximalSlopePsi {U : Type*} [MetricSpace U] (p T : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (u₀ : U) (u : ℝ → U) : Prop :=
  MemACp p T u ∧
  u 0 = u₀ ∧
  (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
  AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
  MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) ∧
  ∀ t ∈ Icc 0 T,
    φ (u t) +
      ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
      ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
    φ (u 0)

/-- Defining formula for `IsCurveOfMaximalSlopePsi`. -/
theorem isCurveOfMaximalSlopePsi_def {U : Type*} [MetricSpace U] (p T : ℝ) (ψ : ℝ → ℝ)
    (φ : U → EReal) (u₀ : U) (u : ℝ → U) :
    IsCurveOfMaximalSlopePsi p T ψ φ u₀ u ↔
      MemACp p T u ∧
      u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
      MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) ∧
      ∀ t ∈ Icc 0 T,
        φ (u t) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
        φ (u 0) :=
  Iff.rfl

/-- Simp characterization of `IsCurveOfMaximalSlopePsi`. -/
@[simp, grind =]
theorem isCurveOfMaximalSlopePsi_iff {U : Type*} [MetricSpace U] {p T : ℝ} {ψ : ℝ → ℝ}
    {φ : U → EReal} {u₀ : U} {u : ℝ → U} :
    IsCurveOfMaximalSlopePsi p T ψ φ u₀ u ↔
      MemACp p T u ∧
      u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
      AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T ∧
      MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) ∧
      ∀ t ∈ Icc 0 T,
        φ (u t) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
        φ (u 0) :=
  Iff.rfl

/-- Equivalent formulation of `IsCurveOfMaximalSlopePsi` for `0 < T` using an explicit Sobolev
element in `TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1`. -/
theorem isCurveOfMaximalSlopePsi_iff_w1p {U : Type*} [MetricSpace U] {p T : ℝ} (hT : 0 < T)
    {ψ : ℝ → ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U} :
    IsCurveOfMaximalSlopePsi p T ψ φ u₀ u ↔
      MemACp p T u ∧
      u 0 = u₀ ∧
      (∀ t ∈ Icc 0 T, u t ∈ effectiveDomain φ) ∧
      (∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
        ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal) ∧
      ∀ t ∈ Icc 0 T,
        φ (u t) +
          ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
        φ (u 0) := by
  rw [isCurveOfMaximalSlopePsi_iff,
    exists_w1p_intervalRepresentativeL_iff hT (fun t ↦ (φ (u t)).toReal)]
  tauto

namespace IsCurveOfMaximalSlopePsi

variable {U : Type*} [MetricSpace U] {p p' c_ψ T : ℝ} {ψ : ℝ → ℝ} {φ : U → EReal}
  {u₀ : U} {u : ℝ → U}

/-- A `ψ`-curve of maximal slope belongs to `AC^p([0, T]; U)`. -/
theorem memACp (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) : MemACp p T u :=
  h.1

/-- A `ψ`-curve of maximal slope starts at `u₀`. -/
theorem init_eq (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) : u 0 = u₀ :=
  h.2.1

/-- Along a `ψ`-curve of maximal slope, `u t ∈ effectiveDomain φ` for all `t ∈ [0, T]`. -/
theorem mem_effectiveDomain (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : u t ∈ Papers.arxiv_2606_14432.effectiveDomain φ :=
  h.2.2.1 t ht

/-- Along a `ψ`-curve of maximal slope, `t ↦ (φ (u t)).toReal` is absolutely continuous on
`[0, T]`. -/
theorem absolutelyContinuousOnInterval_comp (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) :
    AbsolutelyContinuousOnInterval (fun t ↦ (φ (u t)).toReal) 0 T :=
  h.2.2.2.1

/-- Along a `ψ`-curve of maximal slope, `deriv (fun t ↦ (φ (u t)).toReal)` belongs to
`L¹(0, T)`. -/
theorem memLp_deriv_comp (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) :
    MemLp (deriv fun t ↦ (φ (u t)).toReal) 1 (timeMeasure T) :=
  h.2.2.2.2.1

/-- Along a `ψ`-curve of maximal slope with `0 < T`, `(φ ∘ u).toReal` is the continuous
representative of an element of `W^{1,1}(0, T)`. -/
theorem exists_w1p_representative (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) (hT : 0 < T) :
    ∃ w : TauCeti.W1p volume ⟨Ioo 0 T, isOpen_Ioo⟩ 1,
      ∀ t : Icc 0 T, TauCeti.W1p.intervalRepresentativeL hT w t = (φ (u t)).toReal :=
  (exists_w1p_intervalRepresentativeL_iff hT _).2
    ⟨h.absolutelyContinuousOnInterval_comp, h.memLp_deriv_comp⟩

/-- Extended-real energy-dissipation identity along a `ψ`-curve of maximal slope for
`t ∈ [0, T]`. -/
theorem ede_eq (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    φ (u t) +
      ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
      ((∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
    φ (u 0) :=
  h.2.2.2.2.2 t ht

/-- Finiteness of the kinetic dissipation integral over `(0, t)` for every `t ∈ [0, T]`. -/
theorem lintegral_extPsi_ne_top (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) ≠ ∞ := by
  intro htop
  have heq := h.ede_eq ht
  have h0_top : φ (u 0) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u 0)).1 (h.mem_effectiveDomain ⟨le_rfl, ht.1.trans ht.2⟩)
  rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hφ.ne_bot _),
    EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)] at heq
  exact h0_top heq.symm

/-- Finiteness of the dual slope-dissipation integral over `(0, t)` for every `t ∈ [0, T]`. -/
theorem lintegral_extPsiStar_ne_top (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r)) ≠ ∞ := by
  intro htop
  have heq := h.ede_eq ht
  have h0_top : φ (u 0) ≠ ⊤ :=
    (mem_effectiveDomain_iff φ (u 0)).1 (h.mem_effectiveDomain ⟨le_rfl, ht.1.trans ht.2⟩)
  have h1_bot : φ (u t) +
      ((∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hφ.ne_bot _, EReal.coe_ennreal_ne_bot _⟩
  rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot h1_bot] at heq
  exact h0_top heq.symm

/-- Almost-everywhere membership of `u r` in `domLocalSlope φ` along a `ψ`-curve of maximal slope
when `localSlope φ ∘ u` is almost-everywhere measurable. -/
theorem ae_mem_domLocalSlope (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hmeas : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T)) :
    ∀ᵐ r ∂timeMeasure T, u r ∈ domLocalSlope φ := by
  have hm_ext : AEMeasurable (fun r ↦ extPsiStar ψ (localSlope φ (u r))) (timeMeasure T) :=
    (continuous_extPsiStar hψ).measurable.comp_aemeasurable hmeas
  have hfin := ae_lt_top' hm_ext (h.lintegral_extPsiStar_ne_top hφ ⟨hT.le, le_rfl⟩)
  filter_upwards [hfin] with r hr
  rw [mem_domLocalSlope_iff]
  by_contra! htop
  rw [top_le_iff.1 htop, extPsiStar_top] at hr
  exact (lt_irrefl ∞) hr

/-- Along a `ψ`-curve of maximal slope with `localSlope φ ∘ u` almost-everywhere measurable,
`r ↦ (localSlope φ (u r)).toReal` belongs to `L^{p'}(0, T)`. -/
theorem memLp_localSlope (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hmeas : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T)) :
    MemLp (fun r ↦ (localSlope φ (u r)).toReal) (ENNReal.ofReal p') (timeMeasure T) := by
  have hp'_pos : 0 < p' := zero_lt_one.trans hψ.one_lt_p'
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.2 hp'_pos).ne'
  have hp'_real : 0 < (ENNReal.ofReal p').toReal := ENNReal.toReal_pos hp'0 ENNReal.ofReal_ne_top
  have hae_meas : AEMeasurable (fun r ↦ (localSlope φ (u r)).toReal) (timeMeasure T) :=
    ENNReal.measurable_toReal.comp_aemeasurable hmeas
  have hae_dom := h.ae_mem_domLocalSlope hφ hψ hT hmeas
  have hpoint : ∀ᵐ r ∂timeMeasure T,
      ENNReal.ofReal c_ψ * ‖(localSlope φ (u r)).toReal‖ₑ ^ p' ≤
        extPsiStar ψ (localSlope φ (u r)) + ENNReal.ofReal c_ψ⁻¹ := by
    filter_upwards [hae_dom] with r hr
    have hlt : localSlope φ (u r) < ∞ := (mem_domLocalSlope_iff φ (u r)).1 hr
    set s : ℝ := (localSlope φ (u r)).toReal
    have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
    have hcoerc : c_ψ * |s| ^ p' ≤ psiStar ψ s + c_ψ⁻¹ := by
      linarith [psiStar_ge_rpow hψ s]
    have h_lhs : ENNReal.ofReal c_ψ * ‖s‖ₑ ^ p' = ENNReal.ofReal (c_ψ * |s| ^ p') := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg s) hp'_pos.le,
        ← ENNReal.ofReal_mul hψ.c_pos.le]
    have h_rhs : ENNReal.ofReal (psiStar ψ s + c_ψ⁻¹) =
        extPsiStar ψ (localSlope φ (u r)) + ENNReal.ofReal c_ψ⁻¹ := by
      rw [ENNReal.ofReal_add (psiStar_nonneg hψ s) (inv_nonneg.2 hψ.c_pos.le),
        extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hlt.ne]
    exact h_lhs.trans_le ((ENNReal.ofReal_le_ofReal hcoerc).trans_eq h_rhs)
  have hint_prod : ENNReal.ofReal c_ψ *
      ∫⁻ r, ‖(localSlope φ (u r)).toReal‖ₑ ^ p' ∂timeMeasure T < ∞ := by
    rw [← lintegral_const_mul'' _ (hae_meas.eNorm.pow_const p')]
    refine lt_of_le_of_lt (lintegral_mono_ae hpoint) ?_
    have hm_ext : AEMeasurable (fun r ↦ extPsiStar ψ (localSlope φ (u r))) (timeMeasure T) :=
      (continuous_extPsiStar hψ).measurable.comp_aemeasurable hmeas
    rw [lintegral_add_left' hm_ext, setLIntegral_const, Real.volume_Ioo, sub_zero]
    exact ENNReal.add_lt_top.2
      ⟨lt_top_iff_ne_top.2 (h.lintegral_extPsiStar_ne_top hφ ⟨hT.le, le_rfl⟩),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hint_rpow : ∫⁻ r, ‖(localSlope φ (u r)).toReal‖ₑ ^ (ENNReal.ofReal p').toReal
      ∂timeMeasure T < ∞ := by
    rw [ENNReal.toReal_ofReal hp'_pos.le]
    by_contra! htop
    rw [top_le_iff.1 htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hψ.c_pos).ne'] at hint_prod
    exact (lt_irrefl ∞) hint_prod
  rw [memLp_iff, eLpNorm_eq_eLpNorm' hp'0 ENNReal.ofReal_ne_top hae_meas.aestronglyMeasurable]
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp'_real] at hint_rpow
  by_contra! htop
  rw [top_le_iff.1 htop, ENNReal.top_rpow_of_pos hp'_real] at hint_rpow
  exact (lt_irrefl ∞) hint_rpow

/-- Integrability of `r ↦ ψ (metricDerivative u r).toReal` on `(0, T)` along a `ψ`-curve of
maximal slope. -/
theorem integrable_psi_metricDerivative (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T) :
    Integrable (fun r ↦ ψ (TauCeti.metricDerivative u r).toReal) (timeMeasure T) := by
  have hAC := h.memACp.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
  have hae_fin : ∀ᵐ r ∂timeMeasure T, TauCeti.metricDerivative u r < ∞ := by
    rw [timeMeasure_eq_restrict_uIoc hT.le]
    exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
  have hm : AEMeasurable (fun r ↦ ψ (TauCeti.metricDerivative u r).toReal) (timeMeasure T) :=
    hψ.contDiff.continuous.measurable.comp_aemeasurable
      (timeMeasure_eq_restrict_uIoc hT.le ▸
        ENNReal.measurable_toReal.comp_aemeasurable hAC.aemeasurable_metricDerivative)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_congr_ae (f := fun r ↦ ‖ψ (TauCeti.metricDerivative u r).toReal‖ₑ)
      (g := fun r ↦ extPsi ψ (TauCeti.metricDerivative u r)) ?_]
  · exact lt_top_iff_ne_top.2 (h.lintegral_extPsi_ne_top hφ ⟨hT.le, le_rfl⟩)
  · filter_upwards [hae_fin] with r hr
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ.nonneg _), extPsi_def,
      ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]

/-- Integrability of `r ↦ psiStar ψ (localSlope φ (u r)).toReal` on `(0, T)` along a `ψ`-curve of
maximal slope when `localSlope φ ∘ u` is almost-everywhere measurable. -/
theorem integrable_psiStar_localSlope (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hmeas : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T)) :
    Integrable (fun r ↦ psiStar ψ (localSlope φ (u r)).toReal) (timeMeasure T) := by
  have hae_dom := h.ae_mem_domLocalSlope hφ hψ hT hmeas
  have hm : AEMeasurable (fun r ↦ psiStar ψ (localSlope φ (u r)).toReal) (timeMeasure T) :=
    (continuous_psiStar hψ).measurable.comp_aemeasurable
      (ENNReal.measurable_toReal.comp_aemeasurable hmeas)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_congr_ae (f := fun r ↦ ‖psiStar ψ (localSlope φ (u r)).toReal‖ₑ)
      (g := fun r ↦ extPsiStar ψ (localSlope φ (u r))) ?_]
  · exact lt_top_iff_ne_top.2 (h.lintegral_extPsiStar_ne_top hφ ⟨hT.le, le_rfl⟩)
  · filter_upwards [hae_dom] with r hr
    have hlt : localSlope φ (u r) < ∞ := (mem_domLocalSlope_iff φ (u r)).1 hr
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (psiStar_nonneg hψ _), extPsiStar_def,
      ite_eq_right_iff.2 fun htop ↦ absurd htop hlt.ne]

/-- Real Bochner interval-integral form of the energy-dissipation identity along a `ψ`-curve of
maximal slope for every `t ∈ [0, T]`. -/
theorem ede_toReal_eq (h : IsCurveOfMaximalSlopePsi p T ψ φ u₀ u)
    (hφ : IsDrivingEnergy φ) (hψ : IsDissipationPotential p p' c_ψ ψ) (hT : 0 < T)
    (hmeas : AEMeasurable (fun r ↦ localSlope φ (u r)) (timeMeasure T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (φ (u t)).toReal + (∫ r in (0 : ℝ)..t, ψ (TauCeti.metricDerivative u r).toReal) +
      (∫ r in (0 : ℝ)..t, psiStar ψ (localSlope φ (u r)).toReal) = (φ (u 0)).toReal := by
  have hAC := h.memACp.absolutelyContinuousOnInterval hψ.one_lt_p.le hT.le
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hae_fin_md : ∀ᵐ r ∂volume.restrict (Ioo 0 t), TauCeti.metricDerivative u r < ∞ := by
    have hae_T : ∀ᵐ r ∂timeMeasure T, TauCeti.metricDerivative u r < ∞ := by
      rw [timeMeasure_eq_restrict_uIoc hT.le]
      exact ae_lt_top' hAC.aemeasurable_metricDerivative hAC.lintegral_metricDerivative_lt_top.ne
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hae_T
  have hae_dom_t : ∀ᵐ r ∂volume.restrict (Ioo 0 t), localSlope φ (u r) < ∞ := by
    have hae_T := h.ae_mem_domLocalSlope hφ hψ hT hmeas
    have hae_sub : ∀ᵐ r ∂volume.restrict (Ioo 0 t), u r ∈ domLocalSlope φ :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hae_T
    exact hae_sub.mono fun r hr ↦ (mem_domLocalSlope_iff φ (u r)).1 hr
  have hint_psi_T : IntegrableOn (fun r ↦ ψ (TauCeti.metricDerivative u r).toReal)
      (Ioo 0 T) volume :=
    h.integrable_psi_metricDerivative hφ hψ hT
  have hint_psi_t : IntegrableOn (fun r ↦ ψ (TauCeti.metricDerivative u r).toReal)
      (Ioc 0 t) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1 (hint_psi_T.mono_set hsub)
  have hint_star_T : IntegrableOn (fun r ↦ psiStar ψ (localSlope φ (u r)).toReal)
      (Ioo 0 T) volume :=
    h.integrable_psiStar_localSlope hφ hψ hT hmeas
  have hint_star_t : IntegrableOn (fun r ↦ psiStar ψ (localSlope φ (u r)).toReal)
      (Ioc 0 t) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1 (hint_star_T.mono_set hsub)
  have h1 : (∫⁻ r in Ioo 0 t, extPsi ψ (TauCeti.metricDerivative u r)) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..t, ψ (TauCeti.metricDerivative u r).toReal) := by
    rw [intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal hint_psi_t (Eventually.of_forall fun _ ↦ hψ.nonneg _),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine lintegral_congr_ae (hae_fin_md.mono fun r hr ↦ ?_)
    dsimp only
    rw [extPsi_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
  have h2 : (∫⁻ r in Ioo 0 t, extPsiStar ψ (localSlope φ (u r))) =
      ENNReal.ofReal (∫ r in (0 : ℝ)..t, psiStar ψ (localSlope φ (u r)).toReal) := by
    rw [intervalIntegral.integral_of_le ht.1,
      ofReal_integral_eq_lintegral_ofReal hint_star_t
        (Eventually.of_forall fun _ ↦ psiStar_nonneg hψ _),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine lintegral_congr_ae (hae_dom_t.mono fun r hr ↦ ?_)
    dsimp only
    rw [extPsiStar_def, ite_eq_right_iff.2 fun htop ↦ absurd htop hr.ne]
  have hI1_nn : 0 ≤ ∫ r in (0 : ℝ)..t, ψ (TauCeti.metricDerivative u r).toReal :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ hψ.nonneg _
  have hI2_nn : 0 ≤ ∫ r in (0 : ℝ)..t, psiStar ψ (localSlope φ (u r)).toReal :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ psiStar_nonneg hψ _
  have heq := h.ede_eq ht
  have hφt : φ (u t) = ((φ (u t)).toReal : EReal) :=
    (EReal.coe_toReal ((mem_effectiveDomain_iff φ (u t)).1 (h.mem_effectiveDomain ht))
      (hφ.ne_bot _)).symm
  have hφ0 : φ (u 0) = ((φ (u 0)).toReal : EReal) :=
    (EReal.coe_toReal
      ((mem_effectiveDomain_iff φ (u 0)).1 (h.mem_effectiveDomain ⟨le_rfl, hT.le⟩))
      (hφ.ne_bot _)).symm
  rw [h1, h2, EReal.coe_ennreal_ofReal, max_eq_left hI1_nn,
    EReal.coe_ennreal_ofReal, max_eq_left hI2_nn, hφt, hφ0,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
  exact heq

end IsCurveOfMaximalSlopePsi

private lemma extPsi_powerDissipation_eq {p : ℝ} (hp : 0 < p) (r : ℝ≥0∞) :
    extPsi (powerDissipation p) r = r ^ p / ENNReal.ofReal p := by
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [extPsi_top, ENNReal.top_rpow_of_pos hp, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  · simp only [extPsi_def, hr, ↓reduceIte, powerDissipation_def,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_div_of_pos hp,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hr]

private lemma extPsiStar_powerDissipation_eq {p p' : ℝ} (hp : p.HolderConjugate p')
    (r : ℝ≥0∞) :
    extPsiStar (powerDissipation p) r = r ^ p' / ENNReal.ofReal p' := by
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [extPsiStar_top, ENNReal.top_rpow_of_pos hp.symm.pos,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  · simp only [extPsiStar_def, hr, ↓reduceIte, psiStar_powerDissipation hp,
      abs_of_nonneg ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_div_of_pos hp.symm.pos,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.symm.pos.le,
      ENNReal.ofReal_toReal hr]

private lemma lintegral_powerDissipation_eq_dissipation {U : Type*} [MetricSpace U]
    {p p' t : ℝ} (hp : p.HolderConjugate p') (ht : 0 ≤ t) (φ : U → EReal) (u : ℝ → U) :
    (∫⁻ r in Ioo 0 t, extPsi (powerDissipation p) (TauCeti.metricDerivative u r)) +
      (∫⁻ r in Ioo 0 t, extPsiStar (powerDissipation p) (localSlope φ (u r))) =
    TauCeti.dissipation p p' (localSlope φ) u 0 t := by
  simp_rw [extPsi_powerDissipation_eq hp.pos, extPsiStar_powerDissipation_eq hp, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp.pos).ne'),
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp.symm.pos).ne'),
    TauCeti.dissipation_def, TauCeti.curveAction_def, uIoc_of_le ht,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, div_eq_mul_inv, div_eq_mul_inv]

/-- Equivalence between `IsCurveOfMaximalSlopePsi` for the homogeneous `p`-power dissipation
potential `t ↦ |t| ^ p / p` and `TauCeti.IsCurveOfMaximalSlope` on `[0, T]` when `localSlope φ`
is a strong upper gradient for `φ`. -/
theorem isCurveOfMaximalSlopePsi_powerDissipation_iff {U : Type*} [MetricSpace U]
    {p p' T : ℝ} {φ : U → EReal} {u₀ : U} {u : ℝ → U}
    (hφ : IsDrivingEnergy φ) (hp : p.HolderConjugate p') (hT : 0 < T)
    (hg : TauCeti.IsStrongUpperGradient φ (localSlope φ)) :
    IsCurveOfMaximalSlopePsi p T (powerDissipation p) φ u₀ u ↔
      u 0 = u₀ ∧ TauCeti.IsCurveOfMaximalSlope p p' φ (localSlope φ) u (Icc 0 T) := by
  constructor
  · intro h
    refine ⟨h.init_eq, ?_⟩
    have hAC := h.memACp.absolutelyContinuousOnInterval hp.lt.le hT.le
    rw [TauCeti.isCurveOfMaximalSlope_Icc_iff hg hp hT.le hAC]
    refine ⟨(mem_effectiveDomain_iff φ (u 0)).1 (h.mem_effectiveDomain ⟨le_rfl, hT.le⟩),
      hφ.ne_bot _, ?_⟩
    have hede := h.ede_eq ⟨hT.le, le_rfl⟩
    rw [add_assoc, ← EReal.coe_ennreal_add,
      lintegral_powerDissipation_eq_dissipation hp hT.le φ u] at hede
    exact hede.le
  · rintro ⟨hu_init, hcms⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have hAC : AbsolutelyContinuousOnInterval u 0 T :=
      hcms.absolutelyContinuousOnInterval h0_mem hT_mem
    have hede : ∀ t ∈ Icc 0 T,
        φ (u t) +
          ((∫⁻ r in Ioo 0 t,
            extPsi (powerDissipation p) (TauCeti.metricDerivative u r) : ℝ≥0∞) : EReal) +
          ((∫⁻ r in Ioo 0 t,
            extPsiStar (powerDissipation p) (localSlope φ (u r)) : ℝ≥0∞) : EReal) =
        φ (u 0) := fun t ht ↦ by
      rw [add_assoc, ← EReal.coe_ennreal_add,
        lintegral_powerDissipation_eq_dissipation hp ht.1 φ u]
      exact (hcms.apply_eq_add_dissipation hg hp h0_mem ht ht.1).symm
    have hdiss_ne_top : TauCeti.dissipation p p' (localSlope φ) u 0 T ≠ ∞ := by
      intro htop
      have heq := hcms.apply_eq_add_dissipation hg hp h0_mem hT_mem hT.le
      rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (hφ.ne_bot _)] at heq
      exact hcms.apply_ne_top h0_mem heq
    have hact_ne_top : TauCeti.curveAction p u 0 T ≠ ∞ := by
      intro htop
      apply hdiss_ne_top
      rw [TauCeti.dissipation_def, htop,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, top_add]
    have hu_acp : MemACp p T u :=
      (memACp_iff_ac_and_curveAction_ne_top hp.lt hT).2 ⟨hAC, hact_ne_top⟩
    have hint_prod : ∫⁻ r in Ioo 0 T, localSlope φ (u r) * TauCeti.metricDerivative u r ≠ ∞ := by
      have hle := hAC.lintegral_mul_metricDerivative_le_dissipation (g := localSlope φ) hp
      rw [uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hle
      exact ne_top_of_le_ne_top hdiss_ne_top hle
    obtain ⟨hdom, -, _, hw11, -⟩ := memW11_comp_of_isStrongUpperGradient_enorm hφ.ne_bot hg
      hp.lt hT hu_acp ((mem_effectiveDomain_iff φ (u 0)).2 (hcms.apply_ne_top h0_mem)) hint_prod
    exact (isCurveOfMaximalSlopePsi_iff_w1p hT).2 ⟨hu_acp, hu_init, hdom, hw11, hede⟩

end MaximalSlope

/-! ### Metric Ascoli-Arzelà and Metric Aubin-Lions Compactness Tools -/

section Compactness

private lemma edist_liminf_le_of_tendsto {X : Type*} [PseudoEMetricSpace X]
    ⦃v w : ℕ → X⦄ ⦃y z : X⦄ (hv : Tendsto v atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z)) :
    edist y z ≤ liminf (fun n ↦ edist (v n) (w n)) atTop := by
  have hlim : Tendsto (fun n ↦ edist (v n) (w n)) atTop (𝓝 (edist y z)) :=
    (continuous_edist.tendsto (y, z)).comp (hv.prodMk_nhds hw)
  exact hlim.liminf_eq.symm.le

private lemma holderModulus_tendsto_zero {p T M : ℝ} (hp : 1 < p) (t : Icc 0 T) :
    Tendsto (fun s : Icc 0 T ↦ ENNReal.ofReal (|t.val - s.val| ^ (1 - 1 / p) * M))
      (𝓝 t) (𝓝 0) := by
  have hexp : 0 < 1 - 1 / p := sub_pos.2 ((div_lt_one (zero_lt_one.trans hp)).2 hp)
  have hcont : Continuous (fun s : Icc 0 T ↦ ENNReal.ofReal (|t.val - s.val| ^ (1 - 1 / p) * M)) :=
    ENNReal.continuous_ofReal.comp
      ((((continuous_const.sub continuous_subtype_val).abs).rpow_const
        fun _ ↦ Or.inr hexp.le).mul continuous_const)
  have h0 : ENNReal.ofReal (|t.val - t.val| ^ (1 - 1 / p) * M) = 0 := by
    rw [sub_self, abs_zero, Real.zero_rpow hexp.ne', zero_mul, ENNReal.ofReal_zero]
  simpa only [h0] using hcont.tendsto t

private lemma dist_le_holder_of_memACp {U : Type*} [PseudoMetricSpace U] {p T M : ℝ}
    (hp : 1 ≤ p) (hT : 0 ≤ T) {u : ℝ → U} (hu : MemACp p T u)
    (hM : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T →
      ∫ r in s..t, (TauCeti.metricDerivative u r).toReal ≤ (t - s) ^ (1 - 1 / p) * M)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (u s) (u t) ≤ |s - t| ^ (1 - 1 / p) * M := by
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact (hu.dist_le_integral_metricDerivative hp hT hs.1 hst ht.2).trans (hM hs.1 hst ht.2)
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hts)]
    exact (hu.dist_le_integral_metricDerivative hp hT ht.1 hts hs.2).trans (hM ht.1 hts hs.2)

/-- Compactness for `AC^p([0, T]; U)` trajectories under a uniform energy bound: if
`|u_j'| ⇀ η` weakly in `L^p(0, T)` (`1 < p`) and `⨆ j, ⨆ t ∈ Icc 0 T, φ (u_j t) < ⊤`, then a
subsequence converges pointwise everywhere on `[0, T]` to some `u ∈ AC^p([0, T]; U)` with
`|u'| ≤ η` almost everywhere on `(0, T)`. -/
theorem exists_subseq_tendsto_everywhere_of_sup_le {U : Type*} [MetricSpace U]
    {p T : ℝ} {φ : U → EReal} {u_seq : ℕ → ℝ → U} {η : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hφ : IsDrivingEnergy φ)
    (hu : ∀ j, MemACp p T (u_seq j))
    (hweak : TendstoWeakLp p T (fun j r ↦ (TauCeti.metricDerivative (u_seq j) r).toReal) η)
    (hsup : (⨆ j, ⨆ t ∈ Icc 0 T, φ (u_seq j t)) < ⊤) :
    ∃ (u : ℝ → U) (σ : ℕ → ℕ),
      StrictMono σ ∧
      MemACp p T u ∧
      (∀ᵐ r ∂timeMeasure T, (TauCeti.metricDerivative u r).toReal ≤ η r) ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t)) := by
  set S_sup : EReal := ⨆ j, ⨆ t ∈ Icc 0 T, φ (u_seq j t)
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hS_nonneg : 0 ≤ S_sup :=
    (hφ.nonneg (u_seq 0 0)).trans
      ((le_iSup₂ (f := fun t (_ : t ∈ Icc 0 T) ↦ φ (u_seq 0 t)) 0 h0_mem).trans
        (le_iSup (fun j ↦ ⨆ t ∈ Icc 0 T, φ (u_seq j t)) 0))
  have hS_bot : S_sup ≠ ⊥ := ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hS_nonneg)
  let C : ℝ := S_sup.toReal
  have hS_eq : S_sup = (C : EReal) := (EReal.coe_toReal hsup.ne hS_bot).symm
  have hsublevel : ∀ j (t : Icc 0 T), u_seq j t.val ∈ {w : U | φ w ≤ (C : EReal)} := fun j t ↦ by
    change φ (u_seq j t.val) ≤ (C : EReal)
    rw [← hS_eq]
    exact (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 T) ↦ φ (u_seq j s)) t.val t.property).trans
      (le_iSup (fun i ↦ ⨆ s ∈ Icc 0 T, φ (u_seq i s)) j)
  obtain ⟨M, -, hM⟩ := hweak.exists_intervalIntegral_le
  let ω : Icc 0 T → Icc 0 T → ℝ≥0∞ :=
    fun s t ↦ ENNReal.ofReal (|s.val - t.val| ^ (1 - 1 / p) * M)
  have hvω : ∀ s t : Icc 0 T,
      limsup (fun k ↦ edist (u_seq k s.val) (u_seq k t.val)) atTop ≤ ω s t := fun s t ↦ by
    refine limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ (Eventually.of_forall fun k ↦ ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (dist_le_holder_of_memACp hp.le hT.le (hu k) (hM k) s.property t.property)
  have hK_seq : ∀ (_ : Icc 0 T) ⦃w : ℕ → U⦄,
      (∀ n, w n ∈ {x : U | φ x ≤ (C : EReal)}) →
        ∃ y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 y) := fun _ w hw ↦ by
    obtain ⟨y, -, ψ, hψ, hlim⟩ := (hφ.isCompact_sublevel C).isSeqCompact hw
    exact ⟨y, ψ, hψ, hlim⟩
  obtain ⟨σ, hσ, u₀, htend₀, -⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
    (l := 𝓝) (K := fun _ ↦ {x : U | φ x ≤ (C : EReal)})
    edist_liminf_le_of_tendsto hsublevel hK_seq hvω (holderModulus_tendsto_zero hp)
  let u : ℝ → U := IccExtend hT.le u₀
  have htend : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t)) := fun t ht ↦ by
    simpa only [u, IccExtend_of_mem hT.le u₀ ht] using htend₀ ⟨t, ht⟩
  have hbd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ T → dist (u s) (u t) ≤ ∫ r in s..t, η r := by
    intro s t hs hst ht
    have hs_mem : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
    have ht_mem : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
    have hlhs : Tendsto (fun k ↦ dist (u_seq (σ k) s) (u_seq (σ k) t))
        atTop (𝓝 (dist (u s) (u t))) :=
      (htend s hs_mem).dist (htend t ht_mem)
    have hrhs : Tendsto (fun k ↦ ∫ r in s..t, (TauCeti.metricDerivative (u_seq (σ k)) r).toReal)
        atTop (𝓝 (∫ r in s..t, η r)) :=
      (hweak.comp_subseq hσ).tendsto_intervalIntegral hs hst ht
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦
      (hu (σ k)).dist_le_integral_metricDerivative hp.le hT.le hs hst ht)
  exact ⟨u, σ, hσ, (memACp_iff p T u).2 ⟨η, hweak.memLp_limit, hbd⟩,
    ae_metricDerivative_le hp.le hT.le hweak.memLp_limit hbd, htend⟩

/-- Convenience variant of `exists_subseq_tendsto_everywhere_of_sup_le` taking an explicit real
upper bound `C` on `φ (u_j t)` for all `j` and `t ∈ [0, T]`. -/
theorem exists_subseq_tendsto_everywhere_of_forall_le {U : Type*} [MetricSpace U]
    {p T : ℝ} {φ : U → EReal} {u_seq : ℕ → ℝ → U} {η : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hφ : IsDrivingEnergy φ)
    (hu : ∀ j, MemACp p T (u_seq j))
    (hweak : TendstoWeakLp p T (fun j r ↦ (TauCeti.metricDerivative (u_seq j) r).toReal) η)
    (hsup : ∃ C : ℝ, ∀ j, ∀ t ∈ Icc 0 T, φ (u_seq j t) ≤ (C : EReal)) :
    ∃ (u : ℝ → U) (σ : ℕ → ℕ),
      StrictMono σ ∧
      MemACp p T u ∧
      (∀ᵐ r ∂timeMeasure T, (TauCeti.metricDerivative u r).toReal ≤ η r) ∧
      ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t)) := by
  obtain ⟨C, hC⟩ := hsup
  refine exists_subseq_tendsto_everywhere_of_sup_le hp hT hφ hu hweak ?_
  exact lt_of_le_of_lt (iSup_le fun j ↦ iSup₂_le fun t ht ↦ hC j t ht) (EReal.coe_lt_top C)

private lemma aemeasurable_toENNReal_comp_of_continuousOn {U : Type*} [TopologicalSpace U]
    [T2Space U] {φ : U → EReal} (hφ : IsDrivingEnergy φ) {T : ℝ} {v : ℝ → U}
    (hv : ContinuousOn v (Icc 0 T)) :
    AEMeasurable (fun t ↦ (φ (v t)).toENNReal) (timeMeasure T) := by
  have hlsc_φ : LowerSemicontinuous (fun w : U ↦ (φ w).toENNReal) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    have hpre : (fun w : U ↦ (φ w).toENNReal) ⁻¹' Ioi y = φ ⁻¹' Ioi (y : EReal) := by
      ext w
      simp only [mem_preimage, mem_Ioi]
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal (hφ.nonneg w)]
    rw [hpre]
    exact hφ.lowerSemicontinuous.isOpen_preimage (y : EReal)
  have hlsc_comp : LowerSemicontinuousOn (fun t ↦ (φ (v t)).toENNReal) (Ioo 0 T) :=
    (hlsc_φ.lowerSemicontinuousOn univ).comp (hv.mono Ioo_subset_Icc_self) (mapsTo_univ _ _)
  have hmeas_ind : Measurable ((Ioo 0 T).indicator fun t ↦ (φ (v t)).toENNReal) := by
    refine measurable_of_Ioi fun y ↦ ?_
    obtain ⟨O, hO_open, hO_eq⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hlsc_comp y
    have hpre : ((Ioo 0 T).indicator fun t ↦ (φ (v t)).toENNReal) ⁻¹' Ioi y = Ioo 0 T ∩ O := by
      ext t
      by_cases ht : t ∈ Ioo 0 T
      · have hiff : (φ (v t)).toENNReal ∈ Ioi y ↔ t ∈ O := by
          simpa [ht] using congrArg (t ∈ ·) hO_eq
        simp [ht, hiff]
      · simp [ht]
    exact hpre ▸ (isOpen_Ioo.inter hO_open).measurableSet
  exact hmeas_ind.aemeasurable.congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ by simp [ht])

private lemma tendsto_of_cluster_and_dense_dist {U : Type*} [MetricSpace U]
    {w : ℕ → U} {x : ℕ → U} (hx : DenseRange x)
    (hdist : ∀ m, ∃ L : ℝ, Tendsto (fun k ↦ dist (w k) (x m)) atTop (𝓝 L))
    {y : U} {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    (hy : Tendsto (fun r ↦ w (τ r)) atTop (𝓝 y)) :
    Tendsto w atTop (𝓝 y) := by
  have hdist_y : ∀ m, Tendsto (fun k ↦ dist (w k) (x m)) atTop (𝓝 (dist y (x m))) := fun m ↦ by
    obtain ⟨L, hL⟩ := hdist m
    have hsub : Tendsto (fun r ↦ dist (w (τ r)) (x m)) atTop (𝓝 (dist y (x m))) :=
      hy.dist tendsto_const_nhds
    rwa [tendsto_nhds_unique (hL.comp hτ) hsub] at hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m, dist y (x m) < ε / 3 := by
    obtain ⟨z, ⟨m, rfl⟩, hzm⟩ := Metric.mem_closure_iff.1 (hx y) (ε / 3) (by positivity)
    exact ⟨m, hzm⟩
  have hev : ∀ᶠ k in atTop, dist (w k) (x m) < 2 * ε / 3 :=
    (hdist_y m).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun k hk ↦ ?_⟩
  calc dist (w k) y
      ≤ dist (w k) (x m) + dist (x m) y := dist_triangle _ _ _
    _ = dist (w k) (x m) + dist y (x m) := by rw [dist_comm (x m) y]
    _ < 2 * ε / 3 + ε / 3 := add_lt_add (hN k hk) hm
    _ = ε := by ring

/-- Metric Aubin-Lions compactness tool with pinned-point convergence: if `u_j ∈ AC^p([0, T]; U)`
(`1 < p`) has `|u_j'| ⇀ η` weakly in `L^p(0, T)`, `(u_j t₀)_j` is precompact at some
`t₀ ∈ [0, T]`, and `⨆ j, ∫⁻ t in Ioo 0 T, (φ (u_j t)).toENNReal < ∞`, then a subsequence converges
almost everywhere on `(0, T)` and at `t₀` to some `u ∈ AC^p([0, T]; U)` with `|u'| ≤ η` almost
everywhere on `(0, T)`. -/
theorem exists_subseq_tendsto_ae_of_lintegral_le {U : Type*} [MetricSpace U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U] {p T : ℝ} {φ : U → EReal} {u_seq : ℕ → ℝ → U}
    {η : ℝ → ℝ} {t₀ : ℝ}
    (hp : 1 < p) (hT : 0 < T) (hφ : IsDrivingEnergy φ) (ht₀ : t₀ ∈ Icc 0 T)
    (hu : ∀ j, MemACp p T (u_seq j))
    (hweak : TendstoWeakLp p T (fun j r ↦ (TauCeti.metricDerivative (u_seq j) r).toReal) η)
    (hpre : IsCompact (closure (range fun j ↦ u_seq j t₀)))
    (hint : (⨆ j, ∫⁻ t in Ioo 0 T, (φ (u_seq j t)).toENNReal) < ∞) :
    ∃ (u : ℝ → U) (σ : ℕ → ℕ),
      StrictMono σ ∧
      MemACp p T u ∧
      (∀ᵐ r ∂timeMeasure T, (TauCeti.metricDerivative u r).toReal ≤ η r) ∧
      (∀ᵐ t ∂timeMeasure T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t))) ∧
      Tendsto (fun k ↦ u_seq (σ k) t₀) atTop (𝓝 (u t₀)) := by
  -- Step 1: Extract `σ₀` so that `u_seq (σ₀ k) t₀ → u_bar`.
  obtain ⟨u_bar, -, σ₀, hσ₀, hu_bar⟩ :=
    hpre.isSeqCompact fun j ↦ subset_closure (mem_range_self j)
  -- Step 2: Diagonal Ascoli extraction for distance profiles against a countable dense sequence.
  obtain ⟨u_zero, -⟩ := hφ.exists_eq_zero
  have : Nonempty U := ⟨u_zero⟩
  obtain ⟨x, hx_dense⟩ := TopologicalSpace.exists_dense_seq U
  obtain ⟨M, hM0, hM⟩ := hweak.exists_intervalIntegral_le
  have hexp : 0 < 1 - 1 / p := sub_pos.2 ((div_lt_one (zero_lt_one.trans hp)).2 hp)
  have hB_exists : ∀ m, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, dist (u_seq j t₀) (x m) ≤ B := fun m ↦ by
    obtain ⟨B, hB⟩ := hpre.isBounded.subset_closedBall (x m)
    refine ⟨max B 0, le_max_right B 0, fun j ↦ ?_⟩
    exact (Metric.mem_closedBall.1 (hB (subset_closure (mem_range_self j)))).trans
      (le_max_left B 0)
  choose B hB0 hB using hB_exists
  let R : ℕ → ℝ := fun m ↦ T ^ (1 - 1 / p) * M + B m
  let ω : Icc 0 T → Icc 0 T → ℝ≥0∞ :=
    fun s t ↦ ENNReal.ofReal (|s.val - t.val| ^ (1 - 1 / p) * M)
  have hprof_mem : ∀ m k (t : Icc 0 T),
      dist (u_seq k t.val) (x m) ∈ Icc 0 (R m) := fun m k t ↦ by
    refine ⟨dist_nonneg, ?_⟩
    have hdt₀ : dist (u_seq k t.val) (u_seq k t₀) ≤ T ^ (1 - 1 / p) * M := by
      have h1 := dist_le_holder_of_memACp hp.le hT.le (hu k) (hM k) t.property ht₀
      have habs : |t.val - t₀| ≤ T := by
        rw [abs_le]
        exact ⟨by linarith [t.property.1, ht₀.2], by linarith [t.property.2, ht₀.1]⟩
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) habs hexp.le)
        hM0)
    exact (dist_triangle (u_seq k t.val) (u_seq k t₀) (x m)).trans (add_le_add hdt₀ (hB m k))
  have hdiag_step : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ g : Icc 0 T → ℝ, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        Tendsto (fun n ↦ fun t : Icc 0 T ↦ dist (u_seq (σ₀ (ψ (ψ' n))) t.val) (x m))
          atTop (𝓝 g) := by
    intro m ψ hψ
    have hvω : ∀ s t : Icc 0 T,
        limsup (fun n ↦ edist (dist (u_seq (σ₀ (ψ n)) s.val) (x m))
          (dist (u_seq (σ₀ (ψ n)) t.val) (x m))) atTop ≤ ω s t := fun s t ↦ by
      refine limsup_le_of_le ⟨0, fun _ _ ↦ zero_le⟩ (Eventually.of_forall fun n ↦ ?_)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ((abs_dist_sub_le _ _ (x m)).trans ?_)
      exact dist_le_holder_of_memACp hp.le hT.le (hu (σ₀ (ψ n))) (hM (σ₀ (ψ n)))
        s.property t.property
    have hK_seq : ∀ (_ : Icc 0 T) ⦃w : ℕ → ℝ⦄,
        (∀ n, w n ∈ Icc 0 (R m)) →
          ∃ y, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ Tendsto (w ∘ ψ') atTop (𝓝 y) := fun _ w hw ↦ by
      obtain ⟨y, -, ψ', hψ', hlim⟩ := isCompact_Icc.isSeqCompact hw
      exact ⟨y, ψ', hψ', hlim⟩
    obtain ⟨ψ', hψ', g, hg, -⟩ := TauCeti.tendsto_subseq_of_limsup_edist_le
      (l := 𝓝) (K := fun _ ↦ Icc 0 (R m))
      edist_liminf_le_of_tendsto (fun n t ↦ hprof_mem m (σ₀ (ψ n)) t) hK_seq hvω
      (holderModulus_tendsto_zero hp)
    exact ⟨g, ψ', hψ', tendsto_pi_nhds.2 hg⟩
  obtain ⟨ψ_diag, hψ_diag, hprof_conv⟩ :=
    TauCeti.extraction_forall_exists_tendsto (l := 𝓝)
      (x := fun m k (t : Icc 0 T) ↦ dist (u_seq (σ₀ k) t.val) (x m)) hdiag_step
  let σ : ℕ → ℕ := σ₀ ∘ ψ_diag
  have hσ : StrictMono σ := hσ₀.comp hψ_diag
  have hu_bar_σ : Tendsto (fun k ↦ u_seq (σ k) t₀) atTop (𝓝 u_bar) :=
    hu_bar.comp hψ_diag.tendsto_atTop
  have hdist_conv : ∀ t ∈ Icc 0 T, ∀ m,
      ∃ L : ℝ, Tendsto (fun k ↦ dist (u_seq (σ k) t) (x m)) atTop (𝓝 L) := fun t ht m ↦ by
    obtain ⟨g_m, hg_m⟩ := hprof_conv m
    exact ⟨g_m ⟨t, ht⟩, (tendsto_pi_nhds.1 hg_m) ⟨t, ht⟩⟩
  -- Step 3: Fatou's lemma produces a full-measure (hence dense) subset `S ⊆ Ioo 0 T`.
  have hae_meas_φ : ∀ k,
      AEMeasurable (fun t ↦ (φ (u_seq (σ k) t)).toENNReal) (timeMeasure T) := fun k ↦
    aemeasurable_toENNReal_comp_of_continuousOn hφ ((hu (σ k)).continuousOn hp.le hT.le)
  have hfatou : ∫⁻ t, liminf (fun k ↦ (φ (u_seq (σ k) t)).toENNReal) atTop ∂timeMeasure T < ∞ := by
    refine lt_of_le_of_lt (lintegral_liminf_le' hae_meas_φ) ?_
    refine lt_of_le_of_lt ?_ hint
    refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩ fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := hb.exists
    exact hk.trans (le_iSup (fun j ↦ ∫⁻ t in Ioo 0 T, (φ (u_seq j t)).toENNReal) (σ k))
  have hae_lt_top : ∀ᵐ t ∂timeMeasure T,
      liminf (fun k ↦ (φ (u_seq (σ k) t)).toENNReal) atTop < ∞ :=
    ae_lt_top' (.liminf hae_meas_φ) hfatou.ne
  let S : Set ℝ :=
    {t ∈ Ioo 0 T | liminf (fun k ↦ (φ (u_seq (σ k) t)).toENNReal) atTop < ∞}
  have hS_ae : ∀ᵐ t ∂timeMeasure T, t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_lt_top] with t ht hlt
    exact ⟨ht, hlt⟩
  have hS_closure : Icc 0 T ⊆ closure S := by
    have hIoo_sub : Ioo 0 T ⊆ closure S := by
      intro t ht
      rw [mem_closure_iff]
      intro O hO htO
      by_contra! hempty
      have hpos : 0 < volume (O ∩ Ioo 0 T) :=
        (hO.inter isOpen_Ioo).measure_pos volume ⟨t, htO, ht⟩
      have hsub_compl : O ∩ Ioo 0 T ⊆ Ioo 0 T ∩ Sᶜ := fun s hs ↦
        ⟨hs.2, fun hsS ↦ Set.notMem_empty s (hempty ▸ ⟨hs.1, hsS⟩)⟩
      have hzero : volume (Ioo 0 T ∩ Sᶜ) = 0 := by
        have h1 : timeMeasure T Sᶜ = 0 := ae_iff.1 hS_ae
        rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h1
      exact hpos.ne' (le_antisymm ((measure_mono hsub_compl).trans_eq hzero) zero_le)
    simpa only [closure_Ioo hT.ne, closure_closure] using closure_mono hIoo_sub
  -- Step 4: Pointwise convergence along the full sequence `σ` at every `t ∈ S`.
  let S_sub : Set (Icc 0 T) := {z : Icc 0 T | z.val ∈ S}
  have hS_sub_dense : Dense S_sub := by
    intro z
    rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨O, hO_open, rfl⟩ := isOpen_induced_iff.1 hW
    obtain ⟨s, hsO, hsS⟩ := mem_closure_iff.1 (hS_closure z.property) O hO_open hzW
    exact ⟨⟨s, Ioo_subset_Icc_self hsS.1⟩, hsO, hsS⟩
  have hconv_S : ∀ z : S_sub, ∃ y : U,
      Tendsto (fun k ↦ u_seq (σ k) z.1.val) atTop (𝓝 y) := fun z ↦ by
    set L : ℝ≥0∞ := liminf (fun k ↦ (φ (u_seq (σ k) z.1.val)).toENNReal) atTop
    have hL_lt : L < ∞ := z.2.2
    have hL_succ : L < L + 1 := ENNReal.lt_add_right hL_lt.ne one_ne_zero
    have hfreq : ∃ᶠ k in atTop, (φ (u_seq (σ k) z.1.val)).toENNReal < L + 1 :=
      frequently_lt_of_liminf_lt ⟨∞, fun _ _ ↦ le_top⟩ hL_succ
    obtain ⟨τ, hτ, hτ_lt⟩ := extraction_of_frequently_atTop hfreq
    let B_z : ℝ := (L + 1).toReal
    have hB_z_top : L + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hL_lt.ne, ENNReal.one_ne_top⟩
    have hmem_sub : ∀ r, u_seq (σ (τ r)) z.1.val ∈ {w : U | φ w ≤ (B_z : EReal)} := fun r ↦ by
      change φ (u_seq (σ (τ r)) z.1.val) ≤ (B_z : EReal)
      dsimp only [B_z]
      rw [← EReal.coe_toENNReal (hφ.nonneg _), EReal.coe_ennreal_toReal hB_z_top,
        EReal.coe_ennreal_le_coe_ennreal_iff]
      exact (hτ_lt r).le
    obtain ⟨y, -, ρ, hρ, hy_lim⟩ := (hφ.isCompact_sublevel B_z).isSeqCompact hmem_sub
    exact ⟨y, tendsto_of_cluster_and_dense_dist hx_dense (hdist_conv z.1.val z.1.property)
      (hτ.comp hρ).tendsto_atTop hy_lim⟩
  choose y hy using hconv_S
  -- Step 5: Uniform continuity of `y` on `S_sub`, extension to `[0, T]`, `MemACp`, and `u t₀`.
  have hweak_σ : TendstoWeakLp p T
      (fun k r ↦ (TauCeti.metricDerivative (u_seq (σ k)) r).toReal) η := hweak.comp_subseq hσ
  have hy_int : ∀ a b : S_sub, a.1.val ≤ b.1.val →
      dist (y a) (y b) ≤ ∫ r in a.1.val..b.1.val, η r := fun a b hab ↦ by
    have hlhs := (hy a).dist (hy b)
    have hrhs := hweak_σ.tendsto_intervalIntegral a.1.property.1 hab b.1.property.2
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦
      (hu (σ k)).dist_le_integral_metricDerivative hp.le hT.le a.1.property.1 hab b.1.property.2)
  have hy_holder : ∀ a b : S_sub,
      dist (y a) (y b) ≤ |a.1.val - b.1.val| ^ (1 - 1 / p) * M := fun a b ↦ by
    have hlhs := (hy a).dist (hy b)
    exact le_of_tendsto hlhs (Eventually.of_forall fun k ↦
      dist_le_holder_of_memACp hp.le hT.le (hu (σ k)) (hM (σ k)) a.1.property b.1.property)
  have hy_uc : UniformContinuous y := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    by_cases hM_pos : 0 < M
    · let δ : ℝ := (ε / (2 * M)) ^ (1 / (1 - 1 / p))
      have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
      have hdist_ab : |a.1.val - b.1.val| < δ := hab
      have hrpow_lt : |a.1.val - b.1.val| ^ (1 - 1 / p) ≤ ε / (2 * M) := by
        have hle := Real.rpow_le_rpow (abs_nonneg _) hdist_ab.le hexp.le
        simpa only [δ, ← Real.rpow_mul (by positivity : 0 ≤ ε / (2 * M)),
          one_div_mul_cancel hexp.ne', Real.rpow_one] using hle
      calc dist (y a) (y b)
          ≤ |a.1.val - b.1.val| ^ (1 - 1 / p) * M := hy_holder a b
        _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right hrpow_lt hM0
        _ = ε / 2 := by field_simp [hM_pos.ne']
        _ < ε := half_lt_self hε
    · have hM_zero : M = 0 := le_antisymm (le_of_not_gt hM_pos) hM0
      refine ⟨1, zero_lt_one, fun {a b} _ ↦ ?_⟩
      exact (hy_holder a b).trans_lt (by simp [hM_zero, hε])
  let u₀ : Icc 0 T → U := hS_sub_dense.extend y
  have hu₀_cont : Continuous u₀ := (hS_sub_dense.uniformContinuous_extend hy_uc).continuous
  let u : ℝ → U := IccExtend hT.le u₀
  have hu_cont : Continuous u := hu₀_cont.Icc_extend'
  have hu_eq_y : ∀ z : S_sub, u z.1.val = y z := fun z ↦ by
    change IccExtend hT.le u₀ z.1.val = y z
    rw [IccExtend_of_mem hT.le u₀ z.1.property]
    exact hS_sub_dense.extend_of_ind hy_uc z
  have hae_tend : ∀ᵐ t ∂timeMeasure T, Tendsto (fun k ↦ u_seq (σ k) t) atTop (𝓝 (u t)) := by
    filter_upwards [hS_ae] with t htS
    let z : S_sub := ⟨⟨t, Ioo_subset_Icc_self htS.1⟩, htS⟩
    rw [hu_eq_y z]
    exact hy z
  have hη_int : IntervalIntegrable η volume 0 T := by
    have : IsFiniteMeasure (timeMeasure T) := isFiniteMeasure_time T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).1
      (hweak.memLp_limit.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le))
  let Prim : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, η r
  have hPrim_cont : ContinuousOn Prim (Icc 0 T) :=
    uIcc_of_le hT.le ▸
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral hη_int
        left_mem_uIcc).continuousOn
  have hPrim_sub : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T →
      Prim b - Prim a = ∫ r in a..b, η r := fun {a b} ha hb ↦ by
    have ha_u : a ∈ uIcc 0 T := uIcc_of_le hT.le ▸ ha
    have hb_u : b ∈ uIcc 0 T := uIcc_of_le hT.le ▸ hb
    have h0a : IntervalIntegrable η volume 0 a :=
      hη_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ha_u)
    have hab : IntervalIntegrable η volume a b :=
      hη_int.mono_set (uIcc_subset_uIcc ha_u hb_u)
    dsimp only [Prim]
    linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab]
  have hbd : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → b ≤ T → dist (u a) (u b) ≤ ∫ r in a..b, η r := by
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
      have hlhs : Tendsto (fun n ↦ dist (u (a_seq n)) (u (b_seq n))) atTop
          (𝓝 (dist (u a) (u b))) :=
        (hu_cont.tendsto a |>.comp ha_lim).dist (hu_cont.tendsto b |>.comp hb_lim)
      have ha_nhds : Tendsto a_seq atTop (𝓝[Icc 0 T] a) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall ha_icc)
      have hb_nhds : Tendsto b_seq atTop (𝓝[Icc 0 T] b) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
          (Eventually.of_forall hb_icc)
      have hrhs : Tendsto (fun n ↦ ∫ r in (a_seq n)..(b_seq n), η r) atTop
          (𝓝 (∫ r in a..b, η r)) := by
        have hsub_lim : Tendsto (fun n ↦ Prim (b_seq n) - Prim (a_seq n)) atTop
            (𝓝 (Prim b - Prim a)) :=
          ((hPrim_cont b hb_mem).tendsto.comp hb_nhds).sub
            ((hPrim_cont a ha_mem).tendsto.comp ha_nhds)
        simpa only [fun n ↦ hPrim_sub (ha_icc n) (hb_icc n), hPrim_sub ha_mem hb_mem] using
          hsub_lim
      refine le_of_tendsto_of_tendsto hlhs hrhs (hev_lt.mono fun n hn ↦ ?_)
      let za : S_sub := ⟨⟨a_seq n, ha_icc n⟩, haS n⟩
      let zb : S_sub := ⟨⟨b_seq n, hb_icc n⟩, hbS n⟩
      dsimp only
      rw [hu_eq_y za, hu_eq_y zb]
      exact hy_int za zb hn.le
  -- Step 6: Identify `u t₀ = u_bar` by letting `S ∋ t_seq n → t₀`.
  have hu_t₀ : u_bar = u t₀ := by
    obtain ⟨t_seq, htS, ht_lim⟩ := mem_closure_iff_seq_limit.1 (hS_closure ht₀)
    have ht_icc : ∀ n, t_seq n ∈ Icc 0 T := fun n ↦ Ioo_subset_Icc_self (htS n).1
    have hstep_n : ∀ n, dist u_bar (u t₀) ≤
        (∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n), η r) + dist (u (t_seq n)) (u t₀) := fun n ↦ by
      let z : S_sub := ⟨⟨t_seq n, ht_icc n⟩, htS n⟩
      have hconv_tn : Tendsto (fun k ↦ u_seq (σ k) (t_seq n)) atTop (𝓝 (u (t_seq n))) := by
        rw [hu_eq_y z]
        exact hy z
      have hmin_nn : 0 ≤ t₀ ⊓ t_seq n := le_inf ht₀.1 (ht_icc n).1
      have hminmax : t₀ ⊓ t_seq n ≤ t₀ ⊔ t_seq n := inf_le_sup
      have hmax_le : t₀ ⊔ t_seq n ≤ T := sup_le ht₀.2 (ht_icc n).2
      have hlhs : Tendsto (fun k ↦ dist (u_seq (σ k) t₀) (u t₀)) atTop (𝓝 (dist u_bar (u t₀))) :=
        hu_bar_σ.dist tendsto_const_nhds
      have hrhs : Tendsto (fun k ↦
          (∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n),
            (TauCeti.metricDerivative (u_seq (σ k)) r).toReal) +
          dist (u_seq (σ k) (t_seq n)) (u (t_seq n)) + dist (u (t_seq n)) (u t₀)) atTop
          (𝓝 ((∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n), η r) + 0 + dist (u (t_seq n)) (u t₀))) :=
        ((hweak_σ.tendsto_intervalIntegral hmin_nn hminmax hmax_le).add
          (by simpa only [dist_self] using
            hconv_tn.dist (tendsto_const_nhds (x := u (t_seq n))))).add tendsto_const_nhds
      have hineq : ∀ k, dist (u_seq (σ k) t₀) (u t₀) ≤
          (∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n),
            (TauCeti.metricDerivative (u_seq (σ k)) r).toReal) +
          dist (u_seq (σ k) (t_seq n)) (u (t_seq n)) + dist (u (t_seq n)) (u t₀) := fun k ↦ by
        have htri : dist (u_seq (σ k) t₀) (u t₀) ≤
            dist (u_seq (σ k) t₀) (u_seq (σ k) (t_seq n)) +
            dist (u_seq (σ k) (t_seq n)) (u (t_seq n)) + dist (u (t_seq n)) (u t₀) :=
          (dist_triangle _ (u (t_seq n)) _).trans
            (add_le_add_left (dist_triangle _ (u_seq (σ k) (t_seq n)) _) _)
        have hmd_le : dist (u_seq (σ k) t₀) (u_seq (σ k) (t_seq n)) ≤
            ∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n),
              (TauCeti.metricDerivative (u_seq (σ k)) r).toReal := by
          rcases le_total t₀ (t_seq n) with hle | hge
          · simpa only [inf_eq_left.2 hle, sup_eq_right.2 hle] using
              (hu (σ k)).dist_le_integral_metricDerivative hp.le hT.le ht₀.1 hle (ht_icc n).2
          · rw [dist_comm]
            simpa only [inf_eq_right.2 hge, sup_eq_left.2 hge] using
              (hu (σ k)).dist_le_integral_metricDerivative hp.le hT.le (ht_icc n).1 hge ht₀.2
        linarith
      simpa only [add_zero] using le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hineq)
    have hconst : Tendsto (fun _ : ℕ ↦ t₀) atTop (𝓝 t₀) := tendsto_const_nhds
    have hinf_nhds : Tendsto (fun n ↦ t₀ ⊓ t_seq n) atTop (𝓝[Icc 0 T] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [inf_idem] using hconst.min ht_lim)
        (Eventually.of_forall fun n ↦ ⟨le_inf ht₀.1 (ht_icc n).1, inf_le_left.trans ht₀.2⟩)
    have hsup_nhds : Tendsto (fun n ↦ t₀ ⊔ t_seq n) atTop (𝓝[Icc 0 T] t₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [sup_idem] using hconst.max ht_lim)
        (Eventually.of_forall fun n ↦ ⟨ht₀.1.trans le_sup_left, sup_le ht₀.2 (ht_icc n).2⟩)
    have hint_lim : Tendsto (fun n ↦ ∫ r in (t₀ ⊓ t_seq n)..(t₀ ⊔ t_seq n), η r) atTop (𝓝 0) := by
      have hsub_lim : Tendsto (fun n ↦ Prim (t₀ ⊔ t_seq n) - Prim (t₀ ⊓ t_seq n))
          atTop (𝓝 (Prim t₀ - Prim t₀)) :=
        ((hPrim_cont t₀ ht₀).tendsto.comp hsup_nhds).sub
          ((hPrim_cont t₀ ht₀).tendsto.comp hinf_nhds)
      simpa only [sub_self, fun n ↦ hPrim_sub
        ⟨le_inf ht₀.1 (ht_icc n).1, inf_le_left.trans ht₀.2⟩
        ⟨ht₀.1.trans le_sup_left, sup_le ht₀.2 (ht_icc n).2⟩] using hsub_lim
    have hdist_lim : Tendsto (fun n ↦ dist (u (t_seq n)) (u t₀)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, dist_self] using
        (hu_cont.tendsto t₀ |>.comp ht_lim).dist (tendsto_const_nhds (x := u t₀))
    have hzero : dist u_bar (u t₀) ≤ 0 :=
      ge_of_tendsto (by simpa only [add_zero] using hint_lim.add hdist_lim)
        (Eventually.of_forall hstep_n)
    exact dist_le_zero.1 hzero
  exact ⟨u, σ, hσ, (memACp_iff p T u).2 ⟨η, hweak.memLp_limit, hbd⟩,
    ae_metricDerivative_le hp.le hT.le hweak.memLp_limit hbd, hae_tend,
    hu_t₀ ▸ hu_bar_σ⟩

end Compactness

end Papers.arxiv_2606_14432

end

end
