module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehad Alzabut, "Dynamic-memory fractional
   calculus via generator-based memory construction: operational theory, semigroup structure,
   and applications", arXiv:2605.26326v1, https://arxiv.org/abs/2605.26326v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2605_26326.Defs

import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Papers.arxiv_2605_26326.CalculusAndLimits

/-!
# Nonlinear Dynamic-Memory Fractional Langevin System: Formulation and Compactness

Formalizes Sections 4.1 and the integral-equation reformulation and kernel compactness ingredients
of Section 4.2 of Alzabut (`arXiv:2605.26326`) under standard Lean axioms: $L^1$-kernel
Arzelà–Ascoli compactness on $C([0, \mathcal{T}], \mathbb{R}^d)$, the nonlinear dynamic-memory
fractional Langevin system ($\mathcal{DMFLS}$), its exact Volterra integral equation, and the
initial-condition and boundary-term consistency/discrepancy theorems.

## Main declarations

- `continuousOn_dmfi_of_integrableOn`, `dmfiCMap`, `isCompact_closure_image_dmfi`: continuity and
  Arzelà–Ascoli relative compactness of $\mathcal{DMFI}$ for $L^1(0, \mathcal{T})$ kernels.
- `LangevinParams`, `langevinRhs`, `IsClassicalLangevinSol`: parameters, nonlinear forcing, and
  classical solution predicate for the nested Caputo $\mathcal{DMFLS}$.
- `langevinOp`, `IsMildLangevinSol`, `langevin_sol_to_exact_integral`,
  `langevin_sol_to_integral_when_ic_zero`: mild-solution Volterra operator and exact integral
  representation retaining the boundary term $(\int_0^t \Psi_\beta(s)\,ds)(\lambda(0)x_0)$.
- `not_exists_classicalLangevinSol_of_ic_ne_zero`,
  `exists_classicalLangevinSol_not_mild_of_lam_zero_ne`,
  `not_continuousOn_langevinOp_rlKernel_of_ic_ne_zero`: counterexamples and singularity obstructions
  for nonzero $x_1$ and $\lambda(0) x_0 \ne 0$.

## Source correspondence (`dynamic_memory_fractional_derivative.tex`)

- Section 4.1 (`\eqref{MainSystem}`, `\eqref{IC}`, lines 2626–2678): `LangevinParams`,
  `langevinRhs`, `IsClassicalLangevinSol`.
- Section 4.2 (`\eqref{IntegralForm}`, lines 2680–2768): `langevinOp`, `IsMildLangevinSol`,
  `langevin_sol_to_exact_integral`, `langevin_sol_to_integral_when_ic_zero`,
  `not_exists_classicalLangevinSol_of_ic_ne_zero`,
  `exists_classicalLangevinSol_not_mild_of_lam_zero_ne`,
  `not_continuousOn_langevinOp_rlKernel_of_ic_ne_zero`, `isCompact_closure_image_dmfi`.

## Formalization notes

See `README.md#formalization-notes` for the boundary-term and initial-condition discrepancies
formalized by `langevin_sol_to_exact_integral`, `not_exists_classicalLangevinSol_of_ic_ne_zero`,
`exists_classicalLangevinSol_not_mild_of_lam_zero_ne`, and
`not_continuousOn_langevinOp_rlKernel_of_ic_ne_zero`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

namespace Papers.arxiv_2605_26326

noncomputable section

/-! ### 1. Interval Extensions and $L^1$-Kernel Compactness -/

section AnalyticHelpers

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : ↥(Icc (0 : ℝ) T) :=
  ⟨max 0 (min T t), ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩

private lemma clampIcc_of_mem {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) :
    (clampIcc hT t : ℝ) = t := by simp [clampIcc, min_eq_right ht.2, max_eq_right ht.1]

private def extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (t : ℝ) : E := x (clampIcc hT t)

private lemma continuous_extendIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) : Continuous (extendIcc hT x) :=
  x.continuous.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)

private lemma extendIcc_of_mem {E : Type*} [TopologicalSpace E] {T t : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (ht : t ∈ Icc (0 : ℝ) T) : extendIcc hT x t = x ⟨t, ht⟩ := by
  dsimp [extendIcc]; congr 1; exact Subtype.ext (clampIcc_of_mem hT ht)

private lemma norm_extendIcc_le {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (x : C(↥(Icc (0 : ℝ) T), E)) (t : ℝ) : ‖extendIcc hT x t‖ ≤ ‖x‖ := by
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact x.norm_coe_le_norm (clampIcc hT t)

private lemma integral_comp_sub_left_Ioo_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) {t : ℝ} (ht0 : 0 ≤ t) :
    (∫ s in Ioo 0 t, f (t - s)) = ∫ z in Ioo 0 t, f z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0, ← intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_comp_sub_left f t, sub_self, sub_zero]

private lemma integrableOn_smul_continuousOn_Ioo_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ℝ} {g : ℝ → E} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hg : ContinuousOn g (Icc a b)) :
    IntegrableOn (fun s ↦ f s • g s) (Ioo a b) := by
  rcases le_or_gt b a with hba | _
  · rw [Ioo_eq_empty_of_le hba]; exact integrableOn_empty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.smul
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC s (Ioo_subset_Icc_self hs)) (abs_nonneg _)

private lemma tendsto_integral_abs_indicator_sub_translate {ψ : ℝ → ℝ} {T : ℝ}
    (hψ : IntegrableOn ψ (Ioo 0 T)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      ∫ u : ℝ, |(Ioo 0 T).indicator ψ (u + h) - (Ioo 0 T).indicator ψ u| ≤ ε := by
  intro ε hε
  let ψ₀ : ℝ → ℝ := (Ioo 0 T).indicator ψ
  have hψ₀ : Integrable ψ₀ volume := hψ.integrable_indicator measurableSet_Ioo
  obtain ⟨g, hg_supp, hg_int, hg_cont, hg_mem⟩ :=
    hψ₀.exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hg_zero : ∀ u : ℝ, R < |u| → g u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      not_lt_of_ge ((mem_closedBall_zero_iff.mp (hR₀ hm)).trans (le_max_left R₀ 1)) hu
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let M_len : ℝ := 2 * (R + 1) + 1
  have hM_len_pos : 0 < M_len := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn :
      UniformContinuousOn g (Icc (-(R + 2)) (R + 2))) (ε / (3 * M_len)) (by positivity)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun h hh ↦ ?_⟩
  have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_left 1 δ₁)
  have hhδ₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_right 1 δ₁)
  have hψ₀_shift := hψ₀.comp_add_right h
  have hg_shift := hg_mem.comp_add_right h
  have h_int_1 : (∫ u : ℝ, |ψ₀ (u + h) - g (u + h)|) ≤ ε / 3 := by
    rw [integral_add_right_eq_self (fun u : ℝ ↦ |ψ₀ u - g u|) h]
    simpa only [Real.norm_eq_abs] using hg_int
  have h_int_3 : (∫ u : ℝ, |g u - ψ₀ u|) ≤ ε / 3 := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hg_int
  let S : Set ℝ := Icc (-(R + 1)) (R + 1)
  have h_g_bd_all : (fun u : ℝ ↦ |g (u + h) - g u|) ≤
      S.indicator (fun _ : ℝ ↦ ε / (3 * M_len)) := by
    intro u; by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
      have habs := abs_lt.mp hh1
      exact (hδ₁ (u + h) ⟨by linarith [hu.1, habs.1], by linarith [hu.2, habs.2]⟩ u
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (by rwa [Real.dist_eq, add_sub_cancel_left])).le
    · dsimp only; rw [indicator_of_notMem hu]
      have hgt : R + 1 < |u| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu
        rcases hu with hu | hu
        · rw [abs_of_neg (by linarith [hR_pos])]; linarith
        · rw [abs_of_nonneg (by linarith [hR_pos])]; linarith
      have habs : |u| - |h| ≤ |u + h| := by
        simpa [sub_eq_add_neg] using abs_sub_abs_le_abs_sub u (-h)
      rw [hg_zero (u + h) (by linarith), hg_zero u (by linarith), sub_zero, abs_zero]
  have h_int_2 : (∫ u : ℝ, |g (u + h) - g u|) ≤ ε / 3 := by
    calc (∫ u : ℝ, |g (u + h) - g u|)
        ≤ ∫ u : ℝ, S.indicator (fun _ : ℝ ↦ ε / (3 * M_len)) u :=
          integral_mono (hg_shift.sub hg_mem).norm
            ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
              measurableSet_Icc) h_g_bd_all
      _ = (2 * (R + 1)) * (ε / (3 * M_len)) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by linarith [hR_pos]), sub_neg_eq_add]; ring_nf
      _ ≤ M_len * (ε / (3 * M_len)) := by gcongr; dsimp [M_len]; linarith
      _ = ε / 3 := by field_simp [hM_len_pos.ne']
  have i1 := (hψ₀_shift.sub hg_shift).norm
  have i2 := (hg_shift.sub hg_mem).norm
  have i3 := (hg_mem.sub hψ₀).norm
  have h_all : (∫ u : ℝ, |ψ₀ (u + h) - ψ₀ u|) ≤
      (∫ u : ℝ, |ψ₀ (u + h) - g (u + h)|) + (∫ u : ℝ, |g (u + h) - g u|) +
        (∫ u : ℝ, |g u - ψ₀ u|) := by
    calc (∫ u : ℝ, |ψ₀ (u + h) - ψ₀ u|)
        ≤ ∫ u : ℝ, ((fun u ↦ |ψ₀ (u + h) - g (u + h)|) +
            (fun u ↦ |g (u + h) - g u|) + (fun u ↦ |g u - ψ₀ u|)) u :=
          integral_mono (hψ₀_shift.sub hψ₀).norm ((i1.add i2).add i3) fun u ↦ by
            simp only [Pi.add_apply]
            linarith [abs_sub_le (ψ₀ (u + h)) (g (u + h)) (ψ₀ u),
              abs_sub_le (g (u + h)) (g u) (ψ₀ u)]
      _ = _ := (integral_add (i1.add i2) i3).trans (congrArg₂ (· + ·) (integral_add i1 i2) rfl)
  linarith

private lemma dmfi_eq_setIntegral_Ioo_indicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {x : ℝ → E} {T t : ℝ} (ht : t ∈ Icc 0 T) :
    dmfi ψ x t = ∫ s in Ioo 0 T, (Ioo 0 T).indicator ψ (t - s) • x s := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [dmfi_same]; symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [indicator_of_notMem (fun h ↦ by linarith [h.1, hs.1]), zero_smul]
  · rw [dmfi_def, show (∫ s in Ioo 0 t, ψ (t - s) • x s) =
        ∫ s in Ioo 0 T, (Ioo 0 t).indicator (fun s ↦ ψ (t - s) • x s) s by
      rw [integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2)]]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ t} = 0)] with s hst hs
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [indicator_of_mem (⟨hs.1, hlt⟩ : s ∈ Ioo 0 t),
        indicator_of_mem (⟨sub_pos.mpr hlt, (sub_lt_self t hs.1).trans_le ht.2⟩ : t - s ∈ Ioo 0 T)]
    · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ not_lt_of_gt hgt h.2),
        indicator_of_notMem (fun h : t - s ∈ Ioo 0 T ↦ not_lt_of_gt hgt (sub_pos.mp h.1)),
        zero_smul]

private lemma norm_dmfi_sub_dmfi_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (x : C(↥(Icc (0 : ℝ) T), E)) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖dmfi ψ (extendIcc hT x) t₂ - dmfi ψ (extendIcc hT x) t₁‖ ≤
      ‖x‖ * ∫ u : ℝ, |(Ioo 0 T).indicator ψ (u + (t₂ - t₁)) - (Ioo 0 T).indicator ψ u| := by
  let ψ₀ : ℝ → ℝ := (Ioo 0 T).indicator ψ
  have hψ₀ : Integrable ψ₀ volume := hψ.integrable_indicator measurableSet_Ioo
  have hcont : ContinuousOn (extendIcc hT x) (Icc 0 T) := (continuous_extendIcc hT x).continuousOn
  have h_sub : ∀ t : ℝ, Integrable (fun s ↦ ψ₀ (t - s)) volume := fun t ↦
    ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
      (Homeomorph.subLeft t).measurableEmbedding).mpr hψ₀
  rw [dmfi_eq_setIntegral_Ioo_indicator ht₂, dmfi_eq_setIntegral_Ioo_indicator ht₁,
    ← integral_sub (integrableOn_smul_continuousOn_Ioo_local (h_sub t₂).integrableOn hcont)
      (integrableOn_smul_continuousOn_Ioo_local (h_sub t₁).integrableOn hcont),
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (sub_smul _ _ _).symm]
  have hdom : IntegrableOn (fun s ↦ ‖x‖ * |ψ₀ (t₂ - s) - ψ₀ (t₁ - s)|) (Ioo 0 T) :=
    ((h_sub t₂).integrableOn.sub (h_sub t₁).integrableOn).norm.const_mul ‖x‖
  calc ‖∫ s in Ioo 0 T, (ψ₀ (t₂ - s) - ψ₀ (t₁ - s)) • extendIcc hT x s‖
      ≤ ∫ s in Ioo 0 T, ‖x‖ * |ψ₀ (t₂ - s) - ψ₀ (t₁ - s)| :=
        norm_integral_le_of_norm_le hdom (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_extendIcc_le hT x s) (abs_nonneg _))
    _ = ‖x‖ * ∫ s in Ioo 0 T, |ψ₀ (t₂ - s) - ψ₀ (t₁ - s)| := integral_const_mul _ _
    _ ≤ ‖x‖ * ∫ s : ℝ, |ψ₀ (t₂ - s) - ψ₀ (t₁ - s)| :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral ((h_sub t₂).sub (h_sub t₁)).norm
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)) (norm_nonneg x)
    _ = ‖x‖ * ∫ u : ℝ, |ψ₀ (u + (t₂ - t₁)) - ψ₀ u| := by
        congr 1
        rw [← (Measure.measurePreserving_sub_left volume t₁).integral_comp
          (Homeomorph.subLeft t₁).measurableEmbedding (fun u : ℝ ↦ |ψ₀ (u + (t₂ - t₁)) - ψ₀ u|)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
          dsimp only; rw [show t₁ - s + (t₂ - t₁) = t₂ - s by ring])

private lemma norm_dmfi_extendIcc_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T R ε : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : C(↥(Icc (0 : ℝ) T), E), ‖x‖ ≤ R →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₂ - t₁| < δ →
        ‖dmfi ψ (extendIcc hT x) t₂ - dmfi ψ (extendIcc hT x) t₁‖ < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    tendsto_integral_abs_indicator_sub_translate hψ (ε / (2 * (R + 1))) (by positivity)
  refine ⟨δ, hδ_pos, fun x hxR t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
  have hne : R + 1 ≠ 0 := by positivity
  calc ‖dmfi ψ (extendIcc hT x) t₂ - dmfi ψ (extendIcc hT x) t₁‖
      ≤ ‖x‖ * ∫ u : ℝ, |(Ioo 0 T).indicator ψ (u + (t₂ - t₁)) - (Ioo 0 T).indicator ψ u| :=
        norm_dmfi_sub_dmfi_le hT hψ x ht₁ ht₂
    _ ≤ R * (ε / (2 * (R + 1))) := mul_le_mul hxR (hδ (t₂ - t₁) hdist)
        (integral_nonneg fun _ ↦ abs_nonneg _) hR
    _ < (R + 1) * (ε / (2 * (R + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp [hne]
    _ < ε := half_lt_self hε

end AnalyticHelpers

section Compactness

/-- Continuity on $[0, T]$ of $\mathcal{I}_\psi$ applied to the clamped extension of
$x \in C([0, T], E)$ whenever $\psi \in L^1(0, T)$. -/
theorem continuousOn_dmfi_of_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (x : C(↥(Icc (0 : ℝ) T), E)) :
    ContinuousOn (dmfi ψ fun s ↦ x ⟨max 0 (min T s),
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩) (Icc 0 T) := by
  change ContinuousOn (dmfi ψ (extendIcc hT x)) (Icc 0 T)
  rw [Metric.continuousOn_iff]; intro t₁ ht₁ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := norm_dmfi_extendIcc_sub_lt (E := E) hT hψ (norm_nonneg x) hε
  exact ⟨δ, hδ_pos, fun t₂ ht₂ hdist ↦
    (dist_eq_norm _ _).trans_lt (hδ x le_rfl t₁ ht₁ t₂ ht₂ (by rwa [← Real.dist_eq]))⟩

/-- Bundled continuous-map action of $\mathcal{I}_\psi$ on $C([0, T], E)$ when
$\psi \in L^1(0, T)$. -/
def dmfiCMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (x : C(↥(Icc (0 : ℝ) T), E)) : C(↥(Icc (0 : ℝ) T), E) :=
  ⟨fun t ↦ dmfi ψ (fun s ↦ x ⟨max 0 (min T s),
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩) t.1,
    (continuousOn_dmfi_of_integrableOn hT hψ x).comp_continuous continuous_subtype_val
      fun t ↦ t.2⟩

/-- Definitional unfolding of `dmfiCMap`. -/
lemma dmfiCMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (x : C(↥(Icc (0 : ℝ) T), E)) :
    dmfiCMap hT hψ x =
      ⟨fun t ↦ dmfi ψ (fun s ↦ x ⟨max 0 (min T s),
          ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩) t.1,
        (continuousOn_dmfi_of_integrableOn hT hψ x).comp_continuous continuous_subtype_val
          fun t ↦ t.2⟩ := by
  ext t; simp only [dmfiCMap]

/-- Evaluation lemma for `dmfiCMap`. -/
@[simp, grind =] theorem dmfiCMap_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : IntegrableOn ψ (Ioo 0 T))
    (x : C(↥(Icc (0 : ℝ) T), E)) (t : ↥(Icc (0 : ℝ) T)) :
    dmfiCMap hT hψ x t =
      dmfi ψ (fun s ↦ if hs : s ∈ Icc (0 : ℝ) T then x ⟨s, hs⟩ else 0) t.1 := by
  simp only [dmfiCMap, ContinuousMap.coe_mk]
  refine dmfi_congr ψ fun s hs ↦ ?_
  have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
  split_ifs; exact congrArg x (Subtype.ext (clampIcc_of_mem hT hs'))

/-- **Arzelà–Ascoli compactness of $\mathcal{DMFI}$**: for $\psi \in L^1(0, T)$ and any bounded
subset $S \subseteq C([0, T], \mathbb{R}^d)$, the image `dmfiCMap hT hψ '' S` has compact
closure in $C([0, T], \mathbb{R}^d)$. -/
theorem isCompact_closure_image_dmfi {d : ℕ} {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hψ : IntegrableOn ψ (Ioo 0 T))
    {S : Set C(↥(Icc (0 : ℝ) T), EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    IsCompact (closure (dmfiCMap hT hψ '' S)) := by
  have : CompactSpace ↥(Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hS_bd : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (↥(Icc (0 : ℝ) T)) (EuclideanSpace ℝ (Fin d))
  let A : Set (↥(Icc (0 : ℝ) T) →ᵇ EuclideanSpace ℝ (Fin d)) := e '' (dmfiCMap hT hψ '' S)
  have hK_A := BoundedContinuousFunction.arzela_ascoli
    (closedBall 0 ((∫ s in Ioo 0 T, ‖ψ s‖) * R)) (isCompact_closedBall _ _) A
    (by rintro f t ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
        exact mem_closedBall_zero_iff.mpr (norm_dmfi_le hψ (le_max_right _ _)
          (fun s _ ↦ (norm_extendIcc_le hT x s).trans (hS_bd x hxS)) t.2))
    (fun t₁ ↦ Metric.equicontinuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        norm_dmfi_extendIcc_sub_lt (E := EuclideanSpace ℝ (Fin d)) hT hψ (le_max_right _ _) hε
      refine ⟨δ, hδ_pos, fun t₂ hdist ⟨f, hfA⟩ ↦ ?_⟩
      rcases hfA with ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact (dist_eq_norm _ _).trans_lt (hδ x (hS_bd x hxS) t₂.1 t₂.2 t₁.1 t₁.2
        (by simpa only [← Real.dist_eq, Subtype.dist_eq, dist_comm] using hdist)))
  have himg : e.toHomeomorph '' closure (dmfiCMap hT hψ '' S) = closure A :=
    (e.toHomeomorph.image_closure _).trans rfl
  rw [← himg] at hK_A; exact e.toHomeomorph.isCompact_image.mp hK_A

end Compactness

/-! ### 2. Langevin System, Integral Operator, and Initial-Condition Discrepancies -/

/-- Parameters defining the nonlinear dynamic-memory fractional Langevin system on
$[0, \mathcal{T}] \to \mathbb{R}^d$. -/
@[ext] structure LangevinParams (d : ℕ) where
  /-- Terminal time horizon $\mathcal{T} > 0$. -/
  T : ℝ
  /-- Positivity of the time horizon. -/
  hT : 0 < T
  /-- Outer fractional order $\alpha \in (0, 1)$. -/
  α : ℝ
  /-- Order condition $0 < \alpha < 1$. -/
  hα : 0 < α ∧ α < 1
  /-- Inner fractional order $\beta \in (0, 1)$. -/
  β : ℝ
  /-- Order condition $0 < \beta < 1$. -/
  hβ : 0 < β ∧ β < 1
  /-- Damping coefficient $\lambda : \mathbb{R} \to \mathbb{R}$. -/
  lam : ℝ → ℝ
  /-- Linear state interaction matrix $\mathcal{A} \in \mathbb{R}^{d \times d}$. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Linear delayed interaction matrix $\mathcal{B} \in \mathbb{R}^{d \times d}$. -/
  B : Matrix (Fin d) (Fin d) ℝ
  /-- Deviating argument $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  σ : ℝ → ℝ
  /-- Nonlinear forcing $\mathcal{F} : \mathbb{R} \to \mathbb{R}^d \to \mathbb{R}^d \to
  \mathbb{R}^d$. -/
  F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Initial state $x(0) = x_0$. -/
  x₀ : EuclideanSpace ℝ (Fin d)
  /-- Prescribed initial fractional derivative value $x_1$. -/
  x₁ : EuclideanSpace ℝ (Fin d)

/-- Nonlinear right-hand side
$\mathcal{A}x(t) + \mathcal{B}x(\sigma(t)) + \mathcal{F}(t, x(t), x(\sigma(t)))$. -/
def langevinRhs {d : ℕ} (P : LangevinParams d) (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  P.A.toEuclideanLin (x t) + P.B.toEuclideanLin (x (P.σ t)) + P.F t (x t) (x (P.σ t))

/-- Unfolding lemma for `langevinRhs`. -/
lemma langevinRhs_def {d : ℕ} (P : LangevinParams d) :
    langevinRhs P = fun x t ↦
      P.A.toEuclideanLin (x t) + P.B.toEuclideanLin (x (P.σ t)) + P.F t (x t) (x (P.σ t)) := by
  ext x t; simp only [langevinRhs]

/-- Evaluation lemma for `langevinRhs`. -/
@[simp, grind =] theorem langevinRhs_apply {d : ℕ} (P : LangevinParams d)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    langevinRhs P x t =
      P.A.toEuclideanLin (x t) + P.B.toEuclideanLin (x (P.σ t)) + P.F t (x t) (x (P.σ t)) := by
  simp only [langevinRhs]

/-- Classical solution predicate for the nonlinear dynamic-memory fractional Langevin system. -/
def IsClassicalLangevinSol {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiffOn ℝ 1 x (Icc 0 P.T) ∧
    ContDiffOn ℝ 1 (fun t ↦ caputoDmfd (Ψ (1 - P.β)) x t + P.lam t • x t) (Icc 0 P.T) ∧
    (∀ t ∈ Icc 0 P.T,
      caputoDmfd (Ψ (1 - P.α)) (fun s ↦ caputoDmfd (Ψ (1 - P.β)) x s + P.lam s • x s) t =
        langevinRhs P x t) ∧
    x 0 = P.x₀ ∧
    caputoDmfd (Ψ (1 - P.β)) x 0 = P.x₁

/-- Unfolding equivalence for `IsClassicalLangevinSol`. -/
@[simp, grind =] theorem isClassicalLangevinSol_iff {d : ℕ} {P : LangevinParams d}
    {Ψ : ℝ → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsClassicalLangevinSol P Ψ x ↔
      ContDiffOn ℝ 1 x (Icc 0 P.T) ∧
        ContDiffOn ℝ 1 (fun t ↦ caputoDmfd (Ψ (1 - P.β)) x t + P.lam t • x t) (Icc 0 P.T) ∧
        (∀ t ∈ Icc 0 P.T,
          caputoDmfd (Ψ (1 - P.α)) (fun s ↦ caputoDmfd (Ψ (1 - P.β)) x s + P.lam s • x s) t =
            langevinRhs P x t) ∧
        x 0 = P.x₀ ∧
        caputoDmfd (Ψ (1 - P.β)) x 0 = P.x₁ := Iff.rfl

/-- Mild-solution Volterra operator $\mathbb{T}$ associated with the integral form of the
dynamic-memory fractional Langevin system. -/
def langevinOp {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  P.x₀ - dmfi (Ψ P.β) (fun s ↦ P.lam s • x s) t +
    dmfi (Ψ (P.α + P.β)) (langevinRhs P x) t + Ψ P.β t • P.x₁

/-- Unfolding lemma for `langevinOp`. -/
lemma langevinOp_def {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ) :
    langevinOp P Ψ = fun x t ↦
      P.x₀ - dmfi (Ψ P.β) (fun s ↦ P.lam s • x s) t +
        dmfi (Ψ (P.α + P.β)) (langevinRhs P x) t + Ψ P.β t • P.x₁ := by
  ext x t; simp only [langevinOp]

/-- Evaluation lemma for `langevinOp`. -/
@[simp, grind =] theorem langevinOp_apply {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    langevinOp P Ψ x t =
      P.x₀ - dmfi (Ψ P.β) (fun s ↦ P.lam s • x s) t +
        dmfi (Ψ (P.α + P.β)) (langevinRhs P x) t + Ψ P.β t • P.x₁ := by
  simp only [langevinOp]

/-- Mild solution predicate on $[0, \mathcal{T}]$: $x$ is continuous on $[0, \mathcal{T}]$ and
satisfies $x(t) = (\mathbb{T}x)(t)$ for all $t \in [0, \mathcal{T}]$. -/
def IsMildLangevinSol {d : ℕ} (P : LangevinParams d) (Ψ : ℝ → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContinuousOn x (Icc 0 P.T) ∧ ∀ t ∈ Icc 0 P.T, x t = langevinOp P Ψ x t

/-- Unfolding equivalence for `IsMildLangevinSol`. -/
@[simp, grind =] theorem isMildLangevinSol_iff {d : ℕ} {P : LangevinParams d}
    {Ψ : ℝ → ℝ → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsMildLangevinSol P Ψ x ↔
      ContinuousOn x (Icc 0 P.T) ∧ ∀ t ∈ Icc 0 P.T, x t = langevinOp P Ψ x t := Iff.rfl

/-- Exact integral representation satisfied by any classical solution when $\mathcal{I}_\Phi^1 =
\int_0^t$ and the kernel semigroup holds on $(0, \mathcal{T})$, retaining the boundary term
$\left(\int_0^t \Psi_\beta(s)\,\mathrm{d}s\right)(\lambda(0) x_0)$. -/
theorem langevin_sol_to_exact_integral {d : ℕ} {P : LangevinParams d} {Ψ : ℝ → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalLangevinSol P Ψ x)
    (hΨα : IntegrableOn (Ψ P.α) (Ioo 0 P.T)) (hΨ1mα : IntegrableOn (Ψ (1 - P.α)) (Ioo 0 P.T))
    (hΨβ : IntegrableOn (Ψ P.β) (Ioo 0 P.T)) (hΨ1mβ : IntegrableOn (Ψ (1 - P.β)) (Ioo 0 P.T))
    (hsemi_α : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.α) (Ψ (1 - P.α)) z = 1)
    (hsemi_β : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.β) (Ψ (1 - P.β)) z = 1)
    (hsemi_αβ : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.β) (Ψ P.α) z = Ψ (P.α + P.β) z)
    (hlam : ContinuousOn P.lam (Icc 0 P.T)) (hRhs : ContinuousOn (langevinRhs P x) (Icc 0 P.T)) :
    ∀ t ∈ Icc 0 P.T,
      x t = langevinOp P Ψ x t + (∫ s in Ioo 0 t, Ψ P.β s) • (P.lam 0 • P.x₀) := by
  rcases hx with ⟨hx_cd, hy_cd, heq, hx0, hx1⟩
  have hx1_zero : P.x₁ = 0 := by rw [← hx1, caputoDmfd_same]
  let y : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ caputoDmfd (Ψ (1 - P.β)) x s + P.lam s • x s
  have hy_eq : ∀ u ∈ Icc 0 P.T, y u = P.lam 0 • P.x₀ + dmfi (Ψ P.α) (langevinRhs P x) u := by
    intro u hu
    have h1 := dmfi_congr (Ψ P.α) (x₁ := caputoDmfd (Ψ (1 - P.α)) y)
      fun s hs ↦ heq s ⟨hs.1.le, hs.2.le.trans hu.2⟩
    have h2 : dmfi (Ψ P.α) (caputoDmfd (Ψ (1 - P.α)) y) u = y u - y 0 :=
      dmfi_caputoDmfd_eq P.hα.1 P.hα.2 hΨα hΨ1mα
        (fun z hz ↦ hsemi_α z ⟨hz.1, hz.2.trans_le hu.2⟩) hy_cd hu
    rw [h1, show y 0 = P.lam 0 • P.x₀ by simp [y, hx0]] at h2; exact eq_add_of_sub_eq' h2.symm
  intro t ht
  have h_lamx_cont : ContinuousOn (fun s ↦ P.lam s • x s) (Icc 0 P.T) :=
    hlam.smul hx_cd.continuousOn
  have h_cap_cont : ContinuousOn (fun s ↦ caputoDmfd (Ψ (1 - P.β)) x s) (Icc 0 P.T) :=
    (hy_cd.continuousOn.sub h_lamx_cont).congr fun s _ ↦ (add_sub_cancel_right _ _).symm
  have hdmfi_cont : ContinuousOn (dmfi (Ψ P.α) (langevinRhs P x)) (Icc 0 P.T) := by
    let rC : C(↥(Icc 0 P.T), EuclideanSpace ℝ (Fin d)) :=
      ⟨fun u ↦ langevinRhs P x u.1, hRhs.domRestrict⟩
    exact (continuousOn_dmfi_of_integrableOn P.hT.le hΨα rC).congr fun u hu ↦
      dmfi_congr (Ψ P.α) fun s hs ↦ (extendIcc_of_mem P.hT.le rC ⟨hs.1.le, hs.2.le.trans hu.2⟩).symm
  have h_lhs : dmfi (Ψ P.β) y t =
      dmfi (Ψ P.β) (caputoDmfd (Ψ (1 - P.β)) x) t + dmfi (Ψ P.β) (fun s ↦ P.lam s • x s) t :=
    dmfi_add_of_continuousOn hΨβ h_cap_cont h_lamx_cont ht
  have h_rhs1 : dmfi (Ψ P.β) y t = dmfi (Ψ P.β) (fun _ ↦ P.lam 0 • P.x₀) t +
      dmfi (Ψ P.β) (dmfi (Ψ P.α) (langevinRhs P x)) t := by
    rw [dmfi_congr (Ψ P.β) fun s hs ↦ hy_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
    exact dmfi_add_of_continuousOn hΨβ continuousOn_const hdmfi_cont ht
  have h_cap_inv : dmfi (Ψ P.β) (caputoDmfd (Ψ (1 - P.β)) x) t = x t - P.x₀ := by
    rw [dmfi_caputoDmfd_eq P.hβ.1 P.hβ.2 hΨβ hΨ1mβ
      (fun z hz ↦ hsemi_β z ⟨hz.1, hz.2.trans_le ht.2⟩) hx_cd ht, hx0]
  have h_semi_rhs : dmfi (Ψ P.β) (dmfi (Ψ P.α) (langevinRhs P x)) t =
      dmfi (Ψ (P.α + P.β)) (langevinRhs P x) t := by
    rw [dmfi_dmfi_eq_dmfi_halfLineConv hΨβ hΨα hRhs ht, dmfi_def, dmfi_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [hsemi_αβ (t - s) ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans_le ht.2⟩]
  have h_const : dmfi (Ψ P.β) (fun _ ↦ P.lam 0 • P.x₀) t =
      (∫ s in Ioo 0 t, Ψ P.β s) • (P.lam 0 • P.x₀) := by
    rw [dmfi_def, integral_smul_const, integral_comp_sub_left_Ioo_local (Ψ P.β) ht.1]
  rw [h_lhs, h_cap_inv, h_const, h_semi_rhs] at h_rhs1
  rw [langevinOp_apply, hx1_zero, smul_zero, add_zero,
    eq_add_of_sub_eq (eq_sub_of_add_eq h_rhs1)]; abel

/-- Classical solutions satisfy `IsMildLangevinSol` when $x_1 = 0$, $\lambda(0) x_0 = 0$,
$\mathcal{I}_\Phi^1 = \int_0^t$, and the kernel semigroup holds. -/
theorem langevin_sol_to_integral_when_ic_zero {d : ℕ} {P : LangevinParams d} {Ψ : ℝ → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx : IsClassicalLangevinSol P Ψ x)
    (h_lam0 : P.lam 0 • P.x₀ = 0) (hΨα : IntegrableOn (Ψ P.α) (Ioo 0 P.T))
    (hΨ1mα : IntegrableOn (Ψ (1 - P.α)) (Ioo 0 P.T)) (hΨβ : IntegrableOn (Ψ P.β) (Ioo 0 P.T))
    (hΨ1mβ : IntegrableOn (Ψ (1 - P.β)) (Ioo 0 P.T))
    (hsemi_α : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.α) (Ψ (1 - P.α)) z = 1)
    (hsemi_β : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.β) (Ψ (1 - P.β)) z = 1)
    (hsemi_αβ : ∀ z ∈ Ioo 0 P.T, halfLineConv (Ψ P.β) (Ψ P.α) z = Ψ (P.α + P.β) z)
    (hlam : ContinuousOn P.lam (Icc 0 P.T)) (hRhs : ContinuousOn (langevinRhs P x) (Icc 0 P.T)) :
    IsMildLangevinSol P Ψ x :=
  ⟨hx.1.continuousOn, fun t ht ↦ by
    simpa [h_lam0] using langevin_sol_to_exact_integral hx hΨα hΨ1mα hΨβ hΨ1mβ
      hsemi_α hsemi_β hsemi_αβ hlam hRhs t ht⟩

/-- Infeasibility of ${}^c\mathcal{D}_\Phi^\beta x(0) = x_1$: whenever $x_1 \ne 0$, no classical
solution exists for any kernel family $\Psi$. -/
theorem not_exists_classicalLangevinSol_of_ic_ne_zero {d : ℕ} {P : LangevinParams d}
    (Ψ : ℝ → ℝ → ℝ) (hx₁ : P.x₁ ≠ 0) :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin d), IsClassicalLangevinSol P Ψ x := by
  rintro ⟨x, -, -, -, -, hx1⟩; exact hx₁ (by simpa [caputoDmfd_same] using hx1.symm)

/-- Discrepancy example showing that even when $x_1 = 0$, a classical solution with
$\lambda(0) x_0 \ne 0$ need not solve `IsMildLangevinSol`. -/
theorem exists_classicalLangevinSol_not_mild_of_lam_zero_ne :
    ∃ (P : LangevinParams 1) (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      P.x₁ = 0 ∧ IsClassicalLangevinSol P rlKernel x ∧ ¬ IsMildLangevinSol P rlKernel x := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let P : LangevinParams 1 :=
    { T := 1, hT := zero_lt_one, α := 1 / 2, hα := by constructor <;> norm_num,
      β := 1 / 2, hβ := by constructor <;> norm_num, lam := fun _ ↦ 1,
      A := 0, B := 0, σ := fun t ↦ t, F := fun _ _ _ ↦ 0, x₀ := e, x₁ := 0 }
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ e
  have hd : deriv x = 0 := funext fun s ↦ deriv_const s e
  have hy : (fun t ↦ caputoDmfd (rlKernel (1 - P.β)) x t + P.lam t • x t) = fun _ ↦ e := by
    ext t; simp [caputoDmfd_def, hd, P, x]
  refine ⟨P, x, rfl, ⟨contDiffOn_const, hy ▸ contDiffOn_const, fun t _ ↦ ?_,
      rfl, caputoDmfd_same _ _⟩, fun hmild ↦ ?_⟩
  · rw [hy, caputoDmfd_def, show deriv (fun _ : ℝ ↦ e) = 0 from funext fun s ↦ deriv_const s e,
      dmfi_zero, langevinRhs_apply]; simp [P, x]
  · have h1 := hmild.2 1 ⟨zero_le_one, le_rfl⟩
    have hrhs : langevinOp P rlKernel x 1 = e - dmfi (rlKernel (1 / 2)) (fun _ ↦ e) 1 := by
      simp [langevinOp_apply, langevinRhs_def, dmfi_def, P, x]
    have hdmfi : dmfi (rlKernel (1 / 2)) (fun _ ↦ e) 1 =
        ((1 : ℝ) / Real.Gamma (1 / 2 + 1)) • e := by
      rw [dmfi_rlKernel_eq_riemannLiouvilleIntegral,
        riemannLiouvilleIntegral_const (by norm_num) zero_le_one e]; simp
    rw [hrhs, hdmfi] at h1
    have hcoef : (1 : ℝ) = 1 - 1 / Real.Gamma (1 / 2 + 1) := by
      simpa [e, x] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
    linarith [div_pos zero_lt_one (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1))]

/-- For the singular power-law kernel `rlKernel`, when $x_1 \ne 0$, $\mathbb{T}(0)$ blows up as
$t \to 0^+$ and fails to lie in $C([0, \mathcal{T}], \mathbb{R}^d)$. -/
theorem not_continuousOn_langevinOp_rlKernel_of_ic_ne_zero {d : ℕ} {P : LangevinParams d}
    (hx₁ : P.x₁ ≠ 0) (hF0 : ∀ t, P.F t 0 0 = 0) :
    ¬ ContinuousOn (langevinOp P rlKernel 0) (Icc 0 P.T) := by
  intro hc
  have heq : EqOn (fun t ↦ P.x₀ + rlKernel P.β t • P.x₁)
      (langevinOp P rlKernel 0) (Icc 0 P.T) := fun t _ ↦ by
    simp [langevinOp_apply, langevinRhs_def, dmfi_def, hF0]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hc.congr heq).sub continuousOn_const).congr fun t _ ↦ (add_sub_cancel_left _ _).symm)
  have hx1_pos : 0 < ‖P.x₁‖ := norm_pos_iff.mpr hx₁
  have hG_pos : 0 < Real.Gamma P.β := Real.Gamma_pos_of_pos P.hβ.1
  have hpos_exp : 0 < 1 - P.β := sub_pos.mpr P.hβ.2
  let C : ℝ := max 1 ((M + 1) * Real.Gamma P.β / ‖P.x₁‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let t : ℝ := min (P.T / 2) ((C ^ (1 - P.β)⁻¹)⁻¹)
  have ht_pos : 0 < t := lt_min (half_pos P.hT) (inv_pos.mpr (Real.rpow_pos_of_pos hC_pos _))
  have hpow : C ≤ t ^ (P.β - 1) := by
    have h1 : (C ^ (1 - P.β)⁻¹) ^ (1 - P.β) ≤ (t⁻¹) ^ (1 - P.β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _)
        (by simpa [inv_inv] using inv_anti₀ ht_pos (min_le_right (P.T / 2) _)) hpos_exp.le
    rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ hpos_exp.ne', Real.rpow_one,
      Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, neg_sub] at h1
  have hbound := hM t ⟨ht_pos.le, (min_le_left _ _).trans (half_le_self P.hT.le)⟩
  rw [norm_smul, Real.norm_eq_abs, rlKernel_def,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos ht_pos _) hG_pos)] at hbound
  have hgt : M + 1 ≤ t ^ (P.β - 1) / Real.Gamma P.β * ‖P.x₁‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hG_pos]
    exact (div_le_iff₀ hx1_pos).mp ((le_max_right 1 _).trans hpow)
  linarith

end
end Papers.arxiv_2605_26326
