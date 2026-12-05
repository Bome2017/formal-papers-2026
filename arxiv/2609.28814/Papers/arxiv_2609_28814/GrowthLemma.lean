module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Wiman-Valiron
   inequalities in the unit disk outside sets of finite logarithmic measure", arXiv:2609.28814
   (v3), https://arxiv.org/abs/2609.28814v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_28814.LogMeasure

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Growth Lemma, Boundary Calculus, and Logarithmic Measure Transfer

This module proves the growth lemma (`lem:exceptional`), the double-application boundary
calculus estimate (`prop:boundary_calculus`), and the logarithmic coordinate measure transfer
(`eq:measure_transfer_density`) for `arXiv:2609.28814v3`.

## Main declarations

- `Papers.arxiv_2609_28814.growthExceptional_measure_le`,
  `Papers.arxiv_2609_28814.growthExceptional_deriv_measure_le`: exceptional-set Lebesgue measure
  bounds for nondecreasing `C^1` functions.
- `Papers.arxiv_2609_28814.boundary_calculus_bound`: two-stage growth-lemma estimate for
  `U = H + H'` (`H(x) = F(-e^{-x})`).
- `Papers.arxiv_2609_28814.mul_neg_log_div_one_sub_le_one`,
  `Papers.arxiv_2609_28814.inv_neg_log_le_inv_one_sub`,
  `Papers.arxiv_2609_28814.logCoordMap`, `Papers.arxiv_2609_28814.logCoordInv`,
  `Papers.arxiv_2609_28814.diskLogMeasure_image_logCoordMap`,
  `Papers.arxiv_2609_28814.hasFiniteLogMeasure_transfer`: coordinate change `t = e^{-e^{-x}}`
  transferring finite Lebesgue measure on `[x₀, ∞)` to finite logarithmic measure on `[0, 1)`.

## Source correspondence

- Section 2.2 (`lem:exceptional`, `eq:exceptional_lemma`, L267–290):
  `growthExceptional_measure_le`, `growthExceptional_deriv_measure_le`.
- Section 2.3 (`prop:boundary_calculus`, `eq:general_composition`, `eq:Hprime`,
  `eq:variance_cancellation`, L334–365): `boundary_calculus_bound`.
- Section 2.3 (`eq:measure_transfer_density`, L372–377): `mul_neg_log_div_one_sub_le_one`,
  `inv_neg_log_le_inv_one_sub`, `logCoordMap`, `logCoordInv`, `diskLogMeasure_image_logCoordMap`,
  `hasFiniteLogMeasure_transfer`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_28814

/-! ### 1. Exceptional-set growth lemma (Section 2.2) -/

/-- Exceptional-set growth lemma (`lem:exceptional`, `eq:exceptional_lemma`): for a `C¹`
nondecreasing function `v : [x₀, ∞) → [y₀, ∞)` and a continuous positive function `ψ` on
`[y₀, ∞)` with `∫_{y₀}^∞ ψ(y)⁻¹ dy < ∞`, the set `{x ≥ x₀ | ψ (v x) < derivWithin v [x₀, ∞) x}`
is measurable and has Lebesgue measure at most `∫_{v x₀}^∞ ψ(y)⁻¹ dy < ∞`. -/
theorem growthExceptional_measure_le
    {x₀ y₀ : ℝ} {v ψ : ℝ → ℝ}
    (hv_c1 : ContDiffOn ℝ 1 v (Set.Ici x₀))
    (hv_mono : MonotoneOn v (Set.Ici x₀))
    (hv_ge : ∀ x ∈ Set.Ici x₀, y₀ ≤ v x)
    (hψ_cont : ContinuousOn ψ (Set.Ici y₀))
    (hψ_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ y)
    (hψ_int : IntegrableOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ioi y₀)) :
    let B_v := {x ∈ Set.Ici x₀ | ψ (v x) < derivWithin v (Set.Ici x₀) x}
    MeasurableSet B_v ∧
      volume B_v ≤ ENNReal.ofReal (∫ y in Set.Ioi (v x₀), (ψ y)⁻¹) ∧
      volume B_v < ⊤ := by
  classical
  dsimp only
  set B_v : Set ℝ := {x ∈ Set.Ici x₀ | ψ (v x) < derivWithin v (Set.Ici x₀) x}
  have hv_cont : ContinuousOn v (Set.Ici x₀) := hv_c1.continuousOn
  have hv_diff : DifferentiableOn ℝ v (Set.Ici x₀) :=
    hv_c1.differentiableOn one_ne_zero
  have hv'_cont : ContinuousOn (derivWithin v (Set.Ici x₀)) (Set.Ici x₀) :=
    hv_c1.continuousOn_derivWithin (uniqueDiffOn_Ici x₀) le_rfl
  have hψv_cont : ContinuousOn (fun x ↦ ψ (v x)) (Set.Ici x₀) :=
    hψ_cont.comp hv_cont fun x hx ↦ hv_ge x hx
  have hgap_cont : ContinuousOn (fun x ↦ derivWithin v (Set.Ici x₀) x - ψ (v x)) (Set.Ici x₀) :=
    hv'_cont.sub hψv_cont
  have hB_meas : MeasurableSet B_v := by
    let g : ℝ → ℝ := (Set.Ici x₀).piecewise (fun x ↦ derivWithin v (Set.Ici x₀) x - ψ (v x)) 0
    have hg_meas : Measurable g :=
      hgap_cont.measurable_piecewise continuousOn_const measurableSet_Ici
    have hB_eq : B_v = Set.Ici x₀ ∩ {x : ℝ | 0 < g x} := by
      ext x
      simp only [B_v, Set.mem_ofPred_eq, mem_inter_iff, g]
      by_cases hx : x ∈ Set.Ici x₀
      · simp [hx, Set.piecewise_eq_of_mem, sub_pos]
      · simp [hx]
    rw [hB_eq]
    exact measurableSet_Ici.inter (measurableSet_lt measurable_const hg_meas)
  have hv'_nonneg : ∀ x ∈ Set.Ici x₀, 0 ≤ derivWithin v (Set.Ici x₀) x := by
    intro x hx
    have hacc : AccPt x (𝓟 (Set.Ici x₀)) := by
      rw [accPt_principal_iff_nhdsWithin]
      exact (nhdsGT_neBot x).mono (nhdsWithin_mono _ fun y hy ↦ ⟨hx.trans hy.le, hy.ne'⟩)
    exact (hv_diff x hx).hasDerivWithinAt.nonneg_of_monotoneOn hacc hv_mono
  have hψ_inv_cont : ContinuousOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ici y₀) :=
    hψ_cont.inv₀ fun y hy ↦ (hψ_pos y hy).ne'
  have hψv_int : IntegrableOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ioi (v x₀)) :=
    hψ_int.mono_set (Set.Ioi_subset_Ioi (hv_ge x₀ self_mem_Ici))
  have htrunc : ∀ b : ℝ, x₀ ≤ b →
      volume (B_v ∩ Set.Icc x₀ b) ≤ ENNReal.ofReal (∫ y in Set.Ioi (v x₀), (ψ y)⁻¹) := by
    intro b hb
    let h : ℝ → ℝ := fun x ↦ (ψ (v x))⁻¹ * derivWithin v (Set.Ici x₀) x
    have h_cont : ContinuousOn h (Set.Icc x₀ b) := by
      refine (hψ_inv_cont.comp (hv_cont.mono Icc_subset_Ici_self) fun x hx ↦
        hv_ge x (Icc_subset_Ici_self hx)).mul (hv'_cont.mono Icc_subset_Ici_self)
    have h_nonneg : ∀ x ∈ Set.Icc x₀ b, 0 ≤ h x := fun x hx ↦
      mul_nonneg (inv_nonneg.mpr (hψ_pos (v x) (hv_ge x (Icc_subset_Ici_self hx))).le)
        (hv'_nonneg x (Icc_subset_Ici_self hx))
    have h_int_icc : IntegrableOn h (Set.Icc x₀ b) := h_cont.integrableOn_Icc
    have hB_sub_icc : B_v ∩ Set.Icc x₀ b ⊆ Set.Icc x₀ b := Set.inter_subset_right
    have hB_b_meas : MeasurableSet (B_v ∩ Set.Icc x₀ b) := hB_meas.inter measurableSet_Icc
    have hB_b_fin : volume (B_v ∩ Set.Icc x₀ b) < ⊤ :=
      (measure_mono hB_sub_icc).trans_lt measure_Icc_lt_top
    have h_int_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (B_v ∩ Set.Icc x₀ b) :=
      integrableOn_const hB_b_fin.ne
    have h_int_B : IntegrableOn h (B_v ∩ Set.Icc x₀ b) := h_int_icc.mono_set hB_sub_icc
    have h_vol_le : (volume (B_v ∩ Set.Icc x₀ b)).toReal ≤ ∫ x in Set.Icc x₀ b, h x := by
      have h1 : (volume (B_v ∩ Set.Icc x₀ b)).toReal = ∫ _ in B_v ∩ Set.Icc x₀ b, (1 : ℝ) := by
        simp [Measure.real]
      have h2 : ∫ _ in B_v ∩ Set.Icc x₀ b, (1 : ℝ) ≤ ∫ x in B_v ∩ Set.Icc x₀ b, h x := by
        refine setIntegral_mono_on h_int_one h_int_B hB_b_meas fun x hx ↦ ?_
        have hx_pos : 0 < ψ (v x) := hψ_pos (v x) (hv_ge x hx.1.1)
        have hlt : ψ (v x) < derivWithin v (Set.Ici x₀) x := hx.1.2
        have h1_lt : 1 ≤ (ψ (v x))⁻¹ * derivWithin v (Set.Ici x₀) x := by
          rw [← inv_mul_cancel₀ hx_pos.ne']
          exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hx_pos.le)
        exact h1_lt
      have h3 : ∫ x in B_v ∩ Set.Icc x₀ b, h x ≤ ∫ x in Set.Icc x₀ b, h x :=
        setIntegral_mono_set h_int_icc
          (ae_restrict_of_forall_mem measurableSet_Icc h_nonneg) hB_sub_icc.eventuallySubset
      exact h1 ▸ h2.trans h3
    have h_cov : ∫ x in Set.Icc x₀ b, h x = ∫ y in Set.Ioc (v x₀) (v b), (ψ y)⁻¹ := by
      have huicc : Set.uIcc x₀ b = Set.Icc x₀ b := Set.uIcc_of_le hb
      have hv_le : v x₀ ≤ v b := hv_mono self_mem_Ici (show b ∈ Set.Ici x₀ from hb) hb
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]
      have h_sub_formula :
          (∫ x in x₀..b, (ψ (v x))⁻¹ * derivWithin v (Set.Ici x₀) x) =
            ∫ y in v x₀..v b, (ψ y)⁻¹ := by
        refine intervalIntegral.integral_comp_mul_deriv'' (g := fun y ↦ (ψ y)⁻¹)
          (hv_cont.mono (huicc ▸ Icc_subset_Ici_self)) ?_
          (hv'_cont.mono (huicc ▸ Icc_subset_Ici_self)) ?_
        · intro x hx
          rw [min_eq_left hb, max_eq_right hb] at hx
          exact (hv_diff x hx.1.le).hasDerivWithinAt.mono fun y hy ↦ hx.1.le.trans hy.le
        · refine hψ_inv_cont.mono ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [huicc] at hx
          exact hv_ge x hx.1
      change (∫ x in x₀..b, (ψ (v x))⁻¹ * derivWithin v (Set.Ici x₀) x) =
        ∫ y in Set.Ioc (v x₀) (v b), (ψ y)⁻¹
      rw [h_sub_formula, intervalIntegral.integral_of_le hv_le]
    have h_ioc_le : ∫ y in Set.Ioc (v x₀) (v b), (ψ y)⁻¹ ≤ ∫ y in Set.Ioi (v x₀), (ψ y)⁻¹ := by
      refine setIntegral_mono_set hψv_int ?_ Set.Ioc_subset_Ioi_self.eventuallySubset
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_
      exact inv_nonneg.mpr (hψ_pos y ((hv_ge x₀ self_mem_Ici).trans hy.le)).le
    have h_real_le : (volume (B_v ∩ Set.Icc x₀ b)).toReal ≤ ∫ y in Set.Ioi (v x₀), (ψ y)⁻¹ :=
      h_vol_le.trans (h_cov ▸ h_ioc_le)
    rw [← ENNReal.ofReal_toReal hB_b_fin.ne]
    exact ENNReal.ofReal_le_ofReal h_real_le
  have hB_le : volume B_v ≤ ENNReal.ofReal (∫ y in Set.Ioi (v x₀), (ψ y)⁻¹) := by
    let S : ℕ → Set ℝ := fun n ↦ B_v ∩ Set.Icc x₀ (x₀ + n)
    have hS_mono : Monotone S := fun m n hmn ↦
      Set.inter_subset_inter_right B_v
        (Set.Icc_subset_Icc_right (add_le_add_right (Nat.cast_le.mpr hmn) x₀))
    have hS_union : (⋃ n : ℕ, S n) = B_v := by
      ext x
      simp only [mem_iUnion, S, mem_inter_iff, mem_Icc]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_ge (x - x₀)
        exact ⟨n, hx, hx.1, by linarith⟩
    have htend : Tendsto (fun n : ℕ ↦ volume (S n)) atTop (𝓝 (volume B_v)) := by
      simpa [Function.comp_def, hS_union] using
        MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) hS_mono
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ htrunc (x₀ + n) ?_)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨hB_meas, hB_le, hB_le.trans_lt ENNReal.ofReal_lt_top⟩

/-- Corollary of `growthExceptional_measure_le` phrased with the global derivative `deriv v`
when `v` has a continuous nonnegative derivative at every point of `[x₀, ∞)`. -/
theorem growthExceptional_deriv_measure_le
    {x₀ y₀ : ℝ} {v ψ : ℝ → ℝ}
    (hv_deriv : ∀ x ∈ Set.Ici x₀, HasDerivAt v (deriv v x) x)
    (hv'_cont : ContinuousOn (deriv v) (Set.Ici x₀))
    (hv'_nonneg : ∀ x ∈ Set.Ici x₀, 0 ≤ deriv v x)
    (hv_ge : ∀ x ∈ Set.Ici x₀, y₀ ≤ v x)
    (hψ_cont : ContinuousOn ψ (Set.Ici y₀))
    (hψ_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ y)
    (hψ_int : IntegrableOn (fun y : ℝ ↦ (ψ y)⁻¹) (Set.Ioi y₀)) :
    let B_v := {x ∈ Set.Ici x₀ | ψ (v x) < deriv v x}
    MeasurableSet B_v ∧
      volume B_v ≤ ENNReal.ofReal (∫ y in Set.Ioi (v x₀), (ψ y)⁻¹) ∧
      volume B_v < ⊤ := by
  dsimp only
  have hv_diff : DifferentiableOn ℝ v (Set.Ici x₀) := fun x hx ↦
    (hv_deriv x hx).differentiableAt.differentiableWithinAt
  have h_eq : Set.EqOn (derivWithin v (Set.Ici x₀)) (deriv v) (Set.Ici x₀) := fun x hx ↦
    (hv_deriv x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici x₀ x hx)
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Ici x₀) :=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici x₀)).mpr ⟨hv_diff, hv'_cont.congr h_eq⟩
  have hv_mono : MonotoneOn v (Set.Ici x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) hv_diff.continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun x hx ↦ (hv_deriv x hx.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun x hx ↦ hv'_nonneg x hx.le
  have hB_eq : {x ∈ Set.Ici x₀ | ψ (v x) < deriv v x} =
      {x ∈ Set.Ici x₀ | ψ (v x) < derivWithin v (Set.Ici x₀) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro hx
    rw [h_eq hx]
  rw [hB_eq]
  exact growthExceptional_measure_le hv_c1 hv_mono hv_ge hψ_cont hψ_pos hψ_int

/-! ### 2. Boundary calculus via `U = H + H'` (Section 2.3) -/

/-- Double growth-lemma boundary calculus (`prop:boundary_calculus`, `eq:general_composition`):
for `F ∈ C²((s₀, 0))` with `s₀ < 0`, `F' ≥ 0`, `F'' ≥ 0`, `F(s) → +∞` as `s ↑ 0`, and positive
continuous functions `ψ₁, ψ₂` on `[y₀, ∞)` with `ψ₂` nondecreasing and `ψⱼ⁻¹` integrable on
`(y₀, ∞)`, there exist `x₀` and a measurable set `B ⊆ [x₀, ∞)` of finite Lebesgue measure such
that `s₀ < -e^{-x₀}`, `y₀ ≤ F(-e^{-x})` on `[x₀, ∞)`, and
`e^{-2x} F''(-e^{-x}) ≤ ψ₂ (F(-e^{-x}) + ψ₁ (F(-e^{-x})))` on `[x₀, ∞) \ B`. -/
theorem boundary_calculus_bound
    {s₀ y₀ : ℝ} (hs₀ : s₀ < 0) {F ψ₁ ψ₂ : ℝ → ℝ}
    (hF_c2 : ContDiffOn ℝ 2 F (Set.Ioo s₀ 0))
    (hF_d1 : ∀ s ∈ Set.Ioo s₀ 0, 0 ≤ deriv F s)
    (hF_d2 : ∀ s ∈ Set.Ioo s₀ 0, 0 ≤ iteratedDeriv 2 F s)
    (hF_lim : Tendsto F (𝓝[<] 0) atTop)
    (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici y₀))
    (hψ₁_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₁ y)
    (hψ₁_int : IntegrableOn (fun y : ℝ ↦ (ψ₁ y)⁻¹) (Set.Ioi y₀))
    (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici y₀))
    (hψ₂_pos : ∀ y ∈ Set.Ici y₀, 0 < ψ₂ y)
    (hψ₂_mono : MonotoneOn ψ₂ (Set.Ici y₀))
    (hψ₂_int : IntegrableOn (fun y : ℝ ↦ (ψ₂ y)⁻¹) (Set.Ioi y₀)) :
    ∃ (x₀ : ℝ) (B : Set ℝ),
      MeasurableSet B ∧ B ⊆ Set.Ici x₀ ∧ volume B < ⊤ ∧
      s₀ < -Real.exp (-x₀) ∧
      (∀ x ∈ Set.Ici x₀, y₀ ≤ F (-Real.exp (-x))) ∧
      (∀ x ∈ Set.Ici x₀ \ B,
        Real.exp (-2 * x) * iteratedDeriv 2 F (-Real.exp (-x)) ≤
          ψ₂ (F (-Real.exp (-x)) + ψ₁ (F (-Real.exp (-x))))) := by
  have htend_s : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp.neg
    · exact Eventually.of_forall fun x ↦ neg_lt_zero.mpr (Real.exp_pos (-x))
  have hev_mem : ∀ᶠ x : ℝ in atTop, -Real.exp (-x) ∈ Set.Ioo s₀ 0 ∧ y₀ ≤ F (-Real.exp (-x)) := by
    have h1 := htend_s.eventually (Ioo_mem_nhdsLT hs₀)
    have h2 := (hF_lim.comp htend_s).eventually (eventually_ge_atTop y₀)
    exact h1.and h2
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hev_mem
  have hs₀_lt : s₀ < -Real.exp (-x₀) := (hx₀ x₀ le_rfl).1.1
  have h_mem_ioo : ∀ x ∈ Set.Ici x₀, -Real.exp (-x) ∈ Set.Ioo s₀ 0 := fun x hx ↦
    (hx₀ x hx).1
  have h_ge_y₀ : ∀ x ∈ Set.Ici x₀, y₀ ≤ F (-Real.exp (-x)) := fun x hx ↦
    (hx₀ x hx).2
  have hF_c1_deriv : ContDiffOn ℝ 1 (deriv F) (Set.Ioo s₀ 0) :=
    hF_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF_deriv1 : ∀ s ∈ Set.Ioo s₀ 0, HasDerivAt F (deriv F s) s := fun s hs ↦
    ((hF_c2.differentiableOn (by norm_num)) s hs).differentiableAt
      (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt
  have h_d2_eq : ∀ s : ℝ, iteratedDeriv 2 F s = deriv (deriv F) s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hF_deriv2 : ∀ s ∈ Set.Ioo s₀ 0, HasDerivAt (deriv F) (iteratedDeriv 2 F s) s :=
    fun s hs ↦ by
      have hd : HasDerivAt (deriv F) (deriv (deriv F) s) s :=
        ((hF_c1_deriv.differentiableOn one_ne_zero) s hs).differentiableAt
          (isOpen_Ioo.mem_nhds hs) |>.hasDerivAt
      rwa [← h_d2_eq s] at hd
  have hF'_cont : ContinuousOn (deriv F) (Set.Ioo s₀ 0) :=
    hF_c2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hF''_cont : ContinuousOn (iteratedDeriv 2 F) (Set.Ioo s₀ 0) := by
    have hc : ContinuousOn (deriv (deriv F)) (Set.Ioo s₀ 0) :=
      hF_c1_deriv.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    exact hc.congr fun s _ ↦ h_d2_eq s
  let H : ℝ → ℝ := fun x ↦ F (-Real.exp (-x))
  let U : ℝ → ℝ := fun x ↦ H x + deriv H x
  have h_arg_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
    fun x ↦ ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)
  have hH_hasDeriv_of_mem : ∀ x : ℝ, -Real.exp (-x) ∈ Set.Ioo s₀ 0 →
      HasDerivAt H (Real.exp (-x) * deriv F (-Real.exp (-x))) x := fun x hx ↦
    ((hF_deriv1 _ hx).comp x (h_arg_deriv x)).congr_deriv (mul_comm _ _)
  have hH_deriv : ∀ x ∈ Set.Ici x₀, HasDerivAt H (deriv H x) x := fun x hx ↦ by
    have hhd := hH_hasDeriv_of_mem x (h_mem_ioo x hx)
    rwa [hhd.deriv]
  have hH'_eq : Set.EqOn (deriv H) (fun x ↦ Real.exp (-x) * deriv F (-Real.exp (-x)))
      (Set.Ici x₀) := fun x hx ↦ (hH_hasDeriv_of_mem x (h_mem_ioo x hx)).deriv
  have hH'_cont : ContinuousOn (deriv H) (Set.Ici x₀) := by
    refine ContinuousOn.congr ?_ hH'_eq
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ici x₀) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    have h2 : ContinuousOn (fun x : ℝ ↦ deriv F (-Real.exp (-x))) (Set.Ici x₀) :=
      hF'_cont.comp (Real.continuous_exp.comp continuous_neg).neg.continuousOn h_mem_ioo
    exact h1.mul h2
  have hH'_nonneg : ∀ x ∈ Set.Ici x₀, 0 ≤ deriv H x := fun x hx ↦ by
    rw [hH'_eq hx]
    exact mul_nonneg (Real.exp_pos (-x)).le (hF_d1 _ (h_mem_ioo x hx))
  have hU_hasDeriv : ∀ x ∈ Set.Ici x₀,
      HasDerivAt U (Real.exp (-2 * x) * iteratedDeriv 2 F (-Real.exp (-x))) x := fun x hx ↦ by
    have hopen : IsOpen {y : ℝ | s₀ < -Real.exp (-y)} :=
      isOpen_lt continuous_const (Real.continuous_exp.comp continuous_neg).neg
    have hnhds : {y : ℝ | s₀ < -Real.exp (-y)} ∈ 𝓝 x :=
      hopen.mem_nhds (h_mem_ioo x hx).1
    have hev : deriv H =ᶠ[𝓝 x] fun y ↦ Real.exp (-y) * deriv F (-Real.exp (-y)) := by
      filter_upwards [hnhds] with y hy
      have hy_ioo : -Real.exp (-y) ∈ Set.Ioo s₀ 0 := ⟨hy, neg_lt_zero.mpr (Real.exp_pos (-y))⟩
      exact (hH_hasDeriv_of_mem y hy_ioo).deriv
    have hd_exp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
      ((hasDerivAt_neg x).exp).congr_deriv (by ring)
    have hd_F' : HasDerivAt (fun y : ℝ ↦ deriv F (-Real.exp (-y)))
        (iteratedDeriv 2 F (-Real.exp (-x)) * Real.exp (-x)) x := by
      simpa only [Function.comp_def] using
        (hF_deriv2 _ (h_mem_ioo x hx)).comp x (h_arg_deriv x)
    have hd_prod := (hd_exp.mul hd_F').congr_of_eventuallyEq hev
    have hd_sum := (hH_hasDeriv_of_mem x (h_mem_ioo x hx)).add hd_prod
    refine hd_sum.congr_deriv ?_
    have hexp2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
      rw [← Real.exp_add]
      ring_nf
    calc Real.exp (-x) * deriv F (-Real.exp (-x)) +
          ((-Real.exp (-x)) * deriv F (-Real.exp (-x)) +
            Real.exp (-x) * (iteratedDeriv 2 F (-Real.exp (-x)) * Real.exp (-x)))
        = (Real.exp (-x) * Real.exp (-x)) * iteratedDeriv 2 F (-Real.exp (-x)) := by ring
      _ = Real.exp (-2 * x) * iteratedDeriv 2 F (-Real.exp (-x)) := by rw [hexp2]
  have hU_deriv : ∀ x ∈ Set.Ici x₀, HasDerivAt U (deriv U x) x := fun x hx ↦ by
    have hhd := hU_hasDeriv x hx
    rwa [hhd.deriv]
  have hU'_eq : Set.EqOn (deriv U)
      (fun x ↦ Real.exp (-2 * x) * iteratedDeriv 2 F (-Real.exp (-x))) (Set.Ici x₀) :=
    fun x hx ↦ (hU_hasDeriv x hx).deriv
  have hU'_cont : ContinuousOn (deriv U) (Set.Ici x₀) := by
    refine ContinuousOn.congr ?_ hU'_eq
    have h1 : ContinuousOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Set.Ici x₀) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 : ContinuousOn (fun x : ℝ ↦ iteratedDeriv 2 F (-Real.exp (-x))) (Set.Ici x₀) :=
      hF''_cont.comp (Real.continuous_exp.comp continuous_neg).neg.continuousOn h_mem_ioo
    exact h1.mul h2
  have hU'_nonneg : ∀ x ∈ Set.Ici x₀, 0 ≤ deriv U x := fun x hx ↦ by
    rw [hU'_eq hx]
    exact mul_nonneg (Real.exp_pos (-2 * x)).le (hF_d2 _ (h_mem_ioo x hx))
  have hU_ge : ∀ x ∈ Set.Ici x₀, y₀ ≤ U x := fun x hx ↦
    le_add_of_le_of_nonneg (h_ge_y₀ x hx) (hH'_nonneg x hx)
  obtain ⟨hB₁_meas, _, hB₁_lt⟩ :=
    growthExceptional_deriv_measure_le hH_deriv hH'_cont hH'_nonneg h_ge_y₀
      hψ₁_cont hψ₁_pos hψ₁_int
  obtain ⟨hB₂_meas, _, hB₂_lt⟩ :=
    growthExceptional_deriv_measure_le hU_deriv hU'_cont hU'_nonneg hU_ge
      hψ₂_cont hψ₂_pos hψ₂_int
  let B₁ : Set ℝ := {x ∈ Set.Ici x₀ | ψ₁ (H x) < deriv H x}
  let B₂ : Set ℝ := {x ∈ Set.Ici x₀ | ψ₂ (U x) < deriv U x}
  refine ⟨x₀, B₁ ∪ B₂, hB₁_meas.union hB₂_meas,
    Set.union_subset (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1),
    (measure_union_le B₁ B₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hB₁_lt, hB₂_lt⟩),
    hs₀_lt, h_ge_y₀, ?_⟩
  rintro x ⟨hx, hx_not⟩
  rw [mem_union, not_or] at hx_not
  have h1 : deriv H x ≤ ψ₁ (H x) := by
    by_contra! hlt
    exact hx_not.1 ⟨hx, hlt⟩
  have h2 : deriv U x ≤ ψ₂ (U x) := by
    by_contra! hlt
    exact hx_not.2 ⟨hx, hlt⟩
  have hU_le : U x ≤ H x + ψ₁ (H x) := add_le_add_right h1 (H x)
  have hψ₁_mem : H x + ψ₁ (H x) ∈ Set.Ici y₀ :=
    le_add_of_le_of_nonneg (h_ge_y₀ x hx) (hψ₁_pos (H x) (h_ge_y₀ x hx)).le
  have hψ₂_le : ψ₂ (U x) ≤ ψ₂ (H x + ψ₁ (H x)) :=
    hψ₂_mono (hU_ge x hx) hψ₁_mem hU_le
  have hU'_val : deriv U x = Real.exp (-2 * x) * iteratedDeriv 2 F (-Real.exp (-x)) :=
    hU'_eq hx
  rw [← hU'_val]
  exact h2.trans hψ₂_le

/-! ### 3. Density inequalities and logarithmic coordinate transfer (Section 2.3) -/

/-- Density inequality `t (-log t) / (1 - t) ≤ 1` for `t ∈ (0, 1)`
(`eq:measure_transfer_density`). -/
theorem mul_neg_log_div_one_sub_le_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t * (-Real.log t) / (1 - t) ≤ 1 := by
  have ht_pos : 0 < t := ht.1
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hlog : -Real.log t ≤ t⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
  have hmul : t * (-Real.log t) ≤ 1 - t := by
    have h := mul_le_mul_of_nonneg_left hlog ht_pos.le
    have hring : t * (t⁻¹ - 1) = 1 - t := by
      rw [mul_sub, mul_inv_cancel₀ ht_pos.ne', mul_one]
    linarith
  exact (div_le_one h1mt_pos).mpr hmul

/-- Density inequality `(-log t)⁻¹ ≤ (1 - t)⁻¹` for `t ∈ (0, 1)`
(`eq:measure_transfer_density`). -/
theorem inv_neg_log_le_inv_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (-Real.log t)⁻¹ ≤ (1 - t)⁻¹ := by
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hlog : 1 - t ≤ -Real.log t := by
    linarith [Real.log_le_sub_one_of_pos ht.1]
  exact inv_anti₀ h1mt_pos hlog

/-- Logarithmic coordinate map `x ↦ exp (-exp (-x))` mapping `ℝ` onto `(0, 1)`. -/
noncomputable def logCoordMap (x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-x))

/-- Definitional formula for `logCoordMap`. -/
theorem logCoordMap_def :
    logCoordMap = fun x ↦ Real.exp (-Real.exp (-x)) := (rfl)

/-- Evaluation formula for `logCoordMap`. -/
theorem logCoordMap_apply (x : ℝ) :
    logCoordMap x = Real.exp (-Real.exp (-x)) := (rfl)

/-- Inverse logarithmic coordinate map `t ↦ -log (-log t)` mapping `(0, 1)` onto `ℝ`. -/
noncomputable def logCoordInv (t : ℝ) : ℝ :=
  -Real.log (-Real.log t)

/-- Definitional formula for `logCoordInv`. -/
theorem logCoordInv_def :
    logCoordInv = fun t ↦ -Real.log (-Real.log t) := (rfl)

/-- Evaluation formula for `logCoordInv`. -/
theorem logCoordInv_apply (t : ℝ) :
    logCoordInv t = -Real.log (-Real.log t) := (rfl)

/-- `logCoordMap x` always lies in `(0, 1)`. -/
theorem logCoordMap_mem_Ioo (x : ℝ) : logCoordMap x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [logCoordMap_apply]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Real.exp_pos _))⟩

/-- `logCoordMap` is strictly increasing on `ℝ`. -/
theorem strictMono_logCoordMap : StrictMono logCoordMap := by
  intro x y hxy
  rw [logCoordMap_apply, logCoordMap_apply]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hxy)))

/-- `logCoordMap` is monotone on `ℝ`. -/
theorem monotone_logCoordMap : Monotone logCoordMap :=
  strictMono_logCoordMap.monotone

/-- `logCoordMap` is continuous on `ℝ`. -/
theorem continuous_logCoordMap : Continuous logCoordMap := by
  rw [logCoordMap_def]
  fun_prop

/-- Derivative of `logCoordMap` at `x`: `logCoordMap x * exp (-x)`. -/
theorem hasDerivAt_logCoordMap (x : ℝ) :
    HasDerivAt logCoordMap (logCoordMap x * Real.exp (-x)) x := by
  rw [logCoordMap_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x :=
    ((hasDerivAt_neg x).exp.neg).congr_deriv (by ring)
  simpa [logCoordMap_apply] using h1.exp

/-- Left inverse identity `logCoordInv (logCoordMap x) = x` for all `x : ℝ`. -/
@[simp]
theorem logCoordInv_logCoordMap (x : ℝ) : logCoordInv (logCoordMap x) = x := by
  rw [logCoordInv_apply, logCoordMap_apply, Real.log_exp, neg_neg, Real.log_exp, neg_neg]

/-- Right inverse identity `logCoordMap (logCoordInv t) = t` for `t ∈ (0, 1)`. -/
@[simp]
theorem logCoordMap_logCoordInv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    logCoordMap (logCoordInv t) = t := by
  have hpos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  rw [logCoordMap_apply, logCoordInv_apply, neg_neg, Real.exp_log hpos, neg_neg,
    Real.exp_log ht.1]

/-- Exponential identity `Real.exp (logCoordInv t) = (-Real.log t)⁻¹` for `t ∈ (0, 1)`. -/
theorem exp_logCoordInv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (logCoordInv t) = (-Real.log t)⁻¹ := by
  have hpos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  rw [logCoordInv_apply, Real.exp_neg, Real.exp_log hpos]

/-- Upper bound `Real.exp (logCoordInv t) ≤ (1 - t)⁻¹` for `t ∈ (0, 1)`. -/
theorem exp_logCoordInv_le_inv_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.exp (logCoordInv t) ≤ (1 - t)⁻¹ := by
  rw [exp_logCoordInv ht]
  exact inv_neg_log_le_inv_one_sub ht

/-- `logCoordInv` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_logCoordInv : StrictMonoOn logCoordInv (Set.Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hs_pos : 0 < -Real.log s := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  have ht_pos : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht.1 ht.2)
  rw [logCoordInv_apply, logCoordInv_apply]
  exact neg_lt_neg (Real.log_lt_log ht_pos (neg_lt_neg (Real.log_lt_log hs.1 hst)))

/-- As `x → +∞`, `logCoordMap x → 1` from the left. -/
theorem tendsto_logCoordMap_atTop :
    Tendsto logCoordMap atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-Real.exp (-x))) atTop (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hexp
    simpa [logCoordMap_def] using hlim
  · exact Eventually.of_forall fun x ↦ (logCoordMap_mem_Ioo x).2

/-- As `t ↑ 1`, `logCoordInv t → +∞`. -/
theorem tendsto_logCoordInv_nhdsLT :
    Tendsto logCoordInv (𝓝[<] (1 : ℝ)) atTop := by
  have hlog : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝 (1 : ℝ)) (𝓝 (-Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).neg.tendsto
      simpa using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      exact neg_pos.mpr (Real.log_neg ht.1 ht.2)
  have hlim : Tendsto (fun t : ℝ ↦ -Real.log (-Real.log t)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hlog)
  simpa [logCoordInv_def] using hlim

/-- Pushforward measure bound (`eq:measure_transfer_density`): for any measurable `B : Set ℝ`,
`logCoordMap '' B` is measurable and `diskLogMeasure (logCoordMap '' B) ≤ volume B`. -/
theorem diskLogMeasure_image_logCoordMap {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (logCoordMap '' B) ∧ diskLogMeasure (logCoordMap '' B) ≤ volume B := by
  have himg_meas : MeasurableSet (logCoordMap '' B) :=
    hB.image_of_monotoneOn (monotone_logCoordMap.monotoneOn B)
  refine ⟨himg_meas, ?_⟩
  have hinter : (logCoordMap '' B) ∩ Set.Ico (0 : ℝ) 1 = logCoordMap '' B := by
    refine Set.inter_eq_left.mpr ?_
    rintro _ ⟨x, _, rfl⟩
    have hx := logCoordMap_mem_Ioo x
    exact ⟨hx.1.le, hx.2⟩
  rw [diskLogMeasure_apply himg_meas, hinter]
  rw [MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hB
    (fun x _ ↦ (hasDerivAt_logCoordMap x).hasDerivWithinAt)
    (monotone_logCoordMap.monotoneOn B)]
  have hle : ∫⁻ x in B,
      ENNReal.ofReal (logCoordMap x * Real.exp (-x)) * ENNReal.ofReal (1 - logCoordMap x)⁻¹ ≤
      ∫⁻ _ : ℝ in B, (1 : ℝ≥0∞) := by
    refine setLIntegral_mono_ae' hB ?_
    filter_upwards with x _
    have ht : logCoordMap x ∈ Set.Ioo (0 : ℝ) 1 := logCoordMap_mem_Ioo x
    have hlog : Real.exp (-x) = -Real.log (logCoordMap x) := by
      rw [logCoordMap_apply, Real.log_exp, neg_neg]
    have hnn : 0 ≤ logCoordMap x * Real.exp (-x) :=
      mul_nonneg ht.1.le (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hnn, hlog, ← div_eq_mul_inv]
    simpa using ENNReal.ofReal_le_ofReal (mul_neg_log_div_one_sub_le_one ht)
  simpa using hle

/-- Full logarithmic-measure transfer: given measurable `B` with `volume B < ⊤`, setting
`t₀ := logCoordMap x₀` and `E := Set.Icc 0 t₀ ∪ logCoordMap '' B`, we have
`HasFiniteLogMeasure E`, `t₀ ∈ (0, 1)`, `[0, t₀] ⊆ E`, and every `t ∈ (0, 1) \ E` pulls back to
`logCoordInv t ∈ [x₀, ∞) \ B` with `logCoordMap (logCoordInv t) = t` and
`exp (logCoordInv t) ≤ (1 - t)⁻¹`. -/
theorem hasFiniteLogMeasure_transfer
    {x₀ : ℝ} {B : Set ℝ} (hB_meas : MeasurableSet B) (hB_fin : volume B < ⊤) :
    let t₀ := logCoordMap x₀
    let E := Set.Icc (0 : ℝ) t₀ ∪ logCoordMap '' B
    HasFiniteLogMeasure E ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ Set.Icc (0 : ℝ) t₀ ⊆ E ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
        logCoordInv t ∈ Set.Ici x₀ \ B ∧
          logCoordMap (logCoordInv t) = t ∧
          Real.exp (logCoordInv t) ≤ (1 - t)⁻¹ := by
  dsimp only
  obtain ⟨himg_meas, himg_le⟩ := diskLogMeasure_image_logCoordMap hB_meas
  have himg_sub : logCoordMap '' B ⊆ Set.Ico (0 : ℝ) 1 := by
    rintro _ ⟨x, _, rfl⟩
    have hx := logCoordMap_mem_Ioo x
    exact ⟨hx.1.le, hx.2⟩
  have himg_fin : HasFiniteLogMeasure (logCoordMap '' B) :=
    hasFiniteLogMeasure_iff.mpr ⟨himg_meas, himg_sub, himg_le.trans_lt hB_fin⟩
  have ht₀ : logCoordMap x₀ ∈ Set.Ioo (0 : ℝ) 1 := logCoordMap_mem_Ioo x₀
  refine ⟨himg_fin.union_Icc ht₀.2, ht₀, Set.subset_union_left, ?_⟩
  rintro t ⟨ht_ioo, ht_notE⟩
  rw [mem_union, not_or] at ht_notE
  have ht_gt : logCoordMap x₀ < t := by
    by_contra! hle
    exact ht_notE.1 ⟨ht_ioo.1.le, hle⟩
  have hx_gt : x₀ < logCoordInv t := by
    rw [← logCoordMap_logCoordInv ht_ioo] at ht_gt
    exact strictMono_logCoordMap.lt_iff_lt.mp ht_gt
  have hx_notB : logCoordInv t ∉ B := by
    intro hxB
    exact ht_notE.2 ⟨logCoordInv t, hxB, logCoordMap_logCoordInv ht_ioo⟩
  exact ⟨⟨hx_gt.le, hx_notB⟩, logCoordMap_logCoordInv ht_ioo,
    exp_logCoordInv_le_inv_one_sub ht_ioo⟩

end Papers.arxiv_2609_28814
