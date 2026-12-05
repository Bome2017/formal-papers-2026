module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import Papers.arxiv_2605_23256.PluriharmonicFock
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Modulus
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# Berezin Transform and Trace Formula on Pluriharmonic Fock Spaces

Formalization of the first half of Subsection 2.3 (*The Berezin transform of operators*) of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`, L203–229):

1. **Berezin transform (`L206–209`)**:
   `berezinTransform α n T z = ⟪k_{ph,α}(·, z), T k_{ph,α}(·, z)⟫_ℂ`, with linearity,
   continuity, operator-norm bound, self-adjointness, and positivity.
2. **Compactness vanishing (`L210–212`)**: if `T` is compact on `PluriharmonicFock α n`, then
   `berezinTransform α n T z → 0` along `cocompact`.
3. **Berezin trace formula (`\label{tm:berezin-transform-trace-formula}`, L220–226)**:
   for positive operators `T`, exact `ℝ≥0∞` nuclear-norm identity and equivalence of trace-class
   membership with integrability of `(berezinTransform α n T z) * (2 - exp (-‖z‖² / α))`; for
   every trace-class operator `T`, `operatorTrace T` equals the normalized Berezin integral.

## Source correspondence

From `Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`,
Subsection 2.3, L203–229; the Schatten $L^p$ theorem and operator power inequality at L230–258
are formalized in `BerezinSchatten.lean`).

## Formalization Notes

None for L203–229.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate InnerProduct ComplexStarModule

namespace Papers.arxiv_2605_23256

/-! ### 1. Definition and Basic Properties of `berezinTransform` -/

section Basic

/-- **Berezin transform** `T̃(z) = ⟪k_{ph,α}(·, z), T k_{ph,α}(·, z)⟫_ℂ` of a bounded operator
`T` on `PluriharmonicFock α n` (`L206–209`). -/
@[expose] def berezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ⟪normPluriharmonicKernel α n z, T (normPluriharmonicKernel α n z)⟫_ℂ

theorem berezinTransform_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n T z =
      ⟪normPluriharmonicKernel α n z, T (normPluriharmonicKernel α n z)⟫_ℂ :=
  rfl

@[simp] theorem berezinTransform_zero (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n 0 z = 0 := by
  simp [berezinTransform]

@[simp] theorem berezinTransform_add (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (S T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n (S + T) z = berezinTransform α n S z + berezinTransform α n T z := by
  simp [berezinTransform, inner_add_right]

@[simp] theorem berezinTransform_sub (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (S T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n (S - T) z = berezinTransform α n S z - berezinTransform α n T z := by
  simp [berezinTransform, inner_sub_right]

@[simp] theorem berezinTransform_neg (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n (-T) z = -berezinTransform α n T z := by
  simp [berezinTransform]

@[simp] theorem berezinTransform_smul (α : ℝ) [Fact (0 < α)] (n : ℕ) (c : ℂ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    berezinTransform α n (c • T) z = c * berezinTransform α n T z := by
  simp [berezinTransform, inner_smul_right]

/-- Operator-norm bound `‖berezinTransform α n T z‖ ≤ ‖T‖`. -/
theorem norm_berezinTransform_le (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) :
    ‖berezinTransform α n T z‖ ≤ ‖T‖ := by
  calc ‖berezinTransform α n T z‖
      ≤ ‖normPluriharmonicKernel α n z‖ * ‖T (normPluriharmonicKernel α n z)‖ :=
        norm_inner_le_norm _ _
    _ = ‖T (normPluriharmonicKernel α n z)‖ := by rw [norm_normPluriharmonicKernel, one_mul]
    _ ≤ ‖T‖ * ‖normPluriharmonicKernel α n z‖ := T.le_opNorm _
    _ = ‖T‖ := by rw [norm_normPluriharmonicKernel, mul_one]

/-- Continuity of the pluriharmonic kernel map `z ↦ K_{ph,α}(·, z)` in `PluriharmonicFock α n`. -/
@[fun_prop] theorem continuous_pluriharmonicKernel (α : ℝ) [hα : Fact (0 < α)] (n : ℕ) :
    Continuous (pluriharmonicKernel α n) := by
  rw [continuous_iff_continuousAt]; intro z
  have htend_sq : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖pluriharmonicKernel α n w‖ ^ 2 + ‖pluriharmonicKernel α n z‖ ^ 2 -
        2 * (pluriharmonicKernel α n z w).re) (𝓝 z) (𝓝 0) := by
    have hc1 : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦
        2 * Real.exp (‖w‖ ^ 2 / α) - 1) := by fun_prop
    have hc2 : Continuous (fun w : EuclideanSpace ℂ (Fin n) ↦
        (pluriharmonicKernel α n z w).re) :=
      Complex.continuous_re.comp (pluriharmonicKernel α n z).continuous
    have hlim : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
        (2 * Real.exp (‖w‖ ^ 2 / α) - 1) + (2 * Real.exp (‖z‖ ^ 2 / α) - 1) -
          2 * (pluriharmonicKernel α n z w).re) (𝓝 z)
        (𝓝 ((2 * Real.exp (‖z‖ ^ 2 / α) - 1) + (2 * Real.exp (‖z‖ ^ 2 / α) - 1) -
          2 * (pluriharmonicKernel α n z z).re)) :=
      ((hc1.tendsto z).add tendsto_const_nhds).sub (tendsto_const_nhds.mul (hc2.tendsto z))
    have hzz : (pluriharmonicKernel α n z z).re = 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
      have hexp : Complex.exp (⟪z, z⟫_ℂ / (α : ℂ)) = (Real.exp (‖z‖ ^ 2 / α) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_exp]
        congr 1; simp
      rw [pluriharmonicKernel_apply, hexp]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      ring
    rw [hzz, show (2 * Real.exp (‖z‖ ^ 2 / α) - 1) + (2 * Real.exp (‖z‖ ^ 2 / α) - 1) -
        2 * (2 * Real.exp (‖z‖ ^ 2 / α) - 1) = 0 by ring] at hlim
    exact hlim.congr fun w ↦ by simp only [norm_pluriharmonicKernel_sq]
  have hnorm_sq : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖pluriharmonicKernel α n w - pluriharmonicKernel α n z‖ ^ 2) (𝓝 z) (𝓝 0) :=
    htend_sq.congr fun w ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_pluriharmonicKernel]; ring
  have hnorm : Tendsto (fun w : EuclideanSpace ℂ (Fin n) ↦
      ‖pluriharmonicKernel α n w - pluriharmonicKernel α n z‖) (𝓝 z) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun w ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Continuity of the normalized kernel map `z ↦ k_{ph,α}(·, z)` in `PluriharmonicFock α n`. -/
@[fun_prop] theorem continuous_normPluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    Continuous (normPluriharmonicKernel α n) := by
  rw [show normPluriharmonicKernel α n = fun z ↦
      ‖pluriharmonicKernel α n z‖⁻¹ • pluriharmonicKernel α n z from
    funext (normPluriharmonicKernel_def α n)]
  exact ((continuous_pluriharmonicKernel α n).norm.inv₀ fun z ↦
    norm_ne_zero_iff.mpr (pluriharmonicKernel_ne_zero α n z)).smul
    (continuous_pluriharmonicKernel α n)

/-- Continuity of `berezinTransform α n T`. -/
@[fun_prop] theorem continuous_berezinTransform (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) :
    Continuous (berezinTransform α n T) := by
  rw [show berezinTransform α n T = fun z ↦
      ⟪normPluriharmonicKernel α n z, T (normPluriharmonicKernel α n z)⟫_ℂ from
    funext (berezinTransform_def α n T)]
  exact (continuous_normPluriharmonicKernel α n).inner
    (T.continuous.comp (continuous_normPluriharmonicKernel α n))

/-- The Berezin transform of a self-adjoint operator is real-valued. -/
theorem conj_berezinTransform_of_isSelfAdjoint (α : ℝ) [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : IsSelfAdjoint T)
    (z : EuclideanSpace ℂ (Fin n)) :
    conj (berezinTransform α n T z) = berezinTransform α n T z := by
  rw [berezinTransform_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hT]

/-- Real casting identity for the Berezin transform of a self-adjoint operator. -/
theorem coe_re_berezinTransform_of_isSelfAdjoint (α : ℝ) [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : IsSelfAdjoint T)
    (z : EuclideanSpace ℂ (Fin n)) :
    ((berezinTransform α n T z).re : ℂ) = berezinTransform α n T z :=
  Complex.conj_eq_iff_re.mp (conj_berezinTransform_of_isSelfAdjoint α hT z)

/-- The Berezin transform of a positive operator is nonnegative everywhere. -/
theorem re_berezinTransform_nonneg_of_isPositive (α : ℝ) [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive)
    (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ (berezinTransform α n T z).re :=
  hT.re_inner_nonneg_right (normPluriharmonicKernel α n z)

end Basic

/-! ### 2. Compact Operators and Vanishing Along `cocompact` (`L210–212`) -/

section CompactVanishing

private lemma tendsto_inner_normPluriharmonicKernel_cocompact (α : ℝ) [hα : Fact (0 < α)]
    {n : ℕ} (f : PluriharmonicFock α n) :
    Tendsto (fun z ↦ ⟪f, normPluriharmonicKernel α n z⟫_ℂ)
      (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
  have hαpos : 0 < α := hα.out
  have hk_pair : ∀ w : EuclideanSpace ℂ (Fin n),
      Tendsto (fun z ↦ ⟪normPluriharmonicKernel α n w, normPluriharmonicKernel α n z⟫_ℂ)
        (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := fun w ↦ by
    have hbound : ∀ z : EuclideanSpace ℂ (Fin n),
        ‖⟪normPluriharmonicKernel α n w, normPluriharmonicKernel α n z⟫_ℂ‖ ≤
          (2 * Real.exp (‖w‖ * ‖z‖ / α) + 1) * Real.exp (-‖z‖ ^ 2 / (2 * α)) := fun z ↦ by
      rw [normPluriharmonicKernel_def, normPluriharmonicKernel_def, ← Complex.coe_smul,
        ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_pluriharmonicKernel, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      have hw_ge : (1 : ℝ) ≤ ‖pluriharmonicKernel α n w‖ := by
        have hsq : 1 ≤ ‖pluriharmonicKernel α n w‖ ^ 2 := by
          rw [norm_pluriharmonicKernel_sq]
          linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖w‖) hαpos.le)]
        nlinarith [norm_nonneg (pluriharmonicKernel α n w)]
      have hz_ge : Real.exp (‖z‖ ^ 2 / (2 * α)) ≤ ‖pluriharmonicKernel α n z‖ := by
        have hsq : Real.exp (‖z‖ ^ 2 / (2 * α)) ^ 2 ≤ ‖pluriharmonicKernel α n z‖ ^ 2 := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (‖z‖ ^ 2 / (2 * α)) = ‖z‖ ^ 2 / α by ring,
            norm_pluriharmonicKernel_sq]
          linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) hαpos.le)]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hK_le : ‖pluriharmonicKernel α n z w‖ ≤ 2 * Real.exp (‖w‖ * ‖z‖ / α) + 1 := by
        rw [pluriharmonicKernel_apply]
        have h1 : ‖Complex.exp (⟪z, w⟫_ℂ / (α : ℂ))‖ ≤ Real.exp (‖w‖ * ‖z‖ / α) := by
          rw [Complex.norm_exp, Complex.div_ofReal_re]
          refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hαpos.le)
          exact (Complex.re_le_norm _).trans
            ((norm_inner_le_norm z w).trans_eq (mul_comm _ _))
        have h2 : ‖Complex.exp (⟪w, z⟫_ℂ / (α : ℂ))‖ ≤ Real.exp (‖w‖ * ‖z‖ / α) := by
          rw [Complex.norm_exp, Complex.div_ofReal_re]
          refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hαpos.le)
          exact (Complex.re_le_norm _).trans (norm_inner_le_norm w z)
        exact ((norm_sub_le _ 1).trans (add_le_add (norm_add_le _ _) norm_one.le)).trans
          (by linarith)
      have hinv_w : ‖pluriharmonicKernel α n w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw_ge
      have hinv_z : ‖pluriharmonicKernel α n z‖⁻¹ ≤ Real.exp (-‖z‖ ^ 2 / (2 * α)) := by
        rw [neg_div, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hz_ge
      calc ‖pluriharmonicKernel α n w‖⁻¹ * (‖pluriharmonicKernel α n z‖⁻¹ *
              ‖pluriharmonicKernel α n z w‖)
          ≤ 1 * (Real.exp (-‖z‖ ^ 2 / (2 * α)) * (2 * Real.exp (‖w‖ * ‖z‖ / α) + 1)) := by
            gcongr
        _ = (2 * Real.exp (‖w‖ * ‖z‖ / α) + 1) * Real.exp (-‖z‖ ^ 2 / (2 * α)) := by ring
    have hnorm_top : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop
    have ht1 : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦
        2 * Real.exp (‖w‖ * ‖z‖ / α - ‖z‖ ^ 2 / (2 * α))) (cocompact _) (𝓝 0) := by
      have hexp_top : Tendsto (fun r : ℝ ↦ ‖w‖ * r / α - r ^ 2 / (2 * α)) atTop atBot :=
        tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr
          ⟨max (2 * ‖w‖ + 1) (max 1 (-2 * α * B + 1)), fun r hr ↦ by
            have hr1 : 2 * ‖w‖ + 1 ≤ r := (le_max_left _ _).trans hr
            have hr2 : -2 * α * B ≤ r := by
              have h := (le_max_right 1 (-2 * α * B + 1)).trans ((le_max_right _ _).trans hr)
              linarith
            have hrp : 1 ≤ r :=
              (le_max_left 1 (-2 * α * B + 1)).trans ((le_max_right _ _).trans hr)
            have hpoly : r ≤ r * (r - 2 * ‖w‖) := by nlinarith
            have hnum : ‖w‖ * r * 2 - r ^ 2 ≤ -r := by nlinarith
            rw [show ‖w‖ * r / α - r ^ 2 / (2 * α) = (‖w‖ * r * 2 - r ^ 2) / (2 * α) by
              field_simp [hαpos.ne'], div_le_iff₀ (by positivity)]
            linarith⟩
      simpa using ((Real.tendsto_exp_atBot.comp hexp_top).comp hnorm_top).const_mul 2
    have ht2 : Tendsto (fun z : EuclideanSpace ℂ (Fin n) ↦
        Real.exp (-‖z‖ ^ 2 / (2 * α))) (cocompact _) (𝓝 0) := by
      have harg : Tendsto (fun r : ℝ ↦ -r ^ 2 / (2 * α)) atTop atBot :=
        (tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr ⟨max 1 (-2 * α * B), fun r hr ↦ by
          have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
          have hr2 : -2 * α * B ≤ r := (le_max_right _ _).trans hr
          rw [div_le_iff₀ (by positivity)]; nlinarith⟩)
      exact (Real.tendsto_exp_atBot.comp harg).comp hnorm_top
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using ht1.add ht2) (fun _ ↦ norm_nonneg _) fun z ↦ ?_)
    refine (hbound z).trans_eq ?_
    rw [add_mul, mul_assoc, ← Real.exp_add, show ‖w‖ * ‖z‖ / α + -‖z‖ ^ 2 / (2 * α) =
      ‖w‖ * ‖z‖ / α - ‖z‖ ^ 2 / (2 * α) by ring, one_mul]
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (normPluriharmonicKernel α n)),
      Tendsto (fun z ↦ ⟪g, normPluriharmonicKernel α n z⟫_ℂ)
        (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
    intro g hg
    refine Submodule.span_induction ?_
      (by simpa only [inner_zero_left] using tendsto_const_nhds)
      (fun u v _ _ hu hv ↦ by simpa [inner_add_left] using hu.add hv)
      (fun c u _ hu ↦ by simpa [inner_smul_left] using hu.const_smul (starRingEnd ℂ c)) hg
    rintro _ ⟨w, rfl⟩; exact hk_pair w
  have hD : Dense (Submodule.span ℂ (Set.range (normPluriharmonicKernel α n)) :
      Set (PluriharmonicFock α n)) := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (topologicalClosure_span_normPluriharmonicKernel α n)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (hD f) (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hspan g hg_mem) (ε / 2) (half_pos hε)] with z hz
  rw [dist_zero_right] at hz ⊢
  calc ‖⟪f, normPluriharmonicKernel α n z⟫_ℂ‖
      = ‖⟪f - g, normPluriharmonicKernel α n z⟫_ℂ + ⟪g, normPluriharmonicKernel α n z⟫_ℂ‖ := by
        rw [← inner_add_left, sub_add_cancel]
    _ ≤ ‖⟪f - g, normPluriharmonicKernel α n z⟫_ℂ‖ + ‖⟪g, normPluriharmonicKernel α n z⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ ‖f - g‖ * ‖normPluriharmonicKernel α n z‖ + ‖⟪g, normPluriharmonicKernel α n z⟫_ℂ‖ := by
        gcongr; exact norm_inner_le_norm _ _
    _ = ‖f - g‖ + ‖⟪g, normPluriharmonicKernel α n z⟫_ℂ‖ := by
        rw [norm_normPluriharmonicKernel, mul_one]
    _ = dist f g + ‖⟪g, normPluriharmonicKernel α n z⟫_ℂ‖ := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add hg_dist hz
    _ = ε := add_halves ε

/-- General Hilbert-space filter lemma: a compact operator sends any bounded net converging weakly
to `0` to a net converging strongly in norm to `0`. -/
theorem tendsto_norm_apply_zero_of_isCompactOperator_of_weak {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    {T : H₁ →L[𝕜] H₂} (hT : IsCompactOperator T) {l : Filter ι} {u : ι → H₁}
    {C : ℝ} (hC : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hu : ∀ v : H₁, Tendsto (fun i ↦ ⟪v, u i⟫_𝕜) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖T (u i)‖) l (𝓝 0) := by
  classical
  obtain ⟨ι', e, f, σ, _, _, hf, hσ, _, hsum, _⟩ := hT.exists_orthonormal_hasSum_rankOne
  rw [Metric.tendsto_nhds]; intro ε hε
  let C₀ : ℝ := max C 0 + 1
  have hC₀ : 0 < C₀ := by positivity
  have hterm (j : ι') : Tendsto (fun i ↦ ‖((σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) (u i)‖) l
      (𝓝 0) := by
    have h0 := (hu (e j)).norm.const_mul (σ j)
    simp only [norm_zero, mul_zero] at h0
    exact h0.congr fun i ↦ by
      rw [smul_apply, rankOne_apply, norm_smul, norm_smul,
        RCLike.norm_ofReal, abs_of_pos (hσ j), hf.1 j, mul_one]
  have hR_tend (s : Finset ι') : Tendsto
      (fun i ↦ ‖(∑ j ∈ s, (σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) (u i)‖) l (𝓝 0) := by
    have hsum_tend : Tendsto (fun i ↦ ∑ j ∈ s, ‖((σ j : 𝕜) • rankOne 𝕜 (f j) (e j)) (u i)‖) l
        (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert j s' hj ih =>
        simpa only [Finset.sum_insert hj, zero_add] using (hterm j).add ih
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsum_tend (fun _ ↦ norm_nonneg _) fun i ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), sum_apply]
        exact norm_sum_le _ _)
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp hsum (ε / (2 * C₀)) (by positivity)).exists
  let R : H₁ →L[𝕜] H₂ := ∑ j ∈ s, (σ j : 𝕜) • rankOne 𝕜 (f j) (e j)
  have hR_norm : ‖T - R‖ < ε / (2 * C₀) := by rwa [dist_comm, dist_eq_norm] at hs
  filter_upwards [hC, (Metric.tendsto_nhds.mp (hR_tend s) (ε / 2) (half_pos hε))] with i hi hRi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hRi ⊢
  have hdiff : ‖(T - R) (u i)‖ < ε / 2 := by
    calc ‖(T - R) (u i)‖ ≤ ‖T - R‖ * ‖u i‖ := (T - R).le_opNorm _
      _ ≤ ‖T - R‖ * C₀ := mul_le_mul_of_nonneg_left
          (hi.trans (by linarith [le_max_left C 0])) (norm_nonneg _)
      _ < (ε / (2 * C₀)) * C₀ := mul_lt_mul_of_pos_right hR_norm hC₀
      _ = ε / 2 := by field_simp [hC₀.ne']
  calc ‖T (u i)‖ = ‖(T - R) (u i) + R (u i)‖ := by simp
    _ ≤ ‖(T - R) (u i)‖ + ‖R (u i)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hRi
    _ = ε := add_halves ε

/-- If `T : PH^2_α →L[ℂ] PH^2_α` is compact, its Berezin transform tends to `0` at `∞`
(`L210–212`). -/
theorem tendsto_berezinTransform_cocompact_of_isCompactOperator {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : IsCompactOperator T) :
    Tendsto (berezinTransform α n T) (cocompact (EuclideanSpace ℂ (Fin n))) (𝓝 0) := by
  have hnorm := tendsto_norm_apply_zero_of_isCompactOperator_of_weak hT (C := 1)
    (Eventually.of_forall fun z ↦ (norm_normPluriharmonicKernel α n z).le)
    (tendsto_inner_normPluriharmonicKernel_cocompact α)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hnorm (fun _ ↦ norm_nonneg _) fun z ↦ ?_)
  calc ‖berezinTransform α n T z‖
      ≤ ‖normPluriharmonicKernel α n z‖ * ‖T (normPluriharmonicKernel α n z)‖ :=
        norm_inner_le_norm _ _
    _ = ‖T (normPluriharmonicKernel α n z)‖ := by rw [norm_normPluriharmonicKernel, one_mul]

end CompactVanishing

/-! ### 3. Trace Formula for Berezin Transform (`tm:berezin-transform-trace-formula`) -/

section TraceFormula

private lemma countable_orthonormal_of_separableSpace {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [SeparableSpace H] {v : ι → H}
    (hv : Orthonormal 𝕜 v) : Countable ι := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hd : ∀ i : ι, ∃ y : D, y.1 ∈ ball (v i) (1 / 2) := fun i ↦ by
    obtain ⟨y, hyB, hyD⟩ := hDd.inter_open_nonempty _ (isOpen_ball (ε := 1 / 2))
      ⟨v i, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact ⟨⟨y, hyD⟩, hyB⟩
  choose d hd using hd
  have hinj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    have hdist : dist (v i) (v j) < 1 :=
      (dist_triangle (v i) (d i).1 (v j)).trans_lt (by
        have h1 : dist (v i) (d i).1 < 1 / 2 := by rw [dist_comm]; exact mem_ball.mp (hd i)
        have h2 : dist (d i).1 (v j) < 1 / 2 := by rw [hij]; exact mem_ball.mp (hd j)
        linarith)
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hv.1 i, hv.1 j, hv.2 hne, map_zero]; norm_num
    rw [dist_eq_norm] at hdist
    nlinarith [hsq, norm_nonneg (v i - v j)]
  have : Countable D := hDc.to_subtype
  exact hinj.countable

/-- Equivalence between `T.MemSchatten 1` and `TauCeti.OperatorIdealFamily.traceClass` membership
on Hilbert spaces. -/
theorem memSchatten_one_iff_mem_traceClass {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (T : H →L[𝕜] H) :
    T.MemSchatten 1 ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [ContinuousLinearMap.memSchatten_iff_mem_finiteSubmodule_schatten le_rfl,
    TauCeti.OperatorIdealFamily.schatten_one]

/-- Exact `ℝ≥0∞` nuclear-norm Berezin trace formula for positive operators on
`PluriharmonicFock α n` (`tm:berezin-transform-trace-formula`, L220–226). -/
theorem nuclearENorm_eq_lintegral_berezinTransform_of_isPositive {α : ℝ} [Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive) :
    T.nuclearENorm = ∫⁻ z, ENNReal.ofReal ((berezinTransform α n T z).re *
      (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) ∂gaussianMeasure α 2 n := by
  let S : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n := CFC.sqrt T
  have hS_nn : 0 ≤ S := CFC.sqrt_nonneg T
  have hS_pos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hS_nn
  have hS_adj : S† = S := ContinuousLinearMap.isSelfAdjoint_iff'.mp hS_pos.isSelfAdjoint
  have hSS : S ∘L S = T := by
    rw [← ContinuousLinearMap.mul_def]
    exact CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)
  obtain ⟨w, e, he⟩ := exists_hilbertBasis ℂ (PluriharmonicFock α n)
  have : Countable w := countable_orthonormal_of_separableSpace e.orthonormal
  have hpt : ∀ z : EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal ((berezinTransform α n T z).re * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) =
        ∑' i : w, ENNReal.ofReal (‖S (e i) z‖ ^ 2) := fun z ↦ by
    have hK_pos : 0 < 2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by
      linarith [Real.one_le_exp (div_nonneg (sq_nonneg ‖z‖) (Fact.out : 0 < α).le)]
    have hK_eq : (berezinTransform α n T z).re * (2 * Real.exp (‖z‖ ^ 2 / α) - 1) =
        ‖S (pluriharmonicKernel α n z)‖ ^ 2 := by
      rw [berezinTransform_def, normPluriharmonicKernel_def, ← Complex.coe_smul, inner_smul_left,
        map_smul, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, ← mul_inv, ← sq, norm_pluriharmonicKernel_sq,
        mul_right_comm, inv_mul_cancel₀ hK_pos.ne', one_mul, ← hSS, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left S, hS_adj, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hparseval := e.hasSum_norm_sq_inner (S (pluriharmonicKernel α n z))
    have hterm : ∀ i : w, ‖⟪e i, S (pluriharmonicKernel α n z)⟫_ℂ‖ ^ 2 = ‖S (e i) z‖ ^ 2 :=
      fun i ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left S, hS_adj, ← inner_conj_symm,
          inner_pluriharmonicKernel_left, Complex.norm_conj]
    have hsum : HasSum (fun i : w ↦ ‖S (e i) z‖ ^ 2)
        (‖S (pluriharmonicKernel α n z)‖ ^ 2) := by
      simpa only [← hterm] using hparseval
    rw [hK_eq, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg _) hsum.summable]
  have hmeas : ∀ i : w, Measurable fun z : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (‖S (e i) z‖ ^ 2) := fun i ↦
    ((S (e i)).continuous.norm.pow 2).measurable.ennreal_ofReal
  have hint_eq : (∫⁻ z, ENNReal.ofReal ((berezinTransform α n T z).re *
      (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) ∂gaussianMeasure α 2 n) =
      S.hilbertSchmidtEnergy e := by
    rw [lintegral_congr hpt, lintegral_tsum (fun i ↦ (hmeas i).aemeasurable),
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    refine tsum_congr fun i ↦ ?_
    have hnorm : ‖S (e i)‖ ^ 2 = ∫ z, ‖S (e i) z‖ ^ 2 ∂gaussianMeasure α 2 n :=
      (S (e i)).norm_sq_eq_integral
    have hi_int : Integrable (fun z ↦ ‖S (e i) z‖ ^ 2) (gaussianMeasure α 2 n) := by
      have hm : MemLp (S (e i) : _ → _) 2 (gaussianMeasure α 2 n) := (S (e i)).memLp
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal hi_int (ae_of_all _ fun _ ↦ sq_nonneg _), ← hnorm,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hint_eq]
  by_cases hS_hs : S.IsHilbertSchmidt
  · have hT_mem : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule := by
      rw [← hSS]; exact hS_hs.comp_mem_traceClass hS_hs
    have heq := ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hT hT_mem
    have htr : RCLike.re T.operatorTrace = ∑' i : w, ‖S (e i)‖ ^ 2 := by
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem e]
      have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT_mem e
      change RCLike.reCLM (∑' i : w, ⟪e i, T (e i)⟫_ℂ) = ∑' i : w, ‖S (e i)‖ ^ 2
      rw [RCLike.reCLM.map_tsum hdiag]
      exact tsum_congr fun i ↦ by
        rw [RCLike.reCLM_apply, ← hSS, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left S, hS_adj, inner_self_eq_norm_sq_to_K]
        norm_cast
    rw [heq, htr, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (hS_hs.summable_norm_sq_apply e), ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · have hS_inf : S.hilbertSchmidtEnergy e = ∞ :=
      not_ne_iff.mp ((S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e).not.mp hS_hs)
    rw [hS_inf]
    by_contra hT_ne
    have hT_mem : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hT_ne
    have hsum := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT_mem e
    have hsq_sum : Summable fun i : w ↦ ‖S (e i)‖ ^ 2 := hsum.congr fun i ↦ by
      rw [← hSS, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left S,
        hS_adj, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs]
    exact hS_hs ((S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e).mpr
      ((S.hilbertSchmidtEnergy_ne_top_iff_summable e).mpr hsq_sum))

/-- Weight factor `(2 * exp (‖z‖² / α) - 1) * exp (-‖z‖² / α) = 2 - exp (-‖z‖² / α)`. -/
theorem berezinWeight_eq {n : ℕ} (α : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) =
      2 - Real.exp (-‖z‖ ^ 2 / α) := by
  rw [sub_mul, mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one,
    one_mul]

/-- The Berezin weight lies in `[1, 2)` everywhere on `ℂⁿ` for `α > 0`. -/
theorem berezinWeight_mem_Ico {n : ℕ} {α : ℝ} (hα : 0 < α) (z : EuclideanSpace ℂ (Fin n)) :
    1 ≤ (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) ∧
      (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) < 2 := by
  rw [berezinWeight_eq]
  have h1 : Real.exp (-‖z‖ ^ 2 / α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hα.le)
  have hpos : 0 < Real.exp (-‖z‖ ^ 2 / α) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- A positive operator `T` on `PluriharmonicFock α n` is trace-class (`S_1`) iff its Berezin
transform is integrable against `(2 * exp (‖z‖² / α) - 1) * exp (-‖z‖² / α) dA(z)`, and then its
trace equals the normalized Berezin integral (`tm:berezin-transform-trace-formula`, L220–226). -/
theorem isPositive_mem_traceClass_iff_integrable_berezinTransform {α : ℝ} [hα : Fact (0 < α)]
    {n : ℕ} {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n} (hT : T.IsPositive) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule ↔
      Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
        berezinTransform α n T z *
          (((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) : ℝ) : ℂ))
        volume := by
  have hαpos : 0 < α := hα.out
  let w : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)
  have hw_cont : Continuous w := by dsimp [w]; fun_prop
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ (zero_le_one.trans (berezinWeight_mem_Ico hαpos z).1)
  let c : ℝ := (1 / (Real.pi * α)) ^ n
  have hc : 0 < c := by positivity
  have hdens_eq : ∀ z : EuclideanSpace ℂ (Fin n),
      (gaussianDensity α 2 n z).toReal *
          ((berezinTransform α n T z).re * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) =
        c * ((berezinTransform α n T z).re * w z) := fun z ↦ by
    rw [toReal_gaussianDensity_two hαpos.le]
    dsimp [c, w]; ring
  have hlint_eq : (∫⁻ z, ENNReal.ofReal ((berezinTransform α n T z).re *
        (2 * Real.exp (‖z‖ ^ 2 / α) - 1)) ∂gaussianMeasure α 2 n) =
      ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal ((berezinTransform α n T z).re * w z) := by
    have hf_meas : AEMeasurable (gaussianDensity α 2 n) volume :=
      (measurable_gaussianDensity α 2 n).aemeasurable
    have hk_cont : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
        2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by fun_prop
    have hg_meas : AEMeasurable (fun z : EuclideanSpace ℂ (Fin n) ↦
        ENNReal.ofReal ((berezinTransform α n T z).re * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)))
        volume :=
      ((Complex.continuous_re.comp (continuous_berezinTransform α n T)).mul
        hk_cont).measurable.ennreal_ofReal.aemeasurable
    rw [gaussianMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hf_meas hg_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hc.le, hdens_eq z]
  have hmeas_c : AEStronglyMeasurable
      (fun z : EuclideanSpace ℂ (Fin n) ↦ berezinTransform α n T z * (w z : ℂ)) volume :=
    ((continuous_berezinTransform α n T).mul
      (Complex.continuous_ofReal.comp hw_cont)).aestronglyMeasurable
  have heq_norm : ∀ z : EuclideanSpace ℂ (Fin n),
      ‖berezinTransform α n T z * (w z : ℂ)‖ = (berezinTransform α n T z).re * w z := fun z ↦ by
    conv_lhs => rw [← coe_re_berezinTransform_of_isSelfAdjoint α hT.isSelfAdjoint z]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (re_berezinTransform_nonneg_of_isPositive α hT z) (hw_nn z))]
  have hint_iff : Integrable (fun z ↦ berezinTransform α n T z * (w z : ℂ)) volume ↔
      (∫⁻ z, ENNReal.ofReal ((berezinTransform α n T z).re * w z)) < ⊤ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hmeas_c, ?_⟩⟩
    · refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) h.2
      change ENNReal.ofReal _ ≤ ‖berezinTransform α n T z * (w z : ℂ)‖ₑ
      rw [← heq_norm z]
      exact (ofReal_norm _).le
    · refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) h
      change ‖berezinTransform α n T z * (w z : ℂ)‖ₑ ≤ _
      rw [← ofReal_norm, heq_norm z]
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass,
    nuclearENorm_eq_lintegral_berezinTransform_of_isPositive hT, hlint_eq, hint_iff]
  constructor
  · intro hlt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  · intro hlt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

/-- For every trace-class operator `T` on `PluriharmonicFock α n`, its Berezin integrand is
Lebesgue integrable and its trace equals `(α * π)⁻¹ ^ n` times the Berezin integral
(`tm:berezin-transform-trace-formula`, L220–226). -/
theorem integrable_and_operatorTrace_eq_integral_berezinTransform_of_mem_traceClass
    {α : ℝ} [hα : Fact (0 < α)] {n : ℕ}
    {T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
        berezinTransform α n T z *
          (((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) : ℝ) : ℂ)) volume ∧
      T.operatorTrace = ((α * Real.pi)⁻¹ ^ n : ℂ) *
        ∫ z : EuclideanSpace ℂ (Fin n), berezinTransform α n T z *
          (((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) : ℝ) : ℂ) := by
  have hαpos : 0 < α := hα.out
  let w : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    (2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α)
  have hpos_case : ∀ {A : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n},
      A.IsPositive →
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule →
      Integrable (fun z ↦ berezinTransform α n A z * (w z : ℂ)) volume ∧
        A.operatorTrace = ((α * Real.pi)⁻¹ ^ n : ℂ) *
          ∫ z, berezinTransform α n A z * (w z : ℂ) := fun {A} hA_pos hA_mem ↦ by
    have hint := (isPositive_mem_traceClass_iff_integrable_berezinTransform hA_pos).mp hA_mem
    refine ⟨hint, ?_⟩
    have heq_lint : A.nuclearENorm =
        ENNReal.ofReal ((1 / (Real.pi * α)) ^ n) *
          ∫⁻ z, ENNReal.ofReal ((berezinTransform α n A z).re * w z) := by
      have hf_meas : AEMeasurable (gaussianDensity α 2 n) volume :=
        (measurable_gaussianDensity α 2 n).aemeasurable
      have hk_cont : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
          2 * Real.exp (‖z‖ ^ 2 / α) - 1 := by fun_prop
      have hg_meas : AEMeasurable (fun z : EuclideanSpace ℂ (Fin n) ↦
          ENNReal.ofReal ((berezinTransform α n A z).re * (2 * Real.exp (‖z‖ ^ 2 / α) - 1)))
          volume :=
        ((Complex.continuous_re.comp (continuous_berezinTransform α n A)).mul
          hk_cont).measurable.ennreal_ofReal.aemeasurable
      rw [nuclearENorm_eq_lintegral_berezinTransform_of_isPositive hA_pos, gaussianMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ hf_meas hg_meas,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      rw [Pi.mul_apply, ← ENNReal.ofReal_toReal (gaussianDensity_lt_top α 2 n z).ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity), toReal_gaussianDensity_two hαpos.le]
      dsimp [w]; congr 1; ring
    have heq_norm : A.nuclearENorm =
        ENNReal.ofReal (RCLike.re A.operatorTrace) :=
      ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hA_pos hA_mem
    have hre_int : ENNReal.ofReal (RCLike.re A.operatorTrace) =
        ENNReal.ofReal ((1 / (Real.pi * α)) ^ n *
          ∫ z, (berezinTransform α n A z).re * w z) := by
      rw [← heq_norm, heq_lint]
      have hint_re : Integrable (fun z ↦ (berezinTransform α n A z).re * w z) volume := by
        refine (RCLike.reCLM.integrable_comp hint).congr (ae_of_all _ fun z ↦ ?_)
        change (berezinTransform α n A z * (w z : ℂ)).re = (berezinTransform α n A z).re * w z
        conv_lhs => rw [← coe_re_berezinTransform_of_isSelfAdjoint α hA_pos.isSelfAdjoint z]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_re
          (ae_of_all _ fun z ↦ mul_nonneg (re_berezinTransform_nonneg_of_isPositive α hA_pos z)
            (zero_le_one.trans (berezinWeight_mem_Ico hαpos z).1)),
        ← ENNReal.ofReal_mul (by positivity)]
    have hre_eq : RCLike.re A.operatorTrace =
        (1 / (Real.pi * α)) ^ n * ∫ z, (berezinTransform α n A z).re * w z :=
      (ENNReal.ofReal_eq_ofReal_iff
        (ContinuousLinearMap.re_operatorTrace_nonneg_of_isPositive hA_pos hA_mem)
        (mul_nonneg (by positivity) (integral_nonneg fun z ↦
          mul_nonneg (re_berezinTransform_nonneg_of_isPositive α hA_pos z)
            (zero_le_one.trans (berezinWeight_mem_Ico hαpos z).1)))).mp hre_int
    have hconj_tr : star A.operatorTrace = A.operatorTrace := by
      rw [← ContinuousLinearMap.operatorTrace_adjoint,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp hA_pos.isSelfAdjoint]
    have htr_real : ((RCLike.re A.operatorTrace : ℝ) : ℂ) = A.operatorTrace :=
      Complex.conj_eq_iff_re.mp hconj_tr
    have hint_real : ∫ z, berezinTransform α n A z * (w z : ℂ) =
        ((∫ z, (berezinTransform α n A z).re * w z : ℝ) : ℂ) := by
      have hcongr : (fun z ↦ berezinTransform α n A z * (w z : ℂ)) =
          fun z ↦ (((berezinTransform α n A z).re * w z : ℝ) : ℂ) := funext fun z ↦ by
        conv_lhs => rw [← coe_re_berezinTransform_of_isSelfAdjoint α hA_pos.isSelfAdjoint z]
        rw [← Complex.ofReal_mul]
      rw [hcongr]
      exact integral_ofReal
    rw [← htr_real, hre_eq, hint_real]; push_cast; simp [mul_comm (Real.pi : ℂ) α]
  have hsa_case : ∀ {A : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n},
      IsSelfAdjoint A →
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule →
      Integrable (fun z ↦ berezinTransform α n A z * (w z : ℂ)) volume ∧
        A.operatorTrace = ((α * Real.pi)⁻¹ ^ n : ℂ) *
          ∫ z, berezinTransform α n A z * (w z : ℂ) := fun {A} hA_sa hA_mem ↦ by
    obtain ⟨hp_mem, hn_mem⟩ :=
      (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_iff_posPart_and_negPart hA_sa).mp hA_mem
    obtain ⟨hp_int, hp_tr⟩ := hpos_case
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)) hp_mem
    obtain ⟨hn_int, hn_tr⟩ := hpos_case
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg A)) hn_mem
    have hsub_op : A⁺ - A⁻ = A := CFC.posPart_sub_negPart A hA_sa
    refine ⟨?_, ?_⟩
    · rw [← hsub_op]
      exact (hp_int.sub hn_int).congr (ae_of_all _ fun z ↦ by simp [sub_mul])
    · have hd_p := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hp_mem
        (exists_hilbertBasis ℂ (PluriharmonicFock α n)).choose_spec.choose
      have hd_n := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hn_mem
        (exists_hilbertBasis ℂ (PluriharmonicFock α n)).choose_spec.choose
      rw [← hsub_op, ContinuousLinearMap.operatorTrace_sub hd_p hd_n, hp_tr, hn_tr,
        ← mul_sub, ← integral_sub hp_int hn_int]
      congr 2; ext z; simp [sub_mul]
  have hsm := StarModule.complexToReal (E := PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n)
  obtain ⟨hre_mem, him_mem⟩ :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_iff_realPart_and_imaginaryPart T).mp hT
  have hre_sa : IsSelfAdjoint (ℜ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) :=
    (ℜ T).2
  have him_sa : IsSelfAdjoint (ℑ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) :=
    (ℑ T).2
  obtain ⟨hre_int, hre_tr⟩ := hsa_case hre_sa hre_mem
  obtain ⟨him_int, him_tr⟩ := hsa_case him_sa him_mem
  have hsplit : (ℜ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) +
      Complex.I • (ℑ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) = T :=
    realPart_add_I_smul_imaginaryPart T
  refine ⟨?_, ?_⟩
  · rw [← hsplit]
    exact (hre_int.add (him_int.const_mul Complex.I)).congr (ae_of_all _ fun z ↦ by
      dsimp only [w]; simp [add_mul, mul_assoc])
  · have hI_mem : Complex.I • (ℑ T : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (PluriharmonicFock α n) (PluriharmonicFock α n)).finiteSubmodule :=
      Submodule.smul_mem _ _ him_mem
    rw [← hsplit, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hre_mem hI_mem,
      ContinuousLinearMap.operatorTrace_smul, hre_tr, him_tr]
    have hsmul_int : ∫ z, Complex.I * (berezinTransform α n (ℑ T : _) z * (w z : ℂ)) =
        Complex.I * ∫ z, berezinTransform α n (ℑ T : _) z * (w z : ℂ) := integral_const_mul _ _
    calc ((α * Real.pi)⁻¹ ^ n : ℂ) * (∫ z, berezinTransform α n (ℜ T : _) z * (w z : ℂ)) +
          Complex.I * (((α * Real.pi)⁻¹ ^ n : ℂ) *
            (∫ z, berezinTransform α n (ℑ T : _) z * (w z : ℂ)))
        = ((α * Real.pi)⁻¹ ^ n : ℂ) *
            ((∫ z, berezinTransform α n (ℜ T : _) z * (w z : ℂ)) +
              Complex.I * (∫ z, berezinTransform α n (ℑ T : _) z * (w z : ℂ))) := by ring
      _ = ((α * Real.pi)⁻¹ ^ n : ℂ) *
            ((∫ z, berezinTransform α n (ℜ T : _) z * (w z : ℂ)) +
              (∫ z, Complex.I * (berezinTransform α n (ℑ T : _) z * (w z : ℂ)))) := by
            rw [← hsmul_int]
      _ = ((α * Real.pi)⁻¹ ^ n : ℂ) *
            ∫ z, (berezinTransform α n (ℜ T : _) z * (w z : ℂ) +
              Complex.I * (berezinTransform α n (ℑ T : _) z * (w z : ℂ))) := by
            rw [← integral_add hre_int (him_int.const_mul Complex.I)]
      _ = ((α * Real.pi)⁻¹ ^ n : ℂ) * ∫ z,
            berezinTransform α n ((ℜ T : _) + Complex.I • (ℑ T : _)) z *
              (((2 * Real.exp (‖z‖ ^ 2 / α) - 1) * Real.exp (-‖z‖ ^ 2 / α) : ℝ) : ℂ) := by
            congr 2; ext z; dsimp only [w]; simp [add_mul, mul_assoc]

end TraceFormula

end Papers.arxiv_2605_23256
