module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Cieszyński, "Nonexistence of universal Fourier summation formulas for the degree below the
Hölder threshold α=1/3", arXiv:2607.23598 (arXiv:2607.23598v1), https://arxiv.org/abs/2607.23598.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2607.23598/README.md. -/

public import Papers.arxiv_2607_23598.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Measure

/-!
# Fractional Slobodeckij Spaces and Hölder Embedding on the Unit Circle

Formalizes the Gagliardo--Slobodeckij fractional Sobolev seminorm `[f]_{W^{s,p}}`, the circle-valued
fractional Sobolev space `W^{s,p}(S¹; S¹)`, and the continuous embedding
`C^{0,α}(S¹; C) ↪ W^{s,p}(S¹; C)` for `0 < s < α < 1` and `1 < p < ∞` (`\eqref{eq:embedding}` in
Section 2 of Michał Cieszyński, `arXiv:2607.23598v1`).

## Main declarations

* `Papers.«arxiv-2607.23598».slobodeckijEnergy`,
  `Papers.«arxiv-2607.23598».slobodeckijSeminorm`: the Gagliardo--Slobodeckij double-integral
  energy and seminorm `[f]_{W^{s,p}}` on `AddCircle (2 * π)`.
* `Papers.«arxiv-2607.23598».MemCircleWsp`,
  `Papers.«arxiv-2607.23598».CircleWsp`,
  `Papers.«arxiv-2607.23598».CircleWsp.deg`: the circle-valued fractional Sobolev space
  `W^{s,p}(S¹; S¹)` and its Brezis--Nirenberg VMO degree.
* `Papers.«arxiv-2607.23598».slobodeckijKernelConst`,
  `Papers.«arxiv-2607.23598».slobodeckijEnergy_le_mul_nnHolderNorm`,
  `Papers.«arxiv-2607.23598».slobodeckijSeminorm_le_mul_nnHolderNorm`,
  `Papers.«arxiv-2607.23598».memCircleWsp_of_holderSpace`,
  `Papers.«arxiv-2607.23598».circleHolderToCircleWsp`,
  `Papers.«arxiv-2607.23598».deg_circleHolderToCircleWsp`: the continuous embedding
  `C^{0,α}(S¹; C) ↪ W^{s,p}(S¹; C)` (`0 < s < α < 1`, `1 < p < ∞`) and degree compatibility on
  `C^{0,α}(S¹; S¹)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.23598v1`), Section 2
(`[f]_{W^{s,p}}` and `\eqref{eq:embedding}`):
* `[f]_{W^{s,p}}^p := ∫_{S¹} ∫_{S¹} |f(z) - f(w)|^p / d(z, w)^{1 + sp} dμ(z) dμ(w)`:
  `slobodeckijEnergy`, `slobodeckijSeminorm`.
* `C^{0,α}(S¹; C) ↪ W^{s,p}(S¹; C)` (`0 < s < α < 1`, `1 < p < ∞`):
  `slobodeckijEnergy_le_mul_nnHolderNorm`, `slobodeckijSeminorm_le_mul_nnHolderNorm`,
  `memCircleWsp_of_holderSpace`, `circleHolderToCircleWsp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23598

open AddCircle Filter MeasureTheory Metric Set TauCeti.HolderSpace Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Fractional Slobodeckij Energy, Seminorm, and Space `W^{s,p}(S¹; S¹)` -/

/-- Gagliardo--Slobodeckij fractional Sobolev energy
`∫_{S¹} ∫_{S¹} ‖f z - f w‖^p / dist(z, w)^{1 + sp} dμ(z) dμ(w)` on `AddCircle (2 * π)`,
set to `0` on the null diagonal `z = w`. -/
def slobodeckijEnergy (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : ℝ≥0∞ :=
  ∫⁻ z : AddCircle (2 * Real.pi),
    ∫⁻ w : AddCircle (2 * Real.pi),
      if z = w then 0
      else ENNReal.ofReal (‖f z - f w‖ ^ p / dist z w ^ (1 + s * p))
    ∂haarAddCircle
  ∂haarAddCircle

/-- Definitional unfolding of `slobodeckijEnergy`. -/
theorem slobodeckijEnergy_def (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    slobodeckijEnergy s p f =
      ∫⁻ z : AddCircle (2 * Real.pi),
        ∫⁻ w : AddCircle (2 * Real.pi),
          if z = w then 0
          else ENNReal.ofReal (‖f z - f w‖ ^ p / dist z w ^ (1 + s * p))
        ∂haarAddCircle
      ∂haarAddCircle := by rfl

/-- Fractional Sobolev-Slobodeckij seminorm `[f]_{W^{s,p}} = (slobodeckijEnergy s p f)^{1/p}`. -/
def slobodeckijSeminorm (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : ℝ :=
  (slobodeckijEnergy s p f).toReal ^ (1 / p)

/-- Definitional unfolding of `slobodeckijSeminorm`. -/
theorem slobodeckijSeminorm_def (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    slobodeckijSeminorm s p f = (slobodeckijEnergy s p f).toReal ^ (1 / p) := by rfl

/-- Membership predicate for the fractional Sobolev space `W^{s,p}(S¹; ℂ)`. -/
def MemCircleWsp (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) : Prop :=
  AEStronglyMeasurable f haarAddCircle ∧ slobodeckijEnergy s p f < ∞

/-- Definitional unfolding of `MemCircleWsp`. -/
theorem memCircleWsp_def (s p : ℝ) (f : AddCircle (2 * Real.pi) → ℂ) :
    MemCircleWsp s p f =
      (AEStronglyMeasurable f haarAddCircle ∧ slobodeckijEnergy s p f < ∞) := by rfl

/-- The circle-valued fractional Sobolev space `W^{s,p}(S¹; S¹)` of measurable maps
`f : AddCircle (2 * π) → ℂ` with finite `W^{s,p}` energy and `‖f x‖ = 1` everywhere. -/
@[expose] def CircleWsp (s p : ℝ) : Type :=
  {f : AddCircle (2 * Real.pi) → ℂ // MemCircleWsp s p f ∧ ∀ x, ‖f x‖ = 1}

namespace CircleWsp

variable {s p : ℝ}

instance instCoeFun : CoeFun (CircleWsp s p) fun _ ↦ AddCircle (2 * Real.pi) → ℂ :=
  ⟨fun f ↦ f.1⟩

/-- Every `f : CircleWsp s p` takes values of modulus `1` everywhere. -/
theorem norm_apply (f : CircleWsp s p) (x : AddCircle (2 * Real.pi)) : ‖f x‖ = 1 := f.2.2 x

/-- Every `f : CircleWsp s p` is circle-valued almost everywhere. -/
theorem isCircleValuedAE (f : CircleWsp s p) :
    IsCircleValuedAE (2 * Real.pi) (f : AddCircle (2 * Real.pi) → ℂ) :=
  isCircleValuedAE_iff.mpr (ae_of_all _ f.norm_apply)

/-- Brezis--Nirenberg VMO winding degree of `f : CircleWsp s p`. -/
def deg (f : CircleWsp s p) : ℤ :=
  vmoDegree (f : AddCircle (2 * Real.pi) → ℂ)

/-- Definitional unfolding of `CircleWsp.deg`. -/
theorem deg_def (f : CircleWsp s p) :
    f.deg = vmoDegree (f : AddCircle (2 * Real.pi) → ℂ) := by rfl

end CircleWsp

/-! ### 2. Integrability of the Geodesic Radial Kernel and `C^{0,α} ↪ W^{s,p}` Embedding -/

private theorem haarAddCircle_eq_smul_volume_two_pi :
    (haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume := by
  rw [volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
    one_smul]

/-- Radial geodesic kernel integral
`∫_{S¹} dist(z, w)^β dμ(w)` on `AddCircle (2 * π)`, independent of `z : AddCircle (2 * π)`. -/
def radialKernelIntegral (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ u : AddCircle (2 * Real.pi),
    if u = 0 then 0 else ENNReal.ofReal (‖u‖ ^ β)
  ∂haarAddCircle

/-- Definitional unfolding of `radialKernelIntegral`. -/
theorem radialKernelIntegral_def (β : ℝ) :
    radialKernelIntegral β =
      ∫⁻ u : AddCircle (2 * Real.pi),
        if u = 0 then 0 else ENNReal.ofReal (‖u‖ ^ β)
      ∂haarAddCircle := by rfl

private theorem lintegral_dist_rpow_eq_radialKernelIntegral (β : ℝ)
    (z : AddCircle (2 * Real.pi)) :
    (∫⁻ w : AddCircle (2 * Real.pi),
      if z = w then 0 else ENNReal.ofReal (dist z w ^ β) ∂haarAddCircle) =
      radialKernelIntegral β := by
  rw [radialKernelIntegral_def]
  have hshift := lintegral_add_left_eq_self (μ := haarAddCircle)
    (fun u : AddCircle (2 * Real.pi) ↦ if u = 0 then 0 else ENNReal.ofReal (‖u‖ ^ β)) (-z)
  rw [← hshift]
  refine lintegral_congr fun w ↦ ?_
  have hzero : (-z + w = 0) ↔ (z = w) := neg_add_eq_zero
  have hdist : dist z w = ‖-z + w‖ := by
    rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]
  simp only [hzero, hdist]

private theorem volume_restrict_Ioc_eq_Ioo (a b : ℝ) :
    (volume : Measure ℝ).restrict (Set.Ioc a b) = volume.restrict (Set.Ioo a b) := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton b),
    measure_mono_null (fun x hx ↦ False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)) measure_empty⟩
  exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1.1, hlt⟩))

private theorem volume_real_isNegInvariant : (volume : Measure ℝ).IsNegInvariant where
  neg_eq_self := by
    refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
    rw [Measure.neg_apply]
    have hset : -(Set.Ioc a b) = Set.Ico (-b) (-a) := by
      ext x
      simp only [Set.mem_neg, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hset, Real.volume_Ico, Real.volume_Ioc]
    congr 1
    ring

private theorem radialKernelIntegral_lt_top {β : ℝ} (hβ : -1 < β) :
    radialKernelIntegral β < ∞ := by
  rw [radialKernelIntegral_def, haarAddCircle_eq_smul_volume_two_pi, lintegral_smul_measure]
  refine ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ?_
  rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hcongr :
      (∫⁻ t : ℝ in Set.Ioc (-Real.pi) Real.pi,
        if (t : AddCircle (2 * Real.pi)) = 0 then 0
        else ENNReal.ofReal (‖(t : AddCircle (2 * Real.pi))‖ ^ β)) =
      ∫⁻ t : ℝ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (|t| ^ β) := by
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht0 ht
    have htabs : |t| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnorm : ‖(t : AddCircle (2 * Real.pi))‖ = |t| :=
      (norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr htabs
    have hne : (t : AddCircle (2 * Real.pi)) ≠ 0 := by
      intro h0
      have : |t| = 0 := by rw [← hnorm, h0, norm_zero]
      exact ht0 (abs_eq_zero.mp this)
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, hnorm]
  rw [hcongr, ← Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [volume_restrict_Ioc_eq_Ioo]
    have hneg_eq :
        (∫⁻ t : ℝ in Set.Ioo (-Real.pi) 0, ENNReal.ofReal (|t| ^ β)) =
        ∫⁻ t : ℝ in Set.Ioo (-Real.pi) 0, ENNReal.ofReal ((-t) ^ β) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_neg ht.2]
    rw [hneg_eq]
    have hint : IntegrableOn (fun t : ℝ ↦ (-t) ^ β) (Set.Ioo (-Real.pi) 0) volume := by
      have := volume_real_isNegInvariant
      have hset : -Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-Real.pi) 0 := by
        ext x
        simp only [Set.mem_neg, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [← hset]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mpr hβ).comp_neg
    exact hint.lintegral_lt_top
  · rw [volume_restrict_Ioc_eq_Ioo]
    have hpos_eq :
        (∫⁻ t : ℝ in Set.Ioo 0 Real.pi, ENNReal.ofReal (|t| ^ β)) =
        ∫⁻ t : ℝ in Set.Ioo 0 Real.pi, ENNReal.ofReal (t ^ β) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
    rw [hpos_eq]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos).mpr hβ).lintegral_lt_top

private theorem radialKernelIntegral_pos (β : ℝ) : 0 < radialKernelIntegral β := by
  rw [radialKernelIntegral_def, lintegral_pos_iff_support]
  · have hsupp : Function.support
        (fun u : AddCircle (2 * Real.pi) ↦ if u = 0 then 0 else ENNReal.ofReal (‖u‖ ^ β)) =
        ({0} : Set (AddCircle (2 * Real.pi)))ᶜ := by
      ext u
      simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall, mem_compl_iff,
        mem_singleton_iff]
      refine ⟨fun ⟨hu, _⟩ ↦ hu, fun hu ↦ ⟨hu, ?_⟩⟩
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) β)).ne'
    rw [hsupp, measure_compl (measurableSet_singleton 0) (measure_ne_top haarAddCircle _),
      measure_univ, haarAddCircle_singleton, tsub_zero]
    exact zero_lt_one
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.pow_const β))

/-- Radial geodesic kernel constant `C(s, p, α) = ∫_{S¹} dist(0, u)^{(α - s)p - 1} dμ(u)` appearing
in the `C^{0,α}(S¹; C) ↪ W^{s,p}(S¹; C)` embedding (`\eqref{eq:embedding}`). -/
def slobodeckijKernelConst (s p α : ℝ) : ℝ :=
  (radialKernelIntegral ((α - s) * p - 1)).toReal

/-- Definitional unfolding of `slobodeckijKernelConst`. -/
theorem slobodeckijKernelConst_def (s p α : ℝ) :
    slobodeckijKernelConst s p α = (radialKernelIntegral ((α - s) * p - 1)).toReal := by rfl

/-- Nonnegativity of `slobodeckijKernelConst`. -/
theorem slobodeckijKernelConst_nonneg (s p α : ℝ) : 0 ≤ slobodeckijKernelConst s p α :=
  ENNReal.toReal_nonneg

/-- Strict positivity of `slobodeckijKernelConst` for `s < α` and `0 < p`. -/
theorem slobodeckijKernelConst_pos {s p α : ℝ} (hsa : s < α) (hp : 0 < p) :
    0 < slobodeckijKernelConst s p α := by
  have hβ : -1 < (α - s) * p - 1 := by
    have : 0 < (α - s) * p := mul_pos (sub_pos.mpr hsa) hp
    linarith
  exact ENNReal.toReal_pos (radialKernelIntegral_pos _).ne' (radialKernelIntegral_lt_top hβ).ne

/-- **Gagliardo--Slobodeckij energy embedding (`\eqref{eq:embedding}`):** for `0 < s < α < 1`,
`1 < p`, and `f ∈ C^{0,α}(S¹; C)`, `[f]_{W^{s,p}}^p ≤ C(s, p, α) * [f]_{C^{0,α}}^p`. -/
theorem slobodeckijEnergy_le_mul_nnHolderNorm {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
    slobodeckijEnergy s p f ≤
      ENNReal.ofReal (slobodeckijKernelConst s p α *
        (nnHolderNorm α (f : AddCircle (2 * Real.pi) → ℂ) : ℝ) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hβ : -1 < ((α : ℝ) - s) * p - 1 := by
    nlinarith [hs, hsa, hα, hp]
  set C : ℝ := (nnHolderNorm α (f : AddCircle (2 * Real.pi) → ℂ) : ℝ)
  have hC0 : 0 ≤ C := NNReal.coe_nonneg _
  have hpt (z w : AddCircle (2 * Real.pi)) :
      (if z = w then 0
        else ENNReal.ofReal (‖f z - f w‖ ^ p / dist z w ^ (1 + s * p))) ≤
      ENNReal.ofReal (C ^ p) *
        (if z = w then 0
          else ENNReal.ofReal (dist z w ^ (((α : ℝ) - s) * p - 1))) := by
    by_cases hzw : z = w
    · simp [hzw]
    · simp only [hzw, ↓reduceIte]
      have hdpos : 0 < dist z w := dist_pos.mpr hzw
      have hholder : ‖f z - f w‖ ≤ C * dist z w ^ (α : ℝ) := by
        rw [← dist_eq_norm]
        exact f.holderWith.dist_le z w
      have hnum : ‖f z - f w‖ ^ p ≤ C ^ p * dist z w ^ ((α : ℝ) * p) := by
        calc
          ‖f z - f w‖ ^ p ≤ (C * dist z w ^ (α : ℝ)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hholder hp0.le
          _ = C ^ p * (dist z w ^ (α : ℝ)) ^ p :=
            Real.mul_rpow hC0 (Real.rpow_nonneg dist_nonneg _)
          _ = C ^ p * dist z w ^ ((α : ℝ) * p) := by
            rw [← Real.rpow_mul dist_nonneg]
      have hdiv :
          ‖f z - f w‖ ^ p / dist z w ^ (1 + s * p) ≤
            C ^ p * dist z w ^ (((α : ℝ) - s) * p - 1) := by
        calc
          ‖f z - f w‖ ^ p / dist z w ^ (1 + s * p)
              ≤ (C ^ p * dist z w ^ ((α : ℝ) * p)) / dist z w ^ (1 + s * p) := by gcongr
          _ = C ^ p * (dist z w ^ ((α : ℝ) * p) / dist z w ^ (1 + s * p)) :=
            mul_div_assoc _ _ _
          _ = C ^ p * dist z w ^ ((α : ℝ) * p - (1 + s * p)) := by
            rw [← Real.rpow_sub hdpos]
          _ = C ^ p * dist z w ^ (((α : ℝ) - s) * p - 1) := by
            congr 2; ring
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC0 _)]
      exact ENNReal.ofReal_le_ofReal hdiv
  rw [slobodeckijEnergy_def]
  calc
    (∫⁻ z : AddCircle (2 * Real.pi),
        ∫⁻ w : AddCircle (2 * Real.pi),
          if z = w then 0
          else ENNReal.ofReal (‖f z - f w‖ ^ p / dist z w ^ (1 + s * p))
        ∂haarAddCircle ∂haarAddCircle)
        ≤ ∫⁻ z : AddCircle (2 * Real.pi),
            ENNReal.ofReal (C ^ p) * radialKernelIntegral (((α : ℝ) - s) * p - 1)
          ∂haarAddCircle := by
          refine lintegral_mono fun z ↦ ?_
          calc
            (∫⁻ w : AddCircle (2 * Real.pi),
                if z = w then 0
                else ENNReal.ofReal (‖f z - f w‖ ^ p / dist z w ^ (1 + s * p))
              ∂haarAddCircle)
                ≤ ∫⁻ w : AddCircle (2 * Real.pi),
                    ENNReal.ofReal (C ^ p) *
                      (if z = w then 0
                        else ENNReal.ofReal (dist z w ^ (((α : ℝ) - s) * p - 1)))
                  ∂haarAddCircle := lintegral_mono (hpt z)
            _ = ENNReal.ofReal (C ^ p) * radialKernelIntegral (((α : ℝ) - s) * p - 1) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_dist_rpow_eq_radialKernelIntegral]
    _ = ENNReal.ofReal (C ^ p) * radialKernelIntegral (((α : ℝ) - s) * p - 1) := by
          rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (slobodeckijKernelConst s p α * C ^ p) := by
          rw [← ENNReal.ofReal_toReal (radialKernelIntegral_lt_top hβ).ne,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hC0 _), mul_comm,
            ← slobodeckijKernelConst_def]

/-- **Gagliardo--Slobodeckij seminorm embedding (`\eqref{eq:embedding}`):** for `0 < s < α < 1`,
`1 < p`, and `f ∈ C^{0,α}(S¹; C)`, `[f]_{W^{s,p}} ≤ C(s, p, α)^{1/p} * [f]_{C^{0,α}}`. -/
theorem slobodeckijSeminorm_le_mul_nnHolderNorm {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
    slobodeckijSeminorm s p f ≤
      slobodeckijKernelConst s p α ^ (1 / p) *
        (nnHolderNorm α (f : AddCircle (2 * Real.pi) → ℂ) : ℝ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set C : ℝ := (nnHolderNorm α (f : AddCircle (2 * Real.pi) → ℂ) : ℝ)
  have hC0 : 0 ≤ C := NNReal.coe_nonneg _
  have henergy := slobodeckijEnergy_le_mul_nnHolderNorm hs hsa hα hp f
  have hreal : (slobodeckijEnergy s p f).toReal ≤ slobodeckijKernelConst s p α * C ^ p := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top henergy
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg (slobodeckijKernelConst_nonneg s p α) (Real.rpow_nonneg hC0 _))] at hle
  rw [slobodeckijSeminorm_def]
  calc
    (slobodeckijEnergy s p f).toReal ^ (1 / p)
        ≤ (slobodeckijKernelConst s p α * C ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (one_div_nonneg.mpr hp0.le)
    _ = slobodeckijKernelConst s p α ^ (1 / p) * (C ^ p) ^ (1 / p) :=
          Real.mul_rpow (slobodeckijKernelConst_nonneg s p α) (Real.rpow_nonneg hC0 _)
    _ = slobodeckijKernelConst s p α ^ (1 / p) * C := by
          rw [← Real.rpow_mul hC0, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Every `α`-Hölder complex function on `AddCircle (2 * π)` belongs to `W^{s,p}(S¹; C)` for
`0 < s < α < 1` and `1 < p`. -/
theorem memCircleWsp_of_holderSpace {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
    MemCircleWsp s p f :=
  ⟨f.continuous.aestronglyMeasurable,
    (slobodeckijEnergy_le_mul_nnHolderNorm hs hsa hα hp f).trans_lt ENNReal.ofReal_lt_top⟩

/-- Canonical continuous embedding `C^{0,α}(S¹; S¹) → W^{s,p}(S¹; S¹)` for `0 < s < α < 1` and
`1 < p`. -/
def circleHolderToCircleWsp {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : CircleHolder α) : CircleWsp s p :=
  ⟨f, memCircleWsp_of_holderSpace hs hsa hα hp f.toHolder, f.norm_apply⟩

/-- Definitional unfolding of `circleHolderToCircleWsp`. -/
theorem circleHolderToCircleWsp_def {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : CircleHolder α) :
    circleHolderToCircleWsp hs hsa hα hp f =
      ⟨f, memCircleWsp_of_holderSpace hs hsa hα hp f.toHolder, f.norm_apply⟩ := by rfl

@[simp, grind =]
theorem coe_circleHolderToCircleWsp {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : CircleHolder α) :
    ((circleHolderToCircleWsp hs hsa hα hp f : CircleWsp s p) : AddCircle (2 * Real.pi) → ℂ) =
      (f : AddCircle (2 * Real.pi) → ℂ) := by
  rw [circleHolderToCircleWsp_def]

/-- The embedding `C^{0,α}(S¹; S¹) → W^{s,p}(S¹; S¹)` preserves the winding degree. -/
theorem deg_circleHolderToCircleWsp {s p : ℝ} {α : ℝ≥0}
    (hs : 0 < s) (hsa : s < (α : ℝ)) (hα : (α : ℝ) < 1) (hp : 1 < p)
    (f : CircleHolder α) :
    (circleHolderToCircleWsp hs hsa hα hp f).deg = f.deg := by
  rw [CircleWsp.deg_def, coe_circleHolderToCircleWsp, CircleHolder.deg_eq_vmoDegree]

end Papers.arxiv_2607_23598

end
