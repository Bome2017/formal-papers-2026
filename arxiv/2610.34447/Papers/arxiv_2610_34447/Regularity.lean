module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Auxiliary
public import Papers.arxiv_2610_34447.Defs
public import Papers.arxiv_2610_34447.EulerLagrange

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Interior and Boundary Regularity of Minimizers (`arXiv:2610.34447`, §3.1)

This module formalizes the reflection/symmetrization variation infrastructure, weighted
Du Bois–Reymond lemma, interior smoothness, graphical elastica equation, and boundary regularity
of minimizers from Section 3.1 of Marius Müller, *An Alt-Caffarelli problem for elastic graphs*
(`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.reflectW22`, `Papers.arxiv_2610_34447.symmetrizeW22`,
  `Papers.arxiv_2610_34447.ofContDiff`: reflection, symmetrization, and `C²`-to-`W^{2,2}(0, 1)`
  constructors with invariance of `Dℬ(u)` for symmetric graphs.
* `Papers.arxiv_2610_34447.bendingDeriv_eq_zero_of_support_subset_nonzero`: vanishing of the
  first variation `Dℬ(u)(φ) = 0` for perturbations supported away from `{u = 0}`.
* `Papers.arxiv_2610_34447.exists_w22_weighted_primitive` and
  `Papers.arxiv_2610_34447.exists_ae_eq_add_mul_integral_weight`: weighted-primitive test
  variations and weighted Du Bois–Reymond lemma.
* `Papers.arxiv_2610_34447.vuWithin`,
  `Papers.arxiv_2610_34447.deriv2Lp_ae_eq_derivWithin_of_ne_zero`, and
  `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_of_ne_zero`: `C^∞([a, b])` regularity
  and the graphical elastica equation `(v_u' / (1 + u'^2)^(5/4))' = 0` on non-vanishing intervals
  (Proposition 3.2, ).
* `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_on_nonzero`: `C^∞` regularity and the
  graphical elastica equation on `{x ∈ (0, 1) : u(x) ≠ 0}` (Remark 3.3,
  ).
* `Papers.arxiv_2610_34447.exists_delta_smooth_and_deriv2_boundary_eq_zero`: existence of
  `δ ∈ (0, 1 / 2)` with `u ∈ C^∞([0, δ] ∪ [1 - δ, 1])`, `u > 0` near endpoints, and natural
  boundary conditions `u''(0) = u''(1) = 0` (Lemma 3.4, ).

## Main declarations

* `Papers.arxiv_2610_34447.reflectW22`, `Papers.arxiv_2610_34447.symmetrizeW22`,
  `Papers.arxiv_2610_34447.ofContDiff`
* `Papers.arxiv_2610_34447.bendingDeriv_eq_zero_of_support_subset_nonzero`
* `Papers.arxiv_2610_34447.exists_w22_weighted_primitive`
* `Papers.arxiv_2610_34447.exists_ae_eq_add_mul_integral_weight`
* `Papers.arxiv_2610_34447.vuWithin`,
  `Papers.arxiv_2610_34447.deriv2Lp_ae_eq_derivWithin_of_ne_zero`,
  `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_of_ne_zero`
* `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_on_nonzero`
* `Papers.arxiv_2610_34447.exists_delta_smooth_and_deriv2_boundary_eq_zero`

## Source correspondence

* `AltCaffarelliElastica.tex`, §3.1 (lines 548–589):
  * Proposition 3.2:
    `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_of_ne_zero`,
    `Papers.arxiv_2610_34447.deriv2Lp_ae_eq_derivWithin_of_ne_zero`.
  * Remark 3.3:
    `Papers.arxiv_2610_34447.contDiffOn_and_elastica_eq_on_nonzero`.
  * Lemma 3.4:
    `Papers.arxiv_2610_34447.exists_delta_smooth_and_deriv2_boundary_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2610_34447

private lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma projIcc_one_sub (x : ℝ) :
    (projIcc (0 : ℝ) 1 zero_le_one (1 - x) : ℝ) = 1 - (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := by
  simp only [coe_projIcc]
  rcases le_total x 0 with hx0 | hx0
  · rw [min_eq_right (by linarith : x ≤ 1), max_eq_left hx0,
      min_eq_left (by linarith : (1 : ℝ) ≤ 1 - x), max_eq_right zero_le_one]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_right hx1, max_eq_right hx0,
        min_eq_right (by linarith : 1 - x ≤ 1), max_eq_right (by linarith : 0 ≤ 1 - x)]
    · rw [min_eq_left hx1, max_eq_right zero_le_one,
        min_eq_right (by linarith : 1 - x ≤ 1), max_eq_left (by linarith : 1 - x ≤ 0)]
      ring

/-! ### Part 1: Reflection, symmetrization, and smooth-to-`W^{2,2}` constructors -/

private theorem exists_reflectW22_aux (φ : W22Unit) :
    ∃ ψ : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun ψ x = valFun φ (1 - x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun ψ x = -derivFun φ (1 - x)) ∧
      (deriv2Lp ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ deriv2Lp φ (1 - x) := by
  have hmem : MemLp (fun x ↦ deriv2Lp φ (1 - x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hind : MemLp ((Ioo (0 : ℝ) 1).indicator (deriv2Lp φ)) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (memLp_deriv2Lp φ)
    have hcomp : MemLp (fun x ↦ (Ioo (0 : ℝ) 1).indicator (deriv2Lp φ) (1 - x)) 2 volume :=
      hind.comp_measurePreserving (Measure.measurePreserving_sub_left volume (1 : ℝ))
    refine (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).1 ?_
    refine hcomp.ae_eq (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [hx, h1x]
    · have h1x : 1 - x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hx, h1x]
  refine exists_w22_of_ftc_memLp
    ((continuous_valFun φ).comp (continuous_const.sub continuous_id)).continuousOn
    ((continuous_derivFun φ).comp (continuous_const.sub continuous_id)).neg.continuousOn
    (fun x hx ↦ ?_) hmem (fun s hs t ht ↦ ?_)
  · have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd := (hasDerivAt_valFun φ h1x).comp x ((hasDerivAt_id x).const_sub 1)
    exact hd.congr_deriv (by ring)
  · have h1s : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [intervalIntegral.integral_comp_sub_left (deriv2Lp φ) (1 : ℝ) (a := s) (b := t),
      integral_deriv2Lp_eq_derivFun_sub φ h1t h1s]
    ring

/-- Spatial reflection `x ↦ φ(1 - x)` on `W^{2,2}(0, 1)`. -/
def reflectW22 (φ : W22Unit) : W22Unit :=
  (exists_reflectW22_aux φ).choose

/-- Value representative of `reflectW22 φ` on `ℝ`. -/
@[simp]
theorem valFun_reflectW22 (φ : W22Unit) (x : ℝ) :
    valFun (reflectW22 φ) x = valFun φ (1 - x) := by
  have hx := (projIcc (0 : ℝ) 1 zero_le_one x).2
  have h := (exists_reflectW22_aux φ).choose_spec.1 (projIcc 0 1 zero_le_one x) hx
  change valFun (reflectW22 φ) (projIcc 0 1 zero_le_one x) =
    valFun φ (1 - (projIcc 0 1 zero_le_one x : ℝ)) at h
  rw [valFun_of_mem_Icc (reflectW22 φ) hx, ← valFun_def, ← projIcc_one_sub x,
    valFun_of_mem_Icc φ (projIcc (0 : ℝ) 1 zero_le_one (1 - x)).2, Subtype.coe_eta,
    ← valFun_def] at h
  exact h

/-- First-derivative representative of `reflectW22 φ` on `ℝ`. -/
@[simp]
theorem derivFun_reflectW22 (φ : W22Unit) (x : ℝ) :
    derivFun (reflectW22 φ) x = -derivFun φ (1 - x) := by
  have hx := (projIcc (0 : ℝ) 1 zero_le_one x).2
  have h := (exists_reflectW22_aux φ).choose_spec.2.1 (projIcc 0 1 zero_le_one x) hx
  change derivFun (reflectW22 φ) (projIcc 0 1 zero_le_one x) =
    -derivFun φ (1 - (projIcc 0 1 zero_le_one x : ℝ)) at h
  rw [derivFun_of_mem_Icc (reflectW22 φ) hx, ← derivFun_def, ← projIcc_one_sub x,
    derivFun_of_mem_Icc φ (projIcc (0 : ℝ) 1 zero_le_one (1 - x)).2, Subtype.coe_eta,
    ← derivFun_def] at h
  exact h

/-- Weak second derivative of `reflectW22 φ` a.e. on `(0, 1)`. -/
theorem deriv2Lp_reflectW22_ae (φ : W22Unit) :
    (deriv2Lp (reflectW22 φ) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ deriv2Lp φ (1 - x) :=
  (exists_reflectW22_aux φ).choose_spec.2.2

/-- Reflection is an involution on `W^{2,2}(0, 1)`. -/
@[simp]
theorem reflectW22_reflectW22 (φ : W22Unit) : reflectW22 (reflectW22 φ) = φ := by
  apply ext_valFun
  intro x _
  simp [sub_sub_cancel]

/-- Symmetrization `φ̃ = (1 / 2) • (φ + φ(1 - ·))` on `W^{2,2}(0, 1)`. -/
def symmetrizeW22 (φ : W22Unit) : W22Unit :=
  (1 / 2 : ℝ) • (φ + reflectW22 φ)

/-- Definitional formula for `Papers.arxiv_2610_34447.symmetrizeW22`. -/
theorem symmetrizeW22_def (φ : W22Unit) :
    symmetrizeW22 φ = (1 / 2 : ℝ) • (φ + reflectW22 φ) := by rfl

/-- Value representative of `symmetrizeW22 φ`. -/
@[simp]
theorem valFun_symmetrizeW22 (φ : W22Unit) (x : ℝ) :
    valFun (symmetrizeW22 φ) x = (valFun φ x + valFun φ (1 - x)) / 2 := by
  rw [symmetrizeW22_def, valFun_smul, valFun_add, valFun_reflectW22]
  ring

/-- First-derivative representative of `symmetrizeW22 φ`. -/
@[simp]
theorem derivFun_symmetrizeW22 (φ : W22Unit) (x : ℝ) :
    derivFun (symmetrizeW22 φ) x = (derivFun φ x - derivFun φ (1 - x)) / 2 := by
  rw [symmetrizeW22_def, derivFun_smul, derivFun_add, derivFun_reflectW22]
  ring

/-- `symmetrizeW22 φ` is reflection-symmetric for every `φ ∈ W^{2,2}(0, 1)`. -/
theorem isSymmetricGraph_symmetrizeW22 (φ : W22Unit) : IsSymmetricGraph (symmetrizeW22 φ) := by
  intro x _
  rw [valFun_symmetrizeW22, valFun_symmetrizeW22, sub_sub_cancel]
  ring

/-- Reflection invariance `Dℬ(u)(φ(1 - ·)) = Dℬ(u)(φ)` for symmetric `u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.bendingDeriv_reflect {u : W22Unit} (hsym : IsSymmetricGraph u)
    (φ : W22Unit) :
    bendingDeriv u (reflectW22 φ) = bendingDeriv u φ := by
  let F : ℝ → ℝ := fun x ↦
    2 * deriv2Lp u x * deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) -
      5 * deriv2Lp u x ^ 2 * derivFun u x * derivFun φ x /
        (1 + derivFun u x ^ 2) ^ (7 / 2 : ℝ)
  have hcongr : bendingDeriv u (reflectW22 φ) = ∫ x in Ioo (0 : ℝ) 1, F (1 - x) := by
    rw [bendingDeriv_def]
    refine integral_congr_ae ?_
    filter_upwards [deriv2Lp_reflectW22_ae φ, hsym.deriv2Lp_comp_one_sub_ae,
      ae_restrict_mem measurableSet_Ioo] with x hφx hux hxI
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
    have hu' : derivFun u x = -derivFun u (1 - x) := by
      have h1 := hsym.derivFun_one_sub hxIcc
      linarith
    dsimp only [F]
    rw [hφx, ← hux, derivFun_reflectW22, hu', neg_sq]
    ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left F (1 : ℝ), sub_zero, sub_self,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, bendingDeriv_def]

/-- Symmetrization invariance `Dℬ(u)(φ̃) = Dℬ(u)(φ)` for symmetric `u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.bendingDeriv_symmetrize {u : W22Unit} (hsym : IsSymmetricGraph u)
    (φ : W22Unit) :
    bendingDeriv u (symmetrizeW22 φ) = bendingDeriv u φ := by
  rw [symmetrizeW22_def, ← bendingDerivL_apply, map_smul, map_add,
    bendingDerivL_apply, bendingDerivL_apply, hsym.bendingDeriv_reflect φ, smul_eq_mul]
  ring

private theorem exists_ofContDiff_aux {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    ∃ φ : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun φ x = η x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun φ x = deriv η x) ∧
      (deriv2Lp φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv (deriv η) := by
  have hη1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp hη).2.2
  have hη2_cont : Continuous (deriv (deriv η)) := hη1.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv η)) hη2_cont.continuousOn
  refine exists_w22_of_ftc hη.continuous.continuousOn hη1.continuous.continuousOn
    (fun x _ ↦ (hη.differentiable (by norm_num) x).hasDerivAt)
    hη2_cont.aestronglyMeasurable
    ⟨C, fun x hx ↦ hC x (Ioo_subset_Icc_self hx)⟩
    (fun s _ t _ ↦ ?_)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hη1.differentiable one_ne_zero x).hasDerivAt)
    (hη2_cont.intervalIntegrable s t)).symm

/-- Canonical embedding of a `C²(ℝ)` function into `W^{2,2}(0, 1)`. -/
def ofContDiff {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) : W22Unit :=
  (exists_ofContDiff_aux hη).choose

/-- Value representative of `ofContDiff hη` on `[0, 1]`. -/
theorem valFun_ofContDiff {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    valFun (ofContDiff hη) x = η x :=
  (exists_ofContDiff_aux hη).choose_spec.1 x hx

/-- First-derivative representative of `ofContDiff hη` on `[0, 1]`. -/
theorem derivFun_ofContDiff {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivFun (ofContDiff hη) x = deriv η x :=
  (exists_ofContDiff_aux hη).choose_spec.2.1 x hx

/-- Weak second derivative of `ofContDiff hη` a.e. on `(0, 1)`. -/
theorem deriv2Lp_ofContDiff_ae {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) :
    (deriv2Lp (ofContDiff hη) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv (deriv η) :=
  (exists_ofContDiff_aux hη).choose_spec.2.2

/-! ### Part 2: Zero-set-preserving perturbations and weighted Du Bois–Reymond lemma -/

/-- **Zero-set-preserving first-variation lemma.**
If `u` minimizes `ℰ_θ` in `𝒜_sym(h)` and `φ ∈ W^{2,2}(0, 1)` vanishes at `0` and `1` with `|u|`
bounded below by `δ > 0` on `{φ ≠ 0} ∩ [0, 1]`, then `Dℬ(u)(φ) = 0`. -/
theorem bendingDeriv_eq_zero_of_support_subset_nonzero {θ h : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) {φ : W22Unit}
    (hφ0 : valFun φ 0 = 0) (hφ1 : valFun φ 1 = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsupp : ∀ x ∈ Icc (0 : ℝ) 1, valFun φ x ≠ 0 → δ ≤ |valFun u x|) :
    bendingDeriv u φ = 0 := by
  obtain ⟨hu_adm, hu_min⟩ := hmin
  obtain ⟨hsym, hu0, hu1⟩ := hu_adm
  let ψ : W22Unit := symmetrizeW22 φ
  have hψ_sym : IsSymmetricGraph ψ := isSymmetricGraph_symmetrizeW22 φ
  have hψ0 : valFun ψ 0 = 0 := by
    rw [valFun_symmetrizeW22, sub_zero, hφ0, hφ1]; norm_num
  have hψ1 : valFun ψ 1 = 0 := by
    rw [valFun_symmetrizeW22, sub_self, hφ0, hφ1]; norm_num
  have hψ_supp : ∀ x ∈ Icc (0 : ℝ) 1, valFun ψ x ≠ 0 → δ ≤ |valFun u x| := by
    intro x hx hne
    rw [valFun_symmetrizeW22] at hne
    by_cases h1 : valFun φ x = 0
    · have h2 : valFun φ (1 - x) ≠ 0 := by
        intro h2
        exact hne (by rw [h1, h2]; ring)
      have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [← hsym x hx]
      exact hsupp (1 - x) h1x h2
    · exact hsupp x hx h1
  have hadm : ∀ t : ℝ, u + t • ψ ∈ admissibleSym h := fun t ↦ by
    refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
    · rw [valFun_add, valFun_smul, valFun_add, valFun_smul, hsym x hx, hψ_sym x hx]
    · rw [valFun_add, valFun_smul, hu0, hψ0, mul_zero, add_zero]
    · rw [valFun_add, valFun_smul, hu1, hψ1, mul_zero, add_zero]
  let ε : ℝ := δ / (‖valRep ψ‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hpos_eq : ∀ t : ℝ, |t| < ε → posMeasure (u + t • ψ) = posMeasure u := by
    intro t ht
    rw [posMeasure_def, posMeasure_def]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hxI ↦ ?_
    rw [valFun_add, valFun_smul]
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxI
    by_cases hψx : valFun ψ x = 0
    · simp [hψx]
    · have hux : δ ≤ |valFun u x| := hψ_supp x hxIcc hψx
      have hψ_le : |valFun ψ x| ≤ ‖valRep ψ‖ := by
        rw [valFun_of_mem_Icc ψ hxIcc, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (valRep ψ) ⟨x, hxIcc⟩
      have hpert : |t * valFun ψ x| < |valFun u x| := by
        rw [abs_mul]
        calc
          |t| * |valFun ψ x| ≤ |t| * (‖valRep ψ‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          _ < ε * (‖valRep ψ‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
          _ = δ := div_mul_cancel₀ δ (by positivity)
          _ ≤ |valFun u x| := hux
      rw [abs_lt] at hpert
      constructor <;> intro hpos
      · by_contra hle
        push Not at hle
        rw [abs_of_nonpos hle] at hpert
        linarith
      · rw [abs_of_pos hpos] at hpert
        linarith
  have hlocmin : IsLocalMin (fun t : ℝ ↦ bendingEnergy (u + t • ψ)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), bendingEnergy (u + (0 : ℝ) • ψ) ≤ bendingEnergy (u + t • ψ)
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with t ht
    have hle : altCaffarelliEnergy θ u ≤ altCaffarelliEnergy θ (u + t • ψ) :=
      hu_min (hadm t)
    have hpos : posMeasure (u + t • ψ) = posMeasure u :=
      hpos_eq t (abs_lt.2 ht)
    simp only [altCaffarelliEnergy_def, hpos, zero_smul, add_zero] at hle ⊢
    linarith
  have hd0 : bendingDeriv u ψ = 0 :=
    hlocmin.hasDerivAt_eq_zero (hasDerivAt_bendingEnergy_add_smul u ψ)
  rw [← hsym.bendingDeriv_symmetrize φ]
  exact hd0

/-- **Weighted-primitive variation lemma.**
Given `u ∈ W^{2,2}(0, 1)`, `[a, b] ⊆ [0, 1]`, and `ψ ∈ C_0^∞(a, b)` orthogonal to
`w(x) = (1 + u'(x)^2)^(5/4)`, the primitive `φ(x) = ∫_0^x ψ(t) w(t) dt` defines an element of
`W^{2,2}(0, 1)` supported compactly inside `(a, b)` with
`Dℬ(u)(φ) = 2 ∫_{(a, b)} v_u(x) ψ'(x) dx`. -/
theorem exists_w22_weighted_primitive {u : W22Unit} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ioo a b)
    (hψ_int : ∫ x in Ioo a b, ψ x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = 0) :
    ∃ φ : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1,
        valFun φ x = ∫ t in (0 : ℝ)..x, ψ t * (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        derivFun φ x = ψ x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) ∧
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧
        ∀ x ∈ Icc (0 : ℝ) 1, x ∉ K → valFun φ x = 0) ∧
      (valFun φ 0 = 0 ∧ valFun φ 1 = 0) ∧
      bendingDeriv u φ = 2 * ∫ x in Ioo a b, vuFun u x * deriv ψ x := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let w' : ℝ → ℝ := fun x ↦
    (5 / 2 : ℝ) * derivFun u x * deriv2Lp u x * (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ)
  let φFun : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, ψ t * w t
  let φ' : ℝ → ℝ := fun x ↦ ψ x * w x
  let φ'' : ℝ → ℝ := fun x ↦ deriv ψ x * w x + ψ x * w' x
  have hw_cont : Continuous w :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos _).ne'
  have hφ'_cont : Continuous φ' := hψ.continuous.mul hw_cont
  have hφFun_deriv : ∀ x : ℝ, HasDerivAt φFun (φ' x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hφ'_cont.intervalIntegrable 0 x)
      (hφ'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ'_cont.continuousAt
  have hφFun_cont : Continuous φFun :=
    continuous_iff_continuousAt.2 fun x ↦ (hφFun_deriv x).continuousAt
  have hu'_line : TauCeti.HasWeakLineDerivOn volume omega01 (derivFun u) (deriv2Lp u) 1 := by
    have h1 := TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u
    refine (h1.congr_ae ?_).congr_ae_deriv (deriv2Lp_ae_eq_iteratedGradient u).symm
    exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one u
  have hu'_ac : AbsolutelyContinuousOnInterval (derivFun u) 0 1 :=
    hu'_line.absolutelyContinuousOnInterval (integrable_deriv2Lp u)
      (continuous_derivFun u).continuousOn EventuallyEq.rfl zero_le_one
  have hu'_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt (derivFun u) (deriv2Lp u t) t :=
    hu'_line.ae_hasDerivAt (continuous_derivFun u).continuousOn EventuallyEq.rfl zero_le_one
  let F : ℝ → ℝ := fun s ↦ (1 + s ^ 2) ^ (5 / 4 : ℝ)
  have hF_c1 : ContDiff ℝ 1 F :=
    (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun s ↦ (one_add_sq_pos s).ne'
  have hF_deriv : ∀ s : ℝ, HasDerivAt F ((5 / 2 : ℝ) * s * (1 + s ^ 2) ^ (1 / 4 : ℝ)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add 1
    have h2 := h1.rpow_const (p := (5 / 4 : ℝ)) (Or.inl (one_add_sq_pos s).ne')
    refine h2.congr_deriv ?_
    rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]
    ring
  have hw_ac : AbsolutelyContinuousOnInterval w 0 1 :=
    hu'_ac.comp_of_contDiffAt fun s _ ↦ hF_c1.contDiffAt
  have hw_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt w (w' t) t := by
    filter_upwards [hu'_ae] with t ht htI
    have hcomp := (hF_deriv (derivFun u t)).comp t (ht htI)
    exact hcomp.congr_deriv (by dsimp only [w']; ring)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 := by
    have hψ0 : ψ 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun h0 ↦ by linarith [(hψ_supp h0).1, ha]
    have h1 : AbsolutelyContinuousOnInterval (fun t ↦ ∫ r in (0 : ℝ)..t, deriv ψ r) 0 1 :=
      ((hψ.continuous_deriv (by simp)).intervalIntegrable 0 1
        ).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    have h2 : (fun t ↦ ∫ r in (0 : ℝ)..t, deriv ψ r) = ψ := by
      funext t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hψ.differentiable (by simp) x).hasDerivAt)
        ((hψ.continuous_deriv (by simp)).intervalIntegrable 0 t), hψ0, sub_zero]
    rwa [h2] at h1
  have hφ'_ac : AbsolutelyContinuousOnInterval φ' 0 1 := hψ_ac.mul hw_ac
  have hφ'_ae : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt φ' (φ'' t) t := by
    filter_upwards [hw_ae] with t ht htI
    exact ((hψ.differentiable (by simp) t).hasDerivAt).mul (ht htI)
  have hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      φ' t - φ' s = ∫ r in s..t, φ'' r := by
    intro s hs t ht
    have hsub_cc : uIcc s t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc hs ht
    have hsub_oc : uIoc s t ⊆ uIoc (0 : ℝ) 1 := by
      intro r hr
      have hrcc : r ∈ Icc (0 : ℝ) 1 := by
        simpa [uIcc_of_le zero_le_one] using hsub_cc (uIoc_subset_uIcc hr)
      rw [uIoc_of_le zero_le_one]
      have hne0 : r ≠ 0 := by
        rcases le_total s t with hst | hst
        · rw [uIoc_of_le hst] at hr; linarith [hs.1, hr.1]
        · rw [uIoc_of_ge hst] at hr; linarith [ht.1, hr.1]
      exact ⟨lt_of_le_of_ne hrcc.1 hne0.symm, hrcc.2⟩
    refine ((hφ'_ac.mono hsub_cc).integral_eq_sub_of_ae_hasDerivAt ?_).symm
    filter_upwards [hφ'_ae] with r hr hrm
    exact hr (hsub_oc hrm)
  have hφ''_memLp : MemLp φ'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h1 : MemLp (fun x ↦ deriv ψ x * w x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
      have h1_cont : Continuous (fun x ↦ deriv ψ x * w x) :=
        (hψ.continuous_deriv (by simp)).mul hw_cont
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h1_cont.continuousOn
      exact MemLp.of_bound h1_cont.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun x hx ↦ hC x (Ioo_subset_Icc_self hx)))
    have h2 : MemLp (fun x ↦ ψ x * w' x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      let g : ℝ → ℝ := fun x ↦
        (5 / 2 : ℝ) * ψ x * derivFun u x * (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ)
      have hg_cont : Continuous g :=
        ((continuous_const.mul hψ.continuous).mul (continuous_derivFun u)).mul
          ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
            Or.inl (one_add_sq_pos _).ne')
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      have hC_nn : 0 ≤ max C 0 := le_max_right C 0
      refine ((memLp_deriv2Lp u).const_mul (max C 0)).mono ?_ ?_
      · exact (hg_cont.aestronglyMeasurable.mul (memLp_deriv2Lp u).aestronglyMeasurable).congr
          (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply, g, w']; ring)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have heq : ψ x * w' x = g x * deriv2Lp u x := by dsimp only [g, w']; ring
        have hCx : ‖g x‖ ≤ max C 0 := (hC x (Ioo_subset_Icc_self hx)).trans (le_max_left C 0)
        calc
          ‖ψ x * w' x‖ = ‖g x * deriv2Lp u x‖ := by rw [heq]
          _ = ‖g x‖ * ‖deriv2Lp u x‖ := norm_mul _ _
          _ ≤ max C 0 * ‖deriv2Lp u x‖ := mul_le_mul_of_nonneg_right hCx (norm_nonneg _)
          _ = ‖max C 0 * deriv2Lp u x‖ := by rw [norm_mul, Real.norm_of_nonneg hC_nn]
    exact h1.add h2
  obtain ⟨φ, hφ_val, hφ_deriv, hφ_d2⟩ := exists_w22_of_ftc_memLp
    hφFun_cont.continuousOn hφ'_cont.continuousOn (fun x _ ↦ hφFun_deriv x) hφ''_memLp hftc2
  have hK : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧
      ∀ x ∈ Icc (0 : ℝ) 1, x ∉ K → valFun φ x = 0 := by
    by_cases hne : (tsupport ψ).Nonempty
    · obtain ⟨c, hc_mem, hc_min⟩ := hψ_cpt.exists_isMinOn hne continuousOn_id
      obtain ⟨d, hd_mem, hd_max⟩ := hψ_cpt.exists_isMaxOn hne continuousOn_id
      have hc_ab : c ∈ Ioo a b := hψ_supp hc_mem
      have hd_ab : d ∈ Ioo a b := hψ_supp hd_mem
      have hcd : c ≤ d := hc_min hd_mem
      refine ⟨Icc c d, isCompact_Icc, fun t ht ↦ ⟨lt_of_lt_of_le hc_ab.1 ht.1,
        lt_of_le_of_lt ht.2 hd_ab.2⟩, fun x hx hxK ↦ ?_⟩
      rw [hφ_val x hx]
      dsimp only [φFun]
      have hsupp_cd : tsupport ψ ⊆ Icc c d := fun t ht ↦ ⟨hc_min ht, hd_max ht⟩
      have hψ_zero : ∀ t, t ∉ Icc c d → ψ t = 0 := fun t ht ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hsupp_cd hmem)
      rw [mem_Icc, not_and_or, not_le, not_le] at hxK
      rcases hxK with hxc | hdx
      · refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le hx.1] at ht
        have hnot : t ∉ Icc c d := fun h ↦ by linarith [ht.2, h.1]
        simp [hψ_zero t hnot]
      · rw [intervalIntegral.integral_of_le hx.1,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        have hind_eq : (Ioc (0 : ℝ) x).indicator (fun t ↦ ψ t * w t) =
            (Ioo a b).indicator (fun t ↦ ψ t * w t) := by
          funext t
          by_cases ht : t ∈ Icc c d
          · have h1 : t ∈ Ioc (0 : ℝ) x := ⟨by linarith [ha, hc_ab.1, ht.1], by linarith [ht.2]⟩
            have h2 : t ∈ Ioo a b := ⟨by linarith [hc_ab.1, ht.1], by linarith [hd_ab.2, ht.2]⟩
            simp [h1, h2]
          · simp only [Set.indicator, hψ_zero t ht, zero_mul, ite_self]
        rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Ioo]
        exact hψ_int
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨∅, isCompact_empty, empty_subset _, fun x hx _ ↦ ?_⟩
      rw [hφ_val x hx]
      dsimp only [φFun]
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t _ ↦ ?_).trans
        intervalIntegral.integral_zero
      have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty t)
      simp [h0]
  obtain ⟨K, hK_cpt, hK_sub, hK_zero⟩ := hK
  have hφ0 : valFun φ 0 = 0 := by
    rw [hφ_val 0 (left_mem_Icc.2 zero_le_one)]
    simp [φFun]
  have hφ1 : valFun φ 1 = 0 := by
    refine hK_zero 1 (right_mem_Icc.2 zero_le_one) fun h1K ↦ ?_
    have h1ab : (1 : ℝ) ∈ Ioo a b := hK_sub h1K
    linarith [h1ab.2, hb]
  have hDB : bendingDeriv u φ = 2 * ∫ x in Ioo a b, vuFun u x * deriv ψ x := by
    rw [bendingDeriv_eq_two_mul_integral_vuFun u φ]
    congr 1
    have h1 : ∫ x in Ioo (0 : ℝ) 1,
        vuFun u x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
          (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
            (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) =
        ∫ x in Ioo (0 : ℝ) 1, vuFun u x * deriv ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_d2, ae_restrict_mem measurableSet_Ioo] with x hxd2 hxI
      have hpos : 0 < 1 + derivFun u x ^ 2 := one_add_sq_pos _
      have hr5 : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) =
          (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ) * (1 + derivFun u x ^ 2) := by
        conv_lhs => rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have hr9 : (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) =
          (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) := by
        conv_lhs => rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num]
        rw [Real.rpow_add hpos, Real.rpow_one]
      have hne5 : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      have hne9 : (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      rw [hxd2, hφ_deriv x (Ioo_subset_Icc_self hxI)]
      dsimp only [φ'', φ', w, w']
      congr 1
      field_simp [hne5, hne9]
      rw [hr9, hr5]
      ring
    rw [h1, ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    funext x
    by_cases hx : x ∈ Ioo a b
    · have hx01 : x ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb hx
      simp [hx, hx01]
    · have hd0 : deriv ψ x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact hx (hψ_supp (tsupport_deriv_subset hmem))
      simp [hx, hd0]
  exact ⟨φ, hφ_val, hφ_deriv, ⟨K, hK_cpt, hK_sub, hK_zero⟩, ⟨hφ0, hφ1⟩, hDB⟩

/-- **Weighted Du Bois–Reymond lemma.**
If `g ∈ L¹(a, b)` satisfies `∫_{(a, b)} g(x) ψ'(x) dx = 0` for all `ψ ∈ C_0^∞(a, b)` orthogonal to
`w(x) = (1 + u'(x)^2)^(5/4)`, then `g(x) = C₁ + C₂ ∫_a^x w(t) dt` a.e. on `(a, b)`. -/
theorem exists_ae_eq_add_mul_integral_weight {u : W22Unit} {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo a b →
      (∫ x in Ioo a b, ψ x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = 0) →
      ∫ x in Ioo a b, g x * deriv ψ x = 0) :
    ∃ C₁ C₂ : ℝ, g =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ C₁ + C₂ * ∫ t in a..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let W : ℝ → ℝ := fun x ↦ ∫ t in a..x, w t
  have hw_cont : Continuous w :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos _).ne'
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ Real.rpow_pos_of_pos (one_add_sq_pos _) _
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  obtain ⟨ψ₀, hψ₀_supp, hψ₀_cpt, hψ₀_smooth, hψ₀_range, hψ₀_m⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ioo_mem_nhds hm.1 hm.2)
  have hψ₀_nn : ∀ x, 0 ≤ ψ₀ x := fun x ↦ (hψ₀_range (mem_range_self x)).1
  let I₀ : ℝ := ∫ x in Ioo a b, ψ₀ x * w x
  have hI₀_pos : 0 < I₀ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (hψ₀_nn x) (hw_pos x).le)
      ((hψ₀_smooth.continuous.mul hw_cont).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)]
    have hopen : IsOpen (Function.support (fun x ↦ ψ₀ x * w x) ∩ Ioo a b) :=
      ((hψ₀_smooth.continuous.mul hw_cont).isOpen_support).inter isOpen_Ioo
    have hmem : m ∈ Function.support (fun x ↦ ψ₀ x * w x) ∩ Ioo a b := by
      refine ⟨?_, hm⟩
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
      exact ⟨by rw [hψ₀_m]; norm_num, (hw_pos m).ne'⟩
    exact hopen.measure_pos volume ⟨m, hmem⟩
  let C₂ : ℝ := -(∫ x in Ioo a b, g x * deriv ψ₀ x) / I₀
  have hW_cont : Continuous W :=
    intervalIntegral.continuous_primitive (fun s t ↦ hw_cont.intervalIntegrable s t) a
  have hf_int : IntegrableOn (fun x ↦ g x - C₂ * W x) (Ioo a b) volume :=
    hg.sub ((continuous_const.mul hW_cont).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  have hzero : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ x, deriv ψ x • (g x - C₂ * W x) = 0 := by
    intro ψ hψ hψ_supp
    have hψ_cpt : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψ_supp.trans Ioo_subset_Icc_self)
    let c : ℝ := (∫ x in Ioo a b, ψ x * w x) / I₀
    let η : ℝ → ℝ := fun x ↦ ψ x - c * ψ₀ x
    have hη_smooth : ContDiff ℝ ∞ η := hψ.sub (contDiff_const.mul hψ₀_smooth)
    have hη_cpt : HasCompactSupport η := hψ_cpt.sub (hψ₀_cpt.mul_left)
    have hη_supp : tsupport η ⊆ Ioo a b :=
      (tsupport_sub _ _).trans
        (union_subset hψ_supp (tsupport_mul_subset_right.trans hψ₀_supp))
    have hη_int : ∫ x in Ioo a b, η x * w x = 0 := by
      have h1 : IntegrableOn (fun x ↦ ψ x * w x) (Ioo a b) volume :=
        (hψ.continuous.mul hw_cont).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h2 : IntegrableOn (fun x ↦ c * (ψ₀ x * w x)) (Ioo a b) volume :=
        ((continuous_const.mul (hψ₀_smooth.continuous.mul hw_cont)).continuousOn.integrableOn_Icc
          ).mono_set Ioo_subset_Icc_self
      have hrew : (fun x ↦ η x * w x) = fun x ↦ ψ x * w x - c * (ψ₀ x * w x) := by
        funext x; dsimp only [η]; ring
      rw [hrew, integral_sub h1 h2, MeasureTheory.integral_const_mul]
      dsimp only [c, I₀]
      rw [div_mul_cancel₀ _ hI₀_pos.ne', sub_self]
    have hη_eq0 := h η hη_smooth hη_cpt hη_supp hη_int
    have hderiv_η : ∀ x, deriv η x = deriv ψ x - c * deriv ψ₀ x := fun x ↦ by
      have h1 := (hψ.differentiable (by simp) x).hasDerivAt
      have h2 := ((hψ₀_smooth.differentiable (by simp) x).hasDerivAt).const_mul c
      exact (h1.sub h2).deriv
    have hint_gψ : IntegrableOn (fun x ↦ g x * deriv ψ x) (Ioo a b) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hψ.continuous_deriv (by simp)).continuousOn
      refine (hg.norm.const_mul (max M 0)).mono'
        (hg.aestronglyMeasurable.mul (hψ.continuous_deriv (by simp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) (norm_nonneg _)
    have hint_gψ₀ : IntegrableOn (fun x ↦ g x * deriv ψ₀ x) (Ioo a b) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hψ₀_smooth.continuous_deriv (by simp)).continuousOn
      refine (hg.norm.const_mul (max M 0)).mono'
        (hg.aestronglyMeasurable.mul
          (hψ₀_smooth.continuous_deriv (by simp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0)) (norm_nonneg _)
    have hg_rel : ∫ x in Ioo a b, g x * deriv ψ x = -C₂ * ∫ x in Ioo a b, ψ x * w x := by
      have hrew : (fun x ↦ g x * deriv η x) =
          fun x ↦ g x * deriv ψ x - c * (g x * deriv ψ₀ x) := by
        funext x; rw [hderiv_η x]; ring
      rw [hrew, integral_sub hint_gψ (hint_gψ₀.const_mul c),
        MeasureTheory.integral_const_mul] at hη_eq0
      have hcalc : c * ∫ x in Ioo a b, g x * deriv ψ₀ x =
          -C₂ * ∫ x in Ioo a b, ψ x * w x := by
        dsimp only [c, C₂]
        field_simp [hI₀_pos.ne']
      linarith
    have hibp : ∫ x in Ioo a b, deriv ψ x * W x = -∫ x in Ioo a b, ψ x * w x := by
      have h1 := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
        hab.le (hψ.of_le (by simp)) (hw_cont.intervalIntegrable a b)
      have hψb : ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun hb_mem ↦ (hψ_supp hb_mem).2.ne rfl
      simp only [smul_eq_mul, hψb, zero_mul, zero_sub] at h1
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at h1
      exact h1
    have hfull_eq : ∫ x, deriv ψ x • (g x - C₂ * W x) =
        ∫ x in Ioo a b, deriv ψ x * (g x - C₂ * W x) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      congr 1
      funext x
      by_cases hx : x ∈ Ioo a b
      · simp [hx, smul_eq_mul]
      · have hd0 : deriv ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψ_supp (tsupport_deriv_subset hmem))
        simp [hx, hd0]
    have hint_W : IntegrableOn (fun x ↦ deriv ψ x * W x) (Ioo a b) volume :=
      (((hψ.continuous_deriv (by simp)).mul hW_cont).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hrew2 : (fun x ↦ deriv ψ x * (g x - C₂ * W x)) =
        fun x ↦ g x * deriv ψ x - C₂ * (deriv ψ x * W x) := by
      funext x; ring
    rw [hfull_eq, hrew2, integral_sub hint_gψ (hint_W.const_mul C₂),
      MeasureTheory.integral_const_mul, hg_rel, hibp]
    ring
  obtain ⟨C₁, hC₁⟩ :=
    hf_int.locallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hzero
  refine ⟨C₁, C₂, ?_⟩
  filter_upwards [hC₁] with x hx
  change g x - C₂ * W x = C₁ at hx
  linarith

/-! ### Part 3: Proposition 3.2 and Remark 3.3 -/

/-- Classical `v_u` on a closed subinterval `[a, b] ⊆ [0, 1]` via `derivWithin (derivFun u)`. -/
def vuWithin (u : W22Unit) (a b x : ℝ) : ℝ :=
  derivWithin (derivFun u) (Icc a b) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)

/-- Definitional formula for `Papers.arxiv_2610_34447.vuWithin`. -/
theorem vuWithin_def (u : W22Unit) (a b x : ℝ) :
    vuWithin u a b x =
      derivWithin (derivFun u) (Icc a b) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by rfl

private lemma exists_vuFun_ae_eq_of_ne_zero {θ h a b : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hne : ∀ x ∈ Ioo a b, valFun u x ≠ 0) :
    ∃ C₁ C₂ : ℝ, vuFun u =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ C₁ + C₂ * ∫ t in a..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
  refine exists_ae_eq_add_mul_integral_weight hab
    (IntegrableOn.mono_set (integrable_vuFun u) (Ioo_subset_Ioo ha hb)) ?_
  intro ψ hψ hψ_cpt hψ_supp hψ_int
  obtain ⟨φ, _, _, ⟨K, hK_cpt, hK_sub, hK_zero⟩, ⟨hφ0, hφ1⟩, hDB⟩ :=
    exists_w22_weighted_primitive ha hb hψ hψ_cpt hψ_supp hψ_int
  have hDB0 : bendingDeriv u φ = 0 := by
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
        hK_cpt.exists_isMinOn hKne (continuous_valFun u).abs.continuousOn
      have hδ : 0 < |valFun u x₀| := abs_pos.2 (hne x₀ (hK_sub hx₀K))
      refine bendingDeriv_eq_zero_of_support_subset_nonzero hmin hφ0 hφ1 hδ fun x hx hφx ↦ ?_
      have hxK : x ∈ K := by
        by_contra hxnot
        exact hφx (hK_zero x hx hxnot)
      exact hx₀_min hxK
    · rw [not_nonempty_iff_eq_empty] at hKne
      refine bendingDeriv_eq_zero_of_support_subset_nonzero hmin hφ0 hφ1 one_pos fun x hx hφx ↦ ?_
      exact absurd (hK_zero x hx (by rw [hKne]; exact notMem_empty x)) hφx
  linarith

private lemma derivWithin_derivFun_eq_of_vuFun_ae {u : W22Unit} {a b C₁ C₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hae : vuFun u =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ C₁ + C₂ * ∫ t in a..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) :
    (∀ x ∈ Icc a b, HasDerivWithinAt (derivFun u)
      ((C₁ + C₂ * ∫ t in a..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) (Icc a b) x) ∧
    (∀ x ∈ Icc a b, derivWithin (derivFun u) (Icc a b) x =
      (C₁ + C₂ * ∫ t in a..x, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) *
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) ∧
    (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] derivWithin (derivFun u) (Icc a b) := by
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let v : ℝ → ℝ := fun x ↦ C₁ + C₂ * ∫ t in a..x, w t
  have hw_cont : Continuous w :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos _).ne'
  have hv_cont : Continuous v :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun s t ↦ hw_cont.intervalIntegrable s t) a))
  have hd2_ae : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ v x * w x := by
    filter_upwards [hae] with x hx
    rw [vuFun_def] at hx
    have hpos : 0 < w x := Real.rpow_pos_of_pos (one_add_sq_pos _) _
    exact (div_eq_iff hpos.ne').1 hx
  have hftc : ∀ x ∈ Icc a b, derivFun u x = derivFun u a + ∫ r in a..x, v r * w r := by
    intro x hx
    have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have h1 := integral_deriv2Lp_eq_derivFun_sub u ha01 hx01
    have h2 : ∫ r in a..x, deriv2Lp u r = ∫ r in a..x, v r * w r := by
      refine intervalIntegral.integral_congr_ae ?_
      have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 hd2_ae
      filter_upwards [hIoo, volume.ae_ne a, volume.ae_ne b] with r hr hra hrb hr_mem
      rw [uIoc_of_le hx.1] at hr_mem
      exact hr ⟨hr_mem.1, lt_of_le_of_ne (hr_mem.2.trans hx.2) hrb⟩
    linarith
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun s ↦ derivFun u a + ∫ r in a..s, v r * w r)
      (v x * w x) x := fun x ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right
      ((hv_cont.mul hw_cont).intervalIntegrable a x)
      ((hv_cont.mul hw_cont).stronglyMeasurableAtFilter volume (𝓝 x))
      (hv_cont.mul hw_cont).continuousAt
    exact h.const_add (derivFun u a)
  have hhd : ∀ x ∈ Icc a b, HasDerivWithinAt (derivFun u) (v x * w x) (Icc a b) x := fun x hx ↦
    (hF_deriv x).hasDerivWithinAt.congr (fun y hy ↦ hftc y hy) (hftc x hx)
  have hdw : ∀ x ∈ Icc a b, derivWithin (derivFun u) (Icc a b) x = v x * w x := fun x hx ↦
    (hhd x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  refine ⟨hhd, hdw, ?_⟩
  filter_upwards [hd2_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, hdw x (Ioo_subset_Icc_self hxI)]

/-- On any non-vanishing interval `(a, b)`, the weak second derivative `deriv2Lp u` agrees a.e.
with the classical derivative `derivWithin (derivFun u) (Icc a b)`. -/
theorem deriv2Lp_ae_eq_derivWithin_of_ne_zero {θ h a b : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hne : ∀ x ∈ Ioo a b, valFun u x ≠ 0) :
    (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] derivWithin (derivFun u) (Icc a b) := by
  obtain ⟨C₁, C₂, hae⟩ := exists_vuFun_ae_eq_of_ne_zero hmin ha hab hb hne
  exact (derivWithin_derivFun_eq_of_vuFun_ae ha hab hb hae).2.2

/-- **Proposition 3.2 (, `AltCaffarelliElastica.tex`, lines 548–567).**
If `u` is a minimizer of `ℰ_θ` in `𝒜_sym(h)` and `0 ≤ a < b ≤ 1` with `u ≠ 0` on `(a, b)`,
then `u ∈ C^∞([a, b])`, `v_u' / (1 + u'^2)^(5/4)` is constant on `[a, b]`, and its derivative
vanishes identically on `[a, b]`. -/
theorem contDiffOn_and_elastica_eq_of_ne_zero {θ h a b : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hne : ∀ x ∈ Ioo a b, valFun u x ≠ 0) :
    ContDiffOn ℝ ∞ (valFun u) (Icc a b) ∧
    (∃ C : ℝ, ∀ x ∈ Icc a b,
      derivWithin (vuWithin u a b) (Icc a b) x /
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = C) ∧
    (∀ x ∈ Icc a b,
      derivWithin (fun t ↦ derivWithin (vuWithin u a b) (Icc a b) t /
        (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) (Icc a b) x = 0) := by
  obtain ⟨C₁, C₂, hae⟩ := exists_vuFun_ae_eq_of_ne_zero hmin ha hab hb hne
  obtain ⟨hhd, hdw, _⟩ := derivWithin_derivFun_eq_of_vuFun_ae ha hab hb hae
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let v : ℝ → ℝ := fun x ↦ C₁ + C₂ * ∫ t in a..x, w t
  have hw_cont : Continuous w :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos _).ne'
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (C₂ * w x) x := fun x ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable a x)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hw_cont.continuousAt
    exact (h.const_mul C₂).const_add C₁
  have hvu_eq : EqOn (vuWithin u a b) v (Icc a b) := fun x hx ↦ by
    rw [vuWithin_def, hdw x hx]
    have hpos : 0 < w x := Real.rpow_pos_of_pos (one_add_sq_pos _) _
    exact mul_div_cancel_right₀ (v x) hpos.ne'
  have hvu_deriv : ∀ x ∈ Icc a b, derivWithin (vuWithin u a b) (Icc a b) x = C₂ * w x := by
    intro x hx
    have hd : HasDerivWithinAt (vuWithin u a b) (C₂ * w x) (Icc a b) x :=
      (hv_deriv x).hasDerivWithinAt.congr hvu_eq (hvu_eq hx)
    exact hd.derivWithin (uniqueDiffOn_Icc hab x hx)
  have hconst : ∀ x ∈ Icc a b,
      derivWithin (vuWithin u a b) (Icc a b) x / w x = C₂ := fun x hx ↦ by
    rw [hvu_deriv x hx]
    have hpos : 0 < w x := Real.rpow_pos_of_pos (one_add_sq_pos _) _
    exact mul_div_cancel_right₀ C₂ hpos.ne'
  have hderiv_zero : ∀ x ∈ Icc a b,
      derivWithin (fun t ↦ derivWithin (vuWithin u a b) (Icc a b) t / w t) (Icc a b) x = 0 := by
    intro x hx
    have hd : HasDerivWithinAt (fun t ↦ derivWithin (vuWithin u a b) (Icc a b) t / w t) 0
        (Icc a b) x :=
      (hasDerivWithinAt_const x (Icc a b) C₂).congr hconst (hconst x hx)
    exact hd.derivWithin (uniqueDiffOn_Icc hab x hx)
  have hdu_smooth : ContDiffOn ℝ ∞ (derivFun u) (Icc a b) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.2 (continuous_derivFun u).continuousOn
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
      refine ⟨fun x hx ↦ (hhd x hx).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
      have hw_n : ContDiffOn ℝ n w (Icc a b) :=
        (contDiffOn_const.add (ih.pow 2)).rpow_const_of_ne fun x _ ↦ (one_add_sq_pos _).ne'
      have hv_n : ContDiffOn ℝ n v (Icc a b) := by
        have hv_succ : ContDiffOn ℝ ((n : ℕ∞ω) + 1) v (Icc a b) := by
          rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
          refine ⟨fun x _ ↦ (hv_deriv x).hasDerivWithinAt.differentiableWithinAt,
            fun h ↦ absurd h (by simp), ?_⟩
          refine ((contDiffOn_const (c := C₂)).mul hw_n).congr fun x hx ↦ ?_
          exact (hv_deriv x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
        exact hv_succ.of_le (le_self_add)
      exact (hv_n.mul hw_n).congr hdw
  have hu_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt (valFun u) (derivFun u x) (Icc a b) x := by
    intro x hx
    have hftc : ∀ y ∈ Icc a b, valFun u y = valFun u a + ∫ r in a..y, derivFun u r := by
      intro y hy
      have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
      have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hy.1, hy.2.trans hb⟩
      linarith [integral_derivFun_eq_sub u ha01 hy01]
    have hF := (intervalIntegral.integral_hasDerivAt_right
      ((continuous_derivFun u).intervalIntegrable a x)
      ((continuous_derivFun u).stronglyMeasurableAtFilter volume (𝓝 x))
      (continuous_derivFun u).continuousAt).const_add (valFun u a)
    exact hF.hasDerivWithinAt.congr hftc (hftc x hx)
  have hu_smooth : ContDiffOn ℝ ∞ (valFun u) (Icc a b) := by
    rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun x hx ↦ (hu_deriv x hx).differentiableWithinAt, ?_⟩
    exact hdu_smooth.congr fun x hx ↦ (hu_deriv x hx).derivWithin (uniqueDiffOn_Icc hab x hx)
  exact ⟨hu_smooth, ⟨C₂, hconst⟩, hderiv_zero⟩

/-- **Remark 3.3 (, `AltCaffarelliElastica.tex`, lines 569–571).**
Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` is `C^∞` on `{x ∈ (0, 1) : u(x) ≠ 0}` and satisfies
the graphical elastica equation `(v_u' / (1 + u'^2)^(5/4))' = 0` there. -/
theorem contDiffOn_and_elastica_eq_on_nonzero {θ h : ℝ}
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ContDiffOn ℝ ∞ (valFun u) {x ∈ Ioo (0 : ℝ) 1 | valFun u x ≠ 0} ∧
    ∀ x ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x ≠ 0},
      deriv (fun t ↦ deriv (fun s ↦ deriv (derivFun u) s /
        (1 + derivFun u s ^ 2) ^ (5 / 4 : ℝ)) t /
        (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) x = 0 := by
  let U : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | valFun u x ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter ((continuous_valFun u).isOpen_preimage _ isOpen_ne)
  have hlocal : ∀ x ∈ U, ∃ a b : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ Icc a b ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open x hx
    refine ⟨x - ε / 2, x + ε / 2, ?_, by linarith, by linarith, ?_, ?_⟩
    · have hmem : x - ε / 2 ∈ U := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring, abs_neg,
          abs_of_pos (half_pos hε)]
        linarith
      exact hmem.1.1.le
    · have hmem : x + ε / 2 ∈ U := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
          abs_of_pos (half_pos hε)]
        linarith
      exact hmem.1.2.le
    · intro y hy
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  constructor
  · intro x hx
    obtain ⟨a, b, ha, hax, hxb, hb, hsub⟩ := hlocal x hx
    have hprop := contDiffOn_and_elastica_eq_of_ne_zero hmin ha (hax.trans hxb) hb
      (fun t ht ↦ (hsub (Ioo_subset_Icc_self ht)).2)
    exact (hprop.1.contDiffAt (Icc_mem_nhds hax hxb)).contDiffWithinAt
  · intro x hx
    obtain ⟨a, b, ha, hax, hxb, hb, hsub⟩ := hlocal x hx
    obtain ⟨_, ⟨C, hC⟩, _⟩ := contDiffOn_and_elastica_eq_of_ne_zero hmin ha (hax.trans hxb) hb
      (fun t ht ↦ (hsub (Ioo_subset_Icc_self ht)).2)
    have h1 : ∀ s ∈ Ioo a b,
        deriv (derivFun u) s / (1 + derivFun u s ^ 2) ^ (5 / 4 : ℝ) = vuWithin u a b s := by
      intro s hs
      rw [vuWithin_def, derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    have h2 : ∀ t ∈ Ioo a b,
        deriv (fun s ↦ deriv (derivFun u) s / (1 + derivFun u s ^ 2) ^ (5 / 4 : ℝ)) t /
          (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) = C := by
      intro t ht
      have hev : (fun s ↦ deriv (derivFun u) s / (1 + derivFun u s ^ 2) ^ (5 / 4 : ℝ)) =ᶠ[𝓝 t]
          vuWithin u a b := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact h1 s hs
      rw [hev.deriv_eq, ← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hC t (Ioo_subset_Icc_self ht)
    have hev2 : (fun t ↦ deriv (fun s ↦ deriv (derivFun u) s /
        (1 + derivFun u s ^ 2) ^ (5 / 4 : ℝ)) t /
        (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) =ᶠ[𝓝 x] fun _ ↦ C := by
      filter_upwards [Ioo_mem_nhds hax hxb] with t ht
      exact h2 t ht
    rw [hev2.deriv_eq, deriv_const]

/-! ### Part 4: Lemma 3.4 -/

/-- **Lemma 3.4 (, `AltCaffarelliElastica.tex`, lines 574–588).**
For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`0 < h`), there exists `δ ∈ (0, 1 / 2)`
such that `u ∈ C^∞([0, δ] ∪ [1 - δ, 1])`, `u > 0` on `[0, δ]` and `[1 - δ, 1]`, and
`u''(0) = u''(1) = 0`. -/
theorem exists_delta_smooth_and_deriv2_boundary_eq_zero {θ h : ℝ} (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2),
      ContDiffOn ℝ ∞ (valFun u) (Icc 0 δ ∪ Icc (1 - δ) 1) ∧
      (∀ x ∈ Icc 0 δ, 0 < valFun u x) ∧
      (∀ x ∈ Icc (1 - δ) 1, 0 < valFun u x) ∧
      derivWithin (derivFun u) (Icc 0 1) 0 = 0 ∧
      derivWithin (derivFun u) (Icc 0 1) 1 = 0 := by
  have hsym : IsSymmetricGraph u := hmin.1.1
  have hu0 : valFun u 0 = h := hmin.1.2.1
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < valFun u x :=
    (continuous_valFun u).continuousAt.eventually (Ioi_mem_nhds (by rw [hu0]; exact hh))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.1 hnhds
  let δ : ℝ := min (r / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le1 : δ ≤ 1 := by linarith
  have hposL : ∀ x ∈ Icc (0 : ℝ) δ, 0 < valFun u x := fun x hx ↦ by
    refine hr x ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt hx.2 hδ_lt_r
  have hposR : ∀ x ∈ Icc (1 - δ) 1, 0 < valFun u x := fun x hx ↦ by
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    rw [← hsym x hx01]
    exact hposL (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneL : ∀ x ∈ Ioo (0 : ℝ) δ, valFun u x ≠ 0 := fun x hx ↦
    (hposL x (Ioo_subset_Icc_self hx)).ne'
  have hneR : ∀ x ∈ Ioo (1 - δ) 1, valFun u x ≠ 0 := fun x hx ↦
    (hposR x (Ioo_subset_Icc_self hx)).ne'
  obtain ⟨hL_smooth, _, _⟩ :=
    contDiffOn_and_elastica_eq_of_ne_zero hmin le_rfl hδ_pos hδ_le1 hneL
  obtain ⟨hR_smooth, _, _⟩ :=
    contDiffOn_and_elastica_eq_of_ne_zero hmin (by linarith) (by linarith) le_rfl hneR
  have hunion_smooth : ContDiffOn ℝ ∞ (valFun u) (Icc 0 δ ∪ Icc (1 - δ) 1) := by
    intro x hx
    rcases hx with hxL | hxR
    · have hsep : (Icc 0 δ ∪ Icc (1 - δ) 1) ∩ Iio (1 - δ) = Icc 0 δ ∩ Iio (1 - δ) := by
        ext y; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Iio]
        constructor
        · rintro ⟨h1 | h2, hy⟩
          · exact ⟨h1, hy⟩
          · linarith [h2.1]
        · rintro ⟨h1, hy⟩; exact ⟨Or.inl h1, hy⟩
      have hmem : Iio (1 - δ) ∈ 𝓝 x := Iio_mem_nhds (by linarith [hxL.2])
      exact (contDiffWithinAt_inter hmem).1 <| by
        rw [hsep]
        exact (contDiffWithinAt_inter hmem).2 (hL_smooth x hxL)
    · have hsep : (Icc 0 δ ∪ Icc (1 - δ) 1) ∩ Ioi δ = Icc (1 - δ) 1 ∩ Ioi δ := by
        ext y; simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioi]
        constructor
        · rintro ⟨h1 | h2, hy⟩
          · linarith [h1.2]
          · exact ⟨h2, hy⟩
        · rintro ⟨h2, hy⟩; exact ⟨Or.inr h2, hy⟩
      have hmem : Ioi δ ∈ 𝓝 x := Ioi_mem_nhds (by linarith [hxR.1])
      exact (contDiffWithinAt_inter hmem).1 <| by
        rw [hsep]
        exact (contDiffWithinAt_inter hmem).2 (hR_smooth x hxR)
  obtain ⟨C₁, C₂, hae_vu⟩ := exists_vuFun_ae_eq_of_ne_zero hmin le_rfl hδ_pos hδ_le1 hneL
  obtain ⟨hhd_L, hdw_L, hd2_ae_L⟩ := derivWithin_derivFun_eq_of_vuFun_ae le_rfl hδ_pos hδ_le1 hae_vu
  let w : ℝ → ℝ := fun x ↦ (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)
  let v : ℝ → ℝ := fun x ↦ C₁ + C₂ * ∫ t in (0 : ℝ)..x, w t
  have hw_cont : Continuous w :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (one_add_sq_pos _).ne'
  have hv_deriv : ∀ x : ℝ, HasDerivAt v (C₂ * w x) x := fun x ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 x)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hw_cont.continuousAt
    exact (h.const_mul C₂).const_add C₁
  obtain ⟨χ, hχ_supp, _, hχ_smooth, _, hχ_zero⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos)
  let η : ℝ → ℝ := fun x ↦ x * χ x
  have hη_smooth : ContDiff ℝ ∞ η := contDiff_id.mul hχ_smooth
  have hη_supp : tsupport η ⊆ Ioo (-δ) δ :=
    tsupport_mul_subset_right.trans hχ_supp
  have hη_zero : η 0 = 0 := by simp [η]
  have hη_deriv_zero : deriv η 0 = 1 := by
    have hd : HasDerivAt η (1 * χ 0 + 0 * deriv χ 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).mul ((hχ_smooth.differentiable (by simp) 0).hasDerivAt)
    rw [hd.deriv, hχ_zero]
    ring
  have hη_out : ∀ x, δ ≤ x → η x = 0 ∧ deriv η x = 0 ∧ deriv (deriv η) x = 0 := by
    intro x hx
    have hnot : x ∉ tsupport η := fun hmem ↦ by linarith [(hη_supp hmem).2]
    refine ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_deriv_subset hm)),
      image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hnot (tsupport_deriv_subset (tsupport_deriv_subset hm)))⟩
  let φ : W22Unit := ofContDiff (hη_smooth.of_le (by simp))
  have hφ_DB0 : bendingDeriv u φ = 0 := by
    obtain ⟨x₀, hx₀, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.2 hδ_pos.le⟩
        (continuous_valFun u).abs.continuousOn
    have hm_pos : 0 < |valFun u x₀| := abs_pos.2 (hposL x₀ hx₀).ne'
    have hφ0 : valFun φ 0 = 0 := by
      rw [valFun_ofContDiff _ (left_mem_Icc.2 zero_le_one), hη_zero]
    have hφ1 : valFun φ 1 = 0 := by
      rw [valFun_ofContDiff _ (right_mem_Icc.2 zero_le_one)]
      exact (hη_out 1 hδ_le1).1
    refine bendingDeriv_eq_zero_of_support_subset_nonzero hmin hφ0 hφ1 hm_pos fun x hx hφx ↦ ?_
    rw [valFun_ofContDiff _ hx] at hφx
    have hx_lt : x < δ := by
      by_contra hge
      push Not at hge
      exact hφx (hη_out x hge).1
    exact hx₀_min ⟨hx.1, hx_lt.le⟩
  let q : ℝ → ℝ := fun x ↦ deriv η x / w x
  let q' : ℝ → ℝ := fun x ↦
    deriv (deriv η) x / w x -
      (5 / 2 : ℝ) * (v x * w x) * derivFun u x * deriv η x /
        (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)
  have hη1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp (hη_smooth.of_le (by simp))).2.2
  have hq'_cont : Continuous q' := by
    have h1 : Continuous (fun x ↦ deriv (deriv η) x / w x) :=
      (hη1.continuous_deriv le_rfl).div hw_cont fun x ↦
        (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'
    have hv_cont : Continuous v :=
      continuous_iff_continuousAt.2 fun x ↦ (hv_deriv x).continuousAt
    have h2 : Continuous (fun x ↦ (5 / 2 : ℝ) * (v x * w x) * derivFun u x * deriv η x /
        (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) :=
      ((((continuous_const.mul (hv_cont.mul hw_cont)).mul (continuous_derivFun u)).mul
        hη1.continuous)).div
          ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
            Or.inl (one_add_sq_pos _).ne')
          fun x ↦ (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'
    exact h1.sub h2
  have hq_deriv : ∀ x ∈ Ioo (0 : ℝ) δ, HasDerivAt q (q' x) x := by
    intro x hx
    have hdu_at : HasDerivAt (derivFun u) (v x * w x) x :=
      (hhd_L x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hw_at : HasDerivAt w
        ((5 / 2 : ℝ) * derivFun u x * (v x * w x) * (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ)) x := by
      have h1 : HasDerivAt (fun s ↦ 1 + derivFun u s ^ 2) (2 * derivFun u x * (v x * w x)) x := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hdu_at.pow 2).const_add 1
      have h2 := h1.rpow_const (p := (5 / 4 : ℝ)) (Or.inl (one_add_sq_pos _).ne')
      refine h2.congr_deriv ?_
      rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num]
      ring
    have hdη_at : HasDerivAt (deriv η) (deriv (deriv η) x) x :=
      (hη1.differentiable one_ne_zero x).hasDerivAt
    have hpos : 0 < 1 + derivFun u x ^ 2 := one_add_sq_pos _
    have hne_w : w x ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    have hdq := hdη_at.div hw_at hne_w
    refine hdq.congr_deriv ?_
    have hr9 : (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) =
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) := by
      conv_lhs => rw [show (9 / 4 : ℝ) = 5 / 4 + 1 by norm_num]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hr5 : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) =
        (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ) * (1 + derivFun u x ^ 2) := by
      conv_lhs => rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num]
      rw [Real.rpow_add hpos, Real.rpow_one]
    have hne9 : (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
    dsimp only [q', w] at hne_w ⊢
    field_simp [hne_w, hne9]
    rw [hr9, hr5]
    ring
  have hv_cont : Continuous v := continuous_iff_continuousAt.2 fun x ↦ (hv_deriv x).continuousAt
  let F : ℝ → ℝ := fun x ↦ v x * q x - C₂ * η x
  have hF_cont : Continuous F :=
    (hv_cont.mul (hη1.continuous.div hw_cont fun x ↦
      (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne')).sub
        (continuous_const.mul hη_smooth.continuous)
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) δ, HasDerivAt F (v x * q' x) x := fun x hx ↦ by
    have h1 := ((hv_deriv x).mul (hq_deriv x hx)).sub
      (((hη_smooth.differentiable (by simp) x).hasDerivAt).const_mul C₂)
    refine h1.congr_deriv ?_
    have hne_w : w x ≠ 0 := (Real.rpow_pos_of_pos (one_add_sq_pos _) _).ne'
    dsimp only [q]
    field_simp [hne_w]
    ring
  have hint_vq' : ∫ x in (0 : ℝ)..δ, v x * q' x = 0 := by
    have hDB := bendingDeriv_eq_two_mul_integral_vuFun u φ
    rw [hφ_DB0] at hDB
    have hint01 : ∫ x in Ioo (0 : ℝ) 1,
        vuFun u x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
          (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
            (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) = 0 := by linarith
    have hcut : ∫ x in Ioo (0 : ℝ) 1,
        vuFun u x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
          (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
            (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) =
        ∫ x in Ioo (0 : ℝ) δ, v x * q' x := by
      have h1 : ∫ x in Ioo (0 : ℝ) 1,
          vuFun u x * (deriv2Lp φ x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) -
            (5 / 2 : ℝ) * deriv2Lp u x * derivFun u x * derivFun φ x /
              (1 + derivFun u x ^ 2) ^ (9 / 4 : ℝ)) =
          ∫ x in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) δ).indicator (fun x ↦ v x * q' x) x := by
        refine integral_congr_ae ?_
        have hae_vu' := (ae_restrict_iff' measurableSet_Ioo).1 hae_vu
        have hd2_L' := (ae_restrict_iff' measurableSet_Ioo).1 hd2_ae_L
        filter_upwards [deriv2Lp_ofContDiff_ae (hη_smooth.of_le (by simp)),
          ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae hae_vu', ae_restrict_of_ae hd2_L',
          ae_restrict_of_ae (volume.ae_ne δ)] with x hφd2 hx01 hvu_x hd2_x hneδ
        have hx01c : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx01
        rw [hφd2, derivFun_ofContDiff _ hx01c]
        rcases lt_or_gt_of_ne hneδ with hlt | hgt
        · have hxL : x ∈ Ioo (0 : ℝ) δ := ⟨hx01.1, hlt⟩
          rw [indicator_of_mem hxL, hvu_x hxL, hd2_x hxL, hdw_L x (Ioo_subset_Icc_self hxL)]
        · have hxnot : x ∉ Ioo (0 : ℝ) δ := fun h ↦ by linarith [h.2]
          have hout := hη_out x hgt.le
          rw [indicator_of_notMem hxnot, hout.2.1, hout.2.2]
          simp
      rw [h1, MeasureTheory.integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hδ_le1)]
    rw [intervalIntegral.integral_of_le hδ_pos.le, integral_Ioc_eq_integral_Ioo, ← hcut, hint01]
  have hF_sub : F δ - F 0 = 0 := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ_pos.le hF_cont.continuousOn
      hF_deriv ((hv_cont.mul hq'_cont).intervalIntegrable 0 δ)]
    exact hint_vq'
  have hv0 : v 0 = 0 := by
    have hFδ : F δ = 0 := by
      dsimp only [F, q]
      rw [(hη_out δ le_rfl).1, (hη_out δ le_rfl).2.1]
      simp
    have hF0 : F 0 = v 0 / w 0 := by
      dsimp only [F, q]
      rw [hη_zero, hη_deriv_zero]
      ring
    rw [hFδ, hF0, zero_sub, neg_eq_zero] at hF_sub
    have hpos0 : 0 < w 0 := Real.rpow_pos_of_pos (one_add_sq_pos _) _
    exact (div_eq_zero_iff.1 hF_sub).resolve_right hpos0.ne'
  have hd2_0_L : HasDerivWithinAt (derivFun u) 0 (Icc 0 δ) 0 := by
    have h0 := hhd_L 0 (left_mem_Icc.2 hδ_pos.le)
    change HasDerivWithinAt (derivFun u) (v 0 * w 0) (Icc 0 δ) 0 at h0
    rwa [hv0, zero_mul] at h0
  have hd2_0_01 : HasDerivWithinAt (derivFun u) 0 (Icc 0 1) 0 := by
    have hsep : Icc (0 : ℝ) 1 ∩ Iio δ = Icc (0 : ℝ) δ ∩ Iio δ := by
      ext y; simp only [mem_inter_iff, mem_Icc, mem_Iio]
      exact ⟨fun ⟨⟨h0, _⟩, hd⟩ ↦ ⟨⟨h0, hd.le⟩, hd⟩, fun ⟨⟨h0, _⟩, hd⟩ ↦ ⟨⟨h0, by linarith⟩, hd⟩⟩
    have hmem : Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ_pos
    exact (hasDerivWithinAt_inter hmem).1 <| by
      rw [hsep]
      exact (hasDerivWithinAt_inter hmem).2 hd2_0_L
  have hd2_0 : derivWithin (derivFun u) (Icc 0 1) 0 = 0 :=
    hd2_0_01.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))
  have hd2_1_01 : HasDerivWithinAt (derivFun u) 0 (Icc 0 1) 1 := by
    have hmap : MapsTo (fun s : ℝ ↦ 1 - s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hsub_d : HasDerivWithinAt (fun s : ℝ ↦ 1 - s) (-1) (Icc (0 : ℝ) 1) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt
    have hd2_0' : HasDerivWithinAt (derivFun u) 0 (Icc (0 : ℝ) 1) (1 - 1) := by
      simpa using hd2_0_01
    have hcomp := (hd2_0'.comp (1 : ℝ) hsub_d hmap).neg
    have hcongr : EqOn (derivFun u) (fun s ↦ -derivFun u (1 - s)) (Icc (0 : ℝ) 1) := by
      intro s hs
      have h1 := hsym.derivFun_one_sub hs
      linarith
    simpa using hcomp.congr hcongr (hcongr (right_mem_Icc.2 zero_le_one))
  have hd2_1 : derivWithin (derivFun u) (Icc 0 1) 1 = 0 :=
    hd2_1_01.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one))
  exact ⟨δ, ⟨hδ_pos, hδ_lt⟩, hunion_smooth, hposL, hposR, hd2_0, hd2_1⟩

end Papers.arxiv_2610_34447
