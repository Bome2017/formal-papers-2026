module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Analysis.Sobolev.WkpReflexive

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Definitions and Sobolev Infrastructure (`arXiv:2610.34447`, §1)

This module formalizes the canonical Sobolev space `W^{2,2}(0, 1)`, canonical `C¹([0, 1])`
representatives, the symmetric admissible class `𝒜_sym(h)`, the elastic bending energy `ℬ(u)`,
the Alt-Caffarelli energy `ℰ_θ(u)`, minimizers, weak-to-`C¹` compactness, and `C¹` piecewise-`C²`
Sobolev gluing for Marius Müller, *An Alt-Caffarelli problem for elastic graphs*
(`arXiv:2610.34447`):

* `Papers.arxiv_2610_34447.omega01`: the open unit interval `(0, 1) : Opens ℝ`.
* `Papers.arxiv_2610_34447.W22Unit`: the canonical Sobolev space
  `TauCeti.Wkp volume omega01 2 2 = W^{2,2}(0, 1)`.
* `Papers.arxiv_2610_34447.valRep`, `Papers.arxiv_2610_34447.derivRep`,
  `Papers.arxiv_2610_34447.valFun`, `Papers.arxiv_2610_34447.derivFun`,
  `Papers.arxiv_2610_34447.deriv2L`, `Papers.arxiv_2610_34447.deriv2Lp`: the canonical
  `C⁰([0, 1])` value representative, `C⁰([0, 1])` first-derivative representative, their extensions
  to `ℝ` via `projIcc 0 1`, and the `L²(0, 1)` weak second derivative.
* `Papers.arxiv_2610_34447.admissibleSym`: the symmetric admissible set
  `𝒜_sym(h) = {u ∈ W^{2,2}(0, 1) : u = u(1 - ·), u(0) = u(1) = h}` (eq. (1.2)).
* `Papers.arxiv_2610_34447.bendingEnergy`: the elastic bending energy
  `ℬ(u) = ∫ x in Ioo 0 1, u''(x)^2 / (1 + u'(x)^2)^(5/2)` (, eq. (1.3)).
* `Papers.arxiv_2610_34447.posMeasure`, `Papers.arxiv_2610_34447.altCaffarelliEnergy`,
  `Papers.arxiv_2610_34447.infEnergy`, `Papers.arxiv_2610_34447.IsMinimizer`: the positivity
  measure `|{x ∈ (0, 1) : u(x) > 0}|`, total Alt-Caffarelli energy `ℰ_θ(u) = ℬ(u) + θ |{u > 0}|`
  (eq. (1.1)), infimal energy `inf_{𝒜_sym(h)} ℰ_θ`, and global minimizer predicate `IsMinOn`.
* `Papers.arxiv_2610_34447.exists_subseq_weak_and_c1_convergent`: bounded sequences in
  `W^{2,2}(0, 1)` admit subsequences converging weakly in `W^{2,2}(0, 1)` (with `L²` weak
  convergence of `u''`) and uniformly in `C¹([0, 1])`.
* `Papers.arxiv_2610_34447.exists_w22_of_ftc`: assembling `u ∈ W^{2,2}(0, 1)` from a `C¹`
  function on `[0, 1]` with bounded measurable weak second derivative satisfying the fundamental
  theorem of calculus.

## Main declarations

* `Papers.arxiv_2610_34447.omega01`, `Papers.arxiv_2610_34447.W22Unit`
* `Papers.arxiv_2610_34447.valRep`, `Papers.arxiv_2610_34447.derivRep`,
  `Papers.arxiv_2610_34447.valFun`, `Papers.arxiv_2610_34447.derivFun`,
  `Papers.arxiv_2610_34447.deriv2Lp`
* `Papers.arxiv_2610_34447.IsSymmetricGraph`, `Papers.arxiv_2610_34447.admissibleSym`,
  `Papers.arxiv_2610_34447.constW22`, `Papers.arxiv_2610_34447.constW22_mem_admissibleSym`
* `Papers.arxiv_2610_34447.bendingEnergy`, `Papers.arxiv_2610_34447.posMeasure`,
  `Papers.arxiv_2610_34447.altCaffarelliEnergy`, `Papers.arxiv_2610_34447.infEnergy`,
  `Papers.arxiv_2610_34447.IsMinimizer`
* `Papers.arxiv_2610_34447.exists_subseq_weak_and_c1_convergent`,
  `Papers.arxiv_2610_34447.exists_w22_of_ftc`

## Source correspondence

* `AltCaffarelliElastica.tex`, §1:
  * Eq. (1.1) &  (eq. (1.3)): `Papers.arxiv_2610_34447.bendingEnergy`,
    `Papers.arxiv_2610_34447.posMeasure`, `Papers.arxiv_2610_34447.altCaffarelliEnergy`,
    `Papers.arxiv_2610_34447.infEnergy`, `Papers.arxiv_2610_34447.IsMinimizer`.
  * Eq. (1.2): `Papers.arxiv_2610_34447.admissibleSym`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Canonical Sobolev space `W^{2,2}(0, 1)` and `C¹([0, 1])` representatives -/

/-- The open unit interval `(0, 1)` as an `Opens ℝ`. -/
abbrev omega01 : Opens ℝ :=
  ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- The canonical Sobolev space `W^{2,2}(0, 1) = TauCeti.Wkp volume omega01 2 2`. -/
abbrev W22Unit : Type :=
  TauCeti.Wkp volume omega01 2 2

/-- Endpoint `0 ∈ [0, 1]`. -/
def leftEnd01 : Icc (0 : ℝ) 1 :=
  ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- Endpoint `1 ∈ [0, 1]`. -/
def rightEnd01 : Icc (0 : ℝ) 1 :=
  ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- Midpoint `1 / 2 ∈ [0, 1]`. -/
def mid01 : Icc (0 : ℝ) 1 :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

/-- Continuous linear map taking `u ∈ W^{2,2}(0, 1)` to its unique continuous representative in
`C([0, 1], ℝ)`. -/
def valRepL : W22Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one).comp
    (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := omega01) (p := 2) 1)

/-- Continuous representative `u ∈ C([0, 1], ℝ)` of `u ∈ W^{2,2}(0, 1)`. -/
def valRep (u : W22Unit) : C(Icc (0 : ℝ) 1, ℝ) :=
  valRepL u

/-- Definitional formula for `Papers.arxiv_2610_34447.valRep`. -/
theorem valRep_def (u : W22Unit) :
    valRep u = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
      (TauCeti.Wkp.firstOrder 1 u) := by
  change (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)
    (TauCeti.Wkp.firstOrderL 1 u) = _
  rw [TauCeti.Wkp.firstOrderL_apply]

/-- Evaluation of `valRepL` equals `valRep`. -/
theorem valRepL_apply (u : W22Unit) : valRepL u = valRep u := rfl

/-- Continuous linear map taking `u ∈ W^{2,2}(0, 1)` to the unique continuous representative in
`C([0, 1], ℝ)` of its weak first derivative. -/
def derivRepL : W22Unit →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) zero_lt_one

/-- Continuous representative `u' ∈ C([0, 1], ℝ)` of the weak first derivative of
`u ∈ W^{2,2}(0, 1)`. -/
def derivRep (u : W22Unit) : C(Icc (0 : ℝ) 1, ℝ) :=
  derivRepL u

/-- Definitional formula for `Papers.arxiv_2610_34447.derivRep`. -/
theorem derivRep_def (u : W22Unit) :
    derivRep u = TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) zero_lt_one u := rfl

/-- Evaluation of `derivRepL` equals `derivRep`. -/
theorem derivRepL_apply (u : W22Unit) : derivRepL u = derivRep u := rfl

/-- Totalized continuous representative `ℝ → ℝ` of `u ∈ W^{2,2}(0, 1)` obtained by clamping to
`[0, 1]`. -/
def valFun (u : W22Unit) (x : ℝ) : ℝ :=
  valRep u (projIcc 0 1 zero_le_one x)

/-- Definitional formula for `Papers.arxiv_2610_34447.valFun`. -/
theorem valFun_def (u : W22Unit) (x : ℝ) :
    valFun u x = valRep u (projIcc 0 1 zero_le_one x) := rfl

/-- Totalized continuous first-derivative representative `ℝ → ℝ` of `u ∈ W^{2,2}(0, 1)` obtained by
clamping to `[0, 1]`. -/
def derivFun (u : W22Unit) (x : ℝ) : ℝ :=
  derivRep u (projIcc 0 1 zero_le_one x)

/-- Definitional formula for `Papers.arxiv_2610_34447.derivFun`. -/
theorem derivFun_def (u : W22Unit) (x : ℝ) :
    derivFun u x = derivRep u (projIcc 0 1 zero_le_one x) := rfl

/-- On `[0, 1]`, `valFun u` agrees with `valRep u`. -/
@[simp]
theorem valFun_of_mem_Icc (u : W22Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    valFun u x = valRep u ⟨x, hx⟩ := by
  simp [valFun, projIcc_of_mem zero_le_one hx]

/-- On `[0, 1]`, `derivFun u` agrees with `derivRep u`. -/
@[simp]
theorem derivFun_of_mem_Icc (u : W22Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivFun u x = derivRep u ⟨x, hx⟩ := by
  simp [derivFun, projIcc_of_mem zero_le_one hx]

/-- `valFun u` is continuous on `ℝ`. -/
theorem continuous_valFun (u : W22Unit) : Continuous (valFun u) :=
  (valRep u).continuous.comp continuous_projIcc

/-- `derivFun u` is continuous on `ℝ`. -/
theorem continuous_derivFun (u : W22Unit) : Continuous (derivFun u) :=
  (derivRep u).continuous.comp continuous_projIcc

/-- Additivity of `valFun`. -/
theorem valFun_add (u v : W22Unit) (x : ℝ) :
    valFun (u + v) x = valFun u x + valFun v x := by
  change valRepL (u + v) _ = _
  rw [map_add, ContinuousMap.add_apply]
  rfl

/-- Subtraction preservation of `valFun`. -/
theorem valFun_sub (u v : W22Unit) (x : ℝ) :
    valFun (u - v) x = valFun u x - valFun v x := by
  change valRepL (u - v) _ = _
  rw [map_sub, ContinuousMap.sub_apply]
  rfl

/-- Scalar homogeneity of `valFun`. -/
theorem valFun_smul (c : ℝ) (u : W22Unit) (x : ℝ) :
    valFun (c • u) x = c * valFun u x := by
  change valRepL (c • u) _ = _
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  rfl

/-- Additivity of `derivFun`. -/
theorem derivFun_add (u v : W22Unit) (x : ℝ) :
    derivFun (u + v) x = derivFun u x + derivFun v x := by
  change derivRepL (u + v) _ = _
  rw [map_add, ContinuousMap.add_apply]
  rfl

/-- Subtraction preservation of `derivFun`. -/
theorem derivFun_sub (u v : W22Unit) (x : ℝ) :
    derivFun (u - v) x = derivFun u x - derivFun v x := by
  change derivRepL (u - v) _ = _
  rw [map_sub, ContinuousMap.sub_apply]
  rfl

/-- Scalar homogeneity of `derivFun`. -/
theorem derivFun_smul (c : ℝ) (u : W22Unit) (x : ℝ) :
    derivFun (c • u) x = c * derivFun u x := by
  change derivRepL (c • u) _ = _
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  rfl

/-- Almost everywhere on `(0, 1)`, `Wkp.value 2 u` agrees with `valFun u`. -/
theorem value_ae_eq_valFun (u : W22Unit) :
    (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] valFun u := by
  rw [← TauCeti.Wkp.value_firstOrder 1 u]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
    (TauCeti.Wkp.firstOrder 1 u)] with t ht
  rw [ht, valFun_def, valRep_def]

/-- Two functions in `W^{2,2}(0, 1)` are equal iff their continuous representatives `valFun` agree
on `[0, 1]`. -/
theorem ext_valFun {u v : W22Unit} (h : ∀ x ∈ Icc (0 : ℝ) 1, valFun u x = valFun v x) : u = v := by
  have hrep : valRep u = valRep v := by
    ext ⟨x, hx⟩
    simpa [valFun_of_mem_Icc _ hx] using h x hx
  rw [valRep_def, valRep_def] at hrep
  have hfo : TauCeti.Wkp.firstOrder 1 u = TauCeti.Wkp.firstOrder 1 v :=
    TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one hrep
  have hval : TauCeti.Wkp.value 2 u = TauCeti.Wkp.value 2 v := by
    rw [← TauCeti.Wkp.value_firstOrder 1 u, ← TauCeti.Wkp.value_firstOrder 1 v, hfo]
  exact TauCeti.Wkp.ext 2 hval

/-- Almost everywhere on `(0, 1)`, `W1p.gradient (Wkp.firstOrder 1 u)` agrees with `derivFun u`. -/
theorem gradient_ae_eq_derivFun (u : W22Unit) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      derivFun u := by
  rw [TauCeti.Wkp.firstOrder_one]
  exact TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL zero_lt_one u

/-- At every `x ∈ (0, 1)`, `valFun u` has classical derivative `derivFun u x`. -/
theorem hasDerivAt_valFun (u : W22Unit) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (valFun u) (derivFun u x) x := by
  rw [derivFun_of_mem_Icc u (Ioo_subset_Icc_self hx), derivRep_def]
  have h := TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one u hx
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  rw [valFun_def, valRep_def, TauCeti.Wkp.firstOrder_one]

/-- Classical derivative formula `deriv (valFun u) x = derivFun u x` on `(0, 1)`. -/
theorem deriv_valFun_of_mem_Ioo (u : W22Unit) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (valFun u) x = derivFun u x :=
  (hasDerivAt_valFun u hx).deriv

/-- Fundamental theorem of calculus for `valFun u` and `derivFun u` on `[0, 1]`. -/
theorem integral_derivFun_eq_sub (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ r in s..t, derivFun u r = valFun u t - valFun u s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (TauCeti.Wkp.firstOrder 1 u) ⟨s, hs⟩ ⟨t, ht⟩
  simp only [← valRep_def] at hftc
  have hcongr : ∫ r in s..t, (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : ℝ → ℝ) r =
      ∫ r in s..t, derivFun u r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 (gradient_ae_eq_derivFun u)
    filter_upwards [hIoo, volume.ae_ne 0, volume.ae_ne 1] with r hr h0 h1 hr_mem
    have hrIcc : r ∈ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr_mem
    exact hr ⟨lt_of_le_of_ne hrIcc.1 h0.symm, lt_of_le_of_ne hrIcc.2 h1⟩
  rw [← hcongr, hftc, valFun_of_mem_Icc u ht, valFun_of_mem_Icc u hs]

/-- Scalar weak second derivative as a bounded linear operator `W^{2,2}(0, 1) →L[ℝ] L²(0, 1)`. -/
def deriv2L : W22Unit →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
    (volume.restrict (Ioo (0 : ℝ) 1))).comp
      (TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := omega01) (p := 2) 1)

/-- Scalar weak second derivative `u'' ∈ L²(0, 1)` of `u ∈ W^{2,2}(0, 1)`. -/
def deriv2Lp (u : W22Unit) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  deriv2L u

/-- Evaluation of `deriv2L` equals `deriv2Lp`. -/
theorem deriv2L_apply (u : W22Unit) : deriv2L u = deriv2Lp u := rfl

/-- Almost everywhere on `(0, 1)`, `deriv2Lp u` equals `x ↦ Wkp.iteratedGradient 1 u x 1`. -/
theorem deriv2Lp_ae_eq_iteratedGradient (u : W22Unit) :
    (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u x 1 := by
  have h1 : deriv2Lp u = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      (volume.restrict (Ioo (0 : ℝ) 1)) (TauCeti.Wkp.iteratedGradient 1 u) := by
    rw [← deriv2L_apply, deriv2L, ContinuousLinearMap.comp_apply,
      TauCeti.Wkp.iteratedGradientL_apply]
  rw [h1]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u)

/-- Almost everywhere on `(0, 1)`, `deriv2Lp u` agrees with the weak gradient of
`Wkp.derivW1pL 0 1 2 u`. -/
theorem gradient_derivW1pL_ae_eq_deriv2Lp (u : W22Unit) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] deriv2Lp u :=
  (TauCeti.Wkp.gradient_derivW1pL_ae u).trans (deriv2Lp_ae_eq_iteratedGradient u).symm

/-- Fundamental theorem of calculus for `derivFun u` and `deriv2Lp u` on `[0, 1]`. -/
theorem integral_deriv2Lp_eq_derivFun_sub (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ r in s..t, deriv2Lp u r = derivFun u t - derivFun u s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (TauCeti.Wkp.derivW1pL 0 1 2 u) ⟨s, hs⟩ ⟨t, ht⟩
  have hcongr : ∫ r in s..t, (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 1 2 u) : ℝ → ℝ) r =
      ∫ r in s..t, deriv2Lp u r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 (gradient_derivW1pL_ae_eq_deriv2Lp u)
    filter_upwards [hIoo, volume.ae_ne 0, volume.ae_ne 1] with r hr h0 h1 hr_mem
    have hrIcc : r ∈ Icc (0 : ℝ) 1 := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr_mem
    exact hr ⟨lt_of_le_of_ne hrIcc.1 h0.symm, lt_of_le_of_ne hrIcc.2 h1⟩
  rw [← hcongr, hftc, derivFun_of_mem_Icc u ht, derivFun_of_mem_Icc u hs, derivRep_def,
    TauCeti.Wkp.derivIntervalRepresentativeL_def]

/-- `deriv2Lp u` is square-integrable (`MemLp · 2`) on `(0, 1)`. -/
theorem memLp_deriv2Lp (u : W22Unit) :
    MemLp (deriv2Lp u) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Lp.memLp (deriv2Lp u)

/-- `(deriv2Lp u)^2` is integrable on `(0, 1)`. -/
theorem integrable_deriv2Lp_sq (u : W22Unit) :
    Integrable (fun x ↦ deriv2Lp u x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_deriv2Lp u).integrable_norm_pow (by norm_num)

/-- `deriv2Lp u` is integrable on `(0, 1)`. -/
theorem integrable_deriv2Lp (u : W22Unit) :
    Integrable (deriv2Lp u) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (memLp_deriv2Lp u).integrable one_le_two

/-! ### Piecewise-`C²` `W^{2,2}(0, 1)` constructor -/

/-- **Piecewise-`C²` constructor for `W^{2,2}(0, 1)` with `L²` weak second derivative.**
If `f : ℝ → ℝ` is continuous on `[0, 1]`, has classical derivative `f'` on `(0, 1)` with `f'`
continuous on `[0, 1]`, and `f'' : ℝ → ℝ` satisfies `MemLp f'' 2` on `(0, 1)` and
`f' t - f' s = ∫ r in s..t, f'' r` for all `s, t ∈ [0, 1]`, then there exists `u ∈ W^{2,2}(0, 1)`
with `valFun u = f` on `[0, 1]`, `derivFun u = f'` on `[0, 1]`, and `deriv2Lp u =ᵐ f''` on `(0, 1)`.
-/
theorem exists_w22_of_ftc_memLp {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf''_memLp : MemLp f'' 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' s = ∫ r in s..t, f'' r) :
    ∃ u : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun u x = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun u x = f' x) ∧
      (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f'' := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hf_memLp : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hf'_memLp : MemLp f' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hf'_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hd1 : TauCeti.HasWeakLineDerivOn volume omega01 f f' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hf_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      (hf'_cont.mono Ioo_subset_Icc_self |>.locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hderiv1 x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hf''_int : IntegrableOn f'' (Ioo (0 : ℝ) 1) volume := hf''_memLp.integrable one_le_two
  have hd2 : TauCeti.HasWeakLineDerivOn volume omega01 f' f'' 1 := by
    have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := omega01)
      (v := (1 : ℝ)) (f' 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf''_int)
    refine (h0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add f''))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := hftc2 0 (left_mem_Icc.2 zero_le_one) t (Ioo_subset_Icc_self ht)
    dsimp only [Pi.add_apply]
    linarith
  obtain ⟨u, hu0, hu1, hu2⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn (a := 0) (b := 1) (p := 2)
      hf_memLp hf'_memLp hf''_memLp hd1 hd2
  let u' : W22Unit := u
  have hval_eq : valRep u' = ⟨fun x : Icc (0 : ℝ) 1 ↦ f x, hf_cont.domRestrict⟩ := by
    rw [valRep_def, TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one,
      TauCeti.Wkp.value_firstOrder 1 u']
    filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    rfl
  have hderiv_eq : derivRep u' = ⟨fun x : Icc (0 : ℝ) 1 ↦ f' x, hf'_cont.domRestrict⟩ := by
    rw [derivRep_def, TauCeti.Wkp.derivIntervalRepresentativeL_def,
      TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one, TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hu1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxI)]
    rfl
  refine ⟨u', fun x hx ↦ ?_, fun x hx ↦ ?_, (deriv2Lp_ae_eq_iteratedGradient u').trans hu2⟩
  · rw [valFun_of_mem_Icc u' hx, hval_eq]; rfl
  · rw [derivFun_of_mem_Icc u' hx, hderiv_eq]; rfl

/-- **Piecewise-`C²` constructor for `W^{2,2}(0, 1)`.**
If `f : ℝ → ℝ` is continuous on `[0, 1]`, has classical derivative `f'` on `(0, 1)` with `f'`
continuous on `[0, 1]`, and `f'' : ℝ → ℝ` is bounded and measurable on `(0, 1)` such that
`f' t - f' s = ∫ r in s..t, f'' r` for all `s, t ∈ [0, 1]`, then there exists `u ∈ W^{2,2}(0, 1)`
with `valFun u = f` on `[0, 1]`, `derivFun u = f'` on `[0, 1]`, and `deriv2Lp u =ᵐ f''` on `(0, 1)`.
-/
theorem exists_w22_of_ftc {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf''_meas : AEStronglyMeasurable f'' (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf''_bnd : ∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, ‖f'' x‖ ≤ C)
    (hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' s = ∫ r in s..t, f'' r) :
    ∃ u : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun u x = f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun u x = f' x) ∧
      (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f'' := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := hf''_bnd
  have hf''_memLp : MemLp f'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hf''_meas C ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hC))
  exact exists_w22_of_ftc_memLp hf_cont hf'_cont hderiv1 hf''_memLp hftc2

private theorem exists_constW22_aux (c : ℝ) :
    ∃ u : W22Unit,
      (∀ x ∈ Icc (0 : ℝ) 1, valFun u x = c) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, derivFun u x = 0) ∧
      (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
  exists_w22_of_ftc (f := fun _ ↦ c) (f' := fun _ ↦ 0) (f'' := fun _ ↦ 0)
    continuousOn_const continuousOn_const (fun x _ ↦ hasDerivAt_const x c)
    aestronglyMeasurable_const ⟨0, fun _ _ ↦ by simp⟩ (fun _ _ _ _ ↦ by simp)

/-- Constant function `x ↦ c` as an element of `W^{2,2}(0, 1)`. -/
@[no_expose] def constW22 (c : ℝ) : W22Unit :=
  (exists_constW22_aux c).choose

/-- Everywhere, `valFun (constW22 c) x = c`. -/
@[simp]
theorem valFun_constW22 (c : ℝ) (x : ℝ) : valFun (constW22 c) x = c := by
  have h := (exists_constW22_aux c).choose_spec.1
    (projIcc 0 1 zero_le_one x) (projIcc 0 1 zero_le_one x).2
  change valFun (exists_constW22_aux c).choose x = c
  rwa [valFun_of_mem_Icc (exists_constW22_aux c).choose (projIcc 0 1 zero_le_one x).2] at h

/-- Everywhere, `derivFun (constW22 c) x = 0`. -/
@[simp]
theorem derivFun_constW22 (c : ℝ) (x : ℝ) : derivFun (constW22 c) x = 0 := by
  have h := (exists_constW22_aux c).choose_spec.2.1
    (projIcc 0 1 zero_le_one x) (projIcc 0 1 zero_le_one x).2
  change derivFun (exists_constW22_aux c).choose x = 0
  rwa [derivFun_of_mem_Icc (exists_constW22_aux c).choose (projIcc 0 1 zero_le_one x).2] at h

/-- Almost everywhere on `(0, 1)`, `deriv2Lp (constW22 c)` is `0`. -/
theorem deriv2Lp_constW22_ae (c : ℝ) :
    (deriv2Lp (constW22 c) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
  (exists_constW22_aux c).choose_spec.2.2

@[simp]
theorem deriv2Lp_constW22 (c : ℝ) : deriv2Lp (constW22 c) = 0 := by
  apply Lp.ext
  exact (deriv2Lp_constW22_ae c).trans (Lp.coeFn_zero ℝ 2 _).symm

/-! ### Reflection symmetry, admissible set `𝒜_sym(h)`, and energy `ℰ_θ` -/

/-- Reflection symmetry `u(1 - x) = u(x)` on `[0, 1]` for `u ∈ W^{2,2}(0, 1)`. -/
def IsSymmetricGraph (u : W22Unit) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, valFun u (1 - x) = valFun u x

/-- Unfolding lemma for `Papers.arxiv_2610_34447.IsSymmetricGraph`. -/
theorem isSymmetricGraph_def (u : W22Unit) :
    IsSymmetricGraph u ↔ ∀ x ∈ Icc (0 : ℝ) 1, valFun u (1 - x) = valFun u x := Iff.rfl

/-- Antisymmetry of the first derivative `u'(1 - x) = -u'(x)` on `[0, 1]` for symmetric
`u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.derivFun_one_sub {u : W22Unit} (hsym : IsSymmetricGraph u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivFun u (1 - x) = -derivFun u x := by
  have hIoo : EqOn (fun t ↦ derivFun u (1 - t)) (fun t ↦ -derivFun u t) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd_comp : HasDerivAt (fun s : ℝ ↦ valFun u (1 - s)) (-derivFun u (1 - t)) t := by
      have hd1 := (hasDerivAt_valFun u h1t).comp t ((hasDerivAt_id t).const_sub 1)
      refine hd1.congr_deriv ?_
      ring
    have heq : (fun s : ℝ ↦ valFun u (1 - s)) =ᶠ[𝓝 t] valFun u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hsym s (Ioo_subset_Icc_self hs)
    have hd2 := hd_comp.congr_of_eventuallyEq heq.symm
    have huniq := hd2.unique (hasDerivAt_valFun u ht)
    linarith
  have hcontL : Continuous (fun t ↦ derivFun u (1 - t)) :=
    (continuous_derivFun u).comp (continuous_const.sub continuous_id)
  have hcontR : Continuous (fun t ↦ -derivFun u t) :=
    (continuous_derivFun u).neg
  have hclosure : closure (Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 := closure_Ioo zero_ne_one
  have heqOn : EqOn (fun t ↦ derivFun u (1 - t)) (fun t ↦ -derivFun u t)
      (closure (Ioo (0 : ℝ) 1)) :=
    hIoo.closure hcontL hcontR
  rw [hclosure] at heqOn
  exact heqOn hx

/-- At the midpoint `1 / 2`, a symmetric `W^{2,2}(0, 1)` function has vanishing derivative
`u'(1 / 2) = 0`. -/
theorem IsSymmetricGraph.derivFun_half {u : W22Unit} (hsym : IsSymmetricGraph u) :
    derivFun u (1 / 2) = 0 := by
  have h := hsym.derivFun_one_sub (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12] at h
  linarith

/-- Evenness of the weak second derivative `u''(1 - x) = u''(x)` a.e. on `(0, 1)` for symmetric
`u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.deriv2Lp_comp_one_sub_ae {u : W22Unit} (hsym : IsSymmetricGraph u) :
    (fun x ↦ deriv2Lp u (1 - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv2Lp u := by
  have hintL : IntegrableOn (fun x ↦ deriv2Lp u (1 - x)) (Ioo (0 : ℝ) 1) volume := by
    have hfull : Integrable (fun x ↦ (Ioo (0 : ℝ) 1).indicator (deriv2Lp u) (1 - x)) volume := by
      have h1 : Integrable ((Ioo (0 : ℝ) 1).indicator (deriv2Lp u)) volume :=
        (integrable_indicator_iff measurableSet_Ioo).2 (integrable_deriv2Lp u)
      exact h1.comp_sub_left 1
    refine (integrable_indicator_iff measurableSet_Ioo).1 (hfull.congr (Eventually.of_forall
      fun x ↦ ?_))
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [hx, h1x]
    · have h1x : 1 - x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hx, h1x]
  have hdiff_int : LocallyIntegrableOn (fun x ↦ deriv2Lp u (1 - x) - deriv2Lp u x)
      (Ioo (0 : ℝ) 1) volume :=
    (hintL.sub (integrable_deriv2Lp u)).locallyIntegrableOn
  have hftc_prim : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..x, (deriv2Lp u (1 - r) - deriv2Lp u r) = 0 := by
    intro x hx
    have h1 : ∫ r in (0 : ℝ)..x, deriv2Lp u r = derivFun u x - derivFun u 0 :=
      integral_deriv2Lp_eq_derivFun_sub u (left_mem_Icc.2 zero_le_one) hx
    have h2 : ∫ r in (0 : ℝ)..x, deriv2Lp u (1 - r) = derivFun u x - derivFun u 0 := by
      have hc := intervalIntegral.integral_comp_sub_left (deriv2Lp u) (1 : ℝ) (a := 0) (b := x)
      rw [hc, sub_zero, intervalIntegral.integral_symm 1 (1 - x)]
      have h1x_mem : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hftc_rev := integral_deriv2Lp_eq_derivFun_sub u (right_mem_Icc.2 zero_le_one) h1x_mem
      rw [hftc_rev]
      have h0 := hsym.derivFun_one_sub (x := 0) (left_mem_Icc.2 zero_le_one)
      rw [sub_zero] at h0
      have hxx := hsym.derivFun_one_sub hx
      linarith
    have hsub_uIcc : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2
    have hint1 : IntervalIntegrable (fun r ↦ deriv2Lp u (1 - r)) volume 0 x :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hintL).mono_set hsub_uIcc
    have hint2 : IntervalIntegrable (deriv2Lp u) volume 0 x :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrable_deriv2Lp u)).mono_set hsub_uIcc
    rw [intervalIntegral.integral_sub hint1 hint2, h2, h1, sub_self]
  have hw : TauCeti.HasWeakLineDerivOn volume omega01
      (fun x ↦ ∫ r in (0 : ℝ)..x, (deriv2Lp u (1 - r) - deriv2Lp u r))
      (fun x ↦ deriv2Lp u (1 - x) - deriv2Lp u x) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hintL.sub (integrable_deriv2Lp u))
  have hw0 : TauCeti.HasWeakLineDerivOn volume omega01 (fun _ : ℝ ↦ (0 : ℝ))
      (fun x ↦ deriv2Lp u (1 - x) - deriv2Lp u x) 1 := by
    refine hw.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hftc_prim x (Ioo_subset_Icc_self hx)
  have htest : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo (0 : ℝ) 1 →
      ∫ x, g x • (deriv2Lp u (1 - x) - deriv2Lp u x) = 0 := by
    intro g hg hgc hgs
    have htest_fn := hw0.integral_lineDeriv_smul_eq_neg_integral_smul ⟨g, hg, hgc, hgs⟩
    simp only [smul_zero, MeasureTheory.integral_zero] at htest_fn
    exact neg_eq_zero.mp htest_fn.symm
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_int htest
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hae] with x hx
  exact sub_eq_zero.mp hx

/-- The symmetric admissible set
`𝒜_sym(h) = {u ∈ W^{2,2}(0, 1) : u = u(1 - ·), u(0) = u(1) = h}`
(`AltCaffarelliElastica.tex`, eq. (1.2)). -/
def admissibleSym (h : ℝ) : Set W22Unit :=
  {u : W22Unit | IsSymmetricGraph u ∧ valFun u 0 = h ∧ valFun u 1 = h}

/-- Membership characterization for `Papers.arxiv_2610_34447.admissibleSym`. -/
@[grind =]
theorem mem_admissibleSym_iff {h : ℝ} {u : W22Unit} :
    u ∈ admissibleSym h ↔ IsSymmetricGraph u ∧ valFun u 0 = h ∧ valFun u 1 = h := Iff.rfl

/-- The constant function `constW22 h` belongs to `admissibleSym h`. -/
theorem constW22_mem_admissibleSym (h : ℝ) : constW22 h ∈ admissibleSym h :=
  ⟨fun _ _ ↦ by rw [valFun_constW22, valFun_constW22], valFun_constW22 h 0, valFun_constW22 h 1⟩

/-- `admissibleSym h` is nonempty for every `h : ℝ`. -/
theorem admissibleSym_nonempty (h : ℝ) : (admissibleSym h).Nonempty :=
  ⟨constW22 h, constW22_mem_admissibleSym h⟩

/-- The elastic bending energy
`ℬ(u) = ∫ x in Ioo 0 1, u''(x)^2 / (1 + u'(x)^2)^(5/2)` (,
`AltCaffarelliElastica.tex`, eq. (1.3)). -/
def bendingEnergy (u : W22Unit) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)

/-- Definitional formula for `Papers.arxiv_2610_34447.bendingEnergy`. -/
theorem bendingEnergy_def (u : W22Unit) :
    bendingEnergy u =
      ∫ x in Ioo (0 : ℝ) 1, deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) := rfl

/-- `ℬ(u)` rewritten as an interval integral on `0..1`. -/
theorem bendingEnergy_eq_intervalIntegral (u : W22Unit) :
    bendingEnergy u =
      ∫ x in (0 : ℝ)..1, deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) := by
  rw [bendingEnergy_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- The bending energy integrand is integrable on `(0, 1)` for every `u ∈ W^{2,2}(0, 1)`. -/
theorem integrableOn_bendingEnergy_integrand (u : W22Unit) :
    IntegrableOn (fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ))
      (Ioo (0 : ℝ) 1) volume := by
  refine (integrable_deriv2Lp_sq u).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · have hm1 : AEStronglyMeasurable (fun x ↦ deriv2Lp u x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (memLp_deriv2Lp u).aestronglyMeasurable.pow 2
    have hcont2 : Continuous (fun x ↦ ((1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ))⁻¹) :=
      ((continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const
        fun _ ↦ Or.inr (by norm_num)).inv₀ fun x ↦
          (Real.rpow_pos_of_pos (by positivity : 0 < 1 + derivFun u x ^ 2) _).ne'
    exact (hm1.mul hcont2.aestronglyMeasurable).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  · have hden : 1 ≤ (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) :=
      Real.one_le_rpow (by nlinarith [sq_nonneg (derivFun u x)]) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (by positivity) _))]
    exact div_le_self (sq_nonneg _) hden

/-- Nonnegativity `0 ≤ ℬ(u)`. -/
theorem bendingEnergy_nonneg (u : W22Unit) : 0 ≤ bendingEnergy u :=
  integral_nonneg fun _ ↦ div_nonneg (sq_nonneg _)
    (Real.rpow_nonneg (by positivity) _)

/-- On a constant function `constW22 c`, `ℬ(constW22 c) = 0`. -/
@[simp]
theorem bendingEnergy_constW22 (c : ℝ) : bendingEnergy (constW22 c) = 0 := by
  rw [bendingEnergy_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [deriv2Lp_constW22_ae c] with x hx
  have hx0 : deriv2Lp (constW22 c) x = 0 := hx
  rw [hx0]
  simp

/-- If `ℬ(u) = 0` and `u ∈ 𝒜_sym(h)`, then `u = constW22 h`. -/
theorem eq_constW22_of_bendingEnergy_eq_zero {h : ℝ} {u : W22Unit}
    (hu : u ∈ admissibleSym h) (hB : bendingEnergy u = 0) :
    u = constW22 h := by
  have hae_zero :
      (fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (integrableOn_bendingEnergy_integrand u)).1 hB
  have hd2_zero : (deriv2Lp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [hae_zero] with x hx
    have hden : (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + derivFun u x ^ 2) _).ne'
    have hsq0 : deriv2Lp u x ^ 2 = 0 := (div_eq_zero_iff.1 hx).resolve_right hden
    exact sq_eq_zero_iff.1 hsq0
  have hd1_zero : ∀ x ∈ Icc (0 : ℝ) 1, derivFun u x = 0 := by
    intro x hx
    have hftc := integral_deriv2Lp_eq_derivFun_sub u hx (⟨by norm_num, by norm_num⟩ :
      (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
    have hint0 : ∫ r in x..(1 / 2 : ℝ), deriv2Lp u r = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) ?_).trans
        intervalIntegral.integral_zero
      have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 hd2_zero
      filter_upwards [hIoo, volume.ae_ne 0, volume.ae_ne 1] with r hr h0 h1 hr_mem
      have hrIcc : r ∈ Icc (0 : ℝ) 1 :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc hx ⟨by norm_num, by norm_num⟩) hr_mem
      exact hr ⟨lt_of_le_of_ne hrIcc.1 h0.symm, lt_of_le_of_ne hrIcc.2 h1⟩
    rw [hint0, hu.1.derivFun_half] at hftc
    linarith
  apply ext_valFun
  intro x hx
  have hftc := integral_derivFun_eq_sub u (left_mem_Icc.2 zero_le_one) hx
  have hint0 : ∫ r in (0 : ℝ)..x, derivFun u r = 0 := by
    refine intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun r hr ↦ ?_) |>.trans
      intervalIntegral.integral_zero
    exact hd1_zero r (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) hx hr)
  rw [hint0, hu.2.1] at hftc
  rw [valFun_constW22]
  linarith

/-- Symmetry splitting `ℬ(u) = 2 * ∫ x in 0..(1/2), u''(x)^2 / (1 + u'(x)^2)^(5/2)` for symmetric
`u ∈ W^{2,2}(0, 1)`. -/
theorem IsSymmetricGraph.bendingEnergy_eq_two_mul_half {u : W22Unit} (hsym : IsSymmetricGraph u) :
    bendingEnergy u =
      2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)
  have hF_int : IntervalIntegrable F volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (integrableOn_bendingEnergy_integrand u)
  have hsubL : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsubR : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF_int.mono_set hsubL) (hF_int.mono_set hsubR)
  have hsym_int : ∫ x in (1 / 2 : ℝ)..1, F x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), F x := by
    have hc := intervalIntegral.integral_comp_sub_left F (1 : ℝ) (a := 0) (b := 1 / 2)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [sub_zero, h12] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr_ae ?_
    have hd2_ae := (ae_restrict_iff' measurableSet_Ioo).1 hsym.deriv2Lp_comp_one_sub_ae
    filter_upwards [hd2_ae, volume.ae_ne 0] with x hx h0 hx_mem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx_mem
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_mem.1, by linarith [hx_mem.2]⟩
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hxIoo
    dsimp only [F]
    rw [hx hxIoo, hsym.derivFun_one_sub hxIcc, neg_sq]
  rw [bendingEnergy_eq_intervalIntegral]
  change ∫ x in (0 : ℝ)..1, F x = 2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), F x
  linarith

/-- The positivity Lebesgue measure `|{x ∈ (0, 1) : u(x) > 0}|`. -/
def posMeasure (u : W22Unit) : ℝ :=
  volume.real {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x}

/-- Definitional formula for `Papers.arxiv_2610_34447.posMeasure`. -/
theorem posMeasure_def (u : W22Unit) :
    posMeasure u = volume.real {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} := rfl

/-- Nonnegativity `0 ≤ |{u > 0}|`. -/
theorem posMeasure_nonneg (u : W22Unit) : 0 ≤ posMeasure u :=
  measureReal_nonneg

/-- Upper bound `|{u > 0}| ≤ 1`. -/
theorem posMeasure_le_one (u : W22Unit) : posMeasure u ≤ 1 := by
  rw [posMeasure_def]
  have hsub : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} ⊆ Ioo (0 : ℝ) 1 := sep_subset _ _
  have hle : volume.real {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} ≤ volume.real (Ioo (0 : ℝ) 1) :=
    measureReal_mono hsub (by simp)
  simpa [measureReal_def] using hle

/-- If `0 < c`, then `posMeasure (constW22 c) = 1`. -/
theorem posMeasure_constW22_of_pos {c : ℝ} (hc : 0 < c) :
    posMeasure (constW22 c) = 1 := by
  rw [posMeasure_def]
  have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun (constW22 c) x} = Ioo (0 : ℝ) 1 := by
    ext x
    simp [hc]
  rw [hset, measureReal_def, Real.volume_Ioo]
  norm_num

/-- The elastic Alt-Caffarelli energy `ℰ_θ(u) = ℬ(u) + θ |{u > 0}|`
(`AltCaffarelliElastica.tex`, eq. (1.1)). -/
def altCaffarelliEnergy (θ : ℝ) (u : W22Unit) : ℝ :=
  bendingEnergy u + θ * posMeasure u

/-- Definitional formula for `Papers.arxiv_2610_34447.altCaffarelliEnergy`. -/
theorem altCaffarelliEnergy_def (θ : ℝ) (u : W22Unit) :
    altCaffarelliEnergy θ u = bendingEnergy u + θ * posMeasure u := rfl

/-- For `θ ≥ 0`, `ℰ_θ(u) ≥ 0`. -/
theorem altCaffarelliEnergy_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (u : W22Unit) :
    0 ≤ altCaffarelliEnergy θ u :=
  add_nonneg (bendingEnergy_nonneg u) (mul_nonneg hθ (posMeasure_nonneg u))

/-- On `constW22 h` (`h > 0`), `ℰ_θ(constW22 h) = θ`. -/
theorem altCaffarelliEnergy_constW22_of_pos (θ : ℝ) {h : ℝ} (hh : 0 < h) :
    altCaffarelliEnergy θ (constW22 h) = θ := by
  rw [altCaffarelliEnergy_def, bendingEnergy_constW22, posMeasure_constW22_of_pos hh, mul_one,
    zero_add]

/-- The infimal energy `inf_{u ∈ 𝒜_sym(h)} ℰ_θ(u)` defined via `sInf` on the image set. -/
def infEnergy (θ h : ℝ) : ℝ :=
  sInf (altCaffarelliEnergy θ '' admissibleSym h)

/-- Definitional formula for `Papers.arxiv_2610_34447.infEnergy`. -/
theorem infEnergy_def (θ h : ℝ) :
    infEnergy θ h = sInf (altCaffarelliEnergy θ '' admissibleSym h) := rfl

/-- For `θ ≥ 0`, the image `altCaffarelliEnergy θ '' admissibleSym h` is bounded below by `0`. -/
theorem bddBelow_image_altCaffarelliEnergy {θ : ℝ} (hθ : 0 ≤ θ) (h : ℝ) :
    BddBelow (altCaffarelliEnergy θ '' admissibleSym h) :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; exact altCaffarelliEnergy_nonneg hθ u⟩

/-- Lower bound `infEnergy θ h ≤ altCaffarelliEnergy θ u` for any `u ∈ admissibleSym h`
(`θ ≥ 0`). -/
theorem infEnergy_le_of_mem {θ h : ℝ} (hθ : 0 ≤ θ) {u : W22Unit} (hu : u ∈ admissibleSym h) :
    infEnergy θ h ≤ altCaffarelliEnergy θ u :=
  csInf_le (bddBelow_image_altCaffarelliEnergy hθ h) ⟨u, hu, rfl⟩

/-- Greatest-lower-bound criterion `c ≤ infEnergy θ h`. -/
theorem le_infEnergy_iff {θ h c : ℝ} (hθ : 0 ≤ θ) :
    c ≤ infEnergy θ h ↔ ∀ u ∈ admissibleSym h, c ≤ altCaffarelliEnergy θ u := by
  rw [infEnergy_def, le_csInf_iff (bddBelow_image_altCaffarelliEnergy hθ h)
    ((admissibleSym_nonempty h).image _)]
  exact ⟨fun H u hu ↦ H (altCaffarelliEnergy θ u) ⟨u, hu, rfl⟩,
    fun H _ ⟨u, hu, heq⟩ ↦ heq ▸ H u hu⟩

/-- Predicate that `u` is a minimizer of `ℰ_θ` in `𝒜_sym(h)`. -/
def IsMinimizer (θ h : ℝ) (u : W22Unit) : Prop :=
  u ∈ admissibleSym h ∧ IsMinOn (altCaffarelliEnergy θ) (admissibleSym h) u

/-- Characterization of `IsMinimizer θ h u` by pairwise comparison on `admissibleSym h`. -/
theorem isMinimizer_iff {θ h : ℝ} {u : W22Unit} :
    IsMinimizer θ h u ↔ u ∈ admissibleSym h ∧
      ∀ v ∈ admissibleSym h, altCaffarelliEnergy θ u ≤ altCaffarelliEnergy θ v :=
  ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, fun _ hv ↦ hmin hv⟩, fun ⟨hu, hmin⟩ ↦ ⟨hu, fun v hv ↦ hmin v hv⟩⟩

/-- For `θ ≥ 0`, `u` is a minimizer iff `u ∈ admissibleSym h` and `ℰ_θ(u) = infEnergy θ h`. -/
theorem isMinimizer_iff_eq_infEnergy {θ h : ℝ} (hθ : 0 ≤ θ) {u : W22Unit} :
    IsMinimizer θ h u ↔ u ∈ admissibleSym h ∧ altCaffarelliEnergy θ u = infEnergy θ h := by
  rw [isMinimizer_iff]
  refine ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, le_antisymm ?_ (infEnergy_le_of_mem hθ hu)⟩,
    fun ⟨hu, heq⟩ ↦ ⟨hu, fun _ hv ↦ heq ▸ infEnergy_le_of_mem hθ hv⟩⟩
  exact (le_infEnergy_iff hθ).2 hmin

/-! ### Boundedness, weak sequential compactness, and `C¹([0, 1])` convergence -/

/-- Norm control in `W^{2,2}(0, 1)` from `L²` bounds on `valFun`, `derivFun`, and `deriv2Lp`. -/
theorem isBounded_of_c0_c1_deriv2_bounds {u : ℕ → W22Unit} {M₀ M₁ M₂ : ℝ}
    (hM₀ : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |valFun (u n) x| ≤ M₀)
    (hM₁ : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, |derivFun (u n) x| ≤ M₁)
    (hM₂ : ∀ n, ∫ x in Ioo (0 : ℝ) 1, deriv2Lp (u n) x ^ 2 ≤ M₂) :
    IsBounded (range u) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  have hM₁_nn : 0 ≤ max M₁ 0 := le_max_right _ _
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max M₀ 0 + max M₁ 0 + Real.sqrt (max M₂ 0), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hval_le : ‖TauCeti.Wkp.value 2 (u n)‖ ≤ max M₀ 0 := by
    have hsq : ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.Wkp.value 2 (u n) x‖ ^ 2 =
        ‖TauCeti.Wkp.value 2 (u n)‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.value 2 (u n))
    have hint_le : ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.Wkp.value 2 (u n) x‖ ^ 2 ≤ (max M₀ 0) ^ 2 := by
      have hae : (fun x ↦ ‖TauCeti.Wkp.value 2 (u n) x‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun x ↦ valFun (u n) x ^ 2 := by
        filter_upwards [value_ae_eq_valFun (u n)] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      have h1 : ∫ x in Ioo (0 : ℝ) 1, valFun (u n) x ^ 2 ≤
          ∫ _x in Ioo (0 : ℝ) 1, (max M₀ 0) ^ 2 := by
        refine setIntegral_mono_on
          (((continuous_valFun (u n)).pow 2).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
        rw [← sq_abs (valFun (u n) x)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hM₀ n x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)) 2
      simpa [measureReal_def] using h1
    rw [hsq] at hint_le
    nlinarith [norm_nonneg (TauCeti.Wkp.value 2 (u n)), hM₀_nn]
  have hgrad_le : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n))‖ ≤ max M₁ 0 := by
    have hsq : ∫ x in Ioo (0 : ℝ) 1,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n)) x‖ ^ 2 =
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n))‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n)))
    have hint_le : ∫ x in Ioo (0 : ℝ) 1,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n)) x‖ ^ 2 ≤ (max M₁ 0) ^ 2 := by
      have hae : (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n)) x‖ ^ 2) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ derivFun (u n) x ^ 2 := by
        filter_upwards [gradient_ae_eq_derivFun (u n)] with x hx
        rw [hx, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hae]
      have h1 : ∫ x in Ioo (0 : ℝ) 1, derivFun (u n) x ^ 2 ≤
          ∫ _x in Ioo (0 : ℝ) 1, (max M₁ 0) ^ 2 := by
        refine setIntegral_mono_on
          (((continuous_derivFun (u n)).pow 2).continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
        rw [← sq_abs (derivFun (u n) x)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((hM₁ n x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)) 2
      simpa [measureReal_def] using h1
    rw [hsq] at hint_le
    nlinarith [norm_nonneg (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n))), hM₁_nn]
  have hiter_le : ‖TauCeti.Wkp.iteratedGradient 1 (u n)‖ ≤ Real.sqrt (max M₂ 0) := by
    have hsq : ∫ x in Ioo (0 : ℝ) 1, ‖TauCeti.Wkp.iteratedGradient 1 (u n) x‖ ^ 2 =
        ‖TauCeti.Wkp.iteratedGradient 1 (u n)‖ ^ 2 :=
      Lp.integral_norm_sq_eq_norm_sq (TauCeti.Wkp.iteratedGradient 1 (u n))
    have hae_op : (fun x ↦ ‖TauCeti.Wkp.iteratedGradient 1 (u n) x‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ deriv2Lp (u n) x ^ 2 := by
      filter_upwards [deriv2Lp_ae_eq_iteratedGradient (u n)] with x hx
      let A : ℝ →L[ℝ] ℝ := TauCeti.Wkp.iteratedGradient 1 (u n) x
      have hop : ‖A‖ = |A 1| := by
        apply le_antisymm
        · refine A.opNorm_le_bound (abs_nonneg (A 1)) fun v ↦ ?_
          have hv : A v = v * A 1 := by
            simpa only [smul_eq_mul, mul_one] using A.map_smul v (1 : ℝ)
          rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        · have h1 := A.le_opNorm (1 : ℝ)
          simpa only [Real.norm_eq_abs, abs_one, mul_one] using h1
      change ‖A‖ ^ 2 = deriv2Lp (u n) x ^ 2
      rw [hop, ← hx, sq_abs]
    have hint_le : ‖TauCeti.Wkp.iteratedGradient 1 (u n)‖ ^ 2 ≤ max M₂ 0 := by
      rw [← hsq, integral_congr_ae hae_op]
      exact (hM₂ n).trans (le_max_left _ _)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hint_le
  have hsum := TauCeti.Wkp.sumNormTwo_def (u n)
  rw [← TauCeti.Wkp.firstOrder_one (u n)] at hsum
  calc
    ‖u n‖ ≤ TauCeti.Wkp.sumNormTwo (u n) := TauCeti.Wkp.norm_le_sumNormTwo (u n)
    _ = ‖TauCeti.Wkp.value 2 (u n)‖ + ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u n))‖ +
          ‖TauCeti.Wkp.iteratedGradient 1 (u n)‖ := hsum
    _ ≤ max M₀ 0 + max M₁ 0 + Real.sqrt (max M₂ 0) := by linarith

/-- **Compactness of `derivRepL : W^{2,2}(0, 1) →L[ℝ] C([0, 1], ℝ)`.**
Since `derivRepL = intervalRepresentativeL ∘ derivW1pL` factors through `W^{1,2}(0, 1)` where
bounded sets are uniformly bounded and `1/2`-Hölder equicontinuous on `[0, 1]`, `derivRepL` maps
every bounded set in `W^{2,2}(0, 1)` into a relatively compact subset of `C([0, 1], ℝ)`. -/
theorem isCompact_closure_image_derivRepL {S : Set W22Unit} (hS : IsBounded S) :
    IsCompact (closure (derivRepL '' S)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hS
  let M : ℝ := max (‖derivRepL‖ * max R 0) 0
  let L : ℝ := max (‖deriv2L‖ * max R 0) 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  let e := ContinuousMap.equivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  let eh : C(Icc (0 : ℝ) 1, ℝ) ≃ₜ (Icc (0 : ℝ) 1 →ᵇ ℝ) :=
    e.toHomeomorphOfIsInducing
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ).isInducing
  let A : Set (Icc (0 : ℝ) 1 →ᵇ ℝ) := eh '' (derivRepL '' S)
  have hcomp_A : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro _ x ⟨_, ⟨u, huS, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have huR : ‖u‖ ≤ max R 0 := (hR u huS).trans (le_max_left _ _)
      have h1 : ‖derivRepL u x‖ ≤ ‖derivRepL u‖ := ContinuousMap.norm_coe_le_norm (derivRepL u) x
      have h2 : ‖derivRepL u‖ ≤ ‖derivRepL‖ * max R 0 :=
        (derivRepL.le_opNorm u).trans
          (mul_le_mul_of_nonneg_left huR (norm_nonneg derivRepL))
      exact (h1.trans h2).trans (le_max_left _ _)
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      let δ : ℝ := (ε / (L + 1)) ^ 2
      have hδ_pos : 0 < δ := by positivity
      refine ⟨δ, hδ_pos, ?_⟩
      intro x hx b
      obtain ⟨_, ⟨_, ⟨u, huS, rfl⟩, rfl⟩⟩ := b
      change dist (derivRep u x₀) (derivRep u x) < ε
      rw [Real.dist_eq, ← derivFun_of_mem_Icc u x₀.2, ← derivFun_of_mem_Icc u x.2]
      have hftc := integral_deriv2Lp_eq_derivFun_sub u x.2 x₀.2
      have huR : ‖u‖ ≤ max R 0 := (hR u huS).trans (le_max_left _ _)
      have hd2_norm : ‖deriv2Lp u‖ ≤ L := by
        have h1 : ‖deriv2L u‖ ≤ ‖deriv2L‖ * max R 0 :=
          (deriv2L.le_opNorm u).trans
            (mul_le_mul_of_nonneg_left huR (norm_nonneg deriv2L))
        exact h1.trans (le_max_left _ _)
      have hcs : |∫ r in x.1..x₀.1, deriv2Lp u r| ≤
          Real.sqrt |x₀.1 - x.1| * ‖deriv2Lp u‖ := by
        let J : Set ℝ := Ι x.1 x₀.1
        let J₀ : Set ℝ := J ∩ Ioo (0 : ℝ) 1
        have hJ₀_meas : MeasurableSet J₀ := measurableSet_uIoc.inter measurableSet_Ioo
        have hJ₀_fin : (volume.restrict (Ioo (0 : ℝ) 1)) J₀ ≠ ⊤ := measure_ne_top _ _
        let indLp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
          indicatorConstLp 2 hJ₀_meas hJ₀_fin (1 : ℝ)
        have hinner : ⟪indLp, deriv2Lp u⟫_ℝ = ∫ r in J, deriv2Lp u r := by
          rw [L2.inner_def]
          have hae_ind : (indLp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
              J₀.indicator (fun _ ↦ (1 : ℝ)) :=
            indicatorConstLp_coeFn
          have h1 : ∫ r, ⟪indLp r, deriv2Lp u r⟫_ℝ ∂volume.restrict (Ioo (0 : ℝ) 1) =
              ∫ r in Ioo (0 : ℝ) 1, J.indicator (deriv2Lp u) r := by
            refine integral_congr_ae ?_
            filter_upwards [hae_ind, ae_restrict_mem measurableSet_Ioo] with r hr hrI
            rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hr]
            by_cases hrJ : r ∈ J
            · have hrJ₀ : r ∈ J₀ := ⟨hrJ, hrI⟩
              simp [hrJ, hrJ₀]
            · have hrJ₀ : r ∉ J₀ := fun h ↦ hrJ h.1
              simp [hrJ, hrJ₀]
          rw [h1, MeasureTheory.integral_indicator measurableSet_uIoc,
            Measure.restrict_restrict measurableSet_uIoc]
          have hset_eq : (J ∩ Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] J := by
            have hsub1 : (J ∩ Ioo (0 : ℝ) 1 : Set ℝ) ⊆ J := inter_subset_left
            have hdiff_null : volume (J \ (J ∩ Ioo (0 : ℝ) 1)) = 0 := by
              refine measure_mono_null (fun r ⟨hrJ, hnot⟩ ↦ ?_)
                (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ)))
              have hrIcc := uIoc_subset_uIcc.trans (uIcc_subset_Icc x.2 x₀.2) hrJ
              rcases eq_or_lt_of_le hrIcc.1 with rfl | h0
              · exact Or.inl rfl
              · rcases eq_or_lt_of_le hrIcc.2 with rfl | h1
                · exact Or.inr rfl
                · exact absurd ⟨hrJ, ⟨h0, h1⟩⟩ hnot
            exact ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub1, measure_empty], hdiff_null⟩
          exact setIntegral_congr_set hset_eq
        have habs_int : |∫ r in x.1..x₀.1, deriv2Lp u r| = |⟪indLp, deriv2Lp u⟫_ℝ| := by
          rw [hinner]
          rcases le_total x.1 x₀.1 with hle | hge
          · rw [intervalIntegral.integral_of_le hle]
            simp only [J, uIoc_of_le hle]
          · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hge]
            simp only [J, uIoc_of_ge hge]
        have hnorm_ind : ‖indLp‖ ≤ Real.sqrt |x₀.1 - x.1| := by
          rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
            ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
          have hm : (volume.restrict (Ioo (0 : ℝ) 1)).real J₀ ≤ |x₀.1 - x.1| := by
            rw [measureReal_restrict_apply hJ₀_meas]
            have hsub : J₀ ∩ Ioo (0 : ℝ) 1 ⊆ J := fun r hr ↦ hr.1.1
            have hJ_fin : volume J ≠ ⊤ := by
              rw [show J = Ι x.1 x₀.1 from rfl, Real.volume_uIoc]
              exact ENNReal.ofReal_ne_top
            have hle := measureReal_mono hsub hJ_fin
            simpa [J, measureReal_def, Real.volume_uIoc, abs_sub_comm] using hle
          exact Real.sqrt_le_sqrt hm
        calc
          |∫ r in x.1..x₀.1, deriv2Lp u r| = |⟪indLp, deriv2Lp u⟫_ℝ| := habs_int
          _ ≤ ‖indLp‖ * ‖deriv2Lp u‖ := abs_real_inner_le_norm indLp (deriv2Lp u)
          _ ≤ Real.sqrt |x₀.1 - x.1| * ‖deriv2Lp u‖ :=
                mul_le_mul_of_nonneg_right hnorm_ind (norm_nonneg _)
      have hdist_lt : |x₀.1 - x.1| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hx
      have hsqrt_lt : Real.sqrt |x₀.1 - x.1| < ε / (L + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (L + 1))]
        exact Real.sqrt_lt_sqrt (abs_nonneg _) hdist_lt
      calc
        |derivFun u x₀.1 - derivFun u x.1| = |∫ r in x.1..x₀.1, deriv2Lp u r| := by
          rw [hftc]
        _ ≤ Real.sqrt |x₀.1 - x.1| * ‖deriv2Lp u‖ := hcs
        _ ≤ Real.sqrt |x₀.1 - x.1| * L :=
              mul_le_mul_of_nonneg_left hd2_norm (Real.sqrt_nonneg _)
        _ ≤ (ε / (L + 1)) * L :=
              mul_le_mul_of_nonneg_right hsqrt_lt.le hL_nn
        _ < (ε / (L + 1)) * (L + 1) :=
              mul_lt_mul_of_pos_left (lt_add_one L) (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
  have himg : eh.symm '' closure A = closure (derivRepL '' S) := by
    dsimp only [A]
    rw [eh.symm.image_closure, Set.image_image]
    simp
  rw [← himg]
  exact hcomp_A.image eh.symm.continuous

/-- **Weak sequential compactness in `W^{2,2}(0, 1)` with compact embedding into `C¹([0, 1])`.**
Every norm-bounded sequence `(u_n)` in `W^{2,2}(0, 1)` admits a subsequence `(u_{φ n})` and a limit
`u_* ∈ W^{2,2}(0, 1)` such that:
1. `valRep (u_{φ n}) → valRep u_*` uniformly in `C([0, 1], ℝ)`,
2. `derivRep (u_{φ n}) → derivRep u_*` uniformly in `C([0, 1], ℝ)`, and
3. for every `w ∈ L²(0, 1)`, `∫_{(0,1)} w * deriv2Lp (u_{φ n}) → ∫_{(0,1)} w * deriv2Lp u_*`. -/
theorem exists_subseq_weak_and_c1_convergent {u : ℕ → W22Unit} (hbnd : IsBounded (range u)) :
    ∃ uStar : W22Unit, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ valRep (u (φ n))) atTop (𝓝 (valRep uStar)) ∧
      Tendsto (fun n ↦ derivRep (u (φ n))) atTop (𝓝 (derivRep uStar)) ∧
      ∀ w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp (u (φ n)) x)
          atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp uStar x)) := by
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨uStar, φ, hφ, hweak⟩ :=
    TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace hp1 hp_top 2 hbnd
  have hcomp_lo : IsCompactOperator
      (TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := omega01) (p := 2) 1) :=
    TauCeti.Wkp.isCompactOperator_lowerOrderL_interval hp_top zero_lt_one 1
  have hK_lo : IsCompact (closure (TauCeti.Wkp.lowerOrderL 1 '' range u)) :=
    hcomp_lo.isCompact_closure_image_of_bounded hbnd
  have hweak_lo : Tendsto
      (fun n ↦ toWeakSpace ℝ (TauCeti.Wkp volume omega01 2 1)
        (TauCeti.Wkp.lowerOrderL 1 (u (φ n))))
      atTop (𝓝 (toWeakSpace ℝ (TauCeti.Wkp volume omega01 2 1)
        (TauCeti.Wkp.lowerOrderL 1 uStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro f
    exact hweak (f.comp (TauCeti.Wkp.lowerOrderL 1))
  have hstrong_lo : Tendsto (fun n ↦ TauCeti.Wkp.lowerOrderL 1 (u (φ n)))
      atTop (𝓝 (TauCeti.Wkp.lowerOrderL 1 uStar)) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK_lo
      (Eventually.of_forall fun n ↦ subset_closure ⟨u (φ n), mem_range_self _, rfl⟩)
      hweak_lo
  have hval_tendsto : Tendsto (fun n ↦ valRep (u (φ n))) atTop (𝓝 (valRep uStar)) := by
    have heq : ∀ w : W22Unit, valRep w =
        TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
          (TauCeti.Wkp.lowerOrderL 1 w) := fun w ↦ by
      rw [valRep_def, TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.lowerOrderL_apply]
    simp_rw [heq]
    exact ((TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one).continuous.tendsto _).comp
      hstrong_lo
  have hK_deriv : IsCompact (closure (derivRepL '' range u)) :=
    isCompact_closure_image_derivRepL hbnd
  have hweak_deriv : Tendsto
      (fun n ↦ toWeakSpace ℝ C(Icc (0 : ℝ) 1, ℝ) (derivRepL (u (φ n))))
      atTop (𝓝 (toWeakSpace ℝ C(Icc (0 : ℝ) 1, ℝ) (derivRepL uStar))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro f
    exact hweak (f.comp derivRepL)
  have hderiv_tendsto : Tendsto (fun n ↦ derivRep (u (φ n))) atTop (𝓝 (derivRep uStar)) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK_deriv
      (Eventually.of_forall fun n ↦ subset_closure ⟨u (φ n), mem_range_self _, rfl⟩)
      hweak_deriv
  refine ⟨uStar, φ, hφ, hval_tendsto, hderiv_tendsto, fun w ↦ ?_⟩
  let Φw : StrongDual ℝ W22Unit := (innerSL ℝ w).comp deriv2L
  have hΦw_apply : ∀ v : W22Unit, Φw v = ∫ x in Ioo (0 : ℝ) 1, w x * deriv2Lp v x := by
    intro v
    change ⟪w, deriv2Lp v⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]
  simp_rw [← hΦw_apply]
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) Φw

end Papers.arxiv_2610_34447
