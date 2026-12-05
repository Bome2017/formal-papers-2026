module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter V Dovbush, Steven G Krantz, "A
   Canonical Characterization of Normal Functions", arXiv:2601.20603,
   https://arxiv.org/abs/2601.20603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Spherical Lift and Spherical Derivatives of Meromorphic and Holomorphic Functions

This module formalizes the spherical lift and the meromorphic spherical derivative from
Peter V. Dovbush and Steven G. Krantz, *A Canonical Characterization of Normal Functions*
(`arXiv:2601.20603`, `separate-normality.tex`), and connects
`sphericalMu` with the canonical multivariate Levi-form spherical derivative
`Complex.sphericalDeriv` from `PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative`:

1. **Canonical spherical lift (`meromorphicToSphere`)**: lifts a meromorphic function
   `f : ℂ → ℂ` on an open set `U ⊆ ℂ` to a continuous map `U → OnePoint ℂ` by sending poles to
   `∞` and regular points to the coerced value of `toMeromorphicNFOn f U`. Includes continuity on
   open domains (`continuousOn_meromorphicToSphere`) and behavior under pointwise inversion
   (`meromorphicToSphere_inv`).
2. **Meromorphic spherical derivative (`sphericalMu`)**: defines
   `μ(f)(z) = 2 ‖(toMeromorphicNFOn f U)'(z)‖ / (1 + ‖toMeromorphicNFOn f U z‖²)` at non-poles
   and `2 ‖(toMeromorphicNFOn f⁻¹ U)'(z)‖` at poles, proves invariance under inversion
   (`sphericalMu_inv`), the punctured-neighborhood limit characterization
   (`tendsto_sphericalMu_nhdsNE`), continuity on open domains
   (`continuousOn_sphericalMu`), the holomorphic chain rule
   (`sphericalMu_comp_analyticAt`), and the compatibility identity
   `sphericalMu_eq_two_mul_sphericalDeriv` relating `sphericalMu` to `Complex.sphericalDeriv`.

## Main declarations

* `meromorphicToSphere`, `meromorphicToSphere_def`,
  `meromorphicToSphere_apply_of_nonneg_order`,
  `meromorphicToSphere_apply_of_neg_order`,
  `meromorphicToSphere_eq_coe_of_analyticAt`,
  `meromorphicToSphere_eq_coe_of_analyticOnNhd`,
  `continuousOn_meromorphicToSphere`, `meromorphicToSphere_inv`,
  `meromorphicToSphere_inv_of_order_eq_top`
* `sphericalMu`, `sphericalMu_def`,
  `sphericalMu_apply_of_nonneg_order`, `sphericalMu_apply_of_neg_order`,
  `sphericalMu_nonneg`, `sphericalMu_eq_of_analyticAt`,
  `sphericalMu_eq_of_analyticOnNhd`, `tendsto_sphericalMu_nhdsNE`,
  `sphericalMu_inv`, `continuousOn_sphericalMu`,
  `sphericalMu_comp_of_analyticAt`, `sphericalMu_comp_analyticAt`,
  `sphericalMu_comp_analyticOnNhd`, `sphericalMu_eq_two_mul_sphericalDeriv`

## Source correspondence

Corresponds to `separate-normality.tex` (`arXiv:2601.20603v2`):
* Section 1 (`lines 99–155`, Theorems 1.1 and 1.3, Remark 1.2): `meromorphicToSphere`,
  `sphericalMu`, `tendsto_sphericalMu_nhdsNE`, `continuousOn_sphericalMu`.
* Section 2 (`lines 177–207`, eqs.  and ):
  `Complex.re_leviForm_log_one_add_norm_sq_self`, `Complex.sphericalDeriv`,
  `Complex.sSup_sqrt_re_leviForm_log_one_add_norm_sq_eq_sphericalDeriv`,
  `Complex.sphericalDeriv_complex_eq` (from
  `PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative`), and
  `sphericalMu_eq_two_mul_sphericalDeriv`.

## Formalization notes

None. Note that `sphericalMu` carries the factor `2` of the spherical chordal metric, whereas
`Complex.sphericalDeriv` (`lines 191–207`) uses the normalized Levi-form factor `1`, so
`sphericalMu f U z = 2 * Complex.sphericalDeriv f z`. Because `toMeromorphicNFOn` defaults to `0`
outside meromorphic domains, `sphericalMu_eq_of_analyticAt` and `sphericalMu_comp_analyticAt`
carry `MeromorphicOn` hypotheses matching the source setting of functions meromorphic on their
domain.
-/

@[expose] public section

namespace Papers.arxiv_2601_20603

open Complex Filter Function Metric Set Topology
open scoped OnePoint Pointwise

section SphericalLift

/-- Canonical spherical lift `U → OnePoint ℂ` of a function `f : ℂ → ℂ` on `U : Set ℂ`, sending
poles (`meromorphicOrderAt f z < 0`) to `∞` and non-poles to the coerced value of the normal form
`toMeromorphicNFOn f U z`. -/
noncomputable def meromorphicToSphere (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : OnePoint ℂ :=
  if meromorphicOrderAt f z < 0 then ∞ else ((toMeromorphicNFOn f U z : ℂ) : OnePoint ℂ)

/-- Definitional unfolding of `meromorphicToSphere`. -/
theorem meromorphicToSphere_def (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) :
    meromorphicToSphere f U z =
      if meromorphicOrderAt f z < 0 then ∞ else ((toMeromorphicNFOn f U z : ℂ) : OnePoint ℂ) :=
  rfl

/-- At a point where `0 ≤ meromorphicOrderAt f z`, `meromorphicToSphere f U z` is the coerced
normal-form value `(toMeromorphicNFOn f U z : OnePoint ℂ)`. -/
@[simp, grind =]
theorem meromorphicToSphere_apply_of_nonneg_order {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt f z) :
    meromorphicToSphere f U z = ((toMeromorphicNFOn f U z : ℂ) : OnePoint ℂ) := by
  simp [meromorphicToSphere_def, not_lt_of_ge h]

/-- At a point where `meromorphicOrderAt f z < 0`, `meromorphicToSphere f U z = ∞`. -/
@[simp, grind =]
theorem meromorphicToSphere_apply_of_neg_order {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h : meromorphicOrderAt f z < 0) :
    meromorphicToSphere f U z = ∞ := by
  simp [meromorphicToSphere_def, h]

private lemma toMeromorphicNFOn_eventuallyEq_of_analyticAt {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : AnalyticAt ℂ f z) :
    toMeromorphicNFOn f U =ᶠ[𝓝 z] f := by
  filter_upwards [hz.eventually_analyticAt] with w hw
  by_cases hwU : w ∈ U
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf hwU,
      toMeromorphicNFAt_eq_self.mpr hw.meromorphicNFAt]
  · exact toMeromorphicNFOn_eq_self_on_compl hf hwU

/-- For `f` meromorphic on `U` and analytic at `z`,
`meromorphicToSphere f U z = (f z : OnePoint ℂ)`. -/
theorem meromorphicToSphere_eq_coe_of_analyticAt {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : AnalyticAt ℂ f z) :
    meromorphicToSphere f U z = (f z : OnePoint ℂ) := by
  rw [meromorphicToSphere_apply_of_nonneg_order hz.meromorphicOrderAt_nonneg,
    (toMeromorphicNFOn_eventuallyEq_of_analyticAt hf hz).eq_of_nhds]

/-- For `f` analytic on `U` and `z ∈ U`, `meromorphicToSphere f U z = (f z : OnePoint ℂ)`. -/
@[simp, grind =]
theorem meromorphicToSphere_eq_coe_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) :
    meromorphicToSphere f U z = (f z : OnePoint ℂ) :=
  meromorphicToSphere_eq_coe_of_analyticAt hf.meromorphicOn (hf z hz)

/-- The spherical lift `meromorphicToSphere f U` of a meromorphic function `f` on an open set
`U ⊆ ℂ` is continuous on `U`. -/
theorem continuousOn_meromorphicToSphere {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) :
    ContinuousOn (meromorphicToSphere f U) U := by
  rw [hU.continuousOn_iff]
  intro a ha
  rcases lt_or_ge (meromorphicOrderAt f a) 0 with hneg | hnonneg
  · rw [continuousAt_iff_punctured_nhds, meromorphicToSphere_apply_of_neg_order hneg]
    have hev : meromorphicToSphere f U =ᶠ[𝓝[≠] a] fun w ↦ (f w : OnePoint ℂ) := by
      filter_upwards [(hf a ha).eventually_analyticAt] with w hw
      exact meromorphicToSphere_eq_coe_of_analyticAt hf hw
    exact (TauCeti.tendsto_coe_infty_of_tendsto_cobounded
      (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)).congr' hev.symm
  · let g : ℂ → ℂ := toMeromorphicNFOn f U
    have hnf : MeromorphicNFAt g a := meromorphicNFOn_toMeromorphicNFOn f U ha
    have hga : AnalyticAt ℂ g a := by
      rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf ha]
      exact hnonneg
    have hev : meromorphicToSphere f U =ᶠ[𝓝 a] fun w ↦ (g w : OnePoint ℂ) := by
      filter_upwards [hga.eventually_analyticAt, hU.mem_nhds ha] with w hw hwU
      have hord : 0 ≤ meromorphicOrderAt f w := by
        rw [← meromorphicOrderAt_toMeromorphicNFOn hf hwU]
        exact hw.meromorphicOrderAt_nonneg
      exact meromorphicToSphere_apply_of_nonneg_order hord
    exact (OnePoint.continuous_coe.continuousAt.comp hga.continuousAt).congr hev.symm

private lemma toMeromorphicNFOn_eq_zero_of_pos_order {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) (hpos : 0 < meromorphicOrderAt f z) :
    toMeromorphicNFOn f U z = 0 := by
  have hnf : MeromorphicNFAt (toMeromorphicNFOn f U) z := meromorphicNFOn_toMeromorphicNFOn f U hz
  have hne : meromorphicOrderAt (toMeromorphicNFOn f U) z ≠ 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf hz]
    exact hpos.ne'
  by_contra hnz
  exact hne (hnf.meromorphicOrderAt_eq_zero_iff.mpr hnz)

private lemma toMeromorphicNFOn_inv_eq_inv_of_order_eq_zero {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) (hzero : meromorphicOrderAt f z = 0) :
    toMeromorphicNFOn f⁻¹ U =ᶠ[𝓝 z] (toMeromorphicNFOn f U)⁻¹ := by
  let g := toMeromorphicNFOn f U
  let h := toMeromorphicNFOn f⁻¹ U
  have hg_nf : MeromorphicNFAt g z := meromorphicNFOn_toMeromorphicNFOn f U hz
  have hh_nf : MeromorphicNFAt h z := meromorphicNFOn_toMeromorphicNFOn f⁻¹ U hz
  have hg_ord : meromorphicOrderAt g z = 0 := by
    rwa [meromorphicOrderAt_toMeromorphicNFOn hf hz]
  have hh_ord : meromorphicOrderAt h z = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf.inv hz, meromorphicOrderAt_inv, hzero, neg_zero]
  have hg_an : AnalyticAt ℂ g z :=
    hg_nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hg_ord.symm.le
  have hh_an : AnalyticAt ℂ h z :=
    hh_nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp hh_ord.symm.le
  have hg_nz : g z ≠ 0 := hg_nf.meromorphicOrderAt_eq_zero_iff.mp hg_ord
  have hev_ne : h =ᶠ[𝓝[≠] z] g⁻¹ := by
    filter_upwards [hf.inv.toMeromorphicNFOn_eq_self_on_nhdsNE hz,
      hf.toMeromorphicNFOn_eq_self_on_nhdsNE hz] with w hw1 hw2
    simp only [h, g, Pi.inv_apply] at hw1 hw2 ⊢
    rw [hw1, hw2]
  exact (hh_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (hg_an.inv hg_nz).continuousAt).mp hev_ne

private lemma meromorphicOrderAt_inv_pos_of_neg {f : ℂ → ℂ} {z : ℂ}
    (hneg : meromorphicOrderAt f z < 0) : 0 < meromorphicOrderAt f⁻¹ z := by
  lift meromorphicOrderAt f z to ℤ using hneg.ne_top with m hm
  rw [meromorphicOrderAt_inv, ← hm, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
  exact WithTop.coe_lt_coe.mpr (neg_pos.mpr (WithTop.coe_lt_coe.mp (hm ▸ hneg)))

/-- Relation between `meromorphicToSphere f⁻¹ U z` and `meromorphicToSphere f U z` at points `z ∈ U`
where `f` is not locally identically zero (`meromorphicOrderAt f z ≠ ⊤`): spherical inversion
exchanges `0` and `∞` and sends nonzero `w` to `w⁻¹`. -/
theorem meromorphicToSphere_inv {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) (hord : meromorphicOrderAt f z ≠ ⊤) :
    meromorphicToSphere f⁻¹ U z =
      (meromorphicToSphere f U z).elim ((0 : ℂ) : OnePoint ℂ)
        (fun w : ℂ ↦ if w = 0 then ∞ else ((w⁻¹ : ℂ) : OnePoint ℂ)) := by
  rcases lt_trichotomy (meromorphicOrderAt f z) 0 with hneg | hzero | hpos
  · have hpos_inv : 0 < meromorphicOrderAt f⁻¹ z := meromorphicOrderAt_inv_pos_of_neg hneg
    rw [meromorphicToSphere_apply_of_neg_order hneg,
      meromorphicToSphere_apply_of_nonneg_order hpos_inv.le,
      toMeromorphicNFOn_eq_zero_of_pos_order hf.inv hz hpos_inv, OnePoint.elim_infty]
  · have hzero_inv : meromorphicOrderAt f⁻¹ z = 0 := by
      rw [meromorphicOrderAt_inv, hzero, neg_zero]
    have hg_nf : MeromorphicNFAt (toMeromorphicNFOn f U) z :=
      meromorphicNFOn_toMeromorphicNFOn f U hz
    have hg_ord : meromorphicOrderAt (toMeromorphicNFOn f U) z = 0 := by
      rwa [meromorphicOrderAt_toMeromorphicNFOn hf hz]
    have hg_nz : toMeromorphicNFOn f U z ≠ 0 := hg_nf.meromorphicOrderAt_eq_zero_iff.mp hg_ord
    have heq : toMeromorphicNFOn f⁻¹ U z = (toMeromorphicNFOn f U z)⁻¹ :=
      (toMeromorphicNFOn_inv_eq_inv_of_order_eq_zero hf hz hzero).eq_of_nhds
    rw [meromorphicToSphere_apply_of_nonneg_order hzero.symm.le,
      meromorphicToSphere_apply_of_nonneg_order hzero_inv.symm.le, OnePoint.elim_some,
      ite_eq_right_iff.mpr fun h ↦ (hg_nz h).elim, heq]
  · have hneg_inv : meromorphicOrderAt f⁻¹ z < 0 := by
      lift meromorphicOrderAt f z to ℤ using hord with m hm
      rw [meromorphicOrderAt_inv, ← hm, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      have hm_pos : (0 : ℤ) < m := WithTop.coe_lt_coe.mp (hm ▸ hpos)
      exact WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr hm_pos)
    rw [meromorphicToSphere_apply_of_nonneg_order hpos.le,
      meromorphicToSphere_apply_of_neg_order hneg_inv,
      toMeromorphicNFOn_eq_zero_of_pos_order hf hz hpos, OnePoint.elim_some,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Where `f` vanishes identically in a punctured neighborhood of `z ∈ U`
(`meromorphicOrderAt f z = ⊤`), both `meromorphicToSphere f U z` and
`meromorphicToSphere f⁻¹ U z` take the value `((0 : ℂ) : OnePoint ℂ)`. -/
theorem meromorphicToSphere_inv_of_order_eq_top {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : z ∈ U) (hord : meromorphicOrderAt f z = ⊤) :
    meromorphicToSphere f⁻¹ U z = ((0 : ℂ) : OnePoint ℂ) ∧
      meromorphicToSphere f U z = ((0 : ℂ) : OnePoint ℂ) := by
  have hord_inv : meromorphicOrderAt f⁻¹ z = ⊤ := by
    rw [meromorphicOrderAt_inv, hord, WithTop.LinearOrderedAddCommGroup.neg_top]
  have hpos : (0 : WithTop ℤ) < ⊤ := WithTop.coe_lt_top 0
  refine ⟨?_, ?_⟩
  · rw [meromorphicToSphere_apply_of_nonneg_order (hord_inv ▸ hpos.le),
      toMeromorphicNFOn_eq_zero_of_pos_order hf.inv hz (hord_inv ▸ hpos)]
  · rw [meromorphicToSphere_apply_of_nonneg_order (hord ▸ hpos.le),
      toMeromorphicNFOn_eq_zero_of_pos_order hf hz (hord ▸ hpos)]

end SphericalLift

section SphericalMu

/-- The meromorphic spherical derivative `μ(f)(z)`: equals
`2 ‖(toMeromorphicNFOn f U)'(z)‖ / (1 + ‖toMeromorphicNFOn f U z‖²)` when `z` is not a pole, and
`2 ‖(toMeromorphicNFOn f⁻¹ U)'(z)‖` when `z` is a pole. -/
noncomputable def sphericalMu (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℝ :=
  if 0 ≤ meromorphicOrderAt f z then
    2 * ‖deriv (toMeromorphicNFOn f U) z‖ / (1 + ‖toMeromorphicNFOn f U z‖ ^ 2)
  else
    2 * ‖deriv (toMeromorphicNFOn f⁻¹ U) z‖

/-- Definitional unfolding of `sphericalMu`. -/
theorem sphericalMu_def (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) :
    sphericalMu f U z =
      if 0 ≤ meromorphicOrderAt f z then
        2 * ‖deriv (toMeromorphicNFOn f U) z‖ / (1 + ‖toMeromorphicNFOn f U z‖ ^ 2)
      else
        2 * ‖deriv (toMeromorphicNFOn f⁻¹ U) z‖ :=
  rfl

/-- Evaluation of `sphericalMu` at a point of nonnegative meromorphic order. -/
@[simp, grind =]
theorem sphericalMu_apply_of_nonneg_order {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h : 0 ≤ meromorphicOrderAt f z) :
    sphericalMu f U z =
      2 * ‖deriv (toMeromorphicNFOn f U) z‖ / (1 + ‖toMeromorphicNFOn f U z‖ ^ 2) := by
  simp [sphericalMu_def, h]

/-- Evaluation of `sphericalMu` at a pole (`meromorphicOrderAt f z < 0`). -/
@[simp, grind =]
theorem sphericalMu_apply_of_neg_order {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h : meromorphicOrderAt f z < 0) :
    sphericalMu f U z = 2 * ‖deriv (toMeromorphicNFOn f⁻¹ U) z‖ := by
  simp [sphericalMu_def, not_le_of_gt h]

/-- The meromorphic spherical derivative is everywhere nonnegative. -/
theorem sphericalMu_nonneg (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : 0 ≤ sphericalMu f U z := by
  rw [sphericalMu_def]
  split_ifs <;> positivity

/-- For `f` meromorphic on `U` and analytic at `z`, `sphericalMu f U z` equals
`2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)`. -/
theorem sphericalMu_eq_of_analyticAt {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : AnalyticAt ℂ f z) :
    sphericalMu f U z = 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) := by
  have hev := toMeromorphicNFOn_eventuallyEq_of_analyticAt hf hz
  rw [sphericalMu_apply_of_nonneg_order hz.meromorphicOrderAt_nonneg, hev.deriv_eq, hev.eq_of_nhds]

/-- For `f` analytic on `U` and `z ∈ U`, `sphericalMu f U z = 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)`. -/
@[simp, grind =]
theorem sphericalMu_eq_of_analyticOnNhd {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hz : z ∈ U) :
    sphericalMu f U z = 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) :=
  sphericalMu_eq_of_analyticAt hf.meromorphicOn (hf z hz)

private lemma spherical_deriv_inv_eq {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hgz : g z ≠ 0) :
    2 * ‖deriv (fun w ↦ (g w)⁻¹) z‖ / (1 + ‖(g z)⁻¹‖ ^ 2) =
      2 * ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) := by
  have hdg : deriv (fun w ↦ (g w)⁻¹) z = -deriv g z / (g z) ^ 2 :=
    (hg.hasDerivAt.inv hgz).deriv
  rw [hdg, norm_div, norm_neg, norm_pow, norm_inv]
  have hgnz : ‖g z‖ ≠ 0 := norm_ne_zero_iff.mpr hgz
  field_simp
  ring

/-- At every point `a ∈ U` of an open set `U` on which `f` is meromorphic, `2 * ‖deriv f z‖ /
(1 + ‖f z‖ ^ 2)` converges to `sphericalMu f U a` along the punctured neighborhood `𝓝[≠] a`. -/
theorem tendsto_sphericalMu_nhdsNE {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) (ha : a ∈ U) :
    Tendsto (fun z ↦ 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) (𝓝[≠] a)
      (𝓝 (sphericalMu f U a)) := by
  rcases le_or_gt 0 (meromorphicOrderAt f a) with hnonneg | hneg
  · let g : ℂ → ℂ := toMeromorphicNFOn f U
    have hnf : MeromorphicNFAt g a := meromorphicNFOn_toMeromorphicNFOn f U ha
    have hga : AnalyticAt ℂ g a := by
      rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf ha]
      exact hnonneg
    have hcont : ContinuousAt (fun z ↦ 2 * ‖deriv g z‖ / (1 + ‖g z‖ ^ 2)) a :=
      (continuousAt_const.mul hga.deriv.continuousAt.norm).div
        (continuousAt_const.add (hga.continuousAt.norm.pow 2)) (by positivity)
    have hlim : Tendsto (fun z ↦ 2 * ‖deriv g z‖ / (1 + ‖g z‖ ^ 2)) (𝓝[≠] a)
        (𝓝 (sphericalMu f U a)) := by
      rw [sphericalMu_apply_of_nonneg_order hnonneg]
      exact hcont.continuousWithinAt.tendsto
    have hev : (fun z ↦ 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) =ᶠ[𝓝[≠] a]
        fun z ↦ 2 * ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) := by
      have hevf : f =ᶠ[𝓝[≠] a] g := (hf.toMeromorphicNFOn_eq_self_on_nhdsNE ha).symm
      filter_upwards [hevf, hevf.nhdsNE_deriv] with z hfz hdz
      rw [hfz, hdz]
    exact hlim.congr' hev.symm
  · let h : ℂ → ℂ := toMeromorphicNFOn f⁻¹ U
    have hpos_inv : 0 < meromorphicOrderAt f⁻¹ a := meromorphicOrderAt_inv_pos_of_neg hneg
    have hnf : MeromorphicNFAt h a := meromorphicNFOn_toMeromorphicNFOn f⁻¹ U ha
    have hha : AnalyticAt ℂ h a := by
      rw [← hnf.meromorphicOrderAt_nonneg_iff_analyticAt,
        meromorphicOrderAt_toMeromorphicNFOn hf.inv ha]
      exact hpos_inv.le
    have hha0 : h a = 0 := toMeromorphicNFOn_eq_zero_of_pos_order hf.inv ha hpos_inv
    have hcont : ContinuousAt (fun z ↦ 2 * ‖deriv h z‖ / (1 + ‖h z‖ ^ 2)) a :=
      (continuousAt_const.mul hha.deriv.continuousAt.norm).div
        (continuousAt_const.add (hha.continuousAt.norm.pow 2)) (by positivity)
    have hlim : Tendsto (fun z ↦ 2 * ‖deriv h z‖ / (1 + ‖h z‖ ^ 2)) (𝓝[≠] a)
        (𝓝 (sphericalMu f U a)) := by
      rw [sphericalMu_apply_of_neg_order hneg]
      simpa [hha0] using hcont.continuousWithinAt.tendsto
    have hev : (fun z ↦ 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2)) =ᶠ[𝓝[≠] a]
        fun z ↦ 2 * ‖deriv h z‖ / (1 + ‖h z‖ ^ 2) := by
      have hevh : h =ᶠ[𝓝[≠] a] f⁻¹ := hf.inv.toMeromorphicNFOn_eq_self_on_nhdsNE ha
      have hf_an := (hf a ha).eventually_analyticAt
      have hf_nz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf a ha)).mp hneg.ne_top
      filter_upwards [hevh, hevh.nhdsNE_deriv, hf_an, hf_nz,
        mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ha)] with z hhz hdz hfan hfnz _
      change h z = (f z)⁻¹ at hhz
      rw [hhz, hdz]
      exact (spherical_deriv_inv_eq hfan.differentiableAt hfnz).symm
    exact hlim.congr' hev.symm

/-- The meromorphic spherical derivative `sphericalMu f U` is invariant under pointwise inversion
`f ↦ f⁻¹` at all points of an open set `U` where `f` is meromorphic. -/
theorem sphericalMu_inv {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) (hz : z ∈ U) :
    sphericalMu f⁻¹ U z = sphericalMu f U z := by
  have hlim₁ := tendsto_sphericalMu_nhdsNE hU hf hz
  have hlim₂ := tendsto_sphericalMu_nhdsNE hU hf.inv hz
  have hev : (fun w ↦ 2 * ‖deriv f⁻¹ w‖ / (1 + ‖f⁻¹ w‖ ^ 2)) =ᶠ[𝓝[≠] z]
      fun w ↦ 2 * ‖deriv f w‖ / (1 + ‖f w‖ ^ 2) := by
    rcases (hf z hz).eventually_eq_zero_or_eventually_ne_zero with hz0 | hznz
    · have hf0 : f⁻¹ =ᶠ[𝓝[≠] z] 0 := by
        filter_upwards [hz0] with w hw using by simp [hw]
      have hf0' : f =ᶠ[𝓝[≠] z] 0 := hz0
      filter_upwards [hf0, hf0.nhdsNE_deriv, hf0', hf0'.nhdsNE_deriv] with w h1 h2 h3 h4
      change f⁻¹ w = 0 at h1
      change f w = 0 at h3
      simp [h1, h2, h3, h4]
    · filter_upwards [(hf z hz).eventually_analyticAt, hznz] with w hwan hwnz
      exact spherical_deriv_inv_eq hwan.differentiableAt hwnz
  exact tendsto_nhds_unique hlim₂ (hlim₁.congr' hev.symm)

/-- The meromorphic spherical derivative `sphericalMu f U` of a meromorphic function `f` on an open
set `U ⊆ ℂ` is continuous on `U`. -/
theorem continuousOn_sphericalMu {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : MeromorphicOn f U) :
    ContinuousOn (sphericalMu f U) U := by
  rw [hU.continuousOn_iff]
  intro a ha
  rw [continuousAt_iff_punctured_nhds]
  have hev : sphericalMu f U =ᶠ[𝓝[≠] a] fun z ↦ 2 * ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) := by
    filter_upwards [(hf a ha).eventually_analyticAt] with z hz
    exact sphericalMu_eq_of_analyticAt hf hz
  exact (tendsto_sphericalMu_nhdsNE hU hf ha).congr' hev.symm

/-- Chain rule for `sphericalMu` when `f` is analytic at `φ z₀` (no nonvanishing derivative
assumption on `φ` needed). -/
theorem sphericalMu_comp_of_analyticAt {f φ : ℂ → ℂ} {U V : Set ℂ} {z₀ : ℂ}
    (hf : MeromorphicOn f U) (hcomp : MeromorphicOn (f ∘ φ) V)
    (hfa : AnalyticAt ℂ f (φ z₀)) (hφ : AnalyticAt ℂ φ z₀) :
    sphericalMu (f ∘ φ) V z₀ = sphericalMu f U (φ z₀) * ‖deriv φ z₀‖ := by
  rw [sphericalMu_eq_of_analyticAt hcomp (hfa.comp hφ),
    sphericalMu_eq_of_analyticAt hf hfa,
    deriv_comp z₀ hfa.differentiableAt hφ.differentiableAt,
    Function.comp_apply, norm_mul]
  ring

/-- Chain rule for `sphericalMu`: for `f` meromorphic on open `U`, `φ` analytic at `z₀ ∈ V` with
`MapsTo φ V U`, and `f ∘ φ` meromorphic on open `V`,
`sphericalMu (f ∘ φ) V z₀ = sphericalMu f U (φ z₀) * ‖deriv φ z₀‖`. -/
theorem sphericalMu_comp_analyticAt {f φ : ℂ → ℂ} {U V : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hz₀ : z₀ ∈ V) (hmaps : MapsTo φ V U)
    (hφ : AnalyticAt ℂ φ z₀) (hf : MeromorphicOn f U) (hcomp : MeromorphicOn (f ∘ φ) V) :
    sphericalMu (f ∘ φ) V z₀ = sphericalMu f U (φ z₀) * ‖deriv φ z₀‖ := by
  by_cases hconst : EventuallyConst φ (𝓝 z₀)
  · obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
    have hφ0 : deriv φ z₀ = 0 := by
      rw [hc.deriv_eq, deriv_const]
    have hev : f ∘ φ =ᶠ[𝓝 z₀] fun _ ↦ f c := hc.fun_comp f
    have hfc : AnalyticAt ℂ (f ∘ φ) z₀ :=
      (analyticAt_const (v := f c)).congr hev.symm
    have hderiv0 : deriv (f ∘ φ) z₀ = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [sphericalMu_eq_of_analyticAt hcomp hfc, hderiv0, hφ0]
    simp
  · have hmap := hφ.map_nhdsNE hconst
    have hlim_l := tendsto_sphericalMu_nhdsNE hV hcomp hz₀
    have hlim_r : Tendsto
        (fun z ↦ (2 * ‖deriv f (φ z)‖ / (1 + ‖f (φ z)‖ ^ 2)) * ‖deriv φ z‖)
        (𝓝[≠] z₀) (𝓝 (sphericalMu f U (φ z₀) * ‖deriv φ z₀‖)) :=
      ((tendsto_sphericalMu_nhdsNE hU hf (hmaps hz₀)).comp hmap).mul
        hφ.deriv.continuousAt.continuousWithinAt.tendsto.norm
    have hev : (fun z ↦ 2 * ‖deriv (f ∘ φ) z‖ / (1 + ‖f (φ z)‖ ^ 2)) =ᶠ[𝓝[≠] z₀]
        fun z ↦ (2 * ‖deriv f (φ z)‖ / (1 + ‖f (φ z)‖ ^ 2)) * ‖deriv φ z‖ := by
      have hfan : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f (φ z) :=
        hmap ((hf (φ z₀) (hmaps hz₀)).eventually_analyticAt)
      filter_upwards [hfan, nhdsWithin_le_nhds hφ.eventually_analyticAt] with z hfz hφz
      rw [deriv_comp z hfz.differentiableAt hφz.differentiableAt, norm_mul]
      ring
    exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)

/-- Chain rule for `sphericalMu` when `φ` is analytic on all of open `V` and maps `V` into open
`U`. -/
theorem sphericalMu_comp_analyticOnNhd {f φ : ℂ → ℂ} {U V : Set ℂ} {z₀ : ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hz₀ : z₀ ∈ V) (hmaps : MapsTo φ V U)
    (hφ : AnalyticOnNhd ℂ φ V) (hf : MeromorphicOn f U) :
    sphericalMu (f ∘ φ) V z₀ = sphericalMu f U (φ z₀) * ‖deriv φ z₀‖ :=
  sphericalMu_comp_analyticAt hU hV hz₀ hmaps (hφ z₀ hz₀) hf (hf.comp_analyticOnNhd hφ hmaps)

/-- Compatibility between the meromorphic spherical derivative `sphericalMu` and the canonical
spherical derivative `Complex.sphericalDeriv` on `ℂ`: `sphericalMu f U z =
2 * Complex.sphericalDeriv f z` wherever `f` is meromorphic on `U` and analytic at `z`. -/
theorem sphericalMu_eq_two_mul_sphericalDeriv {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hf : MeromorphicOn f U) (hz : AnalyticAt ℂ f z) :
    sphericalMu f U z = 2 * Complex.sphericalDeriv f z := by
  rw [sphericalMu_eq_of_analyticAt hf hz, Complex.sphericalDeriv_complex_eq]
  ring

end SphericalMu

end Papers.arxiv_2601_20603
