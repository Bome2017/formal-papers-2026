module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_21231.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integral Inverse Transforms and Bilinear Concavity for Variational $(G, f)$-Divergence

Properties of the integral inverse-concave transform $G(x) = \int_0^x u(t)^{-1}\,dt$, range
criteria on $[0, \infty)$ and $[0, r)$, concavity of $x \mapsto G^{-1}(G(x) + G(c))$,
concavity/convexity and doubling bounds for $G$, and the bilinear concavity lower bound on
$G^{-1}(G(a) + G(b))$ for *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.integralInvTransform`,
  `Papers.arxiv_2610_21231.intervalIntegrable_inv_of_concaveOn_pos`,
  `Papers.arxiv_2610_21231.continuousOn_integralInvTransform`,
  `Papers.arxiv_2610_21231.integralInvTransform_strictMonoOn`,
  `Papers.arxiv_2610_21231.integralInvTransform_nonneg`,
  `Papers.arxiv_2610_21231.hasDerivAt_integralInvTransform`:
  basic integrability, continuity, strict monotonicity, nonnegativity, and derivative of
  $G(x) = \int_0^x u(t)^{-1}\,dt$ for positive concave weights $u$.
* `Papers.arxiv_2610_21231.concaveOn_inv_add_integralInvTransform`,
  `Papers.arxiv_2610_21231.tendsto_integralInvTransform_atTop`,
  `Papers.arxiv_2610_21231.image_integralInvTransform_Ici_eq`,
  `Papers.arxiv_2610_21231.concaveOn_inv_add_integralInvTransform_Ici`,
  `Papers.arxiv_2610_21231.image_integralInvTransform_Ico_eq_Ici_iff`,
  `Papers.arxiv_2610_21231.concaveOn_inv_add_integralInvTransform_Ico_of_tendsto`:
  range $[0, \infty)$ criteria on $[0, \infty)$ and $[0, r)$ and concavity of
  $x \mapsto G^{-1}(G(x) + G(c))$.
* `Papers.arxiv_2610_21231.concaveOn_integralInvTransform_of_monotoneOn`,
  `Papers.arxiv_2610_21231.convexOn_integralInvTransform_of_antitoneOn`,
  `Papers.arxiv_2610_21231.concave_two_mul_le`,
  `Papers.arxiv_2610_21231.convex_two_mul_ge`:
  concavity/convexity of $G$ for monotone/antitone $u$ and doubling inequalities
  $G(2x) \le 2 G(x)$ and $2 G(x) \le G(2x)$.
* `Papers.arxiv_2610_21231.inv_add_ge_quad`:
  bilinear quadratic lower bound on $G^{-1}(G(a) + G(b))$ over $[0, m]^2$.

Lemmas 6–7, Theorems 3–4, and the integral and non-monotone $u$ remarks live in
`VariationalCriteria.lean`.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  `\label{corol:g}` (Lemma 3), doubling remark (`For_ITW2_cleanedup.tex`), and `\label{lem:pok:1}`
  (Lemma 5); Lemmas 6–7, Theorems 3–4, and the integral/non-monotone remarks live in
  `VariationalCriteria.lean`.

## Formalization Notes

* In Lemma 3, when $\nu < \infty$, the range of
  $G(x) = \int_0^x u(t)^{-1}\,dt$ on $[0, \nu)$ equals $[0, \infty)$ if and only if
  $\lim_{x \to \nu^-} G(x) = +\infty$, whereas when $\nu = +\infty$,
  $\lim_{x \to +\infty} G(x) = +\infty$ holds automatically for every positive concave $u$ on
  $(0, \infty)$.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### Integral Inverse Transform and Concavity of $G^{-1}(G(x) + G(c))$ -/

section IntegralInvTransform

/-- Integral inverse transform $G(x) = \int_0^x u(t)^{-1}\,dt$ associated with a weight function
`u : ℝ → ℝ`. -/
noncomputable def integralInvTransform (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, (u t)⁻¹

/-- Function-level definitional equality for `integralInvTransform`. -/
theorem integralInvTransform_def (u : ℝ → ℝ) :
    integralInvTransform u = fun x ↦ ∫ t in (0 : ℝ)..x, (u t)⁻¹ := by rfl

/-- Pointwise evaluation of `integralInvTransform`. -/
@[simp]
theorem integralInvTransform_apply (u : ℝ → ℝ) (x : ℝ) :
    integralInvTransform u x = ∫ t in (0 : ℝ)..x, (u t)⁻¹ := by rfl

/-- Normalization `integralInvTransform u 0 = 0`. -/
theorem integralInvTransform_zero (u : ℝ → ℝ) :
    integralInvTransform u 0 = 0 := by
  simp [integralInvTransform_apply]

private lemma halfOpenDomain_top_eq :
    {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ici 0 := by
  ext x; simp [ENNReal.ofReal_lt_top]

private lemma openDomain_top_eq :
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < (⊤ : ℝ≥0∞)} = Set.Ioi 0 := by
  ext x; simp [ENNReal.ofReal_lt_top]

private lemma halfOpenDomain_ofReal_eq {r : ℝ} (hr : 0 < r) :
    {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ico 0 r := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff hr

private lemma openDomain_ofReal_eq {r : ℝ} (hr : 0 < r) :
    {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ENNReal.ofReal r} = Set.Ioo 0 r := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff hr

private lemma openDomain_eq_Ioi_or_Ioo {ν : ℝ≥0∞} (hν : 0 < ν) :
    ({x : ℝ | 0 < x ∧ ENNReal.ofReal x < ν} = Set.Ioi 0 ∧
      {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} = Set.Ici 0) ∨
    (ν ≠ ⊤ ∧ 0 < ν.toReal ∧
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ν} = Set.Ioo 0 ν.toReal ∧
      {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} = Set.Ico 0 ν.toReal) := by
  rcases eq_or_ne ν ⊤ with rfl | htop
  · exact Or.inl ⟨openDomain_top_eq, halfOpenDomain_top_eq⟩
  · right
    have hr : 0 < ν.toReal := ENNReal.toReal_pos hν.ne' htop
    refine ⟨htop, hr, ?_, ?_⟩
    · conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      exact openDomain_ofReal_eq hr
    · conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      exact halfOpenDomain_ofReal_eq hr

private lemma isOpen_openDomain (ν : ℝ≥0∞) :
    IsOpen {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ν} := by
  by_cases hν : 0 < ν
  · rcases openDomain_eq_Ioi_or_Ioo hν with ⟨hJ, -⟩ | ⟨-, -, hJ, -⟩
    · rw [hJ]; exact isOpen_Ioi
    · rw [hJ]; exact isOpen_Ioo
  · have h0 : ν = 0 := le_antisymm (not_lt.mp hν) zero_le
    rw [h0]
    convert isOpen_empty using 1
    ext x
    simp

private lemma convex_openDomain (ν : ℝ≥0∞) :
    Convex ℝ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < ν} := by
  by_cases hν : 0 < ν
  · rcases openDomain_eq_Ioi_or_Ioo hν with ⟨hJ, -⟩ | ⟨-, -, hJ, -⟩
    · rw [hJ]; exact convex_Ioi 0
    · rw [hJ]; exact convex_Ioo 0 ν.toReal
  · have h0 : ν = 0 := le_antisymm (not_lt.mp hν) zero_le
    rw [h0]
    convert convex_empty using 1
    ext x
    simp

private lemma convex_halfOpenDomain (ν : ℝ≥0∞) :
    Convex ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} := by
  by_cases hν : 0 < ν
  · rcases openDomain_eq_Ioi_or_Ioo hν with ⟨-, hI⟩ | ⟨-, -, -, hI⟩
    · rw [hI]; exact convex_Ici 0
    · rw [hI]; exact convex_Ico 0 ν.toReal
  · have h0 : ν = 0 := le_antisymm (not_lt.mp hν) zero_le
    rw [h0]
    convert convex_empty using 1
    ext x
    simp

private lemma exists_gt_mem_openDomain {ν : ℝ≥0∞} {x : ℝ}
    (hx : x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}) :
    ∃ b ∈ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν}, x < b := by
  have hν : 0 < ν := zero_le.trans_lt hx.2
  rcases openDomain_eq_Ioi_or_Ioo hν with ⟨hJ, hI⟩ | ⟨-, -, hJ, hI⟩
  · rw [hI] at hx
    have hx0 : 0 ≤ x := hx
    rw [hJ]
    exact ⟨x + 1, Set.mem_Ioi.mpr (by linarith), by linarith⟩
  · rw [hI] at hx
    rw [hJ]
    exact ⟨(x + ν.toReal) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, by linarith [hx.2]⟩

/-- Every concave strictly positive function `u` on `[0, ν)` has an interval-integrable reciprocal
on `0..x` for all `x ∈ [0, ν)`. -/
theorem intervalIntegrable_inv_of_concaveOn_pos {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν} u)
    (hu_pos : ∀ t ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν}, 0 < u t) :
    ∀ x ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact IntervalIntegrable.refl
  · have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} :=
      ⟨le_rfl, by simpa using (zero_le.trans_lt hx.2)⟩
    have hJ_sub : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} ⊆
        {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := fun t ht ↦ ⟨ht.1.le, ht.2⟩
    have hu_conc_open : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u :=
      hu_conc.subset hJ_sub (convex_openDomain ν)
    have hu_cont : ContinuousOn u {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} :=
      hu_conc_open.continuousOn (isOpen_openDomain ν)
    have hIoo_sub : Set.Ioo 0 x ⊆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} := fun t ht ↦
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hx.2⟩
    have hinv_cont : ContinuousOn (fun t ↦ (u t)⁻¹) (Set.Ioo 0 x) :=
      (hu_cont.mono hIoo_sub).inv₀ fun t ht ↦ (hu_pos t (hJ_sub (hIoo_sub ht))).ne'
    have haesm_Ioo : AEStronglyMeasurable (fun t ↦ (u t)⁻¹) (volume.restrict (Set.Ioo 0 x)) :=
      hinv_cont.aestronglyMeasurable measurableSet_Ioo
    have haesm_Ioc : AEStronglyMeasurable (fun t ↦ (u t)⁻¹) (volume.restrict (Set.Ioc 0 x)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact haesm_Ioo
    let m : ℝ := min (u 0) (u x)
    have hm_pos : 0 < m := lt_min (hu_pos 0 h0_mem) (hu_pos x hx)
    have hbound : ∀ t ∈ Set.Ioc 0 x, ‖(u t)⁻¹‖ ≤ m⁻¹ := by
      intro t ht
      have hw1 : 0 ≤ (1 : ℝ) - t / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr ht.2)
      have hw2 : 0 ≤ t / x := div_nonneg ht.1.le hx_pos.le
      have hcomb := hu_conc.2 h0_mem hx hw1 hw2 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx_pos.ne'] at hcomb
      have hut_ge : m ≤ u t := by
        have h1 : m ≤ u 0 := min_le_left _ _
        have h2 : m ≤ u x := min_le_right _ _
        nlinarith
      have hut_pos : 0 < u t := hm_pos.trans_le hut_ge
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hut_pos.le)]
      exact inv_anti₀ hm_pos hut_ge
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx_pos.le]
    refine Integrable.mono' (integrableOn_const (C := m⁻¹) (hs := measure_Ioc_lt_top.ne))
      haesm_Ioc ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbound)

/-- Specialization of `intervalIntegrable_inv_of_concaveOn_pos` to `[0, ∞)`. -/
theorem intervalIntegrable_inv_of_concaveOn_pos_Ici {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) u) (hu_pos : ∀ t ≥ 0, 0 < u t) :
    ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
  intro x hx
  exact intervalIntegrable_inv_of_concaveOn_pos (halfOpenDomain_top_eq.symm ▸ hu_conc)
    (fun t ht ↦ hu_pos t ht.1) x ⟨hx, ENNReal.ofReal_lt_top⟩

/-- Specialization of `intervalIntegrable_inv_of_concaveOn_pos` to `[0, r)` for `0 < r`. -/
theorem intervalIntegrable_inv_of_concaveOn_pos_Ico {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ico 0 r) u) (hu_pos : ∀ t ∈ Set.Ico 0 r, 0 < u t) :
    ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x := by
  intro x hx
  exact intervalIntegrable_inv_of_concaveOn_pos ((halfOpenDomain_ofReal_eq hr).symm ▸ hu_conc)
    (fun t ht ↦ hu_pos t (halfOpenDomain_ofReal_eq hr ▸ ht)) x
    ((halfOpenDomain_ofReal_eq hr).symm ▸ hx)

/-- Continuity of `integralInvTransform u` on `[0, ν)` when `(u ·)⁻¹` is interval-integrable on
`0..x` for all `x ∈ [0, ν)`. -/
theorem continuousOn_integralInvTransform {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    ContinuousOn (integralInvTransform u) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := by
  intro x₀ hx₀
  obtain ⟨b, hb, hx₀b⟩ := exists_gt_mem_openDomain hx₀
  have hb_mem : b ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := ⟨hb.1.le, hb.2⟩
  have hint_b : IntegrableOn (fun t ↦ (u t)⁻¹) (Set.uIcc 0 b) volume := by
    rw [Set.uIcc_of_le hb.1.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp (hu_int b hb_mem)
  have hcont_Icc : ContinuousOn (integralInvTransform u) (Set.Icc 0 b) := by
    simpa [Set.uIcc_of_le hb.1.le, integralInvTransform_def] using
      intervalIntegral.continuousOn_primitive_interval (μ := volume) hint_b
  have hcw : ContinuousWithinAt (integralInvTransform u) (Set.Icc 0 b) x₀ :=
    hcont_Icc x₀ ⟨hx₀.1, hx₀b.le⟩
  refine hcw.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Set.Iio b, Iio_mem_nhds hx₀b, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

/-- Strict monotonicity of `integralInvTransform u` on `[0, ν)`. -/
theorem integralInvTransform_strictMonoOn {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    StrictMonoOn (integralInvTransform u) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := by
  intro a ha b hb hab
  have hu_cont : ContinuousOn u {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} :=
    hu_conc.continuousOn (isOpen_openDomain ν)
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hm0 : 0 < m := by dsimp only [m]; linarith [ha.1]
  have hm_mem : m ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} :=
    ⟨hm0.le, (ENNReal.ofReal_le_ofReal hmb.le).trans_lt hb.2⟩
  have hint_ab : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume a b :=
    (hu_int a ha).symm.trans (hu_int b hb)
  have hint_am : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume a m :=
    (hu_int a ha).symm.trans (hu_int m hm_mem)
  have hint_mb : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume m b :=
    (hu_int m hm_mem).symm.trans (hu_int b hb)
  have hdiff : integralInvTransform u b - integralInvTransform u a =
      ∫ t in a..b, (u t)⁻¹ := by
    simp only [integralInvTransform_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals (hu_int a ha) hint_ab]
  have hsplit : (∫ t in a..b, (u t)⁻¹) =
      (∫ t in a..m, (u t)⁻¹) + ∫ t in m..b, (u t)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb).symm
  have h_am_nn : 0 ≤ ∫ t in a..m, (u t)⁻¹ := by
    rw [intervalIntegral.integral_of_le ham.le]
    refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ inv_nonneg.mpr ?_
    exact (hu_pos t (ha.1.trans_lt ht.1)
      ((ENNReal.ofReal_le_ofReal (ht.2.trans hmb.le)).trans_lt hb.2)).le
  have h_mb_sub : Set.Icc m b ⊆ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} := fun t ht ↦
    ⟨hm0.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
  have h_mb_pos : 0 < ∫ t in m..b, (u t)⁻¹ := by
    refine intervalIntegral.integral_pos hmb
      ((hu_cont.mono h_mb_sub).inv₀ fun t ht ↦ (hu_pos t (h_mb_sub ht).1 (h_mb_sub ht).2).ne')
      (fun t ht ↦ inv_nonneg.mpr
        (hu_pos t (h_mb_sub ⟨ht.1.le, ht.2⟩).1 (h_mb_sub ⟨ht.1.le, ht.2⟩).2).le)
      ⟨b, ⟨hmb.le, le_rfl⟩, inv_pos.mpr (hu_pos b (lt_trans hm0 hmb) hb.2)⟩
  linarith

/-- Nonnegativity of `integralInvTransform u` on `[0, ν)`. -/
theorem integralInvTransform_nonneg {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {x : ℝ} (hx : x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}) :
    0 ≤ integralInvTransform u x := by
  have h0 : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} :=
    ⟨le_rfl, by simpa using zero_le.trans_lt hx.2⟩
  simpa using (integralInvTransform_strictMonoOn hu_conc hu_pos hu_int).monotoneOn h0 hx hx.1

/-- Derivative `(u x)⁻¹` of `integralInvTransform u` at every interior point `x ∈ (0, ν)`. -/
theorem hasDerivAt_integralInvTransform {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {x : ℝ} (hx0 : 0 < x) (hxν : ENNReal.ofReal x < ν) :
    HasDerivAt (integralInvTransform u) (u x)⁻¹ x := by
  let J := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν}
  have hJ_open : IsOpen J := isOpen_openDomain ν
  have hxJ : x ∈ J := ⟨hx0, hxν⟩
  have hinv_cont : ContinuousOn (fun t ↦ (u t)⁻¹) J :=
    (hu_conc.continuousOn hJ_open).inv₀ fun t ht ↦ (hu_pos t ht.1 ht.2).ne'
  have hJ_nhds : J ∈ 𝓝 x := hJ_open.mem_nhds hxJ
  have hcontAt : ContinuousAt (fun t ↦ (u t)⁻¹) x := hinv_cont.continuousAt hJ_nhds
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ (u t)⁻¹) (𝓝 x) volume :=
    hinv_cont.stronglyMeasurableAtFilter hJ_open x hxJ
  simpa [integralInvTransform_def] using
    intervalIntegral.integral_hasDerivAt_right (hu_int x ⟨hx0.le, hxν⟩) hmeas hcontAt

private lemma mem_image_integralInvTransform_of_le {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {b y : ℝ} (hb : b ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν})
    (hy0 : 0 ≤ y) (hyb : y ≤ integralInvTransform u b) :
    y ∈ integralInvTransform u '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := by
  have hsub : Set.Icc 0 b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := fun t ht ↦
    ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
  have hcont : ContinuousOn (integralInvTransform u) (Set.Icc 0 b) :=
    (continuousOn_integralInvTransform hu_int).mono hsub
  have hy_mem : y ∈ Set.Icc (integralInvTransform u 0) (integralInvTransform u b) := by
    simpa using ⟨hy0, hyb⟩
  exact Set.image_mono hsub (intermediate_value_Icc hb.1 hcont hy_mem)

private lemma isOpen_image_openDomain {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    IsOpen (integralInvTransform u '' {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν}) := by
  let J := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν}
  let G := integralInvTransform u
  have hsm := integralInvTransform_strictMonoOn hu_conc hu_pos hu_int
  rw [isOpen_iff_forall_mem_open]
  rintro w ⟨x, hx, rfl⟩
  obtain ⟨b, hb, hxb⟩ := exists_gt_mem_openDomain ⟨hx.1.le, hx.2⟩
  let a := x / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have haJ : a ∈ J := ⟨ha0, (ENNReal.ofReal_le_ofReal hax.le).trans_lt hx.2⟩
  have haI : a ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := ⟨ha0.le, haJ.2⟩
  have hxI : x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := ⟨hx.1.le, hx.2⟩
  have hbI : b ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := ⟨hb.1.le, hb.2⟩
  refine ⟨Set.Ioo (G a) (G b), ?_, isOpen_Ioo, ⟨hsm haI hxI hax, hsm hxI hbI hxb⟩⟩
  intro z hz
  have hsub : Set.Icc a b ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν} := fun t ht ↦
    ⟨ha0.le.trans ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩
  have hcont : ContinuousOn G (Set.Icc a b) :=
    (continuousOn_integralInvTransform hu_int).mono hsub
  obtain ⟨t, ht, rfl⟩ :=
    intermediate_value_Icc (hax.trans hxb).le hcont ⟨hz.1.le, hz.2.le⟩
  exact ⟨t, ⟨ha0.trans_le ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2⟩, rfl⟩

private lemma continuousOn_invFunOn_integralInvTransform {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    ContinuousOn (Function.invFunOn (integralInvTransform u)
        {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν})
      (integralInvTransform u '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}) := by
  let I := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}
  let G := integralInvTransform u
  let GInv := Function.invFunOn G I
  have hsm := integralInvTransform_strictMonoOn hu_conc hu_pos hu_int
  have hinj : Set.InjOn G I := hsm.injOn
  have hleft : ∀ x ∈ I, GInv (G x) = x :=
    hinj.bijOn_image.invOn_invFunOn.1
  dsimp only [GInv, G, I] at hleft
  rintro y₀ ⟨x₀, hx₀, rfl⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, hx₀b⟩ := exists_gt_mem_openDomain hx₀
  let xr := min b (x₀ + ε / 2)
  have hxr_gt : x₀ < xr := lt_min hx₀b (by linarith)
  have hxr_lt_b : xr ≤ b := min_le_left _ _
  have hxr_mem : xr ∈ I :=
    ⟨hx₀.1.trans hxr_gt.le, (ENNReal.ofReal_le_ofReal hxr_lt_b).trans_lt hb.2⟩
  have hxr_eps : xr - x₀ < ε := by
    have : xr ≤ x₀ + ε / 2 := min_le_right _ _
    linarith
  have hG_xr : G x₀ < G xr := hsm hx₀ hxr_mem hxr_gt
  rcases eq_or_lt_of_le hx₀.1 with rfl | hx₀_pos
  · refine ⟨G xr - G 0, sub_pos.mpr hG_xr, ?_⟩
    rintro y ⟨x, hx, rfl⟩ hyd
    rw [hleft x hx, hleft 0 hx₀, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    rw [Real.dist_eq] at hyd
    have hGx_lt : G x < G xr := by linarith [abs_lt.mp hyd]
    have hx_lt_xr : x < xr := by
      by_contra hnot
      exact not_le_of_gt hGx_lt (hsm.monotoneOn hxr_mem hx (not_lt.mp hnot))
    linarith
  · let xl := max (x₀ / 2) (x₀ - ε / 2)
    have hxl_pos : 0 < xl := lt_of_lt_of_le (half_pos hx₀_pos) (le_max_left _ _)
    have hxl_lt : xl < x₀ := max_lt (half_lt_self hx₀_pos) (by linarith)
    have hxl_mem : xl ∈ I :=
      ⟨hxl_pos.le, (ENNReal.ofReal_le_ofReal hxl_lt.le).trans_lt hx₀.2⟩
    have hxl_eps : x₀ - xl < ε := by
      have : x₀ - ε / 2 ≤ xl := le_max_right _ _
      linarith
    have hG_xl : G xl < G x₀ := hsm hxl_mem hx₀ hxl_lt
    let δ := min (G xr - G x₀) (G x₀ - G xl)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hG_xr) (sub_pos.mpr hG_xl)
    refine ⟨δ, hδ, ?_⟩
    rintro y ⟨x, hx, rfl⟩ hyd
    rw [hleft x hx, hleft x₀ hx₀, Real.dist_eq]
    rw [Real.dist_eq] at hyd
    have hd1 : δ ≤ G xr - G x₀ := min_le_left _ _
    have hd2 : δ ≤ G x₀ - G xl := min_le_right _ _
    have hGx_upper : G x < G xr := by linarith [(abs_lt.mp hyd).2]
    have hGx_lower : G xl < G x := by linarith [(abs_lt.mp hyd).1]
    have hx_lt_xr : x < xr := by
      by_contra hnot
      exact not_le_of_gt hGx_upper (hsm.monotoneOn hxr_mem hx (not_lt.mp hnot))
    have hxl_lt_x : xl < x := by
      by_contra hnot
      exact not_le_of_gt hGx_lower (hsm.monotoneOn hx hxl_mem (not_lt.mp hnot))
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Concavity of `x ↦ G⁻¹(G x + G c)` on `{x ∈ [0, ν) | G x + G c ∈ G '' [0, ν)}` for any positive
concave weight `u` on `(0, ν)` with interval-integrable reciprocal. -/
theorem concaveOn_inv_add_integralInvTransform {ν : ℝ≥0∞} {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν} u)
    (hu_pos : ∀ t, 0 < t → ENNReal.ofReal t < ν → 0 < u t)
    (hu_int : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {c : ℝ} (hc : c ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}) :
    let I := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ν}
    let G := integralInvTransform u
    let GInv := Function.invFunOn G I
    ConcaveOn ℝ {x ∈ I | G x + G c ∈ G '' I} (fun x ↦ GInv (G x + G c)) := by
  intro I G GInv
  have hsm := integralInvTransform_strictMonoOn hu_conc hu_pos hu_int
  have hleft : ∀ x ∈ I, GInv (G x) = x :=
    hsm.injOn.bijOn_image.invOn_invFunOn.1
  let D := {x ∈ I | G x + G c ∈ G '' I}
  have hD_conv : Convex ℝ D := by
    refine convex_iff_add_mem.mpr fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_
    have hx_mem : a • x₁ + b • x₂ ∈ I := (convex_halfOpenDomain ν) hx₁.1 hx₂.1 ha hb hab
    refine ⟨hx_mem, ?_⟩
    have hGx_nn : 0 ≤ G (a • x₁ + b • x₂) + G c :=
      add_nonneg (integralInvTransform_nonneg hu_conc hu_pos hu_int hx_mem)
        (integralInvTransform_nonneg hu_conc hu_pos hu_int hc)
    rcases le_total x₁ x₂ with h12 | h21
    · have hle : a • x₁ + b • x₂ ≤ x₂ := by
        simp only [smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left h12 ha,
          show a * x₂ + b * x₂ = x₂ by rw [← add_mul, hab, one_mul]]
      obtain ⟨y₂, hy₂, hy₂_eq⟩ := hx₂.2
      exact mem_image_integralInvTransform_of_le hu_int hy₂ hGx_nn
        ((add_le_add_left (hsm.monotoneOn hx_mem hx₂.1 hle) (G c)).trans_eq hy₂_eq.symm)
    · have hle : a • x₁ + b • x₂ ≤ x₁ := by
        simp only [smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left h21 hb,
          show a * x₁ + b * x₁ = x₁ by rw [← add_mul, hab, one_mul]]
      obtain ⟨y₁, hy₁, hy₁_eq⟩ := hx₁.2
      exact mem_image_integralInvTransform_of_le hu_int hy₁ hGx_nn
        ((add_le_add_left (hsm.monotoneOn hx_mem hx₁.1 hle) (G c)).trans_eq hy₁_eq.symm)
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · refine ⟨hD_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have h0 : G 0 = 0 := integralInvTransform_zero u
    have hx_mem : a • x₁ + b • x₂ ∈ I := (convex_halfOpenDomain ν) hx₁.1 hx₂.1 ha hb hab
    simp only [h0, add_zero, hleft x₁ hx₁.1, hleft x₂ hx₂.1]
    rw [hleft _ hx_mem]
  · let H : ℝ → ℝ := fun x ↦ GInv (G x + G c)
    have hG_cont : ContinuousOn G I := continuousOn_integralInvTransform hu_int
    have hGInv_cont : ContinuousOn GInv (G '' I) :=
      continuousOn_invFunOn_integralInvTransform hu_conc hu_pos hu_int
    have hH_cont : ContinuousOn H D :=
      hGInv_cont.comp ((hG_cont.mono fun x (hx : x ∈ D) ↦ hx.1).add continuousOn_const)
        fun x hx ↦ hx.2
    let J := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ν}
    have hJ_open : IsOpen J := isOpen_openDomain ν
    have hGJ_open : IsOpen (G '' J) := isOpen_image_openDomain hu_conc hu_pos hu_int
    have hGc_pos : 0 < G c := by
      have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, by simpa using zero_le.trans_lt hc.2⟩
      simpa [G] using hsm h0 hc hc_pos
    have hintD_sub : interior D ⊆ J := by
      intro x hx
      have hxD : x ∈ D := interior_subset hx
      refine ⟨?_, hxD.1.2⟩
      by_contra hx_nonpos
      have hx0 : x = 0 := le_antisymm (not_lt.mp hx_nonpos) hxD.1.1
      rw [hx0] at hx
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      have hneg : -ε / 2 ∈ D := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
        linarith)
      linarith [hneg.1.1]
    have hH_mem_J : ∀ x ∈ interior D, H x ∈ J := by
      intro x hx
      have hxD : x ∈ D := interior_subset hx
      have hxJ : x ∈ J := hintD_sub hx
      have hHy_mem : H x ∈ I := Function.invFunOn_mem hxD.2
      have hGHy : G (H x) = G x + G c := Function.invFunOn_eq hxD.2
      have hlt : G x < G (H x) := by linarith
      have hxh : x < H x := by
        by_contra hnot
        exact not_le_of_gt hlt (hsm.monotoneOn hHy_mem hxD.1 (not_lt.mp hnot))
      exact ⟨hxJ.1.trans hxh, hHy_mem.2⟩
    have hH_gt : ∀ x ∈ interior D, x < H x := by
      intro x hx
      have hxD : x ∈ D := interior_subset hx
      have hHy_mem : H x ∈ I := Function.invFunOn_mem hxD.2
      have hGHy : G (H x) = G x + G c := Function.invFunOn_eq hxD.2
      by_contra hnot
      have hle := hsm.monotoneOn hHy_mem hxD.1 (not_lt.mp hnot)
      linarith
    have hH_deriv : ∀ x ∈ interior D, HasDerivAt H (u (H x) / u x) x := by
      intro x hx
      have hxD : x ∈ D := interior_subset hx
      have hxJ : x ∈ J := hintD_sub hx
      have hyJ : H x ∈ J := hH_mem_J x hx
      let w₀ := G x + G c
      have hw₀_eq : G (H x) = w₀ := Function.invFunOn_eq hxD.2
      have hw₀_mem : w₀ ∈ G '' J := ⟨H x, hyJ, hw₀_eq⟩
      have hGJ_sub : G '' J ⊆ G '' I := Set.image_mono fun t ht ↦ ⟨ht.1.le, ht.2⟩
      have hGInv_contAt : ContinuousAt GInv w₀ :=
        (hGInv_cont.mono hGJ_sub).continuousAt (hGJ_open.mem_nhds hw₀_mem)
      have hG_deriv_y : HasDerivAt G (u (H x))⁻¹ (H x) :=
        hasDerivAt_integralInvTransform hu_conc hu_pos hu_int hyJ.1 hyJ.2
      have hlocal_inv : ∀ᶠ w in 𝓝 w₀, G (GInv w) = w := by
        filter_upwards [hGJ_open.mem_nhds hw₀_mem] with w hw
        exact Function.invFunOn_eq (hGJ_sub hw)
      have hGInv_deriv : HasDerivAt GInv ((u (H x))⁻¹)⁻¹ w₀ :=
        HasDerivAt.of_local_left_inverse hGInv_contAt hG_deriv_y
          (inv_ne_zero (hu_pos (H x) hyJ.1 hyJ.2).ne') hlocal_inv
      rw [inv_inv] at hGInv_deriv
      have hGx_deriv : HasDerivAt (fun t ↦ G t + G c) (u x)⁻¹ x :=
        (hasDerivAt_integralInvTransform hu_conc hu_pos hu_int hxJ.1 hxJ.2).add_const (G c)
      have hcomp := hGInv_deriv.comp x hGx_deriv
      simpa [H, Function.comp_def, div_eq_mul_inv] using hcomp
    have hH_diff : DifferentiableOn ℝ H (interior D) :=
      fun x hx ↦ (hH_deriv x hx).differentiableAt.differentiableWithinAt
    have hH_mono : MonotoneOn H (interior D) := by
      intro x₁ hx₁ x₂ hx₂ h12
      have hx₁D : x₁ ∈ D := interior_subset hx₁
      have hx₂D : x₂ ∈ D := interior_subset hx₂
      have hy₁I : H x₁ ∈ I := Function.invFunOn_mem hx₁D.2
      have hy₂I : H x₂ ∈ I := Function.invFunOn_mem hx₂D.2
      have hG1 : G (H x₁) = G x₁ + G c := Function.invFunOn_eq hx₁D.2
      have hG2 : G (H x₂) = G x₂ + G c := Function.invFunOn_eq hx₂D.2
      have hleG : G (H x₁) ≤ G (H x₂) := by
        linarith [hsm.monotoneOn hx₁D.1 hx₂D.1 h12]
      by_contra hnot
      exact not_lt_of_ge hleG (hsm hy₂I hy₁I (not_le.mp hnot))
    -- Concavity of u on J gives an antitone right-derivative u_r on J
    have hnu_cvx : ConvexOn ℝ J (-u) := hu_conc.neg
    let ur : ℝ → ℝ := fun t ↦ -derivWithin (-u) (Set.Ioi t) t
    have hur_deriv : ∀ t ∈ J, HasDerivWithinAt u (ur t) (Set.Ici t) t := by
      intro t ht
      have ht_int : t ∈ interior J := by rwa [hJ_open.interior_eq]
      have hd := (hasDerivWithinAt_Ioi_iff_Ici.mp
        (hnu_cvx.hasDerivWithinAt_rightDeriv_of_mem_interior ht_int)).neg
      simpa [ur] using hd
    have hur_anti : AntitoneOn ur J := by
      intro t₁ ht₁ t₂ ht₂ h12
      have ht₁_int : t₁ ∈ interior J := by rwa [hJ_open.interior_eq]
      have ht₂_int : t₂ ∈ interior J := by rwa [hJ_open.interior_eq]
      exact neg_le_neg (hnu_cvx.monotoneOn_rightDeriv ht₁_int ht₂_int h12)
    let φ : ℝ → ℝ := fun x ↦ u (H x) / u x
    have hu_cont : ContinuousOn u J := hu_conc.continuousOn hJ_open
    have hφ_cont : ContinuousOn φ (interior D) := by
      refine (hu_cont.comp (hH_cont.mono interior_subset) hH_mem_J).div
        (hu_cont.mono hintD_sub) fun x hx ↦ (hu_pos x (hintD_sub hx).1 (hintD_sub hx).2).ne'
    have hφ_anti : AntitoneOn φ (interior D) := by
      intro a ha b hb hab
      have hsub_ab : Set.Icc a b ⊆ interior D := hD_conv.interior.ordConnected.out ha hb
      let φ' : ℝ → ℝ := fun x ↦ u (H x) / (u x) ^ 2 * (ur (H x) - ur x)
      have hφ_rderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt φ (φ' x) (Set.Ici x) x := by
        intro x hx
        have hx_int : x ∈ interior D := hsub_ab ⟨hx.1, hx.2.le⟩
        have hxJ : x ∈ J := hintD_sub hx_int
        have hyJ : H x ∈ J := hH_mem_J x hx_int
        have hux_pos : 0 < u x := hu_pos x hxJ.1 hxJ.2
        have hmaps : Set.MapsTo H (Set.Ici x ∩ interior D) (Set.Ici (H x)) :=
          fun t ht ↦ hH_mono hx_int ht.2 ht.1
        have hH_dw : HasDerivWithinAt H (u (H x) / u x) (Set.Ici x ∩ interior D) x :=
          (hH_deriv x hx_int).hasDerivWithinAt
        have huH_dw_inter : HasDerivWithinAt (fun t ↦ u (H t))
            (ur (H x) * (u (H x) / u x)) (Set.Ici x ∩ interior D) x :=
          (hur_deriv (H x) hyJ).comp x hH_dw hmaps
        have huH_dw : HasDerivWithinAt (fun t ↦ u (H t))
            (ur (H x) * (u (H x) / u x)) (Set.Ici x) x :=
          (hasDerivWithinAt_inter (isOpen_interior.mem_nhds hx_int)).mp huH_dw_inter
        have hdiv := huH_dw.div (hur_deriv x hxJ) hux_pos.ne'
        convert hdiv using 1
        dsimp only [φ']
        field_simp [hux_pos.ne']
      have hφ'_le : ∀ x ∈ Set.Ico a b, φ' x ≤ 0 := by
        intro x hx
        have hx_int : x ∈ interior D := hsub_ab ⟨hx.1, hx.2.le⟩
        have hxJ : x ∈ J := hintD_sub hx_int
        have hyJ : H x ∈ J := hH_mem_J x hx_int
        have hur_le : ur (H x) ≤ ur x := hur_anti hxJ hyJ (hH_gt x hx_int).le
        have huH_pos : 0 < u (H x) := hu_pos (H x) hyJ.1 hyJ.2
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg huH_pos.le (sq_nonneg _)) (sub_nonpos.mpr hur_le)
      exact image_le_of_deriv_right_le_deriv_boundary (hφ_cont.mono hsub_ab) hφ_rderiv
        (B := fun _ ↦ φ a) (B' := fun _ ↦ 0) le_rfl continuousOn_const
        (fun x _ ↦ hasDerivWithinAt_const x (Set.Ici x) (φ a)) hφ'_le ⟨hab, le_rfl⟩
    have hderiv_anti : AntitoneOn (deriv H) (interior D) :=
      hφ_anti.congr fun x hx ↦ ((hH_deriv x hx).deriv).symm
    exact hderiv_anti.concaveOn_of_deriv hD_conv hH_cont hH_diff

/-- Every positive concave function `u` on `(0, ∞)` with interval-integrable reciprocal satisfies
`Tendsto (integralInvTransform u) atTop atTop`, hence maps `[0, ∞)` onto `[0, ∞)`. -/
theorem tendsto_integralInvTransform_atTop {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    Tendsto (integralInvTransform u) atTop atTop := by
  have hu2_pos : 0 < u 2 := hu_pos 2 (by norm_num)
  have hubound : ∀ t ≥ (2 : ℝ), u t ≤ t * u 2 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht2
    · linarith
    · have ht1 : (0 : ℝ) < t - 1 := by linarith
      have hw1 : 0 ≤ (t - 2) / (t - 1) := div_nonneg (by linarith) ht1.le
      have hw2 : 0 ≤ 1 / (t - 1) := div_nonneg zero_le_one ht1.le
      have hw_sum : (t - 2) / (t - 1) + 1 / (t - 1) = 1 := by
        field_simp [ht1.ne']
        ring
      have hpt : ((t - 2) / (t - 1)) • (1 : ℝ) + (1 / (t - 1)) • t = 2 := by
        simp only [smul_eq_mul]
        field_simp [ht1.ne']
        ring
      have hconc := hu_conc.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (by linarith : (0 : ℝ) < t) hw1 hw2 hw_sum
      rw [hpt] at hconc
      simp only [smul_eq_mul] at hconc
      have hu1_pos : 0 < u 1 := hu_pos 1 zero_lt_one
      have hterm1 : 0 ≤ (t - 2) / (t - 1) * u 1 := mul_nonneg hw1 hu1_pos.le
      have hdiv_le : 1 / (t - 1) * u t ≤ u 2 := by linarith
      have hut_le : u t ≤ (t - 1) * u 2 := by
        have hmul := mul_le_mul_of_nonneg_left hdiv_le ht1.le
        have hcancel : (t - 1) * (1 / (t - 1) * u t) = u t := by
          field_simp [ht1.ne']
        linarith
      linarith
  have hlower : ∀ x ≥ (2 : ℝ),
      integralInvTransform u 2 + (u 2)⁻¹ * Real.log (x / 2) ≤ integralInvTransform u x := by
    intro x hx
    have hint_02 : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 2 := hu_int 2 (by norm_num)
    have hint_2x : IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 2 x :=
      hint_02.symm.trans (hu_int x (by linarith))
    have hsplit : integralInvTransform u x =
        integralInvTransform u 2 + ∫ t in (2 : ℝ)..x, (u t)⁻¹ := by
      simp only [integralInvTransform_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals hint_02 hint_2x]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (u 2)⁻¹ * t⁻¹) volume 2 x := by
      refine IntervalIntegrable.const_mul ?_ _
      exact (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by
        dsimp; linarith [ht.1]).intervalIntegrable_of_Icc hx
    have hmono : (∫ t in (2 : ℝ)..x, (u 2)⁻¹ * t⁻¹) ≤ ∫ t in (2 : ℝ)..x, (u t)⁻¹ := by
      refine intervalIntegral.integral_mono_on hx hint_inv hint_2x fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ht.1
      have ht_pos : 0 < t := by linarith
      have hut_pos : 0 < u t := hu_pos t ht_pos
      have hle := inv_anti₀ hut_pos (hubound t ht2)
      simpa [mul_inv_rev, mul_comm] using hle
    have heval : (∫ t in (2 : ℝ)..x, (u 2)⁻¹ * t⁻¹) = (u 2)⁻¹ * Real.log (x / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by linarith)]
    linarith
  have htend_rhs : Tendsto (fun x : ℝ ↦ integralInvTransform u 2 + (u 2)⁻¹ * Real.log (x / 2))
      atTop atTop := by
    have hdiv : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
      tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    have hlog : Tendsto (fun x : ℝ ↦ Real.log (x / 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp hdiv
    have hmul : Tendsto (fun x : ℝ ↦ (u 2)⁻¹ * Real.log (x / 2)) atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr hu2_pos) hlog
    exact tendsto_atTop_add_const_left atTop (integralInvTransform u 2) hmul
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (2 : ℝ)).mono hlower) htend_rhs

/-- Image `integralInvTransform u '' Set.Ici 0 = Set.Ici 0` for every positive concave `u` on
`(0, ∞)` with interval-integrable reciprocal. -/
theorem image_integralInvTransform_Ici_eq {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    integralInvTransform u '' Set.Ici 0 = Set.Ici 0 := by
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x hx.1
  have hcont : ContinuousOn (integralInvTransform u) (Set.Ici 0) := by
    simpa only [halfOpenDomain_top_eq] using continuousOn_integralInvTransform hu_int'
  have hmono : MonotoneOn (integralInvTransform u) (Set.Ici 0) := by
    simpa only [halfOpenDomain_top_eq] using
      (integralInvTransform_strictMonoOn (ν := ⊤) (openDomain_top_eq.symm ▸ hu_conc)
        (fun t ht _ ↦ hu_pos t ht) hu_int').monotoneOn
  simpa using hcont.image_Ici_of_monotoneOn hmono
    (tendsto_integralInvTransform_atTop hu_conc hu_pos hu_int)

/-- Unconditional concavity of `x ↦ G⁻¹(G x + G c)` on `[0, ∞)` when `ν = ∞`. -/
theorem concaveOn_inv_add_integralInvTransform_Ici {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    {c : ℝ} (hc : 0 ≤ c) :
    let G := integralInvTransform u
    let GInv := Function.invFunOn G (Set.Ici 0)
    ConcaveOn ℝ (Set.Ici 0) (fun x ↦ GInv (G x + G c)) := by
  intro G GInv
  have hu_conc' : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} u :=
    openDomain_top_eq.symm ▸ hu_conc
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x hx.1
  have hc' : c ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} :=
    ⟨hc, ENNReal.ofReal_lt_top⟩
  have himg := image_integralInvTransform_Ici_eq hu_conc hu_pos hu_int
  have hgen := concaveOn_inv_add_integralInvTransform hu_conc'
    (fun t ht _ ↦ hu_pos t ht) hu_int' hc'
  dsimp only at hgen
  have hdom : {x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} |
      G x + G c ∈ G '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)}} = Set.Ici 0 := by
    rw [halfOpenDomain_top_eq, himg]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro hx
    have hx' : x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)} :=
      ⟨hx, ENNReal.ofReal_lt_top⟩
    exact add_nonneg
      (integralInvTransform_nonneg hu_conc' (fun t ht _ ↦ hu_pos t ht) hu_int' hx')
      (integralInvTransform_nonneg hu_conc' (fun t ht _ ↦ hu_pos t ht) hu_int' hc')
  rw [hdom] at hgen
  simpa only [GInv, halfOpenDomain_top_eq] using hgen

/-- On a bounded interval `[0, r)` (`0 < r`), the range of `integralInvTransform u` is `[0, ∞)`
if and only if `Tendsto (integralInvTransform u) (𝓝[<] r) atTop`. -/
theorem image_integralInvTransform_Ico_eq_Ici_iff {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    integralInvTransform u '' Set.Ico 0 r = Set.Ici 0 ↔
      Tendsto (integralInvTransform u) (𝓝[<] r) atTop := by
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x (halfOpenDomain_ofReal_eq hr ▸ hx)
  have hsm : StrictMonoOn (integralInvTransform u) (Set.Ico 0 r) := by
    simpa only [halfOpenDomain_ofReal_eq hr] using
      integralInvTransform_strictMonoOn (ν := ENNReal.ofReal r)
        ((openDomain_ofReal_eq hr).symm ▸ hu_conc)
        (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩) hu_int'
  constructor
  · intro himg
    rw [Filter.tendsto_atTop]
    intro B
    have hmem : max B 0 ∈ integralInvTransform u '' Set.Ico 0 r := by
      rw [himg]; exact le_max_right B 0
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmem
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hx₀.2] with x hx_gt hx_lt
    have hx_mem : x ∈ Set.Ico 0 r := ⟨hx₀.1.trans (Set.mem_Ioi.mp hx_gt).le, hx_lt⟩
    have hlt := hsm hx₀ hx_mem hx_gt
    linarith [le_max_left B 0]
  · intro htend
    ext y
    simp only [Set.mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h0 : (0 : ℝ) ∈ Set.Ico 0 r := ⟨le_rfl, hr⟩
      simpa using hsm.monotoneOn h0 hx hx.1
    · intro hy
      have hev := (Filter.tendsto_atTop.mp htend y).and
        (nhdsWithin_le_nhds (Ioi_mem_nhds hr))
      obtain ⟨b, ⟨hb_gt_y, hb0⟩, hbr⟩ := (hev.and self_mem_nhdsWithin).exists
      have hb_mem : b ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < ENNReal.ofReal r} :=
        (halfOpenDomain_ofReal_eq hr).symm ▸ ⟨(Set.mem_Ioi.mp hb0).le, hbr⟩
      have hmem := mem_image_integralInvTransform_of_le hu_int' hb_mem hy hb_gt_y
      rwa [halfOpenDomain_ofReal_eq hr] at hmem

/-- Concavity of `x ↦ G⁻¹(G x + G c)` across all of `[0, r)` when `Tendsto G (𝓝[<] r) atTop`. -/
theorem concaveOn_inv_add_integralInvTransform_Ico_of_tendsto {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x)
    (htend : Tendsto (integralInvTransform u) (𝓝[<] r) atTop)
    {c : ℝ} (hc : c ∈ Set.Ico 0 r) :
    let G := integralInvTransform u
    let GInv := Function.invFunOn G (Set.Ico 0 r)
    G '' Set.Ico 0 r = Set.Ici 0 ∧ ConcaveOn ℝ (Set.Ico 0 r) (fun x ↦ GInv (G x + G c)) := by
  intro G GInv
  have himg := (image_integralInvTransform_Ico_eq_Ici_iff hr hu_conc hu_pos hu_int).mpr htend
  refine ⟨himg, ?_⟩
  have hu_conc' : ConcaveOn ℝ {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal r} u :=
    (openDomain_ofReal_eq hr).symm ▸ hu_conc
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x (halfOpenDomain_ofReal_eq hr ▸ hx)
  have hc' : c ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r} :=
    (halfOpenDomain_ofReal_eq hr).symm ▸ hc
  have hgen := concaveOn_inv_add_integralInvTransform hu_conc'
    (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩) hu_int' hc'
  dsimp only at hgen
  have hdom : {x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r} |
      G x + G c ∈ G '' {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r}} =
      Set.Ico 0 r := by
    rw [halfOpenDomain_ofReal_eq hr, himg]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro hx
    have hx' : x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r} :=
      (halfOpenDomain_ofReal_eq hr).symm ▸ hx
    exact add_nonneg
      (integralInvTransform_nonneg hu_conc'
        (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩) hu_int' hx')
      (integralInvTransform_nonneg hu_conc'
        (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩) hu_int' hc')
  rw [hdom] at hgen
  simpa only [GInv, halfOpenDomain_ofReal_eq hr] using hgen

/-- Concavity of `integralInvTransform u` on `[0, ∞)` when `u` is positive, concave, and
nondecreasing on `(0, ∞)`. -/
theorem concaveOn_integralInvTransform_of_monotoneOn {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioi 0) u)
    (hu_mono : MonotoneOn u (Set.Ioi 0))
    (hu_pos : ∀ t > 0, 0 < u t)
    (hu_int : ∀ x ≥ 0, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    ConcaveOn ℝ (Set.Ici 0) (integralInvTransform u) := by
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < (⊤ : ℝ≥0∞)},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x hx.1
  have hcont : ContinuousOn (integralInvTransform u) (Set.Ici 0) := by
    simpa only [halfOpenDomain_top_eq] using continuousOn_integralInvTransform hu_int'
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (integralInvTransform u) (u x)⁻¹ x :=
    fun x hx ↦ hasDerivAt_integralInvTransform (ν := ⊤) (openDomain_top_eq.symm ▸ hu_conc)
      (fun t ht _ ↦ hu_pos t ht) hu_int' hx ENNReal.ofReal_lt_top
  have hdiff : DifferentiableOn ℝ (integralInvTransform u) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (deriv (integralInvTransform u)) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro x₁ hx₁ x₂ hx₂ h12
    rw [(hderiv x₁ hx₁).deriv, (hderiv x₂ hx₂).deriv]
    exact inv_anti₀ (hu_pos x₁ hx₁) (hu_mono hx₁ hx₂ h12)
  exact hanti.concaveOn_of_deriv (convex_Ici 0) hcont hdiff

/-- Convexity of `integralInvTransform u` on `[0, r)` when `u` is positive, concave, and
nonincreasing on `(0, r)`. -/
theorem convexOn_integralInvTransform_of_antitoneOn {r : ℝ} (hr : 0 < r) {u : ℝ → ℝ}
    (hu_conc : ConcaveOn ℝ (Set.Ioo 0 r) u)
    (hu_anti : AntitoneOn u (Set.Ioo 0 r))
    (hu_pos : ∀ t ∈ Set.Ioo 0 r, 0 < u t)
    (hu_int : ∀ x ∈ Set.Ico 0 r, IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x) :
    ConvexOn ℝ (Set.Ico 0 r) (integralInvTransform u) := by
  have hu_int' : ∀ x ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ENNReal.ofReal r},
      IntervalIntegrable (fun t ↦ (u t)⁻¹) volume 0 x :=
    fun x hx ↦ hu_int x (halfOpenDomain_ofReal_eq hr ▸ hx)
  have hcont : ContinuousOn (integralInvTransform u) (Set.Ico 0 r) := by
    simpa [halfOpenDomain_ofReal_eq hr] using continuousOn_integralInvTransform hu_int'
  have hderiv : ∀ x ∈ Set.Ioo 0 r, HasDerivAt (integralInvTransform u) (u x)⁻¹ x :=
    fun x hx ↦ hasDerivAt_integralInvTransform (ν := ENNReal.ofReal r)
      ((openDomain_ofReal_eq hr).symm ▸ hu_conc)
      (fun t ht1 ht2 ↦ hu_pos t ⟨ht1, (ENNReal.ofReal_lt_ofReal_iff hr).mp ht2⟩) hu_int'
      hx.1 ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hx.2)
  have hint_eq : interior (Set.Ico 0 r) = Set.Ioo 0 r := interior_Ico
  have hdiff : DifferentiableOn ℝ (integralInvTransform u) (interior (Set.Ico 0 r)) := by
    rw [hint_eq]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv (integralInvTransform u)) (interior (Set.Ico 0 r)) := by
    rw [hint_eq]
    intro x₁ hx₁ x₂ hx₂ h12
    rw [(hderiv x₁ hx₁).deriv, (hderiv x₂ hx₂).deriv]
    exact inv_anti₀ (hu_pos x₂ hx₂) (hu_anti hx₁ hx₂ h12)
  exact hmono.convexOn_of_deriv (convex_Ico 0 r) hcont hdiff

/-- Sublinearity `G (2 * x) ≤ 2 * G x` at doubling points for a concave function `G` on `[0, ∞)`
with `G 0 = 0`. -/
theorem concave_two_mul_le {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Set.Ici 0) G) (hG0 : G 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : G (2 * x) ≤ 2 * G x := by
  have h2x : 2 * x ∈ Set.Ici (0 : ℝ) := mul_nonneg zero_le_two hx
  have hcomb := hG.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) h2x
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hG0] at hcomb
  rw [show (1 / 2 : ℝ) * (2 * x) = x by ring] at hcomb
  linarith

/-- Superlinearity `2 * G x ≤ G (2 * x)` at doubling points for a convex function `G` on `[0, ∞)`
with `G 0 = 0`. -/
theorem convex_two_mul_ge {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Ici 0) G) (hG0 : G 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : 2 * G x ≤ G (2 * x) := by
  have h2x : 2 * x ∈ Set.Ici (0 : ℝ) := mul_nonneg zero_le_two hx
  have hcomb := hG.2 (by simp : (0 : ℝ) ∈ Set.Ici 0) h2x
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, hG0] at hcomb
  rw [show (1 / 2 : ℝ) * (2 * x) = x by ring] at hcomb
  linarith

end IntegralInvTransform

/-! ### Bilinear Concavity Lower Bound on $G^{-1}(G(a) + G(b))$ -/

section BilinearConcavity

/-- Bilinear concavity lower bound on `[0, m]^2`: if `G` is injective on `S ⊇ [0, m]` with
`G 0 = 0` and `x ↦ G⁻¹(G x + G c)` is concave on `[0, m]` for every `c ∈ [0, m]`, then
`a + b + (G⁻¹(2 G m) - 2 m) / m^2 * (a * b) ≤ G⁻¹(G a + G b)` for all `a, b ∈ [0, m]`. -/
theorem inv_add_ge_quad {S : Set ℝ} {G : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hS : Set.Icc 0 m ⊆ S) (hinj : Set.InjOn G S) (hG0 : G 0 = 0)
    (hconc : ∀ c ∈ Set.Icc 0 m,
      ConcaveOn ℝ (Set.Icc 0 m) (fun x ↦ Function.invFunOn G S (G x + G c)))
    {a b : ℝ} (ha : a ∈ Set.Icc 0 m) (hb : b ∈ Set.Icc 0 m) :
    let GInv := Function.invFunOn G S
    a + b + (GInv (2 * G m) - 2 * m) / m ^ 2 * (a * b) ≤ GInv (G a + G b) := by
  intro GInv
  have hleft : ∀ x ∈ S, GInv (G x) = x :=
    hinj.bijOn_image.invOn_invFunOn.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 m := ⟨le_rfl, hm.le⟩
  have hm_mem : m ∈ Set.Icc 0 m := ⟨hm.le, le_rfl⟩
  let lam := a / m
  let eta := b / m
  have hlam0 : 0 ≤ lam := div_nonneg ha.1 hm.le
  have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hm).mpr ha.2)
  have heta0 : 0 ≤ eta := div_nonneg hb.1 hm.le
  have heta1 : 0 ≤ 1 - eta := sub_nonneg.mpr ((div_le_one hm).mpr hb.2)
  have ha_eq : (1 - lam) • (0 : ℝ) + lam • m = a := by
    simp only [smul_eq_mul, mul_zero, zero_add, lam, div_mul_cancel₀ _ hm.ne']
  have hb_eq : (1 - eta) • (0 : ℝ) + eta • m = b := by
    simp only [smul_eq_mul, mul_zero, zero_add, eta, div_mul_cancel₀ _ hm.ne']
  have hstep1 := (hconc b hb).2 h0_mem hm_mem hlam1 hlam0 (by ring)
  rw [ha_eq] at hstep1
  simp only [smul_eq_mul] at hstep1
  change (1 - lam) * GInv (G 0 + G b) + lam * GInv (G m + G b) ≤
      GInv (G a + G b) at hstep1
  have hconc_m : ConcaveOn ℝ (Set.Icc 0 m) (fun y ↦ GInv (G m + G y)) := by
    simpa [add_comm] using hconc m hm_mem
  have hstep2 := hconc_m.2 h0_mem hm_mem heta1 heta0 (by ring)
  rw [hb_eq] at hstep2
  simp only [smul_eq_mul] at hstep2
  have hG0b : GInv (G 0 + G b) = b := by
    rw [hG0, zero_add, hleft b (hS hb)]
  have hGm0 : GInv (G m + G 0) = m := by
    rw [hG0, add_zero, hleft m (hS hm_mem)]
  have hGmm : GInv (G m + G m) = GInv (2 * G m) := by ring_nf
  rw [hG0b] at hstep1
  rw [hGm0, hGmm] at hstep2
  have hmul : lam * ((1 - eta) * m + eta * GInv (2 * G m)) ≤ lam * GInv (G m + G b) :=
    mul_le_mul_of_nonneg_left hstep2 hlam0
  have halg : (1 - lam) * b + lam * ((1 - eta) * m + eta * GInv (2 * G m)) =
      a + b + (GInv (2 * G m) - 2 * m) / m ^ 2 * (a * b) := by
    dsimp only [lam, eta]
    field_simp [hm.ne']
    ring
  linarith

end BilinearConcavity

end Papers.arxiv_2610_21231

