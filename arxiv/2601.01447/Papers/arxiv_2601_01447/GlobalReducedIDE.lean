module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.InteriorIDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Global Solution of the First-Order Reduced Integro-Differential Equation

This module glues the interior Volterra solution $g_*$ on $[0, u_0]$ (`interiorSolution`) and the
tail fixed-point solution $g^*$ on $[u_0, \infty)$ (`tailSolution`) into a strictly positive,
continuously differentiable global solution $\hat{g} : (0, \infty) \to (0, \infty)$ of the reduced
integro-differential equation (5) from Section 2 (Lemma 2 and Theorem 1.1) of
Platon Promyslov's *"On the integro-differential equation arising in the ruin problem for annuity
payment models"* (`arXiv:2601.01447`), and establishes its uniqueness, global $L^1(0, \infty)$
integrability, and uniform decay bounds on $u \hat{g}(u)$ and $u^2 \hat{g}'(u)$.

## Main declarations

* `Papers.arxiv_2601_01447.globalReducedSolution`: glued global solution $\hat{g}(u)$ on
  $[0, \infty)$ (extended by $0$ for $u < 0$).
* `Papers.arxiv_2601_01447.globalReducedSolution_of_le`,
  `Papers.arxiv_2601_01447.globalReducedSolution_of_ge`,
  `Papers.arxiv_2601_01447.globalReducedSolution_pos`,
  `Papers.arxiv_2601_01447.globalReducedSolution_continuousOn`.
* `Papers.arxiv_2601_01447.globalReducedSolution_integrableOn_Ioi`,
  `Papers.arxiv_2601_01447.integral_globalReducedSolution_pos`.
* `Papers.arxiv_2601_01447.globalReducedSolution_hasDerivAt`,
  `Papers.arxiv_2601_01447.globalReducedSolution_satisfiesReducedIDE`,
  `Papers.arxiv_2601_01447.globalReducedSolution_continuousOn_deriv`,
  `Papers.arxiv_2601_01447.globalReducedSolution_unique`.
* `Papers.arxiv_2601_01447.exists_bound_globalReducedSolution`,
  `Papers.arxiv_2601_01447.exists_bound_id_mul_globalReducedSolution`,
  `Papers.arxiv_2601_01447.exists_bound_sq_mul_deriv_globalReducedSolution`.
* `Papers.arxiv_2601_01447.globalReducedSolution_standard_witness`.

## Source correspondence

* Section 2, Lemma 2 (lines 257–325) and Theorem 1.1 (lines 140–150):
  `globalReducedSolution`, `globalReducedSolution_satisfiesReducedIDE`,
  `globalReducedSolution_unique`, `globalReducedSolution_integrableOn_Ioi`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2601_01447

private lemma u₀_pos_global {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) : 0 < u₀ :=
  (mul_pos hp.mu_pos hν.expectation_pos).trans hu₀

/-! ### 1. Glued Global Solution $\hat{g}$ on $[0, \infty)$ -/

/-- Global solution $\hat{g}(u)$ of the reduced IDE (5) obtained by gluing $g_*$ on
$[0, u_0]$ and $g^*$ on $[u_0, \infty)$, extended by $0$ for $u < 0$. -/
def globalReducedSolution (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) : ℝ :=
  if u ≤ u₀ then interiorSolution p hp hν hγ hu₀ u else tailSolution p ν u₀ u

theorem globalReducedSolution_of_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ≤ u₀) :
    globalReducedSolution p hp hν hγ hu₀ u = interiorSolution p hp hν hγ hu₀ u := by
  simp [globalReducedSolution, hu]

theorem globalReducedSolution_of_ge {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u₀ ≤ u) :
    globalReducedSolution p hp hν hγ hu₀ u = tailSolution p ν u₀ u := by
  rcases eq_or_lt_of_le hu with rfl | hgt
  · rw [globalReducedSolution_of_le hp hν hγ hu₀ le_rfl, interiorSolution_u₀ hp hν hγ hu₀]
  · simp [globalReducedSolution, not_le.mpr hgt]

theorem globalReducedSolution_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 ≤ u) :
    0 < globalReducedSolution p hp hν hγ hu₀ u := by
  rcases le_or_gt u u₀ with hle | hgt
  · rw [globalReducedSolution_of_le hp hν hγ hu₀ hle]
    exact interiorSolution_pos hp hν hγ hu₀ ⟨hu, hle⟩
  · rw [globalReducedSolution_of_ge hp hν hγ hu₀ hgt.le]
    exact tailSolution_pos hp hν (zero_lt_one.trans hγ) hu₀ u hgt.le

theorem globalReducedSolution_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 ≤ u) :
    0 ≤ globalReducedSolution p hp hν hγ hu₀ u :=
  (globalReducedSolution_pos hp hν hγ hu₀ hu).le

theorem globalReducedSolution_continuousOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (globalReducedSolution p hp hν hγ hu₀) (Ici 0) := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have h1 : ContinuousOn (globalReducedSolution p hp hν hγ hu₀) (Icc 0 u₀) :=
    (interiorSolution_continuousOn hp hν hγ hu₀).congr fun u hu ↦
      globalReducedSolution_of_le hp hν hγ hu₀ hu.2
  have h2 : ContinuousOn (globalReducedSolution p hp hν hγ hu₀) (Ici u₀) :=
    (tailSolution_continuousOn hp hν hγ0 hu₀).congr fun u hu ↦
      globalReducedSolution_of_ge hp hν hγ hu₀ hu
  have hunion : Icc (0 : ℝ) u₀ ∪ Ici u₀ = Ici 0 := Icc_union_Ici_eq_Ici hu₀_pos.le
  rw [← hunion]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici

/-! ### 2. Uniform Decay Bounds and Global $L^1(0, \infty)$ Integrability -/

/-- Global supremum bound $\sup_{u \ge 0} \hat{g}(u) \le C_g$. -/
theorem exists_bound_globalReducedSolution {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C > 0, ∀ u ∈ Ici (0 : ℝ),
      0 < globalReducedSolution p hp hν hγ hu₀ u ∧
        globalReducedSolution p hp hν hγ hu₀ u ≤ C := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (interiorSolution_continuousOn hp hν hγ hu₀)
  let C₂ : ℝ := ‖tailFixedPoint p ν u₀‖ * u₀ ^ (-p.gamma)
  let C : ℝ := max 1 (max C₁ C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u (hu : 0 ≤ u) ↦ ?_⟩
  refine ⟨globalReducedSolution_pos hp hν hγ hu₀ hu, ?_⟩
  rcases le_or_gt u u₀ with hle | hgt
  · rw [globalReducedSolution_of_le hp hν hγ hu₀ hle]
    have hle1 : interiorSolution p hp hν hγ hu₀ u ≤ C₁ :=
      (Real.le_norm_self _).trans (hC₁ u ⟨hu, hle⟩)
    exact hle1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [globalReducedSolution_of_ge hp hν hγ hu₀ hgt.le, tailSolution_of_mem p ν hgt.le]
    have hu_pos : 0 < u := hu₀_pos.trans hgt
    have hf_le : tailFixedPoint p ν u₀ ⟨u, hgt.le⟩ ≤ ‖tailFixedPoint p ν u₀‖ :=
      (Real.le_norm_self _).trans
        (by simpa [Real.norm_eq_abs] using (tailFixedPoint p ν u₀).norm_coe_le_norm ⟨u, hgt.le⟩)
    have hrpow_le : u ^ (-p.gamma) ≤ u₀ ^ (-p.gamma) :=
      Real.rpow_le_rpow_of_nonpos hu₀_pos hgt.le (neg_nonpos.mpr hγ0.le)
    have hprod : u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hgt.le⟩ ≤ C₂ := by
      rw [mul_comm]
      exact mul_le_mul hf_le hrpow_le (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _)
    exact hprod.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Uniform bound $\sup_{u \ge 0} u \hat{g}(u) \le C_1$ (valid since $\gamma > 1$). -/
theorem exists_bound_id_mul_globalReducedSolution {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C > 0, ∀ u ∈ Ici (0 : ℝ), u * globalReducedSolution p hp hν hγ hu₀ u ≤ C := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  obtain ⟨Cg, _, hCg⟩ := exists_bound_globalReducedSolution hp hν hγ hu₀
  let C₂ : ℝ := ‖tailFixedPoint p ν u₀‖ * u₀ ^ (1 - p.gamma)
  let C : ℝ := max 1 (max (u₀ * Cg) C₂)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u (hu : 0 ≤ u) ↦ ?_⟩
  rcases le_or_gt u u₀ with hle | hgt
  · have hmul : u * globalReducedSolution p hp hν hγ hu₀ u ≤ u₀ * Cg :=
      mul_le_mul hle (hCg u hu).2 (hCg u hu).1.le hu₀_pos.le
    exact hmul.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hu_pos : 0 < u := hu₀_pos.trans hgt
    rw [globalReducedSolution_of_ge hp hν hγ hu₀ hgt.le, tailSolution_of_mem p ν hgt.le]
    have hf_le : tailFixedPoint p ν u₀ ⟨u, hgt.le⟩ ≤ ‖tailFixedPoint p ν u₀‖ :=
      (Real.le_norm_self _).trans
        (by simpa [Real.norm_eq_abs] using (tailFixedPoint p ν u₀).norm_coe_le_norm ⟨u, hgt.le⟩)
    have hpow_eq : u * u ^ (-p.gamma) = u ^ (1 - p.gamma) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos]
      ring_nf
    have hrpow_le : u ^ (1 - p.gamma) ≤ u₀ ^ (1 - p.gamma) :=
      Real.rpow_le_rpow_of_nonpos hu₀_pos hgt.le (by linarith)
    calc u * (u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hgt.le⟩)
        = tailFixedPoint p ν u₀ ⟨u, hgt.le⟩ * (u * u ^ (-p.gamma)) := by ring
      _ = tailFixedPoint p ν u₀ ⟨u, hgt.le⟩ * u ^ (1 - p.gamma) := by rw [hpow_eq]
      _ ≤ ‖tailFixedPoint p ν u₀‖ * u₀ ^ (1 - p.gamma) :=
          mul_le_mul hf_le hrpow_le (Real.rpow_nonneg hu_pos.le _) (norm_nonneg _)
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)

/-- Global integrability $\hat{g} \in L^1((0, \infty))$ when $\gamma > 1$. -/
theorem globalReducedSolution_integrableOn_Ioi {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    IntegrableOn (globalReducedSolution p hp hν hγ hu₀) (Ioi 0) volume := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have h1 : IntegrableOn (globalReducedSolution p hp hν hγ hu₀) (Ioc 0 u₀) volume :=
    ((globalReducedSolution_continuousOn hp hν hγ hu₀).mono
      Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (globalReducedSolution p hp hν hγ hu₀) (Ioi u₀) volume := by
    have hmeas : AEStronglyMeasurable (globalReducedSolution p hp hν hγ hu₀)
        (volume.restrict (Ioi u₀)) :=
      ((globalReducedSolution_continuousOn hp hν hγ hu₀).mono
        (Ioi_subset_Ici (le_of_lt hu₀_pos))).aestronglyMeasurable measurableSet_Ioi
    have hdom : IntegrableOn (fun y : ℝ ↦ ‖tailFixedPoint p ν u₀‖ * y ^ (-p.gamma))
        (Ioi u₀) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hu₀_pos).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : u₀ < y)
    have hy_pos : 0 < y := hu₀_pos.trans hy
    rw [globalReducedSolution_of_ge hp hν hγ hu₀ hy.le, tailSolution_of_mem p ν hy.le,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using (tailFixedPoint p ν u₀).norm_coe_le_norm ⟨y, hy.le⟩)
      (Real.rpow_nonneg hy_pos.le _)
  have hunion : Ioc (0 : ℝ) u₀ ∪ Ioi u₀ = Ioi 0 := Ioc_union_Ioi_eq_Ioi hu₀_pos.le
  rw [← hunion]
  exact h1.union h2

/-- Strict positivity of the normalizing constant $\int_0^\infty \hat{g}(y)\,dy > 0$. -/
theorem integral_globalReducedSolution_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    0 < ∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun y (hy : 0 < y) ↦ globalReducedSolution_nonneg hp hν hγ hu₀ hy.le))
    (globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀)]
  have hsub : Ioc 0 u₀ ⊆
      Function.support (globalReducedSolution p hp hν hγ hu₀) ∩ Ioi 0 := by
    intro y hy
    exact ⟨Function.mem_support.mpr
      (globalReducedSolution_pos hp hν hγ hu₀ hy.1.le).ne', hy.1⟩
  have hvol_pos : (0 : ENNReal) < volume (Ioc 0 u₀) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu₀_pos)
  exact hvol_pos.trans_le (measure_mono hsub)

/-! ### 3. Fubini-Volterra Equivalence and Differentiability Across $u_0$ -/

private lemma map_add_left_volume_Ioi_shift (u a : ℝ) :
    (volume.restrict (Ioi (a - u))).map (u + ·) = volume.restrict (Ioi a) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_add u) hs,
    Measure.restrict_apply ((measurable_const_add u) hs), Measure.restrict_apply hs]
  have hpre : (u + ·) ⁻¹' s ∩ Ioi (a - u) = (u + ·) ⁻¹' (s ∩ Ioi a) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Ioi]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [hpre, ← Measure.map_apply (measurable_const_add u) (hs.inter measurableSet_Ioi),
    map_add_left_eq_self]

private lemma ideOpA_globalReducedSolution_eq_split {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ u : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀)
    (hu_pos : 0 < u) (hu_le : u ≤ u₀) :
    ideOpA p ν (globalReducedSolution p hp hν hγ hu₀) u =
      interiorSourceH p ν u₀ u +
        p.mu * ∫ y in Ioc u u₀,
          interiorSolution p hp hν hγ hu₀ y * tailCdf ν (y - u) := by
  have := hν.isProbabilityMeasure
  let gHat := globalReducedSolution p hp hν hγ hu₀
  have hg_int_Ioi0 : IntegrableOn gHat (Ioi 0) volume :=
    globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀
  have hmap_u : (volume.restrict (Ioi (0 : ℝ))).map (u + ·) = volume.restrict (Ioi u) := by
    simpa using map_add_left_volume_Ioi_shift u u
  have hmeas_g : AEStronglyMeasurable gHat (volume.restrict (Ioi u)) :=
    (hg_int_Ioi0.mono_set (Ioi_subset_Ioi hu_pos.le)).aestronglyMeasurable
  have hmeas_tail : AEStronglyMeasurable (fun y ↦ tailCdf ν (y - u))
      (volume.restrict (Ioi u)) :=
    ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hint_prod : IntegrableOn (fun y ↦ gHat y * tailCdf ν (y - u)) (Ioi u) volume := by
    refine (hg_int_Ioi0.mono_set (Ioi_subset_Ioi hu_pos.le)).mono'
      (hmeas_g.mul hmeas_tail) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : u < y)
    have hy0 : 0 ≤ y := (hu_pos.trans hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (globalReducedSolution_nonneg hp hν hγ hu₀ hy0),
      abs_of_nonneg (tailCdf_nonneg ν _)]
    exact mul_le_of_le_one_right (globalReducedSolution_nonneg hp hν hγ hu₀ hy0)
      (tailCdf_le_one ν _)
  have hchange : ∫ z in Ioi (0 : ℝ), gHat (u + z) * tailCdf ν z =
      ∫ y in Ioi u, gHat y * tailCdf ν (y - u) := by
    rw [← hmap_u,
      integral_map (measurable_const_add u).aemeasurable (hmap_u ▸ hmeas_g.mul hmeas_tail)]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    simp
  have hunion : Ioc u u₀ ∪ Ioi u₀ = Ioi u := Ioc_union_Ioi_eq_Ioi hu_le
  have hsplit : ∫ y in Ioi u, gHat y * tailCdf ν (y - u) =
      (∫ y in Ioc u u₀, gHat y * tailCdf ν (y - u)) +
        ∫ y in Ioi u₀, gHat y * tailCdf ν (y - u) := by
    rw [← hunion]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_prod.mono_set (hunion ▸ subset_union_left))
      (hint_prod.mono_set (hunion ▸ subset_union_right))
  have hpart1 : ∫ y in Ioc u u₀, gHat y * tailCdf ν (y - u) =
      ∫ y in Ioc u u₀, interiorSolution p hp hν hγ hu₀ y * tailCdf ν (y - u) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    dsimp only [gHat]
    rw [globalReducedSolution_of_le hp hν hγ hu₀ hy.2]
  have hpart2 : ∫ y in Ioi u₀, gHat y * tailCdf ν (y - u) =
      ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : u₀ < y) ↦ ?_
    dsimp only [gHat]
    rw [globalReducedSolution_of_ge hp hν hγ hu₀ hy.le]
  rw [ideOpA_def, hchange, hsplit, hpart1, hpart2, interiorSourceH_apply]
  ring

private lemma measurable_indicator_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    Measurable ((Icc a b).indicator f) := by
  have hmeas : Measurable (fun x : Icc a b ↦ f x) := hf.domRestrict.measurable
  have hemb : MeasurableEmbedding (Subtype.val : Icc a b → ℝ) :=
    isClosed_Icc.isClosedEmbedding_subtypeVal.measurableEmbedding
  intro s hs
  have hpre : ((Icc a b).indicator f) ⁻¹' s =
      (Subtype.val '' ((fun x : Icc a b ↦ f x) ⁻¹' s)) ∪
        ((Icc a b)ᶜ ∩ ((fun _ ↦ (0 : ℝ)) ⁻¹' s)) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h ↦ Or.inl ⟨hx, h⟩, by
        rintro (⟨_, h⟩ | ⟨hnc, _⟩)
        · exact h
        · exact absurd hx hnc⟩
    · simp only [mem_preimage, indicator_of_notMem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h ↦ Or.inr ⟨hx, h⟩, by
        rintro (⟨hc, _⟩ | ⟨_, h⟩)
        · exact absurd hc hx
        · exact h⟩
  rw [hpre]
  exact (hemb.measurableSet_image.mpr (hmeas hs)).union
    (measurableSet_Icc.compl.inter (measurable_const hs))

private lemma fubini_volterraKernel_integral (p : AnnuityParams)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ u : ℝ}
    (hu_pos : 0 < u) (hu_le : u ≤ u₀) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc u u₀)) :
    (∫ y in Ioc u u₀,
        (∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t)) * g y) =
      ∫ t in u..u₀,
        (t ^ (p.gamma - 2) * Real.exp (p.alpha / t)) *
          ∫ y in Ioc t u₀, g y * tailCdf ν (y - t) := by
  have := hν.isProbabilityMeasure
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  let μ : Measure ℝ := volume.restrict (Ioc u u₀)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hφ_cont : ContinuousOn φ (Icc u u₀) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc u u₀) ↦
        Or.inl (hu_pos.trans_le ht.1).ne').mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Icc u u₀) ↦
          (hu_pos.trans_le ht.1).ne')))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let Ψ : ℝ → ℝ → ℝ := fun t y ↦
    if t < y then φ t * tailCdf ν (y - t) * g y else 0
  have hφ_meas : Measurable φ :=
    (measurable_id.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
  have hg_meas : Measurable ((Icc u u₀).indicator g) :=
    measurable_indicator_Icc hg_cont
  let Ψ' : ℝ → ℝ → ℝ := fun t y ↦
    if t < y then φ t * tailCdf ν (y - t) * (Icc u u₀).indicator g y else 0
  have hΨ'_meas : Measurable (Function.uncurry Ψ') :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((hφ_meas.comp measurable_fst).mul
        ((measurable_tailCdf ν).comp (measurable_snd.sub measurable_fst))).mul
        (hg_meas.comp measurable_snd))
      measurable_const
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ.prod μ) := by
    have hdom : Integrable (fun _ : ℝ × ℝ ↦ max Mφ 0 * max Mg 0) (μ.prod μ) :=
      integrable_const _
    refine hdom.mono' ?_ ?_
    · refine hΨ'_meas.aestronglyMeasurable.congr ?_
      have h_ae : ∀ᵐ q ∂(μ.prod μ), q.2 ∈ Icc u u₀ := by
        have h2 : ∀ᵐ y ∂μ, y ∈ Icc u u₀ :=
          (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun y hy ↦ ⟨hy.1.le, hy.2⟩)
        exact Measure.quasiMeasurePreserving_snd.ae h2
      filter_upwards [h_ae] with q hq
      dsimp only [Function.uncurry, Ψ, Ψ']
      by_cases hlt : q.1 < q.2 <;> simp [hlt, indicator_of_mem hq]
    · have h_ae : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Icc u u₀ ∧ q.2 ∈ Icc u u₀ := by
        have h1 : ∀ᵐ x ∂μ, x ∈ Icc u u₀ :=
          (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun x hx ↦ ⟨hx.1.le, hx.2⟩)
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and
          (Measure.quasiMeasurePreserving_snd.ae h1)
      filter_upwards [h_ae] with q ⟨hq1, hq2⟩
      dsimp only [Function.uncurry, Ψ]
      by_cases hlt : q.1 < q.2
      · rw [ite_eq_left hlt, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (tailCdf_nonneg ν _)]
        have h1 : |φ q.1| ≤ max Mφ 0 := (hMφ q.1 hq1).trans (le_max_left _ _)
        have h2 : |g q.2| ≤ max Mg 0 := (hMg q.2 hq2).trans (le_max_left _ _)
        calc |φ q.1| * tailCdf ν (q.2 - q.1) * |g q.2|
            ≤ (max Mφ 0 * 1) * max Mg 0 :=
              mul_le_mul (mul_le_mul h1 (tailCdf_le_one ν _) (tailCdf_nonneg ν _)
                (le_max_right _ _)) h2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) zero_le_one)
          _ = max Mφ 0 * max Mg 0 := by ring
      · rw [ite_eq_right hlt, norm_zero]
        exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hswap := integral_integral_swap hΨ_int
  have hlhs : (∫ y in Ioc u u₀, (∫ t in u..y, φ t * tailCdf ν (y - t)) * g y) =
      ∫ y, ∫ t, Ψ t y ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y (hy : u < y ∧ y ≤ u₀) ↦ ?_
    rw [intervalIntegral.integral_of_le hy.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← integral_mul_const, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [Ψ]
    by_cases hmem : t ∈ Ioc u u₀
    · by_cases hty : t < y
      · have hmem2 : t ∈ Ioo u y := ⟨hmem.1, hty⟩
        rw [indicator_of_mem hmem2, indicator_of_mem hmem, ite_eq_left hty]
      · have hnmem2 : t ∉ Ioo u y := fun hm ↦ hty hm.2
        rw [indicator_of_notMem hnmem2, indicator_of_mem hmem, ite_eq_right hty]
    · have hnmem2 : t ∉ Ioo u y := fun hm ↦ hmem ⟨hm.1, hm.2.le.trans hy.2⟩
      rw [indicator_of_notMem hnmem2, indicator_of_notMem hmem]
  have hrhs : (∫ t in u..u₀, φ t * ∫ y in Ioc t u₀, g y * tailCdf ν (y - t)) =
      ∫ t, ∫ y, Ψ t y ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hu_le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t (ht : u < t ∧ t ≤ u₀) ↦ ?_
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Ψ]
    by_cases hmem : y ∈ Ioc u u₀
    · by_cases hty : t < y
      · have hmem2 : y ∈ Ioc t u₀ := ⟨hty, hmem.2⟩
        rw [indicator_of_mem hmem2, indicator_of_mem hmem, ite_eq_left hty]
        ring
      · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hty hm.1
        rw [indicator_of_notMem hnmem2, indicator_of_mem hmem, ite_eq_right hty]
    · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hmem ⟨ht.1.trans hm.1, hm.2⟩
      rw [indicator_of_notMem hnmem2, indicator_of_notMem hmem]
  rw [hlhs, hrhs, hswap]

private lemma integratingFactor_mul_globalReducedSolution_eq_integral
    {p : AnnuityParams} (hp : IsValidAnnuityParams p) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ∈ Ioc 0 u₀) :
    integratingFactor p u * globalReducedSolution p hp hν hγ hu₀ u =
      integratingFactor p u₀ * globalReducedSolution p hp hν hγ hu₀ u₀ +
        ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
          ideOpA p ν (globalReducedSolution p hp hν hγ hu₀) t := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have hMu_pos : 0 < integratingFactor p u := integratingFactor_pos p hu.1
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let g_in := interiorSolution p hp hν hγ hu₀
  have hg_in_cont : ContinuousOn g_in (Icc u u₀) :=
    (interiorSolution_continuousOn hp hν hγ hu₀).mono (Icc_subset_Icc_left hu.1.le)
  have hvol := interiorSolution_eq_volterra hp hν hγ hu₀ hu
  rw [volterraForcing_apply] at hvol
  have hM_mul : integratingFactor p u * g_in u =
      integratingFactor p u₀ * tailSolution p ν u₀ u₀ +
        (∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t) +
        p.mu * ∫ y in Ioc u u₀,
          (∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t)) *
            g_in y := by
    calc integratingFactor p u * g_in u
        = integratingFactor p u *
            (((integratingFactor p u₀ / integratingFactor p u) * tailSolution p ν u₀ u₀ +
              (integratingFactor p u)⁻¹ *
                ∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
                  interiorSourceH p ν u₀ t) +
              ∫ y in u..u₀, volterraKernel p ν u y * g_in y) := by
          dsimp only [g_in] at hvol ⊢
          rw [hvol]
      _ = integratingFactor p u₀ * tailSolution p ν u₀ u₀ +
            (∫ t in u..u₀, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
              interiorSourceH p ν u₀ t) +
            p.mu * ∫ y in Ioc u u₀,
              (∫ t in u..y, t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * tailCdf ν (y - t)) *
                g_in y := by
          rw [mul_add, mul_add]
          congr 1
          · congr 1
            · field_simp [hMu_pos.ne']
            · rw [← mul_assoc, mul_inv_cancel₀ hMu_pos.ne', one_mul]
          · rw [intervalIntegral.integral_of_le hu.2, ← integral_const_mul, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
            rw [volterraKernel_apply]
            field_simp [hMu_pos.ne']
  rw [fubini_volterraKernel_integral p hν hu.1 hu.2 hg_in_cont] at hM_mul
  have hsub_u : uIcc u u₀ ⊆ Ioi 0 := by
    rw [uIcc_of_le hu.2]
    exact fun t ht ↦ hu.1.trans_le ht.1
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
  have hφ_cont : ContinuousOn φ (uIcc u u₀) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hsub_u ht).ne').mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id fun t ht ↦ (hsub_u ht).ne')))
  have hint1 : IntervalIntegrable (fun t ↦ φ t * interiorSourceH p ν u₀ t) volume u u₀ :=
    (hφ_cont.mul (interiorSourceH_continuous hp hν hγ hu₀).continuousOn).intervalIntegrable
  have hmeas_g : Measurable ((Icc 0 u₀).indicator (interiorSolution p hp hν hγ hu₀)) :=
    measurable_indicator_Icc (interiorSolution_continuousOn hp hν hγ hu₀)
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_bound_globalReducedSolution hp hν hγ hu₀
  have hφ_meas : Measurable φ :=
    (measurable_id.pow_const _).mul
      (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
  have hinner_meas : AEStronglyMeasurable (fun t ↦ ∫ y in Ioc t u₀, g_in y * tailCdf ν (y - t))
      (volume.restrict (uIoc u u₀)) := by
    have hm_prod : Measurable (Function.uncurry fun t y ↦
        if t < y then
          (Icc 0 u₀).indicator (interiorSolution p hp hν hγ hu₀) y * tailCdf ν (y - t)
        else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((hmeas_g.comp measurable_snd).mul
          ((measurable_tailCdf ν).comp (measurable_snd.sub measurable_fst)))
        measurable_const
    have hprod_int : StronglyMeasurable
        (fun t ↦ ∫ y in Ioc 0 u₀,
          if t < y then
            (Icc 0 u₀).indicator (interiorSolution p hp hν hγ hu₀) y * tailCdf ν (y - t)
          else 0) :=
      hm_prod.stronglyMeasurable.integral_prod_right'
    refine hprod_int.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hu.2] at ht
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hmem : y ∈ Ioc 0 u₀
    · by_cases hty : t < y
      · have hmem2 : y ∈ Ioc t u₀ := ⟨hty, hmem.2⟩
        rw [indicator_of_mem hmem2, indicator_of_mem hmem, ite_eq_left hty,
          indicator_of_mem (Ioc_subset_Icc_self hmem)]
      · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hty hm.1
        rw [indicator_of_notMem hnmem2, indicator_of_mem hmem, ite_eq_right hty]
    · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hmem ⟨(hu.1.trans ht.1).trans hm.1, hm.2⟩
      rw [indicator_of_notMem hnmem2, indicator_of_notMem hmem]
  obtain ⟨Mφ, hMφ⟩ := isCompact_uIcc.exists_bound_of_continuousOn hφ_cont
  have hint2 : IntervalIntegrable
      (fun t ↦ p.mu * (φ t * ∫ y in Ioc t u₀, g_in y * tailCdf ν (y - t))) volume u u₀ := by
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const (c := p.mu * (max Mφ 0 * (Cg * u₀))))
      ((hφ_meas.aestronglyMeasurable.mul hinner_meas).const_mul p.mu) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hu.2] at ht
    have ht_mem : t ∈ uIcc u u₀ := uIcc_of_le hu.2 ▸ ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp.mu_pos]
    have hφ_le : |φ t| ≤ max Mφ 0 := (hMφ t ht_mem).trans (le_max_left _ _)
    have hint_nn : 0 ≤ ∫ y in Ioc t u₀, g_in y * tailCdf ν (y - t) :=
      setIntegral_nonneg measurableSet_Ioc fun y hy ↦
        mul_nonneg (interiorSolution_nonneg hp hν hγ hu₀ ⟨(hu.1.trans ht.1).le.trans hy.1.le, hy.2⟩)
          (tailCdf_nonneg ν _)
    have hint_le : ∫ y in Ioc t u₀, g_in y * tailCdf ν (y - t) ≤ Cg * u₀ := by
      have hdom_y : IntegrableOn (fun _ : ℝ ↦ Cg) (Ioc t u₀) volume :=
        integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
      have hint_ig : IntegrableOn (fun y ↦ g_in y * tailCdf ν (y - t)) (Ioc t u₀) volume := by
        refine hdom_y.mono' ?_ ?_
        · exact (((hg_in_cont.mono (Icc_subset_Icc_left ht.1.le)).aestronglyMeasurable
            measurableSet_Icc).mono_set Ioc_subset_Icc_self |>.mul
            ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          have hy0 : 0 ≤ y := (hu.1.trans ht.1).le.trans hy.1.le
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (interiorSolution_nonneg hp hν hγ hu₀ ⟨hy0, hy.2⟩),
            abs_of_nonneg (tailCdf_nonneg ν _)]
          have hg_le : g_in y ≤ Cg := by
            have := (hCg y hy0).2
            rwa [globalReducedSolution_of_le hp hν hγ hu₀ hy.2] at this
          exact (mul_le_of_le_one_right (interiorSolution_nonneg hp hν hγ hu₀ ⟨hy0, hy.2⟩)
            (tailCdf_le_one ν _)).trans hg_le
      calc ∫ y in Ioc t u₀, g_in y * tailCdf ν (y - t)
          ≤ ∫ _ in Ioc t u₀, Cg := by
            refine setIntegral_mono_on hint_ig hdom_y measurableSet_Ioc fun y hy ↦ ?_
            have hy0 : 0 ≤ y := (hu.1.trans ht.1).le.trans hy.1.le
            have hg_le : g_in y ≤ Cg := by
              have := (hCg y hy0).2
              rwa [globalReducedSolution_of_le hp hν hγ hu₀ hy.2] at this
            exact (mul_le_of_le_one_right (interiorSolution_nonneg hp hν hγ hu₀ ⟨hy0, hy.2⟩)
              (tailCdf_le_one ν _)).trans hg_le
        _ = (u₀ - t) * Cg := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
        _ ≤ u₀ * Cg := mul_le_mul_of_nonneg_right (by linarith [hu.1, ht.1]) hCg_pos.le
        _ = Cg * u₀ := by ring
    rw [abs_of_nonneg hint_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hφ_le hint_le hint_nn (le_max_right _ _)) hp.mu_pos.le
  rw [globalReducedSolution_of_le hp hν hγ hu₀ hu.2,
    globalReducedSolution_of_ge hp hν hγ hu₀ le_rfl]
  rw [hM_mul, add_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hu.2] at ht
  rw [ideOpA_globalReducedSolution_eq_split hp hν hγ hu₀ (hu.1.trans_le ht.1) ht.2]
  dsimp only [φ, g_in]
  ring

/-- Continuity of $A \hat{g}(t)$ for $t \in (0, \infty)$. -/
theorem ideOpA_globalReducedSolution_continuousOn {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (ideOpA p ν (globalReducedSolution p hp hν hγ hu₀)) (Ioi 0) := by
  have := hν.isProbabilityMeasure
  let gHat := globalReducedSolution p hp hν hγ hu₀
  have hg_int : IntegrableOn gHat (Ioi 0) volume :=
    globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, ideOpA_def]
  refine Tendsto.const_mul p.mu ?_
  let a : ℝ := t₀ / 2
  have ha_pos : 0 < a := half_pos ht₀
  have ha_lt : a < t₀ := half_lt_self ht₀
  have hD_null : volume ((fun z ↦ t₀ + z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z}) = 0 :=
    ((tailCdf_antitone ν).countable_not_continuousAt.image _).measure_zero _
  let F : ℝ → ℝ → ℝ := fun t y ↦
    if t < y then gHat y * tailCdf ν (y - t) else 0
  have hev_eq : (fun t ↦ ∫ z in Ioi (0 : ℝ), gHat (t + z) * tailCdf ν z) =ᶠ[𝓝 t₀]
      (fun t ↦ ∫ y in Ioi a, F t y) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha_lt] with t (ht : a < t)
    have hmap : (volume.restrict (Ioi (0 : ℝ))).map (t + ·) = volume.restrict (Ioi t) := by
      simpa using map_add_left_volume_Ioi_shift t t
    have hmeas_g : AEStronglyMeasurable gHat (volume.restrict (Ioi t)) :=
      (hg_int.mono_set (Ioi_subset_Ioi (ha_pos.trans ht).le)).aestronglyMeasurable
    have hmeas_tail : AEStronglyMeasurable (fun y ↦ tailCdf ν (y - t))
        (volume.restrict (Ioi t)) :=
      ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    have hchange : ∫ z in Ioi (0 : ℝ), gHat (t + z) * tailCdf ν z =
        ∫ y in Ioi t, gHat y * tailCdf ν (y - t) := by
      rw [← hmap,
        integral_map (measurable_const_add t).aemeasurable (hmap ▸ hmeas_g.mul hmeas_tail)]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      simp
    rw [hchange, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]
    by_cases hty : t < y
    · have hay : a < y := ht.trans hty
      simp [hty, hay]
    · by_cases hay : a < y <;> simp [hty, hay]
  have heq_t₀ : (∫ z in Ioi (0 : ℝ), gHat (t₀ + z) * tailCdf ν z) = ∫ y in Ioi a, F t₀ y :=
    hev_eq.self_of_nhds
  rw [heq_t₀]
  refine Tendsto.congr' hev_eq.symm ?_
  refine tendsto_integral_filter_of_dominated_convergence gHat ?_ ?_
    (hg_int.mono_set (Ioi_subset_Ioi ha_pos.le)) ?_
  · refine .of_forall fun t ↦ ?_
    have hmeas_g : AEStronglyMeasurable gHat (volume.restrict (Ioi a)) :=
      (hg_int.mono_set (Ioi_subset_Ioi ha_pos.le)).aestronglyMeasurable
    have hmeas_prod : AEStronglyMeasurable (fun y ↦ gHat y * tailCdf ν (y - t))
        (volume.restrict (Ioi a)) :=
      hmeas_g.mul
        ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    refine (hmeas_prod.indicator (measurableSet_Ioi (a := t))).congr (.of_forall fun y ↦ ?_)
    dsimp only [F]
    by_cases hty : t < y <;> simp [hty]
  · refine .of_forall fun t ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ ?_)
    have hy0 : 0 ≤ y := (ha_pos.trans hy).le
    dsimp only [F]
    by_cases hty : t < y
    · rw [ite_eq_left hty, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (globalReducedSolution_nonneg hp hν hγ hu₀ hy0),
        abs_of_nonneg (tailCdf_nonneg ν _)]
      exact mul_le_of_le_one_right (globalReducedSolution_nonneg hp hν hγ hu₀ hy0)
        (tailCdf_le_one ν _)
    · rw [ite_eq_right hty, norm_zero]
      exact globalReducedSolution_nonneg hp hν hγ hu₀ hy0
  · have h_ae1 : ∀ᵐ y ∂(volume.restrict (Ioi a)), y ≠ t₀ :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t₀))
    have h_ae2 : ∀ᵐ y ∂(volume.restrict (Ioi a)),
        y ∉ (fun z ↦ t₀ + z) '' {z : ℝ | ¬ContinuousAt (tailCdf ν) z} :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hD_null)
    filter_upwards [h_ae1, h_ae2] with y hne hcont_mem
    dsimp only [F]
    rcases lt_or_gt_of_ne hne with hy_lt | ht₀_lt
    · have hnot0 : ¬ t₀ < y := hy_lt.not_gt
      have hev_not : ∀ᶠ t in 𝓝 t₀, ¬ t < y :=
        Filter.Eventually.mono (Ioi_mem_nhds hy_lt) fun _ ht hty ↦ ht.not_gt hty
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with t ht
      simp [hnot0, ht]
    · have hcont_at : ContinuousAt (tailCdf ν) (y - t₀) := by
        by_contra hnc
        exact hcont_mem ⟨y - t₀, hnc, by ring⟩
      have hlim : Tendsto (fun t ↦ gHat y * tailCdf ν (y - t)) (𝓝 t₀)
          (𝓝 (gHat y * tailCdf ν (y - t₀))) :=
        tendsto_const_nhds.mul (hcont_at.tendsto.comp (tendsto_const_nhds.sub tendsto_id))
      rw [ite_eq_left ht₀_lt]
      refine hlim.congr' ?_
      filter_upwards [Iio_mem_nhds ht₀_lt] with t (ht : t < y)
      rw [ite_eq_left ht]

private lemma ideOpA_globalReducedSolution_eq_tail_of_ge {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ u : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u₀ ≤ u) :
    ideOpA p ν (globalReducedSolution p hp hν hγ hu₀) u =
      ideOpA p ν (tailSolution p ν u₀) u := by
  simp only [ideOpA_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  rw [globalReducedSolution_of_ge hp hν hγ hu₀ (by linarith)]

/-- At every $u > 0$ (including across the gluing point $u_0$), $\hat{g}$ is differentiable with
derivative $\hat{g}'(u) = \frac{-(\gamma u - \alpha)\hat{g}(u) - A\hat{g}(u)}{u^2}$. -/
theorem globalReducedSolution_hasDerivAt {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    HasDerivAt (globalReducedSolution p hp hν hγ hu₀)
      ((-(p.gamma * u - p.alpha) * globalReducedSolution p hp hν hγ hu₀ u -
        ideOpA p ν (globalReducedSolution p hp hν hγ hu₀) u) / u ^ 2) u := by
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  let gHat := globalReducedSolution p hp hν hγ hu₀
  have h_left_deriv : ∀ x ∈ Ioc 0 u₀,
      HasDerivWithinAt gHat
        ((-(p.gamma * x - p.alpha) * gHat x - ideOpA p ν gHat x) / x ^ 2) (Ioc 0 u₀) x := by
    intro x hx
    rw [reducedIDE_iff_integratingFactor_deriv p ν gHat hx.1]
    let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν gHat t
    have hφ_cont : ContinuousOn φ (Ioi 0) :=
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt ht))).mul
        (ideOpA_globalReducedSolution_continuousOn hp hν hγ hu₀)
    let a : ℝ := min x u₀ / 2
    have ha_pos : 0 < a := half_pos (lt_min hx.1 hu₀_pos)
    have ha_lt_x : a < x := (half_lt_self (lt_min hx.1 hu₀_pos)).trans_le (min_le_left _ _)
    let φ' : ℝ → ℝ := fun t ↦ φ (max a t)
    have hφ'_cont : Continuous φ' :=
      hφ_cont.comp_continuous (continuous_const.max continuous_id)
        fun t ↦ ha_pos.trans_le (le_max_left a t)
    have hd_ftc : HasDerivAt
        (fun z ↦ integratingFactor p u₀ * gHat u₀ + ∫ t in z..u₀, φ' t) (-φ' x) x :=
      (intervalIntegral.integral_hasDerivAt_left (hφ'_cont.intervalIntegrable x u₀)
        hφ'_cont.stronglyMeasurable.stronglyMeasurableAtFilter hφ'_cont.continuousAt).const_add _
    have hφ'x : φ' x = φ x := congrArg φ (max_eq_right ha_lt_x.le)
    rw [hφ'x] at hd_ftc
    have hd_within : HasDerivWithinAt
        (fun z ↦ integratingFactor p u₀ * gHat u₀ + ∫ t in z..u₀, φ' t) (-φ x) (Ioc 0 u₀) x :=
      hd_ftc.hasDerivWithinAt
    have hev : (fun z ↦ integratingFactor p z * gHat z) =ᶠ[𝓝[Ioc 0 u₀] x]
        (fun z ↦ integratingFactor p u₀ * gHat u₀ + ∫ t in z..u₀, φ' t) := by
      have hnhds : Ioo a (u₀ + 1) ∈ 𝓝 x :=
        Ioo_mem_nhds ha_lt_x (lt_of_le_of_lt hx.2 (lt_add_one u₀))
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz_oo hz_ioc
      rw [integratingFactor_mul_globalReducedSolution_eq_integral hp hν hγ hu₀ hz_ioc]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hz_ioc.2] at ht
      exact (congrArg φ (max_eq_right (hz_oo.1.le.trans ht.1))).symm
    have hat : integratingFactor p x * gHat x =
        integratingFactor p u₀ * gHat u₀ + ∫ t in x..u₀, φ' t := by
      rw [integratingFactor_mul_globalReducedSolution_eq_integral hp hν hγ hu₀ hx]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.2] at ht
      exact (congrArg φ (max_eq_right (ha_lt_x.le.trans ht.1))).symm
    refine (hd_within.congr_of_eventuallyEq hev hat).congr_deriv ?_
    dsimp only [φ]
    ring
  have h_right_deriv : ∀ x ∈ Ici u₀,
      HasDerivWithinAt gHat
        ((-(p.gamma * x - p.alpha) * gHat x - ideOpA p ν gHat x) / x ^ 2) (Ici u₀) x := by
    intro x (hx : u₀ ≤ x)
    have htail := tailSolution_satisfiesReducedIDE hp hν hγ0 hu₀ x hx
    rw [← ideOpA_globalReducedSolution_eq_tail_of_ge hp hν hγ hu₀ hx,
      ← globalReducedSolution_of_ge hp hν hγ hu₀ hx] at htail
    have hev : gHat =ᶠ[𝓝[Ici u₀] x] tailSolution p ν u₀ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact globalReducedSolution_of_ge hp hν hγ hu₀ hz
    exact htail.congr_of_eventuallyEq hev (globalReducedSolution_of_ge hp hν hγ hu₀ hx)
  rcases lt_trichotomy u u₀ with hlt | heq | hgt
  · have hmem : Ioc 0 u₀ ∈ 𝓝 u := Ioc_mem_nhds hu hlt
    exact (h_left_deriv u ⟨hu, hlt.le⟩).hasDerivAt hmem
  · subst u
    have hd_l : HasDerivWithinAt gHat
        ((-(p.gamma * u₀ - p.alpha) * gHat u₀ - ideOpA p ν gHat u₀) / u₀ ^ 2) (Iic u₀) u₀ := by
      have hnhds : Ioc 0 u₀ ∈ 𝓝[Iic u₀] u₀ := by
        have hsub : Iic u₀ ∩ Ioi 0 = Ioc 0 u₀ := by
          ext z; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; tauto
        rw [← hsub]
        exact inter_mem_nhdsWithin (Iic u₀) (isOpen_Ioi.mem_nhds hu₀_pos)
      exact (h_left_deriv u₀ ⟨hu₀_pos, le_rfl⟩).mono_of_mem_nhdsWithin hnhds
    have hd_r : HasDerivWithinAt gHat
        ((-(p.gamma * u₀ - p.alpha) * gHat u₀ - ideOpA p ν gHat u₀) / u₀ ^ 2) (Ici u₀) u₀ :=
      h_right_deriv u₀ le_rfl
    have hunion : Iic u₀ ∪ Ici u₀ = univ := Iic_union_Ici
    have hd_u := hd_l.union hd_r
    rwa [hunion, hasDerivWithinAt_univ] at hd_u
  · have hmem : Ici u₀ ∈ 𝓝 u := Ici_mem_nhds hgt
    exact (h_right_deriv u hgt.le).hasDerivAt hmem

/-- Global solution theorem (Theorem 1.1): $\hat{g}$ solves the reduced IDE (5)
on $(0, \infty)$. -/
theorem globalReducedSolution_satisfiesReducedIDE {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    SatisfiesReducedIDE p ν (globalReducedSolution p hp hν hγ hu₀) (Ioi 0) :=
  fun _ hu ↦ (globalReducedSolution_hasDerivAt hp hν hγ hu₀ hu).hasDerivWithinAt

theorem globalReducedSolution_deriv_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    deriv (globalReducedSolution p hp hν hγ hu₀) u =
      (-(p.gamma * u - p.alpha) * globalReducedSolution p hp hν hγ hu₀ u -
        ideOpA p ν (globalReducedSolution p hp hν hγ hu₀) u) / u ^ 2 :=
  (globalReducedSolution_hasDerivAt hp hν hγ hu₀ hu).deriv

theorem globalReducedSolution_continuousOn_deriv {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (deriv (globalReducedSolution p hp hν hγ hu₀)) (Ioi 0) := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  have hg_cont : ContinuousOn gHat (Ioi 0) :=
    (globalReducedSolution_continuousOn hp hν hγ hu₀).mono Ioi_subset_Ici_self
  have hA_cont : ContinuousOn (ideOpA p ν gHat) (Ioi 0) :=
    ideOpA_globalReducedSolution_continuousOn hp hν hγ hu₀
  have hnum : ContinuousOn
      (fun u ↦ -(p.gamma * u - p.alpha) * gHat u - ideOpA p ν gHat u) (Ioi 0) :=
    (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).neg.mul hg_cont).sub
      hA_cont
  have hden : ContinuousOn (fun u : ℝ ↦ u ^ 2) (Ioi 0) :=
    (continuous_pow 2).continuousOn
  refine (hnum.div hden fun _ (hu : 0 < _) ↦ pow_ne_zero 2 hu.ne').congr fun u hu ↦ ?_
  dsimp only [Pi.div_apply]
  exact globalReducedSolution_deriv_eq hp hν hγ hu₀ hu

/-- Uniform bound $\sup_{u > 0} u^2 |\hat{g}'(u)| \le C_2$. -/
theorem exists_bound_sq_mul_deriv_globalReducedSolution {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C > 0, ∀ u ∈ Ioi (0 : ℝ),
      u ^ 2 * |deriv (globalReducedSolution p hp hν hγ hu₀) u| ≤ C := by
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  let gHat := globalReducedSolution p hp hν hγ hu₀
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_bound_globalReducedSolution hp hν hγ hu₀
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_bound_id_mul_globalReducedSolution hp hν hγ hu₀
  let C : ℝ := p.gamma * C1 + p.alpha * Cg + p.mu * Cg * ∫ y, y ∂ν
  have hC_pos : 0 < C := by
    have h1 : 0 < p.gamma * C1 := mul_pos hγ0 hC1_pos
    have h2 : 0 ≤ p.alpha * Cg + p.mu * Cg * ∫ y, y ∂ν := by
      have := hν.expectation_pos.le
      positivity [hp.alpha_pos, hp.mu_pos]
    linarith
  refine ⟨C, hC_pos, fun u (hu : 0 < u) ↦ ?_⟩
  rw [globalReducedSolution_deriv_eq hp hν hγ hu₀ hu]
  have hu2_pos : 0 < u ^ 2 := sq_pos_of_pos hu
  rw [abs_div, abs_of_pos hu2_pos, mul_div_cancel₀ _ hu2_pos.ne']
  have hA_le : |ideOpA p ν gHat u| ≤ p.mu * Cg * ∫ y, y ∂ν := by
    have hmeas : AEStronglyMeasurable gHat (volume.restrict (Ioi u)) :=
      ((globalReducedSolution_continuousOn hp hν hγ hu₀).mono
        (Ioi_subset_Ici hu.le)).aestronglyMeasurable measurableSet_Ioi
    have hbound : ∀ x, u ≤ x → |gHat x| ≤ Cg * x ^ (-(0 : ℝ)) := by
      intro x hx
      have hx0 : 0 ≤ x := hu.le.trans hx
      rw [neg_zero, Real.rpow_zero, mul_one, abs_of_nonneg (hCg x hx0).1.le]
      exact (hCg x hx0).2
    have h := (abs_ideOpA_le hp.mu_pos hν hu le_rfl hCg_pos.le hmeas hbound le_rfl).2
    rwa [neg_zero, Real.rpow_zero, mul_one] at h
  have hg_nn : 0 ≤ gHat u := (hCg u hu.le).1.le
  calc |-(p.gamma * u - p.alpha) * gHat u - ideOpA p ν gHat u|
      ≤ |-(p.gamma * u - p.alpha) * gHat u| + |ideOpA p ν gHat u| := abs_sub _ _
    _ = |p.gamma * u - p.alpha| * gHat u + |ideOpA p ν gHat u| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hg_nn]
    _ ≤ (p.gamma * u + p.alpha) * gHat u + p.mu * Cg * ∫ y, y ∂ν := by
        have habs : |p.gamma * u - p.alpha| ≤ p.gamma * u + p.alpha := by
          calc |p.gamma * u - p.alpha| ≤ |p.gamma * u| + |p.alpha| := abs_sub _ _
            _ = p.gamma * u + p.alpha := by
                rw [abs_of_pos (mul_pos hγ0 hu), abs_of_pos hp.alpha_pos]
        exact add_le_add (mul_le_mul_of_nonneg_right habs hg_nn) hA_le
    _ = p.gamma * (u * gHat u) + p.alpha * gHat u + p.mu * Cg * ∫ y, y ∂ν := by ring
    _ ≤ C := by
        have h1 : p.gamma * (u * gHat u) ≤ p.gamma * C1 :=
          mul_le_mul_of_nonneg_left (hC1 u hu.le) hγ0.le
        have h2 : p.alpha * gHat u ≤ p.alpha * Cg :=
          mul_le_mul_of_nonneg_left (hCg u hu.le).2 hp.alpha_pos.le
        dsimp only [C]
        linarith

/-! ### 4. Global Uniqueness on $(0, \infty)$ -/

/-- Global uniqueness of the reduced IDE solution on $(0, \infty)$: any continuous solution $g$
of (5) on $(0, \infty)$ satisfying $\lim_{u \to \infty} u^\gamma g(u) = 1$ coincides
with $\hat{g}(u)$ for all $u > 0$. -/
theorem globalReducedSolution_unique {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi 0))
    (hg_ide : SatisfiesReducedIDE p ν g (Ioi 0))
    (hg_asymp : Tendsto (fun u ↦ u ^ p.gamma * g u) atTop (𝓝 1)) :
    ∀ u ∈ Ioi (0 : ℝ), g u = globalReducedSolution p hp hν hγ hu₀ u := by
  have := hν.isProbabilityMeasure
  have hu₀_pos : 0 < u₀ := u₀_pos_global hp hν hu₀
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have htail_eq : ∀ u ∈ Ici u₀, g u = tailSolution p ν u₀ u :=
    tailSolution_unique hp hν hγ0 hu₀
      (fun _ hx ↦ (hg_ide _ (hu₀_pos.trans_le hx)).mono (Ici_subset_Ioi.mpr hu₀_pos)) hg_asymp
  have hint_vol : ∀ u ∈ Ioc 0 u₀,
      g u = volterraForcing p ν u₀ u + ∫ y in u..u₀, volterraKernel p ν u y * g y := by
    intro u hu
    have hMu_pos : 0 < integratingFactor p u := integratingFactor_pos p hu.1
    let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t)
    have hsub_u : uIcc u u₀ ⊆ Ioi 0 := by
      rw [uIcc_of_le hu.2]
      exact fun t ht ↦ hu.1.trans_le ht.1
    have hφ_cont : ContinuousOn φ (uIcc u u₀) :=
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hsub_u ht).ne').mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id fun t ht ↦ (hsub_u ht).ne')))
    have hMg_deriv : ∀ t ∈ uIcc u u₀,
        HasDerivAt (fun x ↦ integratingFactor p x * g x) (-φ t * ideOpA p ν g t) t := by
      intro t ht
      have ht_pos : 0 < t := hsub_u ht
      have hd_within := (reducedIDE_iff_integratingFactor_deriv p ν g ht_pos).mp (hg_ide t ht_pos)
      have hd_at := hd_within.hasDerivAt (isOpen_Ioi.mem_nhds ht_pos)
      refine hd_at.congr_deriv ?_
      dsimp only [φ]
      ring
    have hg_cont_Icc : ContinuousOn g (Icc u u₀) :=
      hg_cont.mono fun _ hx ↦ hu.1.trans_le hx.1
    have hg_int_Ioiu : IntegrableOn g (Ioi u) volume := by
      have h1 : IntegrableOn g (Ioc u u₀) volume :=
        hg_cont_Icc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h2 : IntegrableOn g (Ioi u₀) volume := by
        refine ((globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀).mono_set
          (Ioi_subset_Ioi hu₀_pos.le)).congr_fun (fun y (hy : u₀ < y) ↦ ?_) measurableSet_Ioi
        rw [globalReducedSolution_of_ge hp hν hγ hu₀ hy.le, htail_eq y hy.le]
      have hunion : Ioc u u₀ ∪ Ioi u₀ = Ioi u := Ioc_union_Ioi_eq_Ioi hu.2
      rw [← hunion]
      exact h1.union h2
    have hA_split : ∀ t ∈ Icc u u₀,
        ideOpA p ν g t = interiorSourceH p ν u₀ t +
          p.mu * ∫ y in Ioc t u₀, g y * tailCdf ν (y - t) := by
      intro t ht
      have hmap_t : (volume.restrict (Ioi (0 : ℝ))).map (t + ·) = volume.restrict (Ioi t) := by
        simpa using map_add_left_volume_Ioi_shift t t
      have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioi t)) :=
        (hg_int_Ioiu.mono_set (Ioi_subset_Ioi ht.1)).aestronglyMeasurable
      have hmeas_tail : AEStronglyMeasurable (fun y ↦ tailCdf ν (y - t))
          (volume.restrict (Ioi t)) :=
        ((measurable_tailCdf ν).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      have hint_prod : IntegrableOn (fun y ↦ g y * tailCdf ν (y - t)) (Ioi t) volume := by
        refine (hg_int_Ioiu.mono_set (Ioi_subset_Ioi ht.1)).norm.mono'
          (hmeas_g.mul hmeas_tail) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tailCdf_nonneg ν _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (tailCdf_le_one ν _)
      have hchange : ∫ z in Ioi (0 : ℝ), g (t + z) * tailCdf ν z =
          ∫ y in Ioi t, g y * tailCdf ν (y - t) := by
        rw [← hmap_t,
          integral_map (measurable_const_add t).aemeasurable (hmap_t ▸ hmeas_g.mul hmeas_tail)]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        simp
      have hunion : Ioc t u₀ ∪ Ioi u₀ = Ioi t := Ioc_union_Ioi_eq_Ioi ht.2
      have hsplit : ∫ y in Ioi t, g y * tailCdf ν (y - t) =
          (∫ y in Ioc t u₀, g y * tailCdf ν (y - t)) +
            ∫ y in Ioi u₀, g y * tailCdf ν (y - t) := by
        rw [← hunion]
        exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_prod.mono_set (hunion ▸ subset_union_left))
          (hint_prod.mono_set (hunion ▸ subset_union_right))
      have hpart2 : ∫ y in Ioi u₀, g y * tailCdf ν (y - t) =
          ∫ y in Ioi u₀, tailSolution p ν u₀ y * tailCdf ν (y - t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : u₀ < y) ↦ ?_
        rw [htail_eq y hy.le]
      rw [ideOpA_def, hchange, hsplit, hpart2, interiorSourceH_apply]
      ring
    obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont_Icc
    have hint_A : IntervalIntegrable (fun t ↦ -φ t * ideOpA p ν g t) volume u u₀ := by
      have hint1 : IntervalIntegrable (fun t ↦ -φ t * interiorSourceH p ν u₀ t) volume u u₀ :=
        (hφ_cont.neg.mul (interiorSourceH_continuous hp hν hγ hu₀).continuousOn).intervalIntegrable
      have hmeas_g : Measurable ((Icc u u₀).indicator g) :=
        measurable_indicator_Icc hg_cont_Icc
      have hφ_meas : Measurable φ :=
        (measurable_id.pow_const _).mul
          (Real.continuous_exp.measurable.comp (measurable_const.div measurable_id))
      have hinner_meas : AEStronglyMeasurable (fun t ↦ ∫ y in Ioc t u₀, g y * tailCdf ν (y - t))
          (volume.restrict (uIoc u u₀)) := by
        have hm_prod : Measurable (Function.uncurry fun t y ↦
            if t < y then (Icc u u₀).indicator g y * tailCdf ν (y - t) else 0) :=
          Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
            ((hmeas_g.comp measurable_snd).mul
              ((measurable_tailCdf ν).comp (measurable_snd.sub measurable_fst)))
            measurable_const
        have hprod_int : StronglyMeasurable
            (fun t ↦ ∫ y in Ioc u u₀,
              if t < y then (Icc u u₀).indicator g y * tailCdf ν (y - t) else 0) :=
          hm_prod.stronglyMeasurable.integral_prod_right'
        refine hprod_int.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le hu.2] at ht
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        by_cases hmem : y ∈ Ioc u u₀
        · by_cases hty : t < y
          · have hmem2 : y ∈ Ioc t u₀ := ⟨hty, hmem.2⟩
            rw [indicator_of_mem hmem2, indicator_of_mem hmem, ite_eq_left hty,
              indicator_of_mem (Ioc_subset_Icc_self hmem)]
          · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hty hm.1
            rw [indicator_of_notMem hnmem2, indicator_of_mem hmem, ite_eq_right hty]
        · have hnmem2 : y ∉ Ioc t u₀ := fun hm ↦ hmem ⟨ht.1.trans hm.1, hm.2⟩
          rw [indicator_of_notMem hnmem2, indicator_of_notMem hmem]
      obtain ⟨Mφ, hMφ⟩ := isCompact_uIcc.exists_bound_of_continuousOn hφ_cont
      have hint2 : IntervalIntegrable
          (fun t ↦ -φ t * (p.mu * ∫ y in Ioc t u₀, g y * tailCdf ν (y - t))) volume u u₀ := by
        refine IntervalIntegrable.mono_fun'
          (intervalIntegrable_const (c := max Mφ 0 * (p.mu * (max Mg 0 * u₀))))
          ((hφ_meas.neg.aestronglyMeasurable).mul
            (hinner_meas.const_mul p.mu)) ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le hu.2] at ht
        have ht_mem : t ∈ uIcc u u₀ := uIcc_of_le hu.2 ▸ ⟨ht.1.le, ht.2⟩
        simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp.mu_pos]
        have hφ_le : |φ t| ≤ max Mφ 0 := (hMφ t ht_mem).trans (le_max_left _ _)
        have hdom_y : IntegrableOn (fun _ : ℝ ↦ max Mg 0) (Ioc t u₀) volume :=
          integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
        have hint_ig : IntegrableOn (fun y ↦ g y * tailCdf ν (y - t)) (Ioc t u₀) volume := by
          refine hdom_y.mono' ?_ ?_
          · exact (((hg_cont_Icc.mono (Icc_subset_Icc_left ht.1.le)).aestronglyMeasurable
              measurableSet_Icc).mono_set Ioc_subset_Icc_self |>.mul
              ((measurable_tailCdf ν).comp
                (measurable_id.sub measurable_const)).aestronglyMeasurable)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tailCdf_nonneg ν _)]
            have hg_le : |g y| ≤ max Mg 0 :=
              (hMg y ⟨ht.1.le.trans hy.1.le, hy.2⟩).trans (le_max_left _ _)
            exact (mul_le_of_le_one_right (abs_nonneg _) (tailCdf_le_one ν _)).trans hg_le
        have hint_norm : |∫ y in Ioc t u₀, g y * tailCdf ν (y - t)| ≤ max Mg 0 * u₀ := by
          calc |∫ y in Ioc t u₀, g y * tailCdf ν (y - t)|
              ≤ ∫ y in Ioc t u₀, max Mg 0 := by
                rw [← Real.norm_eq_abs]
                refine norm_integral_le_of_norm_le hdom_y ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tailCdf_nonneg ν _)]
                exact (mul_le_of_le_one_right (abs_nonneg _) (tailCdf_le_one ν _)).trans
                  ((hMg y ⟨ht.1.le.trans hy.1.le, hy.2⟩).trans (le_max_left _ _))
            _ = (u₀ - t) * max Mg 0 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                  ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
            _ ≤ u₀ * max Mg 0 :=
                mul_le_mul_of_nonneg_right (by linarith [hu.1, ht.1]) (le_max_right _ _)
            _ = max Mg 0 * u₀ := by ring
        exact mul_le_mul hφ_le
          (mul_le_mul_of_nonneg_left hint_norm hp.mu_pos.le)
          (mul_nonneg hp.mu_pos.le (abs_nonneg _)) (le_max_right _ _)
      refine (hint1.add hint2).congr fun t ht ↦ ?_
      rw [uIoc_of_le hu.2] at ht
      rw [hA_split t ⟨ht.1.le, ht.2⟩]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hMg_deriv hint_A
    have hint1' : IntervalIntegrable (fun t ↦ φ t * interiorSourceH p ν u₀ t) volume u u₀ :=
      (hφ_cont.mul (interiorSourceH_continuous hp hν hγ hu₀).continuousOn).intervalIntegrable
    have hint2' : IntervalIntegrable
        (fun t ↦ p.mu * (φ t * ∫ y in Ioc t u₀, g y * tailCdf ν (y - t))) volume u u₀ := by
      refine ((hint_A.sub (hint1'.neg)).neg).congr fun t ht ↦ ?_
      rw [uIoc_of_le hu.2] at ht
      simp only [Pi.neg_apply]
      rw [hA_split t ⟨ht.1.le, ht.2⟩]
      dsimp only [φ]
      ring
    have hMg_u : integratingFactor p u * g u =
        integratingFactor p u₀ * tailSolution p ν u₀ u₀ +
          (∫ t in u..u₀, φ t * interiorSourceH p ν u₀ t) +
          p.mu * ∫ y in Ioc u u₀,
            (∫ t in u..y, φ t * tailCdf ν (y - t)) * g y := by
      have hfub := fubini_volterraKernel_integral p hν hu.1 hu.2 hg_cont_Icc
      have hint_sum := intervalIntegral.integral_add hint1' hint2'
      dsimp only [φ] at hfub hint_sum ⊢
      rw [hfub, ← intervalIntegral.integral_const_mul, add_assoc, ← hint_sum, ← htail_eq u₀ le_rfl]
      have hcongr_int : (∫ t in u..u₀,
          (t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * interiorSourceH p ν u₀ t +
            p.mu * (t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
              ∫ y in Ioc t u₀, g y * tailCdf ν (y - t)))) =
          -(∫ t in u..u₀, -t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν g t) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hu.2] at ht
        rw [hA_split t ht]
        ring
      have hftc' : ∫ t in u..u₀, -t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν g t =
          integratingFactor p u₀ * g u₀ - integratingFactor p u * g u := by
        simpa [φ] using hftc
      rw [hcongr_int, hftc']
      ring
    calc g u = (integratingFactor p u)⁻¹ * (integratingFactor p u * g u) := by
          rw [← mul_assoc, inv_mul_cancel₀ hMu_pos.ne', one_mul]
      _ = (integratingFactor p u)⁻¹ *
            (integratingFactor p u₀ * tailSolution p ν u₀ u₀ +
              (∫ t in u..u₀, φ t * interiorSourceH p ν u₀ t) +
              p.mu * ∫ y in Ioc u u₀,
                (∫ t in u..y, φ t * tailCdf ν (y - t)) * g y) := by rw [hMg_u]
      _ = volterraForcing p ν u₀ u + ∫ y in u..u₀, volterraKernel p ν u y * g y := by
          conv_rhs => rw [intervalIntegral.integral_of_le hu.2]
          rw [volterraForcing_apply, mul_add, mul_add]
          congr 1
          · congr 1
            field_simp [hMu_pos.ne']
          · rw [← integral_const_mul, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
            rw [volterraKernel_apply]
            dsimp only [φ]
            field_simp [hMu_pos.ne']
  have hint_eq : ∀ u ∈ Ioc 0 u₀, g u = interiorSolution p hp hν hγ hu₀ u :=
    interiorSolution_unique hp hν hγ hu₀
      (hg_cont.mono Ioc_subset_Ioi_self) hint_vol
  intro u (hu : 0 < u)
  rcases le_or_gt u u₀ with hle | hgt
  · rw [globalReducedSolution_of_le hp hν hγ hu₀ hle]
    exact hint_eq u ⟨hu, hle⟩
  · rw [globalReducedSolution_of_ge hp hν hγ hu₀ hgt.le]
    exact htail_eq u hgt.le

/-! ### 5. Canonical Non-Degenerate Witness -/

/-- Canonical non-degenerate witness for $\hat{g}$ on `standardAnnuityParams` and `expMeasure 1`:
$\hat{g}(1) > 0$, $\hat{g} \in L^1((0, \infty))$, and $\hat{g}$ solves the reduced IDE (5)
on $(0, \infty)$. -/
theorem globalReducedSolution_standard_witness :
    let hp := isValidAnnuityParams_standard
    let hν := isValidJumpMeasure_expMeasure zero_lt_one
    let hγ := gamma_standardAnnuityParams
    let hu₀ := tailThreshold_gt standardAnnuityParams (expMeasure 1)
    0 < globalReducedSolution standardAnnuityParams hp hν hγ hu₀ 1 ∧
      IntegrableOn (globalReducedSolution standardAnnuityParams hp hν hγ hu₀) (Ioi 0) volume ∧
      SatisfiesReducedIDE standardAnnuityParams (expMeasure 1)
        (globalReducedSolution standardAnnuityParams hp hν hγ hu₀) (Ioi 0) := by
  dsimp only
  exact ⟨globalReducedSolution_pos _ _ _ _ zero_le_one,
    globalReducedSolution_integrableOn_Ioi _ _ _ _,
    globalReducedSolution_satisfiesReducedIDE _ _ _ _⟩

end Papers.arxiv_2601_01447

end
