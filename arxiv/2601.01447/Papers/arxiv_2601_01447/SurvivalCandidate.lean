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

public import Papers.arxiv_2601_01447.GlobalReducedIDE

/-!
# Normalized Survival Probability Candidate $G(u)$ and Ruin IDE Verification

Formalization of the normalized antiderivative candidate (Section 3, eq. (13) with
$C_0 = 0$ and $C = (\int_0^\infty \hat{g}(s)\,ds)^{-1}$):
$$G(u) := \frac{\int_0^u \hat{g}(s)\,ds}{\int_0^\infty \hat{g}(s)\,ds}, \qquad u \ge 0,$$
extended by $0$ on $(-\infty, 0]$, for Platon Promyslov's *"On the integro-differential equation
arising in the ruin problem for annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.survivalCandidate`: normalized antiderivative $G(u)$.
* `Papers.arxiv_2601_01447.survivalCandidate_zero`,
  `Papers.arxiv_2601_01447.survivalCandidate_pos`,
  `Papers.arxiv_2601_01447.survivalCandidate_lt_one`,
  `Papers.arxiv_2601_01447.survivalCandidate_strictMonoOn`,
  `Papers.arxiv_2601_01447.survivalCandidate_continuous`,
  `Papers.arxiv_2601_01447.survivalCandidate_hasDerivAt`,
  `Papers.arxiv_2601_01447.survivalCandidate_contDiffOn`,
  `Papers.arxiv_2601_01447.survivalCandidate_satisfiesRuinsIDE`,
  `Papers.arxiv_2601_01447.tendsto_survivalCandidate_atTop`,
  `Papers.arxiv_2601_01447.tendsto_one_sub_survivalCandidate_asymptotic`.

## Source correspondence

* Section 3 (eq. (13), lines 331–336, 361–365, and line 379):
  `survivalCandidate`, `survivalCandidate_satisfiesRuinsIDE`, `tendsto_survivalCandidate_atTop`,
  `tendsto_one_sub_survivalCandidate_asymptotic`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2601_01447

/-! ### 1. Definition and Basic Order/Range Properties of $G(u)$ -/

/-- Normalized candidate survival function (Section 3, eq. (13)):
$G(u) = (\int_0^\infty \hat{g}(s)\,ds)^{-1} \int_0^u \hat{g}(s)\,ds$ for $u > 0$,
and $G(u) = 0$ for $u \le 0$. -/
def survivalCandidate (p : AnnuityParams) (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else (∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
    ∫ y in Ioc (0 : ℝ) u, globalReducedSolution p hp hν hγ hu₀ y

theorem survivalCandidate_eq_zero_of_nonpos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : u ≤ 0) :
    survivalCandidate p hp hν hγ hu₀ u = 0 := by
  simp [survivalCandidate, hu]

theorem survivalCandidate_zero {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    survivalCandidate p hp hν hγ hu₀ 0 = 0 :=
  survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ le_rfl

theorem survivalCandidate_eq_div_of_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 ≤ u) :
    survivalCandidate p hp hν hγ hu₀ u =
      (∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        ∫ y in Ioc (0 : ℝ) u, globalReducedSolution p hp hν hγ hu₀ y := by
  rcases eq_or_lt_of_le hu with rfl | hgt
  · simp [survivalCandidate]
  · simp [survivalCandidate, not_le.mpr hgt]

theorem survivalCandidate_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    0 < survivalCandidate p hp hν hγ hu₀ u := by
  rw [survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ hu.le]
  have hden := integral_globalReducedSolution_pos hp hν hγ hu₀
  have hnum : 0 < ∫ y in Ioc (0 : ℝ) u, globalReducedSolution p hp hν hγ hu₀ y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun y hy ↦ globalReducedSolution_nonneg hp hν hγ hu₀ hy.1.le))
      ((globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀).mono_set Ioc_subset_Ioi_self)]
    have hsub : Ioc (0 : ℝ) u ⊆
        Function.support (globalReducedSolution p hp hν hγ hu₀) ∩ Ioc 0 u :=
      fun y hy ↦ ⟨Function.mem_support.mpr
        (globalReducedSolution_pos hp hν hγ hu₀ hy.1.le).ne', hy⟩
    have hvol : (0 : ENNReal) < volume (Ioc (0 : ℝ) u) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)
    exact hvol.trans_le (measure_mono hsub)
  exact mul_pos (inv_pos.mpr hden) hnum

theorem survivalCandidate_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    0 ≤ survivalCandidate p hp hν hγ hu₀ u := by
  rcases le_or_gt u 0 with hle | hgt
  · rw [survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hle]
  · exact (survivalCandidate_pos hp hν hγ hu₀ hgt).le

theorem one_sub_survivalCandidate_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 ≤ u) :
    1 - survivalCandidate p hp hν hγ hu₀ u =
      (∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        ∫ y in Ioi u, globalReducedSolution p hp hν hγ hu₀ y := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  have hden_pos := integral_globalReducedSolution_pos hp hν hγ hu₀
  have hg_int := globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀
  have hunion : Ioc (0 : ℝ) u ∪ Ioi u = Ioi 0 := Ioc_union_Ioi_eq_Ioi hu
  have hsplit : (∫ y in Ioi (0 : ℝ), gHat y) =
      (∫ y in Ioc (0 : ℝ) u, gHat y) + ∫ y in Ioi u, gHat y := by
    rw [← hunion]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hu))
  rw [survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ hu]
  dsimp only [gHat] at hsplit ⊢
  calc 1 - (∫ y in Ioi (0 : ℝ), gHat y)⁻¹ * ∫ y in Ioc (0 : ℝ) u, gHat y
      = (∫ y in Ioi (0 : ℝ), gHat y)⁻¹ *
          ((∫ y in Ioi (0 : ℝ), gHat y) - ∫ y in Ioc (0 : ℝ) u, gHat y) := by
        rw [mul_sub, inv_mul_cancel₀ hden_pos.ne']
    _ = (∫ y in Ioi (0 : ℝ), gHat y)⁻¹ * ∫ y in Ioi u, gHat y := by
        congr 1; linarith

theorem survivalCandidate_lt_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    survivalCandidate p hp hν hγ hu₀ u < 1 := by
  rcases le_or_gt u 0 with hle | hgt
  · rw [survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hle]; exact zero_lt_one
  · rw [← sub_pos, one_sub_survivalCandidate_eq hp hν hγ hu₀ hgt.le]
    have hden := integral_globalReducedSolution_pos hp hν hγ hu₀
    have htail : 0 < ∫ y in Ioi u, globalReducedSolution p hp hν hγ hu₀ y := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_iff' measurableSet_Ioi).mpr
          (.of_forall fun y (hy : u < y) ↦
            globalReducedSolution_nonneg hp hν hγ hu₀ (hgt.trans hy).le))
        ((globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀).mono_set
          (Ioi_subset_Ioi hgt.le))]
      have hsub : Ioc u (u + 1) ⊆
          Function.support (globalReducedSolution p hp hν hγ hu₀) ∩ Ioi u :=
        fun y hy ↦ ⟨Function.mem_support.mpr
          (globalReducedSolution_pos hp hν hγ hu₀ (hgt.trans hy.1).le).ne', hy.1⟩
      have hvol : (0 : ENNReal) < volume (Ioc u (u + 1)) := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hvol.trans_le (measure_mono hsub)
    exact mul_pos (inv_pos.mpr hden) htail

theorem survivalCandidate_le_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (u : ℝ) :
    survivalCandidate p hp hν hγ hu₀ u ≤ 1 :=
  (survivalCandidate_lt_one hp hν hγ hu₀ u).le

theorem survivalCandidate_strictMonoOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    StrictMonoOn (survivalCandidate p hp hν hγ hu₀) (Ici 0) := by
  intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
  rw [survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ ha,
    survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ hb]
  have hden := inv_pos.mpr (integral_globalReducedSolution_pos hp hν hγ hu₀)
  refine mul_lt_mul_of_pos_left ?_ hden
  have hg_int := globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀
  have hunion : Ioc (0 : ℝ) a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc ha hab.le
  have hsplit : (∫ y in Ioc (0 : ℝ) b, globalReducedSolution p hp hν hγ hu₀ y) =
      (∫ y in Ioc (0 : ℝ) a, globalReducedSolution p hp hν hγ hu₀ y) +
        ∫ y in Ioc a b, globalReducedSolution p hp hν hγ hu₀ y := by
    rw [← hunion]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_int.mono_set Ioc_subset_Ioi_self)
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
  have hpos_ab : 0 < ∫ y in Ioc a b, globalReducedSolution p hp hν hγ hu₀ y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun y hy ↦
          globalReducedSolution_nonneg hp hν hγ hu₀ (ha.trans hy.1.le)))
      (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))]
    have hsub : Ioc a b ⊆
        Function.support (globalReducedSolution p hp hν hγ hu₀) ∩ Ioc a b :=
      fun y hy ↦ ⟨Function.mem_support.mpr
        (globalReducedSolution_pos hp hν hγ hu₀ (ha.trans hy.1.le)).ne', hy⟩
    have hvol : (0 : ENNReal) < volume (Ioc a b) := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol.trans_le (measure_mono hsub)
  linarith

theorem survivalCandidate_mono {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Monotone (survivalCandidate p hp hν hγ hu₀) := by
  intro a b hab
  rcases le_or_gt b 0 with hb0 | hb0
  · rw [survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ (hab.trans hb0),
      survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hb0]
  · rcases le_or_gt a 0 with ha0 | ha0
    · rw [survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ ha0]
      exact survivalCandidate_nonneg hp hν hγ hu₀ b
    · rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (survivalCandidate_strictMonoOn hp hν hγ hu₀ ha0.le hb0.le hlt).le

/-! ### 2. Continuity, $C^2$ Regularity on $(0, \infty)$, and Ruin IDE Verification -/

/-- Continuity of $G(u)$ on all of $\mathbb{R}$. -/
theorem survivalCandidate_continuous {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Continuous (survivalCandidate p hp hν hγ hu₀) := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have h1 : ContinuousOn (survivalCandidate p hp hν hγ hu₀) (Iic 0) :=
    continuousOn_const.congr fun u hu ↦ survivalCandidate_eq_zero_of_nonpos hp hν hγ hu₀ hu
  have h2 : ContinuousOn (survivalCandidate p hp hν hγ hu₀) (Ici 0) := by
    let gExt : ℝ → ℝ := fun x ↦ gHat (max 0 x)
    have hgExt_cont : Continuous gExt :=
      (globalReducedSolution_continuousOn hp hν hγ hu₀).comp_continuous
        (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
    have hprim : Continuous (fun u : ℝ ↦ c₀ * ∫ y in (0 : ℝ)..u, gExt y) :=
      continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hgExt_cont.intervalIntegrable a b) 0)
    refine hprim.continuousOn.congr fun u (hu : 0 ≤ u) ↦ ?_
    dsimp only [c₀, gHat]
    rw [survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ hu, intervalIntegral.integral_of_le hu]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    exact (congrArg gHat (max_eq_right hy.1.le)).symm
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- First derivative of $G(u)$ on $(0, \infty)$:
$G'(u) = (\int_0^\infty \hat{g}(s)\,ds)^{-1} \hat{g}(u)$. -/
theorem survivalCandidate_hasDerivAt {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    HasDerivAt (survivalCandidate p hp hν hγ hu₀)
      ((∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        globalReducedSolution p hp hν hγ hu₀ u) u := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  let gExt : ℝ → ℝ := fun x ↦ gHat (max 0 x)
  have hgExt_cont : Continuous gExt :=
    (globalReducedSolution_continuousOn hp hν hγ hu₀).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  have hd_int : HasDerivAt (fun x ↦ c₀ * ∫ y in (0 : ℝ)..x, gExt y) (c₀ * gExt u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 u)
      hgExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter hgExt_cont.continuousAt).const_mul c₀
  rw [show gExt u = gHat u from congrArg gHat (max_eq_right hu.le)] at hd_int
  refine hd_int.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x (hx : 0 < x)
  rw [survivalCandidate_eq_div_of_nonneg hp hν hγ hu₀ hx.le, intervalIntegral.integral_of_le hx.le]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  exact (congrArg gHat (max_eq_right hy.1.le)).symm

theorem survivalCandidate_deriv_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    deriv (survivalCandidate p hp hν hγ hu₀) u =
      (∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        globalReducedSolution p hp hν hγ hu₀ u :=
  (survivalCandidate_hasDerivAt hp hν hγ hu₀ hu).deriv

/-- Second derivative of $G(u)$ on $(0, \infty)$:
$G''(u) = (\int_0^\infty \hat{g}(s)\,ds)^{-1} \hat{g}'(u)$. -/
theorem survivalCandidate_hasDerivAt_deriv {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    HasDerivAt (deriv (survivalCandidate p hp hν hγ hu₀))
      ((∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        deriv (globalReducedSolution p hp hν hγ hu₀) u) u := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hd_g : HasDerivAt gHat (deriv gHat u) u :=
    (globalReducedSolution_hasDerivAt hp hν hγ hu₀ hu).differentiableAt.hasDerivAt
  have hd_mul : HasDerivAt (fun x ↦ c₀ * gHat x) (c₀ * deriv gHat u) u := hd_g.const_mul c₀
  refine hd_mul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x (hx : 0 < x)
  exact survivalCandidate_deriv_eq hp hν hγ hu₀ hx

theorem survivalCandidate_deriv2_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ u : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hu : 0 < u) :
    deriv (deriv (survivalCandidate p hp hν hγ hu₀)) u =
      (∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ *
        deriv (globalReducedSolution p hp hν hγ hu₀) u :=
  (survivalCandidate_hasDerivAt_deriv hp hν hγ hu₀ hu).deriv

/-- $G$ is $C^2$ on $(0, \infty)$. -/
theorem survivalCandidate_contDiffOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContDiffOn ℝ 2 (survivalCandidate p hp hν hγ hu₀) (Ioi 0) := by
  let G := survivalCandidate p hp hν hγ hu₀
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hG1_cont : ContinuousOn (deriv G) (Ioi 0) :=
    (continuousOn_const.mul
      ((globalReducedSolution_continuousOn hp hν hγ hu₀).mono Ioi_subset_Ici_self)).congr
      fun u hu ↦ survivalCandidate_deriv_eq hp hν hγ hu₀ hu
  have hG2_cont : ContinuousOn (deriv (deriv G)) (Ioi 0) :=
    (continuousOn_const.mul (globalReducedSolution_continuousOn_deriv hp hν hγ hu₀)).congr
      fun u hu ↦ survivalCandidate_deriv2_eq hp hν hγ hu₀ hu
  have hG1_cd : ContDiffOn ℝ 1 (deriv G) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun u hu ↦
      (survivalCandidate_hasDerivAt_deriv hp hν hγ hu₀ hu).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hG2_cont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun u hu ↦
    (survivalCandidate_hasDerivAt hp hν hγ hu₀ hu).differentiableAt.differentiableWithinAt,
    by simp, hG1_cd⟩

/-- Uniform growth bound $\sup_{u > 0} u |G'(u)| \le C_1$. -/
theorem exists_bound_id_mul_deriv_survivalCandidate {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C > 0, ∀ u ∈ Ioi (0 : ℝ),
      u * |deriv (survivalCandidate p hp hν hγ hu₀) u| ≤ C := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (integral_globalReducedSolution_pos hp hν hγ hu₀)
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_bound_id_mul_globalReducedSolution hp hν hγ hu₀
  refine ⟨c₀ * C1, mul_pos hc₀_pos hC1_pos, fun u (hu : 0 < u) ↦ ?_⟩
  rw [survivalCandidate_deriv_eq hp hν hγ hu₀ hu, abs_mul, abs_of_pos hc₀_pos,
    abs_of_pos (globalReducedSolution_pos hp hν hγ hu₀ hu.le)]
  calc u * (c₀ * gHat u) = c₀ * (u * gHat u) := by ring
    _ ≤ c₀ * C1 := mul_le_mul_of_nonneg_left (hC1 u hu.le) hc₀_pos.le

/-- Uniform growth bound $\sup_{u > 0} u^2 |G''(u)| \le C_2$. -/
theorem exists_bound_sq_mul_deriv2_survivalCandidate {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∃ C > 0, ∀ u ∈ Ioi (0 : ℝ),
      u ^ 2 * |deriv (deriv (survivalCandidate p hp hν hγ hu₀)) u| ≤ C := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (integral_globalReducedSolution_pos hp hν hγ hu₀)
  obtain ⟨C2, hC2_pos, hC2⟩ := exists_bound_sq_mul_deriv_globalReducedSolution hp hν hγ hu₀
  refine ⟨c₀ * C2, mul_pos hc₀_pos hC2_pos, fun u (hu : 0 < u) ↦ ?_⟩
  rw [survivalCandidate_deriv2_eq hp hν hγ hu₀ hu, abs_mul, abs_of_pos hc₀_pos]
  calc u ^ 2 * (c₀ * |deriv gHat u|) = c₀ * (u ^ 2 * |deriv gHat u|) := by ring
    _ ≤ c₀ * C2 := mul_le_mul_of_nonneg_left (hC2 u hu) hc₀_pos.le

/-- $G$ is a classical solution on $(0, \infty)$ of the second-order ruin
integro-differential equation (3). -/
theorem survivalCandidate_satisfiesRuinsIDE {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    SatisfiesRuinsIDE p ν (survivalCandidate p hp hν hγ hu₀) := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hred : SatisfiesReducedIDE p ν (fun u ↦ c₀ * gHat u) (Ioi 0) := by
    intro u (hu : 0 < u)
    have hd := (globalReducedSolution_satisfiesReducedIDE hp hν hγ hu₀ u hu).const_mul c₀
    refine hd.congr_deriv ?_
    simp only [ideOpA_def]
    have hint : (∫ z in Ioi (0 : ℝ), c₀ * gHat (u + z) * tailCdf ν z) =
        c₀ * ∫ z in Ioi (0 : ℝ), gHat (u + z) * tailCdf ν z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
    rw [hint]
    ring
  exact satisfiesRuinsIDE_of_reducedIDE hp hν
    (fun u hu ↦ survivalCandidate_hasDerivAt hp hν hγ hu₀ hu)
    (continuousOn_const.mul
      ((globalReducedSolution_continuousOn hp hν hγ hu₀).mono Ioi_subset_Ici_self))
    (fun u hu ↦ ((globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀).mono_set
      (Ioi_subset_Ioi hu.le)).const_mul c₀)
    hred

/-! ### 3. Boundary Limit $G(\infty) = 1$ and Power-Law Tail Asymptotics -/

/-- Exact power-law tail asymptotic for $1 - G(u)$ as $u \to \infty$ (Section 3, line 379):
$$\lim_{u \to \infty} u^{\gamma - 1} (1 - G(u))
  = \frac{1}{(\gamma - 1) \int_0^\infty \hat{g}(y)\,dy}.$$ -/
theorem tendsto_one_sub_survivalCandidate_asymptotic {p : AnnuityParams}
    (hp : IsValidAnnuityParams p) {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Tendsto (fun u ↦ u ^ (p.gamma - 1) * (1 - survivalCandidate p hp hν hγ hu₀ u)) atTop
      (𝓝 (((p.gamma - 1) * ∫ y in Ioi (0 : ℝ),
        globalReducedSolution p hp hν hγ hu₀ y)⁻¹)) := by
  let gHat := globalReducedSolution p hp hν hγ hu₀
  let c₀ : ℝ := (∫ y in Ioi (0 : ℝ), gHat y)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (integral_globalReducedSolution_pos hp hν hγ hu₀)
  have hγ1_pos : 0 < p.gamma - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < p.gamma := zero_lt_one.trans hγ
  have hasymp_g : Tendsto (fun y ↦ y ^ p.gamma * gHat y) atTop (𝓝 1) := by
    refine (tailSolution_asymptotic hp hν hγ0 hu₀).congr' ?_
    filter_upwards [Ici_mem_atTop u₀] with y hy
    dsimp only [gHat]
    rw [globalReducedSolution_of_ge hp hν hγ hu₀ hy]
  have hmain_int : Tendsto (fun u ↦ u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y) atTop
      (𝓝 ((p.gamma - 1)⁻¹)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (1 / 2) ((ε / 2) * (p.gamma - 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos (half_pos hε) hγ1_pos)
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hasymp_g δ hδ_pos
    let R : ℝ := max 1 (max u₀ R₁)
    refine ⟨R, fun u (hu : R ≤ u) ↦ ?_⟩
    have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hR₁_le : R₁ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
    have h_low : ∀ y ∈ Ioi u, (1 - δ) * y ^ (-p.gamma) ≤ gHat y := by
      intro y (hy : u < y)
      have hy_pos : 0 < y := hu_pos.trans hy
      have hdist := hR₁ y (hR₁_le.trans hy.le)
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have hyγ_pos : 0 < y ^ p.gamma := Real.rpow_pos_of_pos hy_pos _
      calc (1 - δ) * y ^ (-p.gamma)
          = (1 - δ) * (y ^ p.gamma)⁻¹ := by rw [Real.rpow_neg hy_pos.le]
        _ ≤ (y ^ p.gamma * gHat y) * (y ^ p.gamma)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [hdist.2]) (inv_nonneg.mpr hyγ_pos.le)
        _ = gHat y := by field_simp [hyγ_pos.ne']
    have h_high : ∀ y ∈ Ioi u, gHat y ≤ (1 + δ) * y ^ (-p.gamma) := by
      intro y (hy : u < y)
      have hy_pos : 0 < y := hu_pos.trans hy
      have hdist := hR₁ y (hR₁_le.trans hy.le)
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      have hyγ_pos : 0 < y ^ p.gamma := Real.rpow_pos_of_pos hy_pos _
      calc gHat y = (y ^ p.gamma * gHat y) * (y ^ p.gamma)⁻¹ := by field_simp [hyγ_pos.ne']
        _ ≤ (1 + δ) * (y ^ p.gamma)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [hdist.1]) (inv_nonneg.mpr hyγ_pos.le)
        _ = (1 + δ) * y ^ (-p.gamma) := by rw [Real.rpow_neg hy_pos.le]
    have hrpow_int : IntegrableOn (fun y : ℝ ↦ y ^ (-p.gamma)) (Ioi u) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hu_pos
    have hrpow_val : (∫ y in Ioi u, y ^ (-p.gamma)) = u ^ (1 - p.gamma) / (p.gamma - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hu_pos]
      have h1 : -p.gamma + 1 = 1 - p.gamma := by ring
      have hne1 : 1 - p.gamma ≠ 0 := by linarith
      have hne2 : p.gamma - 1 ≠ 0 := hγ1_pos.ne'
      rw [h1]
      field_simp
      ring
    have hg_int_u : IntegrableOn gHat (Ioi u) volume :=
      (globalReducedSolution_integrableOn_Ioi hp hν hγ hu₀).mono_set (Ioi_subset_Ioi hu_pos.le)
    have hint_low : (1 - δ) * (u ^ (1 - p.gamma) / (p.gamma - 1)) ≤ ∫ y in Ioi u, gHat y := by
      rw [← hrpow_val, ← integral_const_mul]
      exact setIntegral_mono_on (hrpow_int.const_mul _) hg_int_u measurableSet_Ioi h_low
    have hint_high : (∫ y in Ioi u, gHat y) ≤ (1 + δ) * (u ^ (1 - p.gamma) / (p.gamma - 1)) := by
      rw [← hrpow_val, ← integral_const_mul]
      exact setIntegral_mono_on hg_int_u (hrpow_int.const_mul _) measurableSet_Ioi h_high
    have hpow_cancel : u ^ (p.gamma - 1) * u ^ (1 - p.gamma) = 1 := by
      rw [← Real.rpow_add hu_pos, show (p.gamma - 1) + (1 - p.gamma) = 0 by ring, Real.rpow_zero]
    have hu_pow_pos : 0 < u ^ (p.gamma - 1) := Real.rpow_pos_of_pos hu_pos _
    have hprod_low : (1 - δ) * (p.gamma - 1)⁻¹ ≤ u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y := by
      calc (1 - δ) * (p.gamma - 1)⁻¹
          = u ^ (p.gamma - 1) * ((1 - δ) * (u ^ (1 - p.gamma) / (p.gamma - 1))) := by
            rw [div_eq_mul_inv]
            calc (1 - δ) * (p.gamma - 1)⁻¹ = 1 * ((1 - δ) * (p.gamma - 1)⁻¹) := by ring
              _ = (u ^ (p.gamma - 1) * u ^ (1 - p.gamma)) * ((1 - δ) * (p.gamma - 1)⁻¹) := by
                  rw [hpow_cancel]
              _ = u ^ (p.gamma - 1) * ((1 - δ) * (u ^ (1 - p.gamma) * (p.gamma - 1)⁻¹)) := by ring
        _ ≤ u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y :=
            mul_le_mul_of_nonneg_left hint_low hu_pow_pos.le
    have hprod_high : u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y ≤ (1 + δ) * (p.gamma - 1)⁻¹ := by
      calc u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y
          ≤ u ^ (p.gamma - 1) * ((1 + δ) * (u ^ (1 - p.gamma) / (p.gamma - 1))) :=
            mul_le_mul_of_nonneg_left hint_high hu_pow_pos.le
        _ = (1 + δ) * (p.gamma - 1)⁻¹ := by
            rw [div_eq_mul_inv]
            calc u ^ (p.gamma - 1) * ((1 + δ) * (u ^ (1 - p.gamma) * (p.gamma - 1)⁻¹))
                = (u ^ (p.gamma - 1) * u ^ (1 - p.gamma)) * ((1 + δ) * (p.gamma - 1)⁻¹) := by ring
              _ = (1 + δ) * (p.gamma - 1)⁻¹ := by rw [hpow_cancel, one_mul]
    rw [Real.dist_eq, abs_lt]
    have hδ_bound : δ * (p.gamma - 1)⁻¹ ≤ ε / 2 := by
      calc δ * (p.gamma - 1)⁻¹ ≤ ((ε / 2) * (p.gamma - 1)) * (p.gamma - 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (inv_nonneg.mpr hγ1_pos.le)
        _ = ε / 2 := by field_simp [hγ1_pos.ne']
    constructor <;> linarith
  have hlim_c : Tendsto (fun u ↦ c₀ * (u ^ (p.gamma - 1) * ∫ y in Ioi u, gHat y)) atTop
      (𝓝 (c₀ * (p.gamma - 1)⁻¹)) :=
    hmain_int.const_mul c₀
  rw [show c₀ * (p.gamma - 1)⁻¹ = ((p.gamma - 1) * ∫ y in Ioi (0 : ℝ), gHat y)⁻¹ by
    dsimp only [c₀]; rw [mul_inv, mul_comm]] at hlim_c
  refine hlim_c.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
  rw [one_sub_survivalCandidate_eq hp hν hγ hu₀ hu]
  dsimp only [c₀, gHat]
  ring

/-- Boundary limit $G(\infty) = \lim_{u \to \infty} G(u) = 1$ (Section 3, line 361). -/
theorem tendsto_survivalCandidate_atTop {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 1 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Tendsto (survivalCandidate p hp hν hγ hu₀) atTop (𝓝 1) := by
  have hγ1_pos : 0 < p.gamma - 1 := sub_pos.mpr hγ
  have hneg : -(p.gamma - 1) < 0 := neg_lt_zero.mpr hγ1_pos
  have hpow0 : Tendsto (fun u : ℝ ↦ u ^ (-(p.gamma - 1))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hγ1_pos
  have hasymp := tendsto_one_sub_survivalCandidate_asymptotic hp hν hγ hu₀
  have hprod0 : Tendsto
      (fun u ↦ u ^ (-(p.gamma - 1)) *
        (u ^ (p.gamma - 1) * (1 - survivalCandidate p hp hν hγ hu₀ u))) atTop
      (𝓝 (0 * ((p.gamma - 1) * ∫ y in Ioi (0 : ℝ),
        globalReducedSolution p hp hν hγ hu₀ y)⁻¹)) :=
    hpow0.mul hasymp
  rw [zero_mul] at hprod0
  have h1_sub0 : Tendsto (fun u ↦ 1 - survivalCandidate p hp hν hγ hu₀ u) atTop (𝓝 0) := by
    refine hprod0.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, one_mul]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1_sub0

end Papers.arxiv_2601_01447

end
