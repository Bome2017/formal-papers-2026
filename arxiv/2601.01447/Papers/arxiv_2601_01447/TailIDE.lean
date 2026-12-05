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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_01447.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Existence, Uniqueness, and Domain Consistency of the Tail IDE Solution

This module formalizes the contraction-mapping existence, positivity, regularity, asymptotics,
and uniqueness of the solution $g^*$ to the first-order reduced integro-differential equation
(5) on $[u_0, \infty)$ for $u_0 > \mu \mathbb{E}[\xi]$ (Lemma 1, eqs. (8)–(9)),
together with Remark 2 on independence of the initial point $u_0$ and the $\kappa = 1$
parameter specialization, for Platon Promyslov's *"On the integro-differential equation arising in
the ruin problem for annuity payment models"* (`arXiv:2601.01447`).

## Main declarations

* `Papers.arxiv_2601_01447.unweightTail`,
  `Papers.arxiv_2601_01447.tailWeightedOp`,
  `Papers.arxiv_2601_01447.tailWeightedOp_apply`,
  `Papers.arxiv_2601_01447.tailContractionConst`,
  `Papers.arxiv_2601_01447.contractingWith_tailWeightedOp`,
  `Papers.arxiv_2601_01447.tailFixedPoint`.
* `Papers.arxiv_2601_01447.tailSolution`,
  `Papers.arxiv_2601_01447.tailSolution_pos`,
  `Papers.arxiv_2601_01447.tailSolution_continuousOn`,
  `Papers.arxiv_2601_01447.tailSolution_asymptotic`,
  `Papers.arxiv_2601_01447.tailSolution_integratingFactor_eq`,
  `Papers.arxiv_2601_01447.tailSolution_satisfiesReducedIDE`,
  `Papers.arxiv_2601_01447.tailSolution_continuousOn_deriv`,
  `Papers.arxiv_2601_01447.tailSolution_unique`.
* `Papers.arxiv_2601_01447.tailSolution_eq_of_le`,
  `Papers.arxiv_2601_01447.gamma_eq_of_kappa_one`,
  `Papers.arxiv_2601_01447.gamma_eq_beta_add_one`,
  `Papers.arxiv_2601_01447.tailSolution_standard_witness`.

## Source correspondence

* Section 2, Remarks 1–2 (lines 192--194, 238--241): `gamma_eq_of_kappa_one`,
  `gamma_eq_beta_add_one`, `tailSolution_eq_of_le`.
* Section 2, Lemma 1 (lines 196--236) and eqs. (8)–(9): `unweightTail`,
  `tailWeightedOp`, `contractingWith_tailWeightedOp`, `tailSolution`, `tailSolution_pos`,
  `tailSolution_continuousOn`, `tailSolution_asymptotic`, `tailSolution_integratingFactor_eq`,
  `tailSolution_satisfiesReducedIDE`, `tailSolution_continuousOn_deriv`, `tailSolution_unique`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability BoundedContinuousFunction
open scoped Topology NNReal

namespace Papers.arxiv_2601_01447

/-! ### 1. Analytic Preliminaries: Power-Law Tail Integrals, Dominated Convergence, and FTC -/

private lemma u₀_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) : 0 < u₀ :=
  (mul_pos hp.mu_pos hν.expectation_pos).trans hu₀

private lemma hasDerivAt_neg_inv_rpow {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ -x⁻¹) (t ^ (-2 : ℝ)) t := by
  refine (hasDerivAt_inv ht.ne').neg.congr_deriv ?_
  rw [neg_neg, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, Nat.cast_ofNat]

private lemma integrableOn_Ioi_rpow_neg_two {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi u) := by
  have htend : Tendsto (fun x : ℝ ↦ -x⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht ↦ hasDerivAt_neg_inv_rpow (lt_of_lt_of_le hu ht))
    (fun t ht ↦ Real.rpow_nonneg (hu.trans ht).le _) htend

private lemma integral_Ioi_rpow_neg_two {u : ℝ} (hu : 0 < u) :
    ∫ t in Ioi u, t ^ (-2 : ℝ) = u⁻¹ := by
  have htend : Tendsto (fun x : ℝ ↦ -x⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht ↦ hasDerivAt_neg_inv_rpow (lt_of_lt_of_le hu ht))
    (fun t ht ↦ Real.rpow_nonneg (hu.trans ht).le _) htend, zero_sub, neg_neg]

private lemma continuousOn_ideOpA_of_continuousOn (p : AnnuityParams) {ν : Measure ℝ}
    (hν : IsValidJumpMeasure ν) {u₀ q M : ℝ} (hu₀ : 0 < u₀) (hq : 0 ≤ q) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici u₀))
    (hg_bound : ∀ x, u₀ ≤ x → |g x| ≤ M * x ^ (-q)) :
    ContinuousOn (ideOpA p ν g) (Ici u₀) := by
  have := hν.isProbabilityMeasure
  intro u (hu : u₀ ≤ u)
  rw [ContinuousWithinAt]
  simp only [ideOpA_def]
  refine Tendsto.const_mul p.mu ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (M * u₀ ^ (-q)) * tailCdf ν z) ?_ ?_
    ((integral_tailCdf_Ioi_eq hν).1.const_mul _) ?_
  · refine eventually_nhdsWithin_iff.mpr (.of_forall fun x (hx : u₀ ≤ x) ↦ ?_)
    have hcont_x : ContinuousOn (fun z ↦ g (x + z)) (Ioi 0) :=
      hg_cont.comp (continuous_const_add x).continuousOn
        fun z (hz : 0 < z) ↦ show u₀ ≤ x + z by linarith
    exact (hcont_x.aestronglyMeasurable measurableSet_Ioi).mul
      (measurable_tailCdf ν).aestronglyMeasurable
  · refine eventually_nhdsWithin_iff.mpr (.of_forall fun x (hx : u₀ ≤ x) ↦ ?_)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z (hz : 0 < z) ↦ ?_)
    have hux : u₀ ≤ x + z := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tailCdf_nonneg ν z)]
    refine mul_le_mul_of_nonneg_right ?_ (tailCdf_nonneg ν z)
    exact (hg_bound (x + z) hux).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu₀ hux (neg_nonpos.mpr hq)) hM)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun z (hz : 0 < z) ↦ ?_)
    have huz : u + z ∈ Ici u₀ := show u₀ ≤ u + z by linarith
    have htend : Tendsto (fun x ↦ g (x + z)) (𝓝[Ici u₀] u) (𝓝 (g (u + z))) :=
      ContinuousWithinAt.comp (f := fun x : ℝ ↦ x + z) (hg_cont (u + z) huz)
        (continuous_add_const z).continuousWithinAt
        fun x (hx : u₀ ≤ x) ↦ show u₀ ≤ x + z by linarith
    exact htend.mul_const (tailCdf ν z)

private lemma hasDerivWithinAt_integral_Ioi {φ : ℝ → ℝ} {u₀ : ℝ}
    (hφ_cont : ContinuousOn φ (Ici u₀)) (hφ_int : IntegrableOn φ (Ioi u₀))
    {u : ℝ} (hu : u ∈ Ici u₀) :
    HasDerivWithinAt (fun x ↦ ∫ t in Ioi x, φ t) (-φ u) (Ici u₀) u := by
  have hu' : u₀ ≤ u := hu
  let b : ℝ := u + 1
  have hub : u < b := lt_add_one u
  let φ' : ℝ → ℝ := fun t ↦ φ (max u₀ t)
  have hφ'_cont : Continuous φ' :=
    hφ_cont.comp_continuous (continuous_const.max continuous_id) (le_max_left u₀)
  have h_sub_deriv : HasDerivWithinAt (fun x ↦ ∫ t in x..b, φ' t) (-φ u) (Ici u₀) u := by
    have hII : IntervalIntegrable φ' volume u b := hφ'_cont.intervalIntegrable u b
    have hmeas : StronglyMeasurableAtFilter φ' (𝓝 u) :=
      hφ'_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    have hcont : ContinuousAt φ' u := hφ'_cont.continuousAt
    have hd := (intervalIntegral.integral_hasDerivAt_left hII hmeas hcont).hasDerivWithinAt
      (s := Ici u₀)
    rwa [show φ' u = φ u from congrArg φ (max_eq_right hu')] at hd
  have heq_on : ∀ x ∈ Ici u₀ ∩ Iio b,
      (∫ t in x..b, φ' t) + ∫ t in Ioi b, φ t = ∫ t in Ioi x, φ t := by
    intro x ⟨(hx₁ : u₀ ≤ x), (hx₂ : x < b)⟩
    have hint_x : IntegrableOn φ (Ioi x) := hφ_int.mono_set (Ioi_subset_Ioi hx₁)
    have hint_b : IntegrableOn φ (Ioi b) :=
      hφ_int.mono_set (Ioi_subset_Ioi (by linarith))
    have hcongr : ∫ t in x..b, φ' t = ∫ t in x..b, φ t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx₂.le] at ht
      exact congrArg φ (max_eq_right (hx₁.trans ht.1))
    rw [hcongr]
    exact intervalIntegral.integral_interval_add_Ioi hint_x hint_b
  have hev : (fun x ↦ ∫ t in Ioi x, φ t) =ᶠ[𝓝[Ici u₀] u]
      (fun x ↦ (∫ t in x..b, φ' t) + ∫ t in Ioi b, φ t) := by
    filter_upwards [inter_mem_nhdsWithin (Ici u₀) (isOpen_Iio.mem_nhds hub)] with x hx
    exact (heq_on x hx).symm
  have hat : ∫ t in Ioi u, φ t = (∫ t in u..b, φ' t) + ∫ t in Ioi b, φ t :=
    (heq_on u ⟨hu, hub⟩).symm
  exact (h_sub_deriv.add_const (∫ t in Ioi b, φ t)).congr_of_eventuallyEq hev hat

/-! ### 2. Weighted Banach Space $(Ici\ u_0) \to^b \mathbb{R}$ and Contraction Operator -/

/-- Unweighting map sending $h \in C_b([u_0, \infty))$ to the function $g_h$ equal to
$x^{-\gamma} h(x)$ on $[u_0, \infty)$ and $0$ on $(-\infty, u_0)$. -/
def unweightTail (p : AnnuityParams) (u₀ : ℝ) (h : Ici u₀ →ᵇ ℝ) (x : ℝ) : ℝ :=
  if hx : u₀ ≤ x then x ^ (-p.gamma) * h ⟨x, hx⟩ else 0

@[simp]
theorem unweightTail_of_le (p : AnnuityParams) {u₀ x : ℝ} (hx : u₀ ≤ x)
    (h : Ici u₀ →ᵇ ℝ) :
    unweightTail p u₀ h x = x ^ (-p.gamma) * h ⟨x, hx⟩ :=
  dite_eq_left hx

@[simp]
theorem unweightTail_of_lt (p : AnnuityParams) {u₀ x : ℝ} (hx : x < u₀)
    (h : Ici u₀ →ᵇ ℝ) :
    unweightTail p u₀ h x = 0 :=
  dite_eq_right (not_le.mpr hx)

theorem unweightTail_sub (p : AnnuityParams) (u₀ : ℝ) (h₁ h₂ : Ici u₀ →ᵇ ℝ) (x : ℝ) :
    unweightTail p u₀ (h₁ - h₂) x = unweightTail p u₀ h₁ x - unweightTail p u₀ h₂ x := by
  by_cases hx : u₀ ≤ x
  · simp only [unweightTail_of_le p hx, FunLike.coe_sub, Pi.sub_apply]
    ring
  · simp only [unweightTail_of_lt p (not_le.mp hx), sub_zero]

private lemma continuousOn_unweightTail (p : AnnuityParams) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (h : Ici u₀ →ᵇ ℝ) :
    ContinuousOn (unweightTail p u₀ h) (Ici u₀) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub_eq : (Ici u₀).domRestrict (unweightTail p u₀ h) =
      fun x : Ici u₀ ↦ (x : ℝ) ^ (-p.gamma) * h x := by
    ext x
    exact dite_eq_left x.2
  rw [hsub_eq]
  have hpow : Continuous (fun x : Ici u₀ ↦ (x : ℝ) ^ (-p.gamma)) :=
    continuous_subtype_val.rpow_const fun x ↦ Or.inl (lt_of_lt_of_le hu₀ x.2).ne'
  exact hpow.mul h.continuous

private lemma aestronglyMeasurable_unweightTail (p : AnnuityParams) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (h : Ici u₀ →ᵇ ℝ) :
    AEStronglyMeasurable (unweightTail p u₀ h) (volume.restrict (Ioi u₀)) :=
  ((continuousOn_unweightTail p hu₀ h).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi

private lemma abs_unweightTail_le (p : AnnuityParams) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (h : Ici u₀ →ᵇ ℝ) :
    ∀ x, u₀ ≤ x → |unweightTail p u₀ h x| ≤ ‖h‖ * x ^ (-p.gamma) := by
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hu₀ hx
  rw [unweightTail_of_le p hx, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm ⟨x, hx⟩)
    (Real.rpow_nonneg hx_pos.le _)

private noncomputable def tailIntegrand (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ)
    (h : Ici u₀ →ᵇ ℝ) (t : ℝ) : ℝ :=
  t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν (unweightTail p u₀ h) t

private lemma continuousOn_tailIntegrand (p : AnnuityParams)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (h : Ici u₀ →ᵇ ℝ) :
    ContinuousOn (tailIntegrand p ν u₀ h) (Ici u₀) := by
  have hA : ContinuousOn (ideOpA p ν (unweightTail p u₀ h)) (Ici u₀) :=
    continuousOn_ideOpA_of_continuousOn p hν hu₀ hγ.le (norm_nonneg h)
      (continuousOn_unweightTail p hu₀ h) (abs_unweightTail_le p hu₀ h)
  have hp1 : ContinuousOn (fun t : ℝ ↦ t ^ (p.gamma - 2)) (Ici u₀) :=
    ContinuousOn.rpow_const continuousOn_id fun t (ht : u₀ ≤ t) ↦
      Or.inl (lt_of_lt_of_le hu₀ ht).ne'
  have hp2 : ContinuousOn (fun t : ℝ ↦ Real.exp (p.alpha / t)) (Ici u₀) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun t (ht : u₀ ≤ t) ↦
        (lt_of_lt_of_le hu₀ ht).ne')
  exact (hp1.mul hp2).mul hA

private lemma integrableOn_tailIntegrand {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (h : Ici u₀ →ᵇ ℝ) :
    IntegrableOn (tailIntegrand p ν u₀ h) (Ioi u₀) := by
  have hmeas_u₀ : AEStronglyMeasurable (unweightTail p u₀ h) (volume.restrict (Ioi u₀)) :=
    aestronglyMeasurable_unweightTail p hu₀ h
  let C : ℝ := Real.exp (p.alpha / u₀) * p.mu * ‖h‖ * ∫ y, y ∂ν
  have hdom : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Ioi u₀) :=
    (integrableOn_Ioi_rpow_neg_two hu₀).const_mul C
  have hmeas_int : AEStronglyMeasurable (tailIntegrand p ν u₀ h) (volume.restrict (Ioi u₀)) :=
    ((continuousOn_tailIntegrand p hν hγ hu₀ h).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  refine hdom.mono' hmeas_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : u₀ < t)
  have ht_pos : 0 < t := hu₀.trans ht
  have hmeas_t : AEStronglyMeasurable (unweightTail p u₀ h) (volume.restrict (Ioi t)) :=
    hmeas_u₀.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht.le) le_rfl)
  have hbound_t : ∀ x, t ≤ x → |unweightTail p u₀ h x| ≤ ‖h‖ * x ^ (-p.gamma) :=
    fun x hx ↦ abs_unweightTail_le p hu₀ h x (ht.le.trans hx)
  have hA_le := (abs_ideOpA_le hp.mu_pos hν ht_pos hγ.le (norm_nonneg h)
    hmeas_t hbound_t le_rfl).2
  have hexp_le : Real.exp (p.alpha / t) ≤ Real.exp (p.alpha / u₀) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hp.alpha_pos.le hu₀ ht.le)
  have hrpow_mul : t ^ (p.gamma - 2) * t ^ (-p.gamma) = t ^ (-2 : ℝ) := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    ring
  rw [Real.norm_eq_abs]
  dsimp only [tailIntegrand]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
    abs_of_pos (Real.exp_pos _)]
  calc t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * |ideOpA p ν (unweightTail p u₀ h) t|
      ≤ t ^ (p.gamma - 2) * Real.exp (p.alpha / u₀) *
          (p.mu * ‖h‖ * t ^ (-p.gamma) * ∫ y, y ∂ν) := by
        gcongr
    _ = C * (t ^ (p.gamma - 2) * t ^ (-p.gamma)) := by
        dsimp only [C]
        ring
    _ = C * t ^ (-2 : ℝ) := by rw [hrpow_mul]

private lemma exp_mul_abs_integral_tailIntegrand_le
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (h : Ici u₀ →ᵇ ℝ) (u : Ici u₀) :
    Real.exp (-p.alpha / (u : ℝ)) * |∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t| ≤
      (p.mu * ‖h‖ * ∫ y, y ∂ν) * (u : ℝ)⁻¹ := by
  have hu_pos : 0 < (u : ℝ) := lt_of_lt_of_le hu₀ u.2
  let K : ℝ := p.mu * ‖h‖ * ∫ y, y ∂ν
  have hdom : IntegrableOn (fun t : ℝ ↦ K * t ^ (-2 : ℝ)) (Ioi (u : ℝ)) :=
    (integrableOn_Ioi_rpow_neg_two hu_pos).const_mul K
  have hmeas_u₀ : AEStronglyMeasurable (unweightTail p u₀ h) (volume.restrict (Ioi u₀)) :=
    aestronglyMeasurable_unweightTail p hu₀ h
  have hpt : ∀ t ∈ Ioi (u : ℝ),
      Real.exp (-p.alpha / (u : ℝ)) * |tailIntegrand p ν u₀ h t| ≤ K * t ^ (-2 : ℝ) := by
    intro t (ht : (u : ℝ) < t)
    have ht_pos : 0 < t := hu_pos.trans ht
    have hut : u₀ ≤ t := u.2.trans ht.le
    have hmeas_t : AEStronglyMeasurable (unweightTail p u₀ h) (volume.restrict (Ioi t)) :=
      hmeas_u₀.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hut) le_rfl)
    have hbound_t : ∀ x, t ≤ x → |unweightTail p u₀ h x| ≤ ‖h‖ * x ^ (-p.gamma) :=
      fun x hx ↦ abs_unweightTail_le p hu₀ h x (hut.trans hx)
    have hA_le := (abs_ideOpA_le hp.mu_pos hν ht_pos hγ.le (norm_nonneg h)
      hmeas_t hbound_t le_rfl).2
    have hexp_le : Real.exp (-p.alpha / (u : ℝ)) * Real.exp (p.alpha / t) ≤ 1 := by
      rw [← Real.exp_add, neg_div, Real.exp_le_one_iff]
      have hdiv : p.alpha / t ≤ p.alpha / (u : ℝ) :=
        div_le_div_of_nonneg_left hp.alpha_pos.le hu_pos ht.le
      linarith
    have hrpow_mul : t ^ (p.gamma - 2) * t ^ (-p.gamma) = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht_pos]
      congr 1
      ring
    dsimp only [tailIntegrand]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-p.alpha / (u : ℝ)) *
          (t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * |ideOpA p ν (unweightTail p u₀ h) t|)
        = (Real.exp (-p.alpha / (u : ℝ)) * Real.exp (p.alpha / t)) *
            (t ^ (p.gamma - 2) * |ideOpA p ν (unweightTail p u₀ h) t|) := by ring
      _ ≤ 1 * (t ^ (p.gamma - 2) * (p.mu * ‖h‖ * t ^ (-p.gamma) * ∫ y, y ∂ν)) := by
          gcongr
      _ = K * (t ^ (p.gamma - 2) * t ^ (-p.gamma)) := by
          dsimp only [K]
          ring
      _ = K * t ^ (-2 : ℝ) := by rw [hrpow_mul]
  calc Real.exp (-p.alpha / (u : ℝ)) * |∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t|
      ≤ Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), |tailIntegrand p ν u₀ h t| := by
        gcongr
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t ↦ tailIntegrand p ν u₀ h t)
    _ = ∫ t in Ioi (u : ℝ), Real.exp (-p.alpha / (u : ℝ)) * |tailIntegrand p ν u₀ h t| := by
        rw [← integral_const_mul]
    _ ≤ ∫ t in Ioi (u : ℝ), K * t ^ (-2 : ℝ) := by
        refine integral_mono_of_nonneg
          ((ae_restrict_iff' measurableSet_Ioi).mpr
            (.of_forall fun t _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _)))
          hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hpt t ht
    _ = K * (u : ℝ)⁻¹ := by
        rw [integral_const_mul, integral_Ioi_rpow_neg_two hu_pos]

private lemma continuous_tailWeightedOpFun {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (h : Ici u₀ →ᵇ ℝ) :
    Continuous (fun u : Ici u₀ ↦
      Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t) := by
  have hcont_exp : ContinuousOn (fun u : ℝ ↦ Real.exp (-p.alpha / u)) (Ici u₀) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun u (hu : u₀ ≤ u) ↦
        (lt_of_lt_of_le hu₀ hu).ne')
  have hcont_int : ContinuousOn (fun u : ℝ ↦ ∫ t in Ioi u, tailIntegrand p ν u₀ h t) (Ici u₀) :=
    fun u hu ↦ (hasDerivWithinAt_integral_Ioi (continuousOn_tailIntegrand p hν hγ hu₀ h)
      (integrableOn_tailIntegrand hp hν hγ hu₀ h) hu).continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mp (hcont_exp.add (hcont_exp.mul hcont_int))

private lemma norm_tailWeightedOpFun_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma)
    {u₀ : ℝ} (hu₀ : 0 < u₀) (h : Ici u₀ →ᵇ ℝ) (u : Ici u₀) :
    ‖Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t‖ ≤
      1 + (p.mu * ‖h‖ * ∫ y, y ∂ν) / u₀ := by
  have hu_pos : 0 < (u : ℝ) := lt_of_lt_of_le hu₀ u.2
  have hexp1 : Real.exp (-p.alpha / (u : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, Right.neg_nonpos_iff]
    exact div_nonneg hp.alpha_pos.le hu_pos.le
  have hint_le : Real.exp (-p.alpha / (u : ℝ)) *
      |∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t| ≤
      (p.mu * ‖h‖ * ∫ y, y ∂ν) / u₀ := by
    refine (exp_mul_abs_integral_tailIntegrand_le hp hν hγ hu₀ h u).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hu₀ u.2) ?_
    exact mul_nonneg (mul_nonneg hp.mu_pos.le (norm_nonneg h))
      (integral_nonneg_of_ae (hν.ae_pos.mono fun _ hy ↦ hy.le))
  rw [Real.norm_eq_abs]
  calc |Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t|
      ≤ |Real.exp (-p.alpha / (u : ℝ))| +
          |Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t| :=
        abs_add_le _ _
    _ = Real.exp (-p.alpha / (u : ℝ)) +
          Real.exp (-p.alpha / (u : ℝ)) * |∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t| := by
        rw [abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 + (p.mu * ‖h‖ * ∫ y, y ∂ν) / u₀ := add_le_add hexp1 hint_le

/-- Weighted integral operator $\widetilde{S} : C_b([u_0, \infty)) \to C_b([u_0, \infty))$
corresponding to $S g = g_0 + T g$:
$$(\widetilde{S} h)(u) = e^{-\alpha/u} + e^{-\alpha/u} \int_{u}^{\infty} t^{\gamma - 2}
  e^{\alpha/t} (A g_h)(t)\,dt.$$ -/
def tailWeightedOp (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ)
    (h : Ici u₀ →ᵇ ℝ) : Ici u₀ →ᵇ ℝ :=
  let _ := Classical.propDecidable
    (IsValidAnnuityParams p ∧ IsValidJumpMeasure ν ∧ 0 < p.gamma ∧ p.mu * ∫ y, y ∂ν < u₀)
  if hcond : IsValidAnnuityParams p ∧ IsValidJumpMeasure ν ∧ 0 < p.gamma ∧
      p.mu * ∫ y, y ∂ν < u₀ then
    have hu₀_pos : 0 < u₀ := u₀_pos hcond.1 hcond.2.1 hcond.2.2.2
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun u : Ici u₀ ↦
        Real.exp (-p.alpha / (u : ℝ)) +
          Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t)
      (continuous_tailWeightedOpFun hcond.1 hcond.2.1 hcond.2.2.1 hu₀_pos h)
      (1 + (p.mu * ‖h‖ * ∫ y, y ∂ν) / u₀)
      (norm_tailWeightedOpFun_le hcond.1 hcond.2.1 hcond.2.2.1 hu₀_pos h)
  else 0

theorem tailWeightedOp_apply {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (h : Ici u₀ →ᵇ ℝ) (u : Ici u₀) :
    tailWeightedOp p ν u₀ h u =
      Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) *
          ∫ t in Ioi (u : ℝ),
            t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
              ideOpA p ν (unweightTail p u₀ h) t := by
  dsimp only [tailWeightedOp]
  rw [dite_eq_left ⟨hp, hν, hγ, hu₀⟩]
  rfl

/-- Contraction constant $\theta := \mu \mathbb{E}[\xi] / u_0$ in $\mathbb{R}_{\ge 0}$. -/
def tailContractionConst (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((p.mu * ∫ y, y ∂ν) / u₀)

theorem coe_tailContractionConst {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    (tailContractionConst p ν u₀ : ℝ) = (p.mu * ∫ y, y ∂ν) / u₀ :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg hp.mu_pos.le hν.expectation_pos.le)
    (u₀_pos hp hν hu₀).le)

theorem tailContractionConst_lt_one {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    tailContractionConst p ν u₀ < 1 :=
  Real.toNNReal_lt_one.mpr ((div_lt_one (u₀_pos hp hν hu₀)).mpr hu₀)

/-- Contraction property of $\widetilde{S}$ on $(Ici\ u_0) \to^b \mathbb{R}$ when
$u_0 > \mu \mathbb{E}[\xi]$ and $\gamma > 0$. -/
theorem contractingWith_tailWeightedOp {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContractingWith (tailContractionConst p ν u₀) (tailWeightedOp p ν u₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  refine ⟨tailContractionConst_lt_one hp hν hu₀, LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_⟩
  rw [coe_tailContractionConst hp hν hu₀,
    dist_le (mul_nonneg (div_nonneg (mul_nonneg hp.mu_pos.le hν.expectation_pos.le)
      hu₀_pos.le) dist_nonneg)]
  intro u
  rw [tailWeightedOp_apply hp hν hγ hu₀ h₁ u, tailWeightedOp_apply hp hν hγ hu₀ h₂ u]
  have hint₁ : IntegrableOn (tailIntegrand p ν u₀ h₁) (Ioi (u : ℝ)) :=
    (integrableOn_tailIntegrand hp hν hγ hu₀_pos h₁).mono_set (Ioi_subset_Ioi u.2)
  have hint₂ : IntegrableOn (tailIntegrand p ν u₀ h₂) (Ioi (u : ℝ)) :=
    (integrableOn_tailIntegrand hp hν hγ hu₀_pos h₂).mono_set (Ioi_subset_Ioi u.2)
  have hsub_int : (∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₁ t) -
      ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₂ t =
      ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ (h₁ - h₂) t := by
    rw [← integral_sub hint₁ hint₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : (u : ℝ) < t) ↦ ?_
    have hut : u₀ ≤ t := u.2.trans ht.le
    have ht_pos : 0 < t := hu₀_pos.trans_le hut
    have hA₁ := (abs_ideOpA_le hp.mu_pos hν ht_pos hγ.le (norm_nonneg h₁)
      ((aestronglyMeasurable_unweightTail p hu₀_pos h₁).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hut) le_rfl))
      (fun x hx ↦ abs_unweightTail_le p hu₀_pos h₁ x (hut.trans hx)) le_rfl).1
    have hA₂ := (abs_ideOpA_le hp.mu_pos hν ht_pos hγ.le (norm_nonneg h₂)
      ((aestronglyMeasurable_unweightTail p hu₀_pos h₂).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hut) le_rfl))
      (fun x hx ↦ abs_unweightTail_le p hu₀_pos h₂ x (hut.trans hx)) le_rfl).1
    have hA_sub : ideOpA p ν (unweightTail p u₀ h₁) t -
        ideOpA p ν (unweightTail p u₀ h₂) t =
        ideOpA p ν (unweightTail p u₀ (h₁ - h₂)) t := by
      simp only [ideOpA_def]
      rw [← mul_sub, ← integral_sub hA₁ hA₂]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [unweightTail_sub, sub_mul]
    dsimp only [tailIntegrand]
    rw [← mul_sub, hA_sub]
  rw [Real.dist_eq]
  have hdiff : (Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₁ t) -
      (Real.exp (-p.alpha / (u : ℝ)) +
        Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₂ t) =
      Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ (h₁ - h₂) t := by
    calc (Real.exp (-p.alpha / (u : ℝ)) +
            Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₁ t) -
          (Real.exp (-p.alpha / (u : ℝ)) +
            Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₂ t)
        = Real.exp (-p.alpha / (u : ℝ)) *
            ((∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₁ t) -
              ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h₂ t) := by ring
      _ = Real.exp (-p.alpha / (u : ℝ)) *
            ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ (h₁ - h₂) t := by
          rw [hsub_int]
  dsimp only [tailIntegrand] at hdiff
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-p.alpha / (u : ℝ)) * |∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ (h₁ - h₂) t|
      ≤ (p.mu * ‖h₁ - h₂‖ * ∫ y, y ∂ν) * (u : ℝ)⁻¹ :=
        exp_mul_abs_integral_tailIntegrand_le hp hν hγ hu₀_pos (h₁ - h₂) u
    _ ≤ (p.mu * ‖h₁ - h₂‖ * ∫ y, y ∂ν) * u₀⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ hu₀_pos u.2) ?_
        exact mul_nonneg (mul_nonneg hp.mu_pos.le (norm_nonneg _)) hν.expectation_pos.le
    _ = ((p.mu * ∫ y, y ∂ν) / u₀) * dist h₁ h₂ := by
        rw [dist_eq_norm]
        ring

/-- Unique fixed point of $\widetilde{S}$ in $(Ici\ u_0) \to^b \mathbb{R}$. -/
def tailFixedPoint (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) : Ici u₀ →ᵇ ℝ :=
  let _ := Classical.propDecidable
    (IsValidAnnuityParams p ∧ IsValidJumpMeasure ν ∧ 0 < p.gamma ∧ p.mu * ∫ y, y ∂ν < u₀)
  if h : IsValidAnnuityParams p ∧ IsValidJumpMeasure ν ∧ 0 < p.gamma ∧
      p.mu * ∫ y, y ∂ν < u₀ then
    (contractingWith_tailWeightedOp h.1 h.2.1 h.2.2.1 h.2.2.2).fixedPoint
      (tailWeightedOp p ν u₀)
  else 0

theorem isFixedPt_tailFixedPoint {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Function.IsFixedPt (tailWeightedOp p ν u₀) (tailFixedPoint p ν u₀) := by
  dsimp only [tailFixedPoint]
  rw [dite_eq_left ⟨hp, hν, hγ, hu₀⟩]
  exact (contractingWith_tailWeightedOp hp hν hγ hu₀).fixedPoint_isFixedPt

theorem tailFixedPoint_unique {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {h : Ici u₀ →ᵇ ℝ}
    (hh : Function.IsFixedPt (tailWeightedOp p ν u₀) h) :
    h = tailFixedPoint p ν u₀ := by
  dsimp only [tailFixedPoint]
  rw [dite_eq_left ⟨hp, hν, hγ, hu₀⟩]
  exact (contractingWith_tailWeightedOp hp hν hγ hu₀).fixedPoint_unique hh

/-! ### 3. Tail Solution $g^*$ on $[u_0, \infty)$: Existence, Positivity, Regularity, Uniqueness -/

/-- Solution $g^*(u)$ of the reduced IDE on $[u_0, \infty)$ obtained by unweighting the fixed point
$h^*$ of $\widetilde{S}$ via $g^*(u) = u^{-\gamma} h^*(u)$ (and $0$ outside $[u_0, \infty)$). -/
def tailSolution (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) (u : ℝ) : ℝ :=
  if hu : u ∈ Ici u₀ then u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hu⟩ else 0

@[simp]
theorem tailSolution_of_mem (p : AnnuityParams) (ν : Measure ℝ) {u₀ u : ℝ}
    (hu : u ∈ Ici u₀) :
    tailSolution p ν u₀ u = u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hu⟩ :=
  dite_eq_left hu

@[simp]
theorem tailSolution_of_notMem (p : AnnuityParams) (ν : Measure ℝ) {u₀ u : ℝ}
    (hu : u ∉ Ici u₀) :
    tailSolution p ν u₀ u = 0 :=
  dite_eq_right hu

theorem tailSolution_eq_unweightTail (p : AnnuityParams) (ν : Measure ℝ) (u₀ : ℝ) :
    tailSolution p ν u₀ = unweightTail p u₀ (tailFixedPoint p ν u₀) := by
  ext u
  by_cases hu : u ∈ Ici u₀
  · rw [tailSolution_of_mem p ν hu, unweightTail_of_le p hu]
  · rw [tailSolution_of_notMem p ν hu, unweightTail_of_lt p (not_le.mp hu)]

private lemma tailFixedPoint_nonneg {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∀ x : Ici u₀, 0 ≤ tailFixedPoint p ν u₀ x := by
  have hiter : ∀ n : ℕ, ∀ x : Ici u₀, 0 ≤ ((tailWeightedOp p ν u₀)^[n] 0) x := by
    intro n
    induction n with
    | zero =>
      intro x
      simp
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply',
        tailWeightedOp_apply hp hν hγ hu₀ ((tailWeightedOp p ν u₀)^[n] 0) x]
      have hint_nonneg : 0 ≤ ∫ t in Ioi (x : ℝ),
          tailIntegrand p ν u₀ ((tailWeightedOp p ν u₀)^[n] 0) t := by
        refine setIntegral_nonneg measurableSet_Ioi fun t (ht : (x : ℝ) < t) ↦ ?_
        have hut : u₀ ≤ t := x.2.trans ht.le
        have ht_pos : 0 < t := (u₀_pos hp hν hu₀).trans_le hut
        have hunw : ∀ y, 0 ≤ unweightTail p u₀ ((tailWeightedOp p ν u₀)^[n] 0) y := by
          intro y
          by_cases hy : u₀ ≤ y
          · rw [unweightTail_of_le p hy]
            exact mul_nonneg
              (Real.rpow_nonneg ((u₀_pos hp hν hu₀).trans_le hy).le _) (ih ⟨y, hy⟩)
          · rw [unweightTail_of_lt p (not_le.mp hy)]
        have hA_nonneg : 0 ≤ ideOpA p ν (unweightTail p u₀ ((tailWeightedOp p ν u₀)^[n] 0)) t :=
          mul_nonneg hp.mu_pos.le
            (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
              mul_nonneg (hunw (t + z)) (tailCdf_nonneg ν z))
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le) hA_nonneg
      exact add_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le hint_nonneg)
  intro x
  have htend_op : Tendsto (fun n ↦ (tailWeightedOp p ν u₀)^[n] 0) atTop
      (𝓝 ((contractingWith_tailWeightedOp hp hν hγ hu₀).fixedPoint (tailWeightedOp p ν u₀))) :=
    (contractingWith_tailWeightedOp hp hν hγ hu₀).tendsto_iterate_fixedPoint 0
  have hfp_eq : tailFixedPoint p ν u₀ =
      (contractingWith_tailWeightedOp hp hν hγ hu₀).fixedPoint (tailWeightedOp p ν u₀) := by
    dsimp only [tailFixedPoint]
    exact dite_eq_left ⟨hp, hν, hγ, hu₀⟩
  rw [← hfp_eq] at htend_op
  have htend_pt : Tendsto (fun n ↦ ((tailWeightedOp p ν u₀)^[n] 0) x) atTop
      (𝓝 (tailFixedPoint p ν u₀ x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp htend_op
  exact ge_of_tendsto htend_pt (.of_forall fun n ↦ hiter n x)

/-- Positivity of $g^*(u)$ for all $u \in [u_0, \infty)$. -/
theorem tailSolution_pos {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∀ u ∈ Ici u₀, 0 < tailSolution p ν u₀ u := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hnonneg : ∀ x : Ici u₀, 0 ≤ tailFixedPoint p ν u₀ x :=
    tailFixedPoint_nonneg hp hν hγ hu₀
  intro u (hu : u₀ ≤ u)
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
  rw [tailSolution_of_mem p ν hu]
  have hfix : tailFixedPoint p ν u₀ ⟨u, hu⟩ =
      tailWeightedOp p ν u₀ (tailFixedPoint p ν u₀) ⟨u, hu⟩ :=
    (DFunLike.congr_fun (isFixedPt_tailFixedPoint hp hν hγ hu₀).eq ⟨u, hu⟩).symm
  rw [hfix, tailWeightedOp_apply hp hν hγ hu₀ (tailFixedPoint p ν u₀) ⟨u, hu⟩]
  have hint_nonneg : 0 ≤ ∫ t in Ioi u,
      tailIntegrand p ν u₀ (tailFixedPoint p ν u₀) t := by
    refine setIntegral_nonneg measurableSet_Ioi fun t (ht : u < t) ↦ ?_
    have hut : u₀ ≤ t := hu.trans ht.le
    have ht_pos : 0 < t := hu₀_pos.trans_le hut
    have hunw : ∀ y, 0 ≤ unweightTail p u₀ (tailFixedPoint p ν u₀) y := by
      intro y
      by_cases hy : u₀ ≤ y
      · rw [unweightTail_of_le p hy]
        exact mul_nonneg (Real.rpow_nonneg (hu₀_pos.trans_le hy).le _) (hnonneg ⟨y, hy⟩)
      · rw [unweightTail_of_lt p (not_le.mp hy)]
    have hA_nonneg : 0 ≤ ideOpA p ν (unweightTail p u₀ (tailFixedPoint p ν u₀)) t :=
      mul_nonneg hp.mu_pos.le
        (setIntegral_nonneg measurableSet_Ioi fun z _ ↦
          mul_nonneg (hunw (t + z)) (tailCdf_nonneg ν z))
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le) hA_nonneg
  have hfp_pos : 0 < Real.exp (-p.alpha / u) +
      Real.exp (-p.alpha / u) * ∫ t in Ioi u,
        tailIntegrand p ν u₀ (tailFixedPoint p ν u₀) t :=
    lt_of_lt_of_le (Real.exp_pos _)
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hint_nonneg))
  exact mul_pos (Real.rpow_pos_of_pos hu_pos _) hfp_pos

/-- Continuity of $g^*$ on $[u_0, \infty)$. -/
theorem tailSolution_continuousOn {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (tailSolution p ν u₀) (Ici u₀) := by
  have hγ_pos : 0 < p.gamma := hγ
  rw [tailSolution_eq_unweightTail]
  exact continuousOn_unweightTail p (u₀_pos hp hν hu₀) (tailFixedPoint p ν u₀)

/-- Power-law tail asymptotics $\lim_{u \to \infty} u^\gamma g^*(u) = 1$. -/
theorem tailSolution_asymptotic {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    Tendsto (fun u ↦ u ^ p.gamma * tailSolution p ν u₀ u) atTop (𝓝 1) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  let hstar := tailFixedPoint p ν u₀
  have hev : (fun u ↦ u ^ p.gamma * tailSolution p ν u₀ u) =ᶠ[atTop]
      (fun u ↦ Real.exp (-p.alpha / u) +
        Real.exp (-p.alpha / u) * ∫ t in Ioi u, tailIntegrand p ν u₀ hstar t) := by
    filter_upwards [Ici_mem_atTop u₀] with u (hu : u₀ ≤ u)
    have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
    rw [tailSolution_of_mem p ν hu, ← mul_assoc, ← Real.rpow_add hu_pos,
      add_neg_cancel, Real.rpow_zero, one_mul]
    have hfix := DFunLike.congr_fun (isFixedPt_tailFixedPoint hp hν hγ hu₀).eq ⟨u, hu⟩
    rw [← hfix, tailWeightedOp_apply hp hν hγ hu₀ hstar ⟨u, hu⟩]
    rfl
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-p.alpha / u)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ -p.alpha / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp h0
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-p.alpha / u) *
      ∫ t in Ioi u, tailIntegrand p ν u₀ hstar t) atTop (𝓝 0) := by
    let C : ℝ := p.mu * ‖hstar‖ * ∫ y, y ∂ν
    have hC_lim : Tendsto (fun u : ℝ ↦ C * u⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC_lim
    filter_upwards [Ici_mem_atTop u₀] with u (hu : u₀ ≤ u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_abs_integral_tailIntegrand_le hp hν hγ hu₀_pos hstar ⟨u, hu⟩
  simpa only [add_zero] using h1.add h2

/-- Integrating-factor integral equation on $[u_0, \infty)$:
$$u^\gamma e^{\alpha/u} g^*(u) = 1 + \int_u^\infty t^{\gamma - 2} e^{\alpha/t} (A g^*)(t)\,dt.$$ -/
theorem tailSolution_integratingFactor_eq {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ∀ u ∈ Ici u₀,
      integratingFactor p u * tailSolution p ν u₀ u =
        1 + ∫ t in Ioi u,
          t ^ (p.gamma - 2) * Real.exp (p.alpha / t) *
            ideOpA p ν (tailSolution p ν u₀) t := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
  have hfix : tailFixedPoint p ν u₀ ⟨u, hu⟩ =
      tailWeightedOp p ν u₀ (tailFixedPoint p ν u₀) ⟨u, hu⟩ :=
    (DFunLike.congr_fun (isFixedPt_tailFixedPoint hp hν hγ hu₀).eq ⟨u, hu⟩).symm
  rw [integratingFactor_def, tailSolution_of_mem p ν hu]
  have hrpow : u ^ p.gamma * Real.exp (p.alpha / u) *
      (u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hu⟩) =
      Real.exp (p.alpha / u) * tailFixedPoint p ν u₀ ⟨u, hu⟩ := by
    calc u ^ p.gamma * Real.exp (p.alpha / u) *
          (u ^ (-p.gamma) * tailFixedPoint p ν u₀ ⟨u, hu⟩)
        = Real.exp (p.alpha / u) * (u ^ p.gamma * u ^ (-p.gamma)) *
            tailFixedPoint p ν u₀ ⟨u, hu⟩ := by ring
      _ = Real.exp (p.alpha / u) * tailFixedPoint p ν u₀ ⟨u, hu⟩ := by
          rw [← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [hrpow, hfix, tailWeightedOp_apply hp hν hγ hu₀ (tailFixedPoint p ν u₀) ⟨u, hu⟩]
  have hexp_mul : Real.exp (p.alpha / u) * Real.exp (-p.alpha / u) = 1 := by
    rw [← Real.exp_add, show p.alpha / u + -p.alpha / u = 0 by ring, Real.exp_zero]
  rw [mul_add, ← mul_assoc, hexp_mul, one_mul, tailSolution_eq_unweightTail]

/-- The tail solution $g^*$ satisfies the reduced integro-differential equation on
$[u_0, \infty)$. -/
theorem tailSolution_satisfiesReducedIDE {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    SatisfiesReducedIDE p ν (tailSolution p ν u₀) (Ici u₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  let g := tailSolution p ν u₀
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν g t
  have hφ_cont : ContinuousOn φ (Ici u₀) := by
    dsimp only [g, φ]
    rw [tailSolution_eq_unweightTail]
    exact continuousOn_tailIntegrand p hν hγ hu₀_pos (tailFixedPoint p ν u₀)
  have hφ_int : IntegrableOn φ (Ioi u₀) := by
    dsimp only [g, φ]
    rw [tailSolution_eq_unweightTail]
    exact integrableOn_tailIntegrand hp hν hγ hu₀_pos (tailFixedPoint p ν u₀)
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hu₀_pos hu
  rw [reducedIDE_iff_integratingFactor_deriv p ν g hu_pos]
  have hderiv_int : HasDerivWithinAt (fun x ↦ 1 + ∫ t in Ioi x, φ t)
      (-φ u) (Ici u₀) u :=
    (hasDerivWithinAt_integral_Ioi hφ_cont hφ_int hu).const_add 1
  have hev : (fun x ↦ integratingFactor p x * g x) =ᶠ[𝓝[Ici u₀] u]
      (fun x ↦ 1 + ∫ t in Ioi x, φ t) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact tailSolution_integratingFactor_eq hp hν hγ hu₀ x hx
  have hat : integratingFactor p u * g u = 1 + ∫ t in Ioi u, φ t :=
    tailSolution_integratingFactor_eq hp hν hγ hu₀ u hu
  refine (hderiv_int.congr_of_eventuallyEq hev hat).congr_deriv ?_
  dsimp only [φ]
  ring

/-- Continuity of the derivative $(g^*)'$ on $(u_0, \infty)$. -/
theorem tailSolution_continuousOn_deriv {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) :
    ContinuousOn (deriv (tailSolution p ν u₀)) (Ioi u₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  let g := tailSolution p ν u₀
  have hg_cont : ContinuousOn g (Ioi u₀) :=
    (tailSolution_continuousOn hp hν hγ hu₀).mono Ioi_subset_Ici_self
  have hA_cont : ContinuousOn (ideOpA p ν g) (Ioi u₀) := by
    refine (continuousOn_ideOpA_of_continuousOn p hν hu₀_pos hγ.le
      (norm_nonneg (tailFixedPoint p ν u₀))
      (tailSolution_continuousOn hp hν hγ hu₀) ?_).mono Ioi_subset_Ici_self
    intro x hx
    rw [tailSolution_eq_unweightTail]
    exact abs_unweightTail_le p hu₀_pos (tailFixedPoint p ν u₀) x hx
  have h_eq : EqOn (deriv g)
      (fun u ↦ (-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) (Ioi u₀) := by
    intro u (hu : u₀ < u)
    have hd_within := tailSolution_satisfiesReducedIDE hp hν hγ hu₀ u hu.le
    have hnhds : Ici u₀ ∈ 𝓝 u :=
      mem_nhds_iff.mpr ⟨Ioi u₀, Ioi_subset_Ici_self, isOpen_Ioi, hu⟩
    exact (hd_within.hasDerivAt hnhds).deriv
  have h_rhs_cont : ContinuousOn
      (fun u ↦ (-(p.gamma * u - p.alpha) * g u - ideOpA p ν g u) / u ^ 2) (Ioi u₀) := by
    refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun u (hu : u₀ < u) ↦
      pow_ne_zero 2 (hu₀_pos.trans hu).ne'
    have hlin : ContinuousOn (fun u ↦ -(p.gamma * u - p.alpha)) (Ioi u₀) :=
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).neg
    exact (hlin.mul hg_cont).sub hA_cont
  exact h_rhs_cont.congr h_eq

/-- Uniqueness of the reduced IDE solution on $[u_0, \infty)$ with asymptotic behavior
$u^\gamma g(u) \to 1$ as $u \to \infty$. -/
theorem tailSolution_unique {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) {g : ℝ → ℝ}
    (hg_ide : SatisfiesReducedIDE p ν g (Ici u₀))
    (hg_asymp : Tendsto (fun u ↦ u ^ p.gamma * g u) atTop (𝓝 1)) :
    EqOn g (tailSolution p ν u₀) (Ici u₀) := by
  have hu₀_pos : 0 < u₀ := u₀_pos hp hν hu₀
  have hg_cont : ContinuousOn g (Ici u₀) :=
    fun u hu ↦ (hg_ide u hu).continuousWithinAt
  have hprod_cont : ContinuousOn (fun u ↦ u ^ p.gamma * g u) (Ici u₀) :=
    (ContinuousOn.rpow_const continuousOn_id fun u (hu : u₀ ≤ u) ↦
      Or.inl (lt_of_lt_of_le hu₀_pos hu).ne').mul hg_cont
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hg_asymp 1 zero_lt_one
  let M₁ : ℝ := max u₀ R
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hprod_cont.mono fun x (hx : x ∈ Icc u₀ M₁) ↦ hx.1)
  let C : ℝ := max C₀ 2
  have h_bdd : ∀ u ∈ Ici u₀, ‖u ^ p.gamma * g u‖ ≤ C := by
    intro u (hu : u₀ ≤ u)
    rcases le_or_gt u M₁ with huM | huM
    · exact (hC₀ u ⟨hu, huM⟩).trans (le_max_left C₀ 2)
    · have huR : R ≤ u := (le_max_right u₀ R).trans huM.le
      have hdist : dist (u ^ p.gamma * g u) 1 < 1 := hR u huR
      rw [Real.dist_eq, abs_lt] at hdist
      have habs : |u ^ p.gamma * g u| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (Real.norm_eq_abs _ ▸ habs).trans (le_max_right C₀ 2)
  let h : Ici u₀ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : Ici u₀ ↦ (u : ℝ) ^ p.gamma * g u)
    (continuousOn_iff_continuous_domRestrict.mp hprod_cont)
    C (fun u ↦ h_bdd u u.2)
  have hunw_eq : EqOn (unweightTail p u₀ h) g (Ici u₀) := by
    intro x (hx : u₀ ≤ x)
    have hx_pos : 0 < x := lt_of_lt_of_le hu₀_pos hx
    rw [unweightTail_of_le p hx]
    change x ^ (-p.gamma) * (x ^ p.gamma * g x) = g x
    rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hA_eq : EqOn (ideOpA p ν (unweightTail p u₀ h)) (ideOpA p ν g) (Ici u₀) := by
    intro u (hu : u₀ ≤ u)
    simp only [ideOpA_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [hunw_eq (show u₀ ≤ u + z by linarith)]
  have hfix : Function.IsFixedPt (tailWeightedOp p ν u₀) h := by
    ext u
    have hu_pos : 0 < (u : ℝ) := lt_of_lt_of_le hu₀_pos u.2
    rw [tailWeightedOp_apply hp hν hγ hu₀ h u]
    let F : ℝ → ℝ := fun x ↦ integratingFactor p x * g x
    let F' : ℝ → ℝ := fun t ↦ -t ^ (p.gamma - 2) * Real.exp (p.alpha / t) * ideOpA p ν g t
    have hF_cont : ContinuousWithinAt F (Ici (u : ℝ)) u := by
      have hM_cont : ContinuousWithinAt (integratingFactor p) (Ici (u : ℝ)) u :=
        ((ContinuousOn.rpow_const continuousOn_id fun x (hx : (u : ℝ) ≤ x) ↦
          Or.inl (hu_pos.trans_le hx).ne').mul
          (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.div continuousOn_id fun x (hx : (u : ℝ) ≤ x) ↦
              (hu_pos.trans_le hx).ne'))) u self_mem_Ici
      exact hM_cont.mul ((hg_cont u u.2).mono (Ici_subset_Ici.mpr u.2))
    have hF_deriv : ∀ x ∈ Ioi (u : ℝ), HasDerivAt F (F' x) x := by
      intro x (hx : (u : ℝ) < x)
      have hx_pos : 0 < x := hu_pos.trans hx
      have hx_u₀ : u₀ < x := lt_of_le_of_lt u.2 hx
      have hd_within := (reducedIDE_iff_integratingFactor_deriv p ν g hx_pos).mp
        (hg_ide x hx_u₀.le)
      have hnhds : Ici u₀ ∈ 𝓝 x :=
        mem_nhds_iff.mpr ⟨Ioi u₀, Ioi_subset_Ici_self, isOpen_Ioi, hx_u₀⟩
      exact hd_within.hasDerivAt hnhds
    have hF'_int : IntegrableOn F' (Ioi (u : ℝ)) := by
      have hint_h : IntegrableOn (fun t ↦ -tailIntegrand p ν u₀ h t) (Ioi (u : ℝ)) :=
        ((integrableOn_tailIntegrand hp hν hγ hu₀_pos h).mono_set (Ioi_subset_Ioi u.2)).neg
      refine hint_h.congr_fun (fun t (ht : (u : ℝ) < t) ↦ ?_) measurableSet_Ioi
      dsimp only [F', tailIntegrand]
      rw [hA_eq (u.2.trans ht.le)]
      ring
    have hF_tend : Tendsto F atTop (𝓝 1) := by
      have hF_eq : F = fun x ↦ Real.exp (p.alpha / x) * (x ^ p.gamma * g x) := by
        ext x
        dsimp only [F]
        rw [integratingFactor_def]
        ring
      rw [hF_eq]
      have h0 : Tendsto (fun x : ℝ ↦ p.alpha / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hexp1 : Tendsto (fun x : ℝ ↦ Real.exp (p.alpha / x)) atTop (𝓝 1) := by
        rw [← Real.exp_zero]
        exact Real.continuous_exp.continuousAt.tendsto.comp h0
      simpa only [one_mul] using hexp1.mul hg_asymp
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_tend
    have hint_eq : ∫ t in Ioi (u : ℝ), F' t =
        -(∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : (u : ℝ) < t) ↦ ?_
      dsimp only [F', tailIntegrand]
      rw [hA_eq (u.2.trans ht.le)]
      ring
    rw [hint_eq] at hftc
    have hMg_eq : integratingFactor p u * g u =
        1 + ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t := by
      linarith
    have hexp_mul : Real.exp (-p.alpha / (u : ℝ)) * (integratingFactor p u * g u) = h u := by
      rw [integratingFactor_def]
      calc Real.exp (-p.alpha / (u : ℝ)) * ((u : ℝ) ^ p.gamma * Real.exp (p.alpha / u) * g u)
          = (Real.exp (-p.alpha / (u : ℝ)) * Real.exp (p.alpha / u)) *
              ((u : ℝ) ^ p.gamma * g u) := by
            ring
        _ = (u : ℝ) ^ p.gamma * g u := by
            rw [← Real.exp_add, show -p.alpha / (u : ℝ) + p.alpha / u = 0 by ring,
              Real.exp_zero, one_mul]
        _ = h u := rfl
    calc Real.exp (-p.alpha / (u : ℝ)) +
          Real.exp (-p.alpha / (u : ℝ)) * ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t
        = Real.exp (-p.alpha / (u : ℝ)) *
            (1 + ∫ t in Ioi (u : ℝ), tailIntegrand p ν u₀ h t) := by
          ring
      _ = Real.exp (-p.alpha / (u : ℝ)) * (integratingFactor p u * g u) := by rw [← hMg_eq]
      _ = h u := hexp_mul
  have hh_star : h = tailFixedPoint p ν u₀ := tailFixedPoint_unique hp hν hγ hu₀ hfix
  intro u hu
  rw [← hunw_eq hu, tailSolution_eq_unweightTail, hh_star]

/-! ### 4. Remarks 1–2: Independence of Initial Point $u_0$ and $\kappa = 1$ Specialization -/

/-- Independence of the tail solution $g^*(u; u_0)$ with respect to the threshold $u_0$:
if $u_0 > \mu \mathbb{E}[\xi]$ and $u_1 \ge u_0$, then $g^*(u; u_0) = g^*(u; u_1)$ on
$[u_1, \infty)$. -/
theorem tailSolution_eq_of_le {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν) (hγ : 0 < p.gamma) {u₀ u₁ : ℝ}
    (hu₀ : p.mu * ∫ y, y ∂ν < u₀) (hle : u₀ ≤ u₁) :
    ∀ u ∈ Ici u₁, tailSolution p ν u₀ u = tailSolution p ν u₁ u := by
  have hu₁ : p.mu * ∫ y, y ∂ν < u₁ := hu₀.trans_le hle
  have hide₀ : SatisfiesReducedIDE p ν (tailSolution p ν u₀) (Ici u₀) :=
    tailSolution_satisfiesReducedIDE hp hν hγ hu₀
  have hide₁ : SatisfiesReducedIDE p ν (tailSolution p ν u₀) (Ici u₁) :=
    fun u hu ↦ (hide₀ u (Ici_subset_Ici.mpr hle hu)).mono (Ici_subset_Ici.mpr hle)
  exact tailSolution_unique hp hν hγ hu₁ hide₁ (tailSolution_asymptotic hp hν hγ hu₀)

/-- Parameter identity for full risky investment ($\kappa = 1$): $\gamma = 2a / \sigma^2$. -/
theorem gamma_eq_of_kappa_one {p : AnnuityParams} (hκ : p.κ = 1) :
    p.gamma = 2 * p.a / p.σ ^ 2 := by
  simp [AnnuityParams.gamma_def, hκ]

/-- Relation $\gamma = \beta + 1$ for full risky investment ($\kappa = 1$) with zero risk-free
rate ($r = 0$), where $\beta = 2a / \sigma^2 - 1$. -/
theorem gamma_eq_beta_add_one {p : AnnuityParams} (hκ : p.κ = 1) (hr : p.r = 0) :
    p.gamma = (2 * p.a / p.σ ^ 2 - 1) + 1 := by
  simp [AnnuityParams.gamma_def, hκ, hr]

/-! ### 5. Canonical Non-Degenerate Witness -/

/-- Canonical non-degenerate witness on `standardAnnuityParams`, `expMeasure 1`, and $u_0 = 3$:
$\mu \mathbb{E}[\xi] = 2 < 3$, $g^*(3) > 0$, and $u^\gamma g^*(u) \to 1$ as $u \to \infty$. -/
theorem tailSolution_standard_witness :
    standardAnnuityParams.mu * ∫ y, y ∂(expMeasure 1) < 3 ∧
      0 < tailSolution standardAnnuityParams (expMeasure 1) 3 3 ∧
      Tendsto (fun u ↦ u ^ standardAnnuityParams.gamma *
        tailSolution standardAnnuityParams (expMeasure 1) 3 u) atTop (𝓝 1) := by
  have hp : IsValidAnnuityParams standardAnnuityParams := isValidAnnuityParams_standard
  have hν : IsValidJumpMeasure (expMeasure 1) := isValidJumpMeasure_expMeasure zero_lt_one
  have hγ : 0 < standardAnnuityParams.gamma := zero_lt_one.trans gamma_standardAnnuityParams
  have hκ : standardAnnuityParams.κ = 1 := rfl
  have hσ : standardAnnuityParams.σ = 1 := rfl
  have hlam : standardAnnuityParams.lam = 1 := rfl
  have hmu : standardAnnuityParams.mu = 2 := by
    rw [AnnuityParams.mu_def, hlam, hκ, hσ]
    norm_num
  have hu₀ : standardAnnuityParams.mu * ∫ y, y ∂(expMeasure 1) < 3 := by
    rw [hmu, integral_id_expMeasure zero_lt_one]
    norm_num
  exact ⟨hu₀, tailSolution_pos hp hν hγ hu₀ 3 self_mem_Ici,
    tailSolution_asymptotic hp hν hγ hu₀⟩

end Papers.arxiv_2601_01447
