/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Connected.LocallyConnected
import Papers.arxiv_2609_02601.Basic
import Papers.arxiv_2609_02601.HalfDomainAsymptotics
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Level-set and sublevel-set energy asymptotics for holomorphic functions

Formalization of Section 2 and the Introduction level-set theorems of `arXiv:2609.02601`:
exact energy asymptotics for the `1`-dimensional level-set integral
`∫_{Γ_ε} |f'(z)| ds = 2π (∑ k_j + (1/2) ∑ ℓ_ν) ε + o(ε)` and the `2`-dimensional
sublevel-set energy `∫_{E_ε} |f'(z)|^2 dA = π (∑ k_j + (1/2) ∑ ℓ_ν) ε^2 + o(ε^2)` as
`ε → 0⁺`, unweighted Hausdorff and area upper bounds in terms of the zero multiplicities,
uniform upper bounds with maximum multiplicity `κ`, and the localized single-zero ball corollary.

## Main declarations

* `Papers.arxiv_2609_02601.levelSet`: the level set `{z ∈ Metric.ball 0 1 | ‖f z‖ = ε}` (`Γ_ε`).
* `Papers.arxiv_2609_02601.sublevelSet`: the sublevel set `{z ∈ Metric.ball 0 1 | ‖f z‖ < ε}`
  (`E_ε`).
* `Papers.arxiv_2609_02601.theorem_level_set_asymptotics`: sharp `O(ε)` level-set energy and
  `O(ε^2)` sublevel-set Dirichlet energy asymptotics.
* `Papers.arxiv_2609_02601.theorem_level_set_asymptotics_of_isPreconnected`: connected-domain
  form of `theorem_level_set_asymptotics`.
* `Papers.arxiv_2609_02601.theorem_level_set_upper_bounds`: multiplicity-indexed `μH[1]` and
  area upper bounds.
* `Papers.arxiv_2609_02601.corollary_uniform_level_set_bounds`: uniform `ε^(1/κ)` and `ε^(2/κ)`
  upper bounds.
* `Papers.arxiv_2609_02601.theorem_level_set_ball_unique_zero`: localized single-zero ball
  level-set energy asymptotic and `μH[1]` upper bound via similarity scaling.

## Source correspondence

* Theorem 1.1 (`\label{thm3.2}`, lines 202–212 and 654–707) of `arXiv:2609.02601`:
  `theorem_level_set_asymptotics`.
* Theorem 1.2 (`\label{thm3.3}`, lines 235–252 and 856–915) of `arXiv:2609.02601`:
  `theorem_level_set_upper_bounds`.
* Corollary 1.3 (`\label{c01}`, lines 275–286 and 1044–1072) of `arXiv:2609.02601`:
  `corollary_uniform_level_set_bounds`.

## Formalization Notes

None.
-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2609_02601

/-! ### Level sets and sublevel sets -/

section Definitions

/-- Level set `Γ_ε = {z ∈ 𝔻 | ‖f z‖ = ε}` on the unit disk. -/
def levelSet (f : ℂ → ℂ) (ε : ℝ) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | ‖f z‖ = ε}

/-- Sublevel set `E_ε = {z ∈ 𝔻 | ‖f z‖ < ε}` on the unit disk. -/
def sublevelSet (f : ℂ → ℂ) (ε : ℝ) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | ‖f z‖ < ε}

theorem levelSet_def (f : ℂ → ℂ) (ε : ℝ) :
    levelSet f ε = {z ∈ Metric.ball (0 : ℂ) 1 | ‖f z‖ = ε} := by
  rw [levelSet]

@[simp]
theorem mem_levelSet_iff {f : ℂ → ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ levelSet f ε ↔ ‖z‖ < 1 ∧ ‖f z‖ = ε := by
  simp [levelSet]

theorem sublevelSet_def (f : ℂ → ℂ) (ε : ℝ) :
    sublevelSet f ε = {z ∈ Metric.ball (0 : ℂ) 1 | ‖f z‖ < ε} := by
  rw [sublevelSet]

@[simp]
theorem mem_sublevelSet_iff {f : ℂ → ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ sublevelSet f ε ↔ ‖z‖ < 1 ∧ ‖f z‖ < ε := by
  simp [sublevelSet]

end Definitions

/-! ### Local normal-form geometry and piece-by-piece estimates -/

section LocalHelpers

private lemma image_circleMap_Ioc_two_pi {ρ : ℝ} (hρ : 0 < ρ) :
    circleMap 0 ρ '' Ioc 0 (2 * Real.pi) = Metric.sphere (0 : ℂ) ρ := by
  ext w
  simp only [mem_image, mem_Ioc, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨θ, _, h⟩ ↦ h ▸ by simp [norm_circleMap_zero, abs_of_pos hρ], fun hw ↦ ?_⟩
  have hrep : circleMap 0 ρ w.arg = w := by
    simpa [circleMap, hw] using Complex.norm_mul_exp_arg_mul_I w
  have harg := Complex.arg_mem_Ioc w
  by_cases hpos : 0 < w.arg
  · exact ⟨w.arg, ⟨hpos, harg.2.trans (by linarith [Real.pi_pos])⟩, hrep⟩
  · exact ⟨w.arg + 2 * Real.pi, ⟨by linarith [harg.1], by linarith⟩,
      by simpa [periodic_circleMap 0 ρ w.arg] using hrep⟩

private lemma injOn_circleMap_Ioc_two_pi {ρ : ℝ} (hρ : 0 < ρ) :
    InjOn (circleMap 0 ρ) (Ioc 0 (2 * Real.pi)) := by
  rw [← uIoc_of_le Real.two_pi_pos.le]
  exact injOn_circleMap_of_abs_sub_le hρ.ne'
    (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])

private lemma rpow_inv_natCast_pow_eq {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (ε ^ ((1 : ℝ) / m)) ^ m = ε := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_cancel hm', Real.rpow_one]

private lemma rpow_inv_natCast_sub_one_mul {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (ε ^ ((1 : ℝ) / m)) ^ (m - 1) * ε ^ ((1 : ℝ) / m) = ε := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  calc (ε ^ ((1 : ℝ) / m)) ^ (m - 1) * ε ^ ((1 : ℝ) / m)
      = (ε ^ ((1 : ℝ) / m)) ^ (m - 1 + 1) := by rw [pow_succ]
    _ = (ε ^ ((1 : ℝ) / m)) ^ m := by rw [hm_eq]
    _ = ε := rpow_inv_natCast_pow_eq hε hm

private lemma rpow_inv_natCast_lt {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) {m : ℕ} (hm : 0 < m)
    (hε_lt : ε < r₀ ^ m) : ε ^ ((1 : ℝ) / m) < r₀ :=
  lt_of_pow_lt_pow_left₀ m hr₀.le (by simpa only [rpow_inv_natCast_pow_eq hε hm] using hε_lt)

private lemma rpow_inv_natCast_tendsto_nhdsGT {m : ℕ} (hm : 0 < m) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / m)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hcont : Continuous (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / m)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  have htend0 : Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / m)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : ((1 : ℝ) / m) ≠ 0)] using
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact Real.rpow_pos_of_pos hε _

private lemma norm_pow_eq_iff {w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ} (hm : 0 < m) :
    ‖w ^ m‖ = ρ ^ m ↔ ‖w‖ = ρ := by
  rw [norm_pow]
  exact ⟨fun h ↦ (pow_left_inj₀ (norm_nonneg w) hρ hm.ne').mp h, fun h ↦ by rw [h]⟩

private lemma norm_pow_lt_iff {w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {m : ℕ} (hm : 0 < m) :
    ‖w ^ m‖ < ρ ^ m ↔ ‖w‖ < ρ := by
  rw [norm_pow]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ m hρ h, fun h ↦ pow_lt_pow_left₀ h (norm_nonneg w) hm.ne'⟩

private lemma measurableSet_norm_eq_of_isOpen {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (ε : ℝ) : MeasurableSet {z ∈ V | ‖f z‖ = ε} := by
  have hlt : IsOpen {z ∈ V | ‖f z‖ < ε} := hf.norm.isOpen_inter_preimage hV isOpen_Iio
  have hgt : IsOpen {z ∈ V | ε < ‖f z‖} := hf.norm.isOpen_inter_preimage hV isOpen_Ioi
  have heq : {z ∈ V | ‖f z‖ = ε} = (V \ {z ∈ V | ‖f z‖ < ε}) \ {z ∈ V | ε < ‖f z‖} := by
    ext z; simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
    exact ⟨fun ⟨hzV, hfz⟩ ↦ ⟨⟨hzV, fun _ ↦ hfz.ge⟩, fun _ ↦ hfz.le⟩,
      fun ⟨⟨hzV, h1⟩, h2⟩ ↦ ⟨hzV, le_antisymm (h2 hzV) (h1 hzV)⟩⟩
  rw [heq]; exact (hV.measurableSet.diff hlt.measurableSet).diff hgt.measurableSet

private lemma measurableSet_norm_lt_of_isOpen {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (ε : ℝ) : MeasurableSet {z ∈ V | ‖f z‖ < ε} :=
  (hf.norm.isOpen_inter_preimage hV isOpen_Iio).measurableSet

private lemma preimage_pow_inter {f : ℂ → ℂ} {e : OpenPartialHomeomorph ℂ ℂ}
    {m : ℕ} (hm : 0 < m) (hpow : ∀ z ∈ e.source, f z = e z ^ m) {V : Set ℂ} (hVe : V ⊆ e.source)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ_pow : ρ ^ m = ε) :
    e.symm '' ((e '' V) ∩ Metric.sphere 0 ρ) = {z ∈ V | ‖f z‖ = ε} ∧
      e.symm '' ((e '' V) ∩ Metric.ball 0 ρ) = {z ∈ V | ‖f z‖ < ε} := by
  constructor
  · ext z; simp only [mem_image, mem_inter_iff, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
    refine ⟨?_, fun ⟨hz, hfz⟩ ↦ ⟨e z, ⟨⟨z, hz, rfl⟩,
      (norm_pow_eq_iff hρ0.le hm).mp (by rw [← hpow z (hVe hz), hfz, hρ_pow])⟩,
      e.left_inv (hVe hz)⟩⟩
    rintro ⟨w, ⟨⟨z', hz', rfl⟩, hw⟩, rfl⟩
    rw [e.left_inv (hVe hz')]; exact ⟨hz', by rw [hpow z' (hVe hz'), norm_pow, hw, hρ_pow]⟩
  · ext z; simp only [mem_image, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    refine ⟨?_, fun ⟨hz, hfz⟩ ↦ ⟨e z, ⟨⟨z, hz, rfl⟩,
      (norm_pow_lt_iff hρ0.le hm).mp (by rwa [← hpow z (hVe hz), hρ_pow])⟩,
      e.left_inv (hVe hz)⟩⟩
    rintro ⟨w, ⟨⟨z', hz', rfl⟩, hw⟩, rfl⟩
    rw [e.left_inv (hVe hz'), hpow z' (hVe hz'), ← hρ_pow]
    exact ⟨hz', (norm_pow_lt_iff hρ0.le hm).mpr hw⟩

private lemma integral_Ioo_boundary_weight {m : ℕ} (hm : 0 < m) {ρ ε : ℝ} (hρ0 : 0 < ρ)
    (hρ_pow : ρ ^ m = ε) (a : ℝ) :
    ∫ t in Ioo 0 ρ, (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (a * t) = (a * (m : ℝ) / 2) * ε ^ 2 := by
  have hcongr : ∫ t in Ioo 0 ρ, (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (a * t) =
      ∫ t in Ioo 0 ρ, (a * (m : ℝ) ^ 2) * t ^ (2 * m - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [← (by omega : 2 * (m - 1) + 1 = 2 * m - 1), pow_succ]; ring
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hρ0.le,
    intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
  have hexp : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
    exact_mod_cast (by omega : 2 * m - 1 + 1 = 2 * m)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [(by omega : 2 * m - 1 + 1 = 2 * m), hexp,
    (by rw [mul_comm 2 m, pow_mul, hρ_pow] : ρ ^ (2 * m) = ε ^ 2)]
  field_simp [hm_ne]

private lemma deriv_pullback_mul {f : ℂ → ℂ} {e : OpenPartialHomeomorph ℂ ℂ}
    {r₀ : ℝ} {m : ℕ} (htgt : e.target = Metric.ball 0 r₀)
    (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    {w : ℂ} (hw : w ∈ Metric.ball 0 r₀) :
    deriv f (e.symm w) * deriv e.symm w = (m : ℂ) * w ^ (m - 1) := by
  have hw_tgt : w ∈ e.target := htgt.symm ▸ hw
  have hf_comp : (fun y ↦ f (e.symm y)) =ᶠ[𝓝 w] fun y ↦ y ^ m := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    have hy_tgt : y ∈ e.target := htgt.symm ▸ hy
    rw [hpow (e.symm y) (e.map_target hy_tgt), e.right_inv hy_tgt]
  have hdf : HasDerivAt f (deriv f (e.symm w)) (e.symm w) :=
    (hfU (e.symm w) (e.map_target hw_tgt)).hasDerivAt
  have hde : HasDerivAt e.symm (deriv e.symm w) w := (he_symm w hw).differentiableAt.hasDerivAt
  exact ((hdf.comp w hde).congr_of_eventuallyEq hf_comp.symm).unique (hasDerivAt_pow m w)

private lemma integrableOn_norm_deriv_on_sphere_pullback {f : ℂ → ℂ}
    {e : OpenPartialHomeomorph ℂ ℂ} {r₀ c₁ c₂ : ℝ} {m : ℕ} (hc₁ : 0 < c₁)
    (htgt : e.target = Metric.ball 0 r₀) (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    (hds_bd : ∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂)
    {ρ : ℝ} (hρ0 : 0 < ρ) {S : Set ℂ}
    (hS_sub : S ⊆ {z ∈ e.source | ‖f z‖ = ρ ^ m})
    (hS_meas : MeasurableSet S) (hm : 0 < m) (hL_fin : μH[1] S ≠ ⊤) :
    IntegrableOn (fun z ↦ ‖deriv f z‖) S μH[1] := by
  have hbd : ∀ᵐ z ∂μH[1].restrict S, ‖‖deriv f z‖‖ ≤ ((m : ℝ) * ρ ^ (m - 1)) / c₁ := by
    refine ae_restrict_of_forall_mem hS_meas fun z hz ↦ ?_
    have hz_src : z ∈ e.source := (hS_sub hz).1
    have hw_ball : e z ∈ Metric.ball 0 r₀ := htgt ▸ e.map_source hz_src
    have hderiv_eq : deriv f z * deriv e.symm (e z) = (m : ℂ) * (e z) ^ (m - 1) := by
      simpa only [e.left_inv hz_src] using deriv_pullback_mul htgt he_symm hpow hfU hw_ball
    have hnorm_ez : ‖e z‖ = ρ :=
      (norm_pow_eq_iff hρ0.le hm).mp (by simpa only [← hpow z hz_src] using (hS_sub hz).2)
    have hprod : ‖deriv f z‖ * ‖deriv e.symm (e z)‖ = (m : ℝ) * ρ ^ (m - 1) := by
      rw [← norm_mul, hderiv_eq, norm_mul, Complex.norm_natCast, norm_pow, hnorm_ez]
    have hc₁_le : c₁ ≤ ‖deriv e.symm (e z)‖ := (hds_bd (e z) hw_ball).1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖deriv f z‖ = (‖deriv f z‖ * ‖deriv e.symm (e z)‖) / ‖deriv e.symm (e z)‖ := by
          have hne : ‖deriv e.symm (e z)‖ ≠ 0 := (hc₁.trans_le hc₁_le).ne'
          field_simp [hne]
      _ = ((m : ℝ) * ρ ^ (m - 1)) / ‖deriv e.symm (e z)‖ := by rw [hprod]
      _ ≤ ((m : ℝ) * ρ ^ (m - 1)) / c₁ := by gcongr
  exact MeasureTheory.Measure.integrableOn_of_bounded hL_fin
    (measurable_deriv f).norm.aestronglyMeasurable hbd

private lemma hasDerivAt_circlePullback {e : OpenPartialHomeomorph ℂ ℂ} {r₀ ρ : ℝ}
    (htgt : e.target = Metric.ball 0 r₀) (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hds : ∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < r₀) :
    let γ : ℝ → ℂ := fun θ ↦ e.symm (circleMap 0 ρ θ)
    (∀ θ : ℝ, DifferentiableAt ℝ γ θ ∧
      deriv γ θ = deriv e.symm (circleMap 0 ρ θ) * (circleMap 0 ρ θ * I) ∧ deriv γ θ ≠ 0) ∧
      InjOn γ (Ioc 0 (2 * Real.pi)) := by
  intro γ
  refine ⟨fun θ ↦ ?_, ?_⟩
  · have hmem : circleMap 0 ρ θ ∈ Metric.ball 0 r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
    have hcomp : HasDerivAt γ (deriv e.symm (circleMap 0 ρ θ) * (circleMap 0 ρ θ * I)) θ := by
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
        (he_symm _ hmem).differentiableAt.hasDerivAt.scomp θ (hasDerivAt_circleMap 0 ρ θ)
    exact ⟨hcomp.differentiableAt, hcomp.deriv, hcomp.deriv ▸
      mul_ne_zero (hds _ hmem) (mul_ne_zero (circleMap_ne_center hρ0.ne') Complex.I_ne_zero)⟩
  · refine (e.symm.injOn.mono fun w hw ↦ ?_).comp (injOn_circleMap_Ioc_two_pi hρ0) fun θ _ ↦
      circleMap_mem_sphere 0 hρ0.le θ
    rw [e.symm_source, htgt, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw ▸ hρ1

private lemma norm_deriv_mul_circlePullback {f : ℂ → ℂ} {e : OpenPartialHomeomorph ℂ ℂ}
    {r₀ ρ : ℝ} {m : ℕ} (hm : 0 < m) (htgt : e.target = Metric.ball 0 r₀)
    (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    (hds : ∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0) (hρ0 : 0 < ρ) (hρ1 : ρ < r₀) (θ : ℝ) :
    let γ : ℝ → ℂ := fun θ ↦ e.symm (circleMap 0 ρ θ)
    ‖deriv γ θ‖ * ‖deriv f (γ θ)‖ = (m : ℝ) * ρ ^ m := by
  intro γ
  have hmem : circleMap 0 ρ θ ∈ Metric.ball 0 r₀ := by
    rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
  obtain ⟨hγ_d, _⟩ := hasDerivAt_circlePullback htgt he_symm hds hρ0 hρ1
  have hmul := deriv_pullback_mul htgt he_symm hpow hfU hmem
  have hpow_m : ρ ^ (m - 1) * ρ = ρ ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm]; rw [pow_succ]
  calc ‖deriv γ θ‖ * ‖deriv f (γ θ)‖
      = (‖deriv e.symm (circleMap 0 ρ θ)‖ * (‖circleMap 0 ρ θ‖ * ‖I‖)) *
          ‖deriv f (e.symm (circleMap 0 ρ θ))‖ := by rw [(hγ_d θ).2.1, norm_mul, norm_mul]
    _ = ‖deriv f (e.symm (circleMap 0 ρ θ)) * deriv e.symm (circleMap 0 ρ θ)‖ * ρ := by
        rw [norm_mul, norm_circleMap_zero, abs_of_pos hρ0, Complex.norm_I, mul_one]; ring
    _ = (m : ℝ) * ρ ^ (m - 1) * ρ := by
        rw [hmul, norm_mul, Complex.norm_natCast, norm_pow, norm_circleMap_zero, abs_of_pos hρ0]
    _ = (m : ℝ) * ρ ^ m := by rw [mul_assoc, hpow_m]

private lemma hausdorffMeasure_sphere_inter_slice {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    let Eρ : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 ρ θ ∈ Ω}
    MeasurableSet Eρ ∧ circleMap 0 ρ '' Eρ = Ω ∩ Metric.sphere 0 ρ ∧
      μH[1] (Ω ∩ Metric.sphere 0 ρ) = ENNReal.ofReal ρ * volume Eρ ∧
      μH[1] (Ω ∩ Metric.sphere 0 ρ) ≠ ⊤ := by
  intro Eρ
  have hE : MeasurableSet Eρ :=
    measurableSet_Ioc.inter (hΩ_open.measurableSet.preimage (continuous_circleMap 0 ρ).measurable)
  have himg : circleMap 0 ρ '' Eρ = Ω ∩ Metric.sphere 0 ρ := by
    ext w
    refine ⟨fun ⟨θ, ⟨_, hwΩ⟩, h⟩ ↦ h ▸ ⟨hwΩ, circleMap_mem_sphere 0 hρ0.le θ⟩,
      fun ⟨hwΩ, hw_sph⟩ ↦ ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := (image_circleMap_Ioc_two_pi hρ0).symm ▸ hw_sph
    exact ⟨θ, ⟨hθ, hwΩ⟩, rfl⟩
  have hmeas : μH[1] (Ω ∩ Metric.sphere 0 ρ) = ENNReal.ofReal ρ * volume Eρ := by
    rw [← himg, hausdorffMeasure_one_image_eq_lintegral hE
      (fun θ _ ↦ (hasDerivAt_circleMap 0 ρ θ).differentiableAt)
      (fun θ _ ↦ (hasDerivAt_circleMap 0 ρ θ).deriv ▸
        mul_ne_zero (circleMap_ne_center hρ0.ne') Complex.I_ne_zero)
      ((injOn_circleMap_Ioc_two_pi hρ0).mono fun _ h ↦ h.1)]
    have hdn : ∀ θ ∈ Eρ, ‖deriv (circleMap 0 ρ) θ‖ₑ = ENNReal.ofReal ρ := fun θ _ ↦ by
      rw [(hasDerivAt_circleMap 0 ρ θ).deriv, ← ofReal_norm, norm_mul, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hρ0]
    rw [setLIntegral_congr_fun hE hdn, setLIntegral_const]
  refine ⟨hE, himg, hmeas, ?_⟩
  rw [hmeas]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (((measure_mono (fun _ h ↦ h.1 : Eρ ⊆ Ioc 0 (2 * Real.pi))).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)

private lemma local_pow_piece {f : ℂ → ℂ} {m : ℕ} (hm : 0 < m)
    {r₀ c₁ c₂ : ℝ} (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {e : OpenPartialHomeomorph ℂ ℂ} (htgt : e.target = Metric.ball 0 r₀)
    (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    (hds : ∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0)
    (hds_bd : ∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂)
    {V : Set ℂ} (hVo : IsOpen V) (hVe : V ⊆ e.source) :
    let Ω : Set ℂ := e '' V
    ∀ ε ∈ Ioo 0 (r₀ ^ m),
      let ρ : ℝ := ε ^ ((1 : ℝ) / m)
      MeasurableSet {z ∈ V | ‖f z‖ = ε} ∧ MeasurableSet {z ∈ V | ‖f z‖ < ε} ∧
      μH[1] {z ∈ V | ‖f z‖ = ε} ≤ ENNReal.ofReal c₂ * μH[1] (Ω ∩ Metric.sphere 0 ρ) ∧
      μH[1] {z ∈ V | ‖f z‖ = ε} ≠ ⊤ ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖) {z ∈ V | ‖f z‖ = ε} μH[1] ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) {z ∈ V | ‖f z‖ < ε} ∧
      volume {z ∈ V | ‖f z‖ < ε} ≤ ENNReal.ofReal (c₂ ^ 2) * volume (Ω ∩ Metric.ball 0 ρ) ∧
      ∫ z in {z ∈ V | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1] =
        (m : ℝ) * ρ ^ (m - 1) * (μH[1]).real (Ω ∩ Metric.sphere 0 ρ) ∧
      ∫ z in {z ∈ V | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2 =
        ∫ t in Ioo 0 ρ, (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (μH[1]).real (Ω ∩ Metric.sphere 0 t) := by
  intro Ω ε hε ρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε.1 _
  have hρ1 : ρ < r₀ := rpow_inv_natCast_lt hε.1 hr₀ hm hε.2
  have hρ_pow : ρ ^ m = ε := rpow_inv_natCast_pow_eq hε.1 hm
  have hΩ_open : IsOpen Ω := e.isOpen_image_of_subset_source hVo hVe
  have hcont_f : ContinuousOn f V := fun z hz ↦ (hfU z (hVe hz)).continuousAt.continuousWithinAt
  have hmeas_L := measurableSet_norm_eq_of_isOpen hVo hcont_f ε
  have hmeas_S := measurableSet_norm_lt_of_isOpen hVo hcont_f ε
  obtain ⟨hsph_eq, hball_eq⟩ := preimage_pow_inter hm hpow hVe hρ0 hρ_pow
  obtain ⟨hE_meas, himg_E, hΩ_sph_eq, hΩ_sph_fin⟩ :=
    hausdorffMeasure_sphere_inter_slice hΩ_open hρ0
  let Eρ : Set ℝ := {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 ρ θ ∈ Ω}
  let γ : ℝ → ℂ := fun θ ↦ e.symm (circleMap 0 ρ θ)
  obtain ⟨hγ_d, hγ_inj⟩ := hasDerivAt_circlePullback htgt he_symm hds hρ0 hρ1
  have himg_γ : γ '' Eρ = {z ∈ V | ‖f z‖ = ε} := by
    change (e.symm ∘ circleMap 0 ρ) '' Eρ = _; rw [Set.image_comp, himg_E, hsph_eq]
  have hmeas_eq : μH[1] {z ∈ V | ‖f z‖ = ε} = ∫⁻ θ in Eρ, ‖deriv γ θ‖ₑ :=
    himg_γ ▸ hausdorffMeasure_one_image_eq_lintegral hE_meas
      (fun θ _ ↦ (hγ_d θ).1) (fun θ _ ↦ (hγ_d θ).2.2) (hγ_inj.mono fun _ h ↦ h.1)
  have hle_enn : μH[1] {z ∈ V | ‖f z‖ = ε} ≤ ENNReal.ofReal c₂ * μH[1] (Ω ∩ Metric.sphere 0 ρ) := by
    rw [hmeas_eq, hΩ_sph_eq, ← mul_assoc, ← ENNReal.ofReal_mul hc₂.le,
      ← setLIntegral_const (μ := volume)]
    refine setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun θ _ ↦ ?_)
    have hmem : circleMap 0 ρ θ ∈ Metric.ball 0 r₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [(hγ_d θ).2.1, norm_mul, norm_mul, norm_circleMap_zero, abs_of_pos hρ0,
      Complex.norm_I, mul_one]
    exact mul_le_mul_of_nonneg_right (hds_bd _ hmem).2 hρ0.le
  have hfin : μH[1] {z ∈ V | ‖f z‖ = ε} ≠ ⊤ :=
    (hle_enn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_sph_fin.lt_top)).ne
  have hint_L : IntegrableOn (fun z ↦ ‖deriv f z‖) {z ∈ V | ‖f z‖ = ε} μH[1] :=
    integrableOn_norm_deriv_on_sphere_pullback hc₁ htgt he_symm hpow hfU hds_bd hρ0
      (fun _ hz ↦ ⟨hVe hz.1, by simpa only [hρ_pow] using hz.2⟩) hmeas_L hm hfin
  have hΩ_ball_meas : MeasurableSet (Ω ∩ Metric.ball 0 ρ) :=
    hΩ_open.measurableSet.inter measurableSet_ball
  have hdiff_set : ∀ w ∈ Ω ∩ Metric.ball (0 : ℂ) ρ, DifferentiableAt ℂ e.symm w := fun w hw ↦
    (he_symm w (Metric.ball_subset_ball hρ1.le hw.2)).differentiableAt
  have hinj_set : InjOn e.symm (Ω ∩ Metric.ball 0 ρ) := e.symm.injOn.mono fun w hw ↦ by
    rw [e.symm_source, htgt]; exact Metric.ball_subset_ball hρ1.le hw.2
  have hpull_sq : ∀ w ∈ Ω ∩ Metric.ball (0 : ℂ) ρ,
      ‖deriv e.symm w‖ ^ 2 • ‖deriv f (e.symm w)‖ ^ 2 = (m : ℝ) ^ 2 * ‖w‖ ^ (2 * (m - 1)) := by
    intro w hw
    have hmul := deriv_pullback_mul htgt he_symm hpow hfU (Metric.ball_subset_ball hρ1.le hw.2)
    rw [smul_eq_mul, mul_comm, ← mul_pow, ← norm_mul, hmul, norm_mul, Complex.norm_natCast,
      norm_pow, mul_pow, ← pow_mul, mul_comm (m - 1) 2]
  let g : ℂ → ℝ := fun w ↦ (m : ℝ) ^ 2 * ‖w‖ ^ (2 * (m - 1))
  have hg_ball : IntegrableOn g (Metric.ball 0 ρ) :=
    ((continuous_const.mul (continuous_norm.pow _)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) ρ)).mono_set ball_subset_closedBall
  have hint_S : IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) {z ∈ V | ‖f z‖ < ε} := by
    rw [← hball_eq, TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hdiff_set
      hΩ_ball_meas hinj_set]
    exact (hg_ball.mono_set inter_subset_right).congr_fun
      (fun w hw ↦ (hpull_sq w hw).symm) hΩ_ball_meas
  have hvol_le : volume {z ∈ V | ‖f z‖ < ε} ≤
      ENNReal.ofReal (c₂ ^ 2) * volume (Ω ∩ Metric.ball 0 ρ) := by
    rw [← hball_eq, TauCeti.volume_image_eq_lintegral_enorm_deriv_sq hdiff_set
      hΩ_ball_meas.nullMeasurableSet hinj_set]
    calc ∫⁻ w in Ω ∩ Metric.ball 0 ρ, ‖deriv e.symm w‖ₑ ^ 2
        ≤ ∫⁻ _ in Ω ∩ Metric.ball 0 ρ, ENNReal.ofReal (c₂ ^ 2) := by
          refine setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun w hw ↦ ?_)
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
            (hds_bd w (Metric.ball_subset_ball hρ1.le hw.2)).2 2)
      _ = ENNReal.ofReal (c₂ ^ 2) * volume (Ω ∩ Metric.ball 0 ρ) := setLIntegral_const _ _
  have hL_int : ∫ z in {z ∈ V | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1] =
      (m : ℝ) * ρ ^ (m - 1) * (μH[1]).real (Ω ∩ Metric.sphere 0 ρ) := by
    rw [← himg_γ, setIntegral_hausdorffMeasure_one_image hE_meas
      (fun θ _ ↦ (hγ_d θ).1) (fun θ _ ↦ (hγ_d θ).2.2) (hγ_inj.mono fun _ h ↦ h.1)]
    have hcongr : ∫ θ in Eρ, ‖deriv γ θ‖ • ‖deriv f (γ θ)‖ = ∫ _ in Eρ, (m : ℝ) * ε :=
      setIntegral_congr_fun hE_meas fun θ _ ↦ by
        rw [smul_eq_mul, norm_deriv_mul_circlePullback hm htgt he_symm hpow hfU hds hρ0 hρ1 θ,
          hρ_pow]
    have hreal_sph : (μH[1]).real (Ω ∩ Metric.sphere 0 ρ) = ρ * volume.real Eρ := by
      rw [measureReal_def, hΩ_sph_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0.le,
        measureReal_def]
    rw [hcongr, setIntegral_const, smul_eq_mul, hreal_sph, ← rpow_inv_natCast_sub_one_mul hε.1 hm]
    ring
  have hS_int : ∫ z in {z ∈ V | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2 =
      ∫ t in Ioo 0 ρ, (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (μH[1]).real (Ω ∩ Metric.sphere 0 t) := by
    rw [← hball_eq, TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hdiff_set
      hΩ_ball_meas hinj_set, setIntegral_congr_fun hΩ_ball_meas hpull_sq,
      inter_comm Ω (Metric.ball 0 ρ), ← setIntegral_indicator hΩ_open.measurableSet,
      TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : ℂ) ρ
        (hg_ball.indicator hΩ_open.measurableSet)]
    simp only [Complex.finrank_real_complex, Nat.add_one_sub_one,
      Measure.euclideanHausdorffMeasure_one]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hsph_eq' : ∫ w in Metric.sphere (0 : ℂ) t, Ω.indicator g w ∂μH[1] =
        ∫ w in Metric.sphere (0 : ℂ) t,
          Ω.indicator (fun _ ↦ (m : ℝ) ^ 2 * t ^ (2 * (m - 1))) w ∂μH[1] := by
      refine setIntegral_congr_fun isClosed_sphere.measurableSet fun w hw ↦ ?_
      have hnw : ‖w‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, g, hnw]
    rw [hsph_eq', setIntegral_indicator hΩ_open.measurableSet, setIntegral_const, smul_eq_mul,
      inter_comm Ω (Metric.sphere 0 t), mul_comm]
  exact ⟨hmeas_L, hmeas_S, hle_enn, hfin, hint_L, hint_S, hvol_le, hL_int, hS_int⟩

private lemma hausdorffMeasureReal_sphere {t : ℝ} (ht : 0 < t) :
    (μH[1]).real (Metric.sphere (0 : ℂ) t) = 2 * Real.pi * t := by
  have h := (hausdorffMeasure_sphere_inter_slice isOpen_univ ht).2.2.1
  rw [univ_inter, (by ext; simp :
    {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | circleMap 0 t θ ∈ (univ : Set ℂ)} =
      Ioc 0 (2 * Real.pi))] at h
  rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  ring

private lemma integrableOn_Ioo_halfDomain_slice {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    {ℓ : ℕ} {ρ : ℝ} :
    IntegrableOn
      (fun t ↦ (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1)) * (μH[1]).real (Ω ∩ Metric.sphere 0 t))
      (Ioo 0 ρ) := by
  let g : ℂ → ℝ := fun w ↦ (ℓ : ℝ) ^ 2 * ‖w‖ ^ (2 * (ℓ - 1))
  have hg_ball : IntegrableOn g (Metric.ball 0 ρ) :=
    ((continuous_const.mul (continuous_norm.pow _)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) ρ)).mono_set ball_subset_closedBall
  have hF_int : Integrable ((Metric.ball (0 : ℂ) ρ).indicator (Ω.indicator g)) :=
    (integrable_indicator_iff measurableSet_ball).2 (hg_ball.indicator hΩ_open.measurableSet)
  have hsph := (TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : ℂ) hF_int).mono_set
    (Ioo_subset_Ioi_self : Ioo 0 ρ ⊆ Ioi 0)
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one,
    Measure.euclideanHausdorffMeasure_one] at hsph
  refine hsph.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have hcongr_t :
      ∫ w in Metric.sphere (0 : ℂ) t, (Metric.ball (0 : ℂ) ρ).indicator (Ω.indicator g) w ∂μH[1] =
        ∫ w in Metric.sphere (0 : ℂ) t,
          Ω.indicator (fun _ ↦ (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1))) w ∂μH[1] := by
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun w hw ↦ ?_
    have hwb : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hw
      exact hw ▸ ht.2
    have hnw : ‖w‖ = t := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    simp only [indicator_of_mem hwb]; by_cases hwΩ : w ∈ Ω <;> simp [hwΩ, g, hnw]
  dsimp only
  rw [hcongr_t, setIntegral_indicator hΩ_open.measurableSet, setIntegral_const, smul_eq_mul,
    inter_comm Ω (Metric.sphere 0 t), mul_comm]

private lemma interior_zero_piece {f : ℂ → ℂ} {m : ℕ}
    (hm : 0 < m) {r₀ c₁ c₂ : ℝ} (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {e : OpenPartialHomeomorph ℂ ℂ} (htgt : e.target = Metric.ball 0 r₀)
    (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    (hds : ∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0)
    (hds_bd : ∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂) :
    ∀ ε ∈ Ioo 0 (r₀ ^ m),
      MeasurableSet {z ∈ e.source | ‖f z‖ = ε} ∧ MeasurableSet {z ∈ e.source | ‖f z‖ < ε} ∧
      μH[1] {z ∈ e.source | ‖f z‖ = ε} ≠ ⊤ ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖) {z ∈ e.source | ‖f z‖ = ε} μH[1] ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) {z ∈ e.source | ‖f z‖ < ε} ∧
      ∫ z in {z ∈ e.source | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1] = 2 * Real.pi * (m : ℝ) * ε ∧
      ∫ z in {z ∈ e.source | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2 = Real.pi * (m : ℝ) * ε ^ 2 ∧
      (μH[1]).real {z ∈ e.source | ‖f z‖ = ε} ≤ (2 * Real.pi * c₂) * ε ^ ((1 : ℝ) / m) ∧
      volume.real {z ∈ e.source | ‖f z‖ < ε} ≤ (Real.pi * c₂ ^ 2) * ε ^ ((2 : ℝ) / m) := by
  intro ε hε
  let ρ : ℝ := ε ^ ((1 : ℝ) / m)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε.1 _
  have hρ1 : ρ < r₀ := rpow_inv_natCast_lt hε.1 hr₀ hm hε.2
  have himg_e : e '' e.source = Metric.ball 0 r₀ := by rw [e.image_source_eq_target, htgt]
  obtain ⟨hmL, hmS, hle, hfin, hiL, hiS, hvol, hL, hS⟩ :=
    local_pow_piece hm hr₀ hc₁ hc₂ htgt he_symm hpow hfU hds hds_bd e.open_source subset_rfl ε hε
  rw [himg_e, inter_eq_self_of_subset_right (sphere_subset_ball hρ1)] at hle hL
  rw [himg_e, inter_eq_self_of_subset_right (Metric.ball_subset_ball hρ1.le)] at hvol
  refine ⟨hmL, hmS, hfin, hiL, hiS, ?_, ?_, ?_, ?_⟩
  · have hpow' : (ε ^ ((1 : ℝ) / m)) ^ (m - 1) * ρ = ε := rpow_inv_natCast_sub_one_mul hε.1 hm
    rw [hL, hausdorffMeasureReal_sphere hρ0,
      show (m : ℝ) * (ε ^ ((1 : ℝ) / m)) ^ (m - 1) * (2 * Real.pi * ρ) =
        2 * Real.pi * (m : ℝ) * ((ε ^ ((1 : ℝ) / m)) ^ (m - 1) * ρ) by ring, hpow']
  · have hcongr :
        ∫ t in Ioo 0 ρ,
          (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (μH[1]).real (e '' e.source ∩ sphere 0 t) =
          ∫ t in Ioo 0 ρ, (m : ℝ) ^ 2 * t ^ (2 * (m - 1)) * (2 * Real.pi * t) :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [himg_e, inter_eq_self_of_subset_right (sphere_subset_ball (ht.2.trans hρ1)),
          hausdorffMeasureReal_sphere ht.1]
    rw [hS, hcongr,
      integral_Ioo_boundary_weight hm hρ0 (rpow_inv_natCast_pow_eq hε.1 hm) (2 * Real.pi)]; ring
  · have hsph_fin : μH[1] (Metric.sphere (0 : ℂ) ρ) ≠ ⊤ := by
      have h1 := (hausdorffMeasure_sphere_inter_slice isOpen_univ hρ0).2.2.2; rwa [univ_inter] at h1
    rw [measureReal_def]
    calc (μH[1] {z ∈ e.source | ‖f z‖ = ε}).toReal
        ≤ (ENNReal.ofReal c₂ * μH[1] (Metric.sphere (0 : ℂ) ρ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsph_fin) hle
      _ = c₂ * (μH[1] (Metric.sphere (0 : ℂ) ρ)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₂.le]
      _ = (2 * Real.pi * c₂) * ε ^ ((1 : ℝ) / m) := by
          rw [← measureReal_def, hausdorffMeasureReal_sphere hρ0]; ring
  · have hball_fin : volume (Metric.ball (0 : ℂ) ρ) ≠ ⊤ := by
      rw [Complex.volume_ball (0 : ℂ) ρ]; finiteness
    have hρ_sq : ρ ^ 2 = ε ^ ((2 : ℝ) / m) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hε.1.le, Nat.cast_ofNat]; congr 1; ring
    rw [measureReal_def]
    calc (volume {z ∈ e.source | ‖f z‖ < ε}).toReal
        ≤ (ENNReal.ofReal (c₂ ^ 2) * volume (Metric.ball (0 : ℂ) ρ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_fin) hvol
      _ = c₂ ^ 2 * (volume (Metric.ball (0 : ℂ) ρ)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c₂)]
      _ = (Real.pi * c₂ ^ 2) * ε ^ ((2 : ℝ) / m) := by
          rw [Complex.volume_ball (0 : ℂ) ρ, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hρ0.le, ENNReal.coe_toReal, NNReal.coe_real_pi, hρ_sq]
          ring

private lemma boundary_zero_piece {f : ℂ → ℂ} {q : ℂ} {ℓ : ℕ}
    (hq_norm : ‖q‖ = 1) (hℓ : 0 < ℓ) {r₀ c₁ c₂ : ℝ} (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {e : OpenPartialHomeomorph ℂ ℂ} (htgt : e.target = Metric.ball 0 r₀)
    (hq_src : q ∈ e.source) (heq : e q = 0)
    (he : AnalyticOnNhd ℂ e e.source) (he_symm : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ ℓ) (hfU : ∀ z ∈ e.source, DifferentiableAt ℂ f z)
    (hds : ∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0)
    (hds_bd : ∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂) :
    (∀ ε ∈ Ioo 0 (r₀ ^ ℓ),
      MeasurableSet {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε} ∧
      MeasurableSet {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε} ∧
      μH[1] {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε} ≠ ⊤ ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖) {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε} μH[1] ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε}) ∧
    (fun ε : ℝ ↦
        (∫ z in {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1]) -
          Real.pi * (ℓ : ℝ) * ε) =o[𝓝[>] 0] id ∧
    (fun ε : ℝ ↦
        (∫ z in {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2) -
          (Real.pi / 2) * (ℓ : ℝ) * ε ^ 2) =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
    (∃ δ₀ > 0, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ ε ∈ Ioo 0 δ₀,
      (μH[1]).real {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε} ≤ C * ε ^ ((1 : ℝ) / ℓ) ∧
      volume.real {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε} ≤ C' * ε ^ ((2 : ℝ) / ℓ)) := by
  let Ω : Set ℂ := e '' (e.source ∩ Metric.ball (0 : ℂ) 1)
  have hΩ_open : IsOpen Ω :=
    e.isOpen_image_of_subset_source (e.open_source.inter Metric.isOpen_ball) inter_subset_left
  have hΩ : HasC1BoundaryAtZero Ω :=
    hasC1BoundaryAtZero_of_openPartialHomeomorph_sphere hr₀ htgt hq_src heq hq_norm he he_symm
      (hds 0 (Metric.mem_ball_self hr₀))
  have hpiece := local_pow_piece (V := e.source ∩ Metric.ball (0 : ℂ) 1) hℓ hr₀ hc₁ hc₂ htgt
    he_symm hpow hfU hds hds_bd (e.open_source.inter Metric.isOpen_ball) inter_subset_left
  obtain ⟨hL_o, _⟩ := lemma_half_domain_asymptotics hΩ
  refine ⟨fun ε hε ↦ ⟨(hpiece ε hε).1, (hpiece ε hε).2.1, (hpiece ε hε).2.2.2.1,
    (hpiece ε hε).2.2.2.2.1, (hpiece ε hε).2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · let ρf : ℝ → ℝ := fun ε ↦ ε ^ ((1 : ℝ) / ℓ)
    have hmul := ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ (ρf ε) ^ (ℓ - 1))
      (𝓝[>] 0)).const_mul_left (ℓ : ℝ)).mul_isLittleO
        (hL_o.comp_tendsto (rpow_inv_natCast_tendsto_nhdsGT hℓ))
    refine hmul.congr' ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (pow_pos hr₀ ℓ)] with ε hε
      dsimp only [ρf, Function.comp_apply]
      rw [(hpiece ε hε).2.2.2.2.2.2.2.1]
      have hpow_l : (ε ^ ((1 : ℝ) / ℓ)) ^ (ℓ - 1) * (ε ^ ((1 : ℝ) / ℓ)) = ε :=
        rpow_inv_natCast_sub_one_mul hε.1 hℓ
      calc (ℓ : ℝ) * (ε ^ ((1 : ℝ) / ℓ)) ^ (ℓ - 1) *
              ((μH[1]).real (Ω ∩ Metric.sphere 0 (ε ^ ((1 : ℝ) / ℓ))) -
                Real.pi * (ε ^ ((1 : ℝ) / ℓ)))
          = (ℓ : ℝ) * (ε ^ ((1 : ℝ) / ℓ)) ^ (ℓ - 1) *
              (μH[1]).real (Ω ∩ Metric.sphere 0 (ε ^ ((1 : ℝ) / ℓ))) -
            (ℓ : ℝ) * ((ε ^ ((1 : ℝ) / ℓ)) ^ (ℓ - 1) * (ε ^ ((1 : ℝ) / ℓ))) * Real.pi := by ring
        _ = (ℓ : ℝ) * (ε ^ ((1 : ℝ) / ℓ)) ^ (ℓ - 1) *
              (μH[1]).real (Ω ∩ Metric.sphere 0 (ε ^ ((1 : ℝ) / ℓ))) -
            Real.pi * (ℓ : ℝ) * ε := by rw [hpow_l]; ring
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [ρf, Function.comp_apply, id_eq]
      exact rpow_inv_natCast_sub_one_mul hε hℓ
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < c / (ℓ : ℝ) := div_pos hc (Nat.cast_pos.mpr hℓ)
    obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp ((Asymptotics.isLittleO_iff.mp hL_o) hc')
    filter_upwards [Ioo_mem_nhdsGT (pow_pos (lt_min hr₀ hδ) ℓ)] with ε hε
    have hε_r₀ : ε < r₀ ^ ℓ := hε.2.trans_le (pow_le_pow_left₀ (by positivity) (min_le_left _ _) ℓ)
    let ρ : ℝ := ε ^ ((1 : ℝ) / ℓ)
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε.1 _
    have hρ_δ : ρ < δ :=
      (rpow_inv_natCast_lt hε.1 (lt_min hr₀ hδ) hℓ hε.2).trans_le (min_le_right _ _)
    have hρ_pow : ρ ^ ℓ = ε := rpow_inv_natCast_pow_eq hε.1 hℓ
    have hint_f1 := integrableOn_Ioo_halfDomain_slice hΩ_open (ℓ := ℓ) (ρ := ρ)
    have hint_f2 : IntegrableOn
        (fun t ↦ (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1)) * (Real.pi * t)) (Ioo 0 ρ) :=
      (((continuous_const.mul (continuous_id.pow _)).mul
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hint_ub : IntegrableOn
        (fun t ↦ (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1)) * ((c / (ℓ : ℝ)) * t)) (Ioo 0 ρ) :=
      (((continuous_const.mul (continuous_id.pow _)).mul
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    have hub_eq : ∫ t in Ioo 0 ρ, (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1)) * ((c / (ℓ : ℝ)) * t) =
        (c / 2) * ε ^ 2 := by
      rw [integral_Ioo_boundary_weight hℓ hρ0 hρ_pow (c / (ℓ : ℝ))]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      field_simp [hℓ_ne]
    have hdiff_int :
        (∫ z in {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2) -
          (Real.pi / 2) * (ℓ : ℝ) * ε ^ 2 =
          ∫ t in Ioo 0 ρ, (ℓ : ℝ) ^ 2 * t ^ (2 * (ℓ - 1)) *
            ((μH[1]).real (Ω ∩ Metric.sphere 0 t) - Real.pi * t) := by
      rw [(hpiece ε ⟨hε.1, hε_r₀⟩).2.2.2.2.2.2.2.2,
        show (Real.pi / 2) * (ℓ : ℝ) * ε ^ 2 = ((Real.pi * (ℓ : ℝ)) / 2) * ε ^ 2 by ring,
        ← integral_Ioo_boundary_weight hℓ hρ0 hρ_pow Real.pi, ← integral_sub hint_f1 hint_f2]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      ring
    have hnorm_le :
        ‖(∫ z in {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε}, ‖deriv f z‖ ^ 2) -
          (Real.pi / 2) * (ℓ : ℝ) * ε ^ 2‖ ≤ (c / 2) * ε ^ 2 := by
      rw [hdiff_int, ← hub_eq]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        ((hint_f1.sub hint_f2).congr_fun (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring)
          measurableSet_Ioo).norm hint_ub measurableSet_Ioo fun t ht ↦ ?_)
      have hbd := hδ_mem ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans hρ_δ, ht.1⟩
      change ‖(μH[1]).real (Ω ∩ Metric.sphere 0 t) - Real.pi * t‖ ≤ (c / (ℓ : ℝ)) * ‖id t‖ at hbd
      rw [id_eq, Real.norm_of_nonneg ht.1.le] at hbd
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (pow_nonneg ht.1.le _)]
      exact mul_le_mul_of_nonneg_left hbd (mul_nonneg (sq_nonneg _) (pow_nonneg ht.1.le _))
    rw [Real.norm_of_nonneg (sq_nonneg ε)]
    exact hnorm_le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε))
  · obtain ⟨δ₁, hδ₁, α, β, hα, hβ, h_ub⟩ := lemma_half_domain_upper_bounds hΩ
    refine ⟨(min r₀ δ₁) ^ ℓ, pow_pos (lt_min hr₀ hδ₁) ℓ, c₂ * α, c₂ ^ 2 * β,
      mul_pos hc₂ hα, mul_pos (pow_pos hc₂ 2) hβ, fun ε hε ↦ ?_⟩
    let ρ : ℝ := ε ^ ((1 : ℝ) / ℓ)
    have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε.1 _
    obtain ⟨hL_ub, hA_ub⟩ := h_ub ρ
      ⟨hρ0, (rpow_inv_natCast_lt hε.1 (lt_min hr₀ hδ₁) hℓ hε.2).trans_le (min_le_right _ _)⟩
    have hpc := hpiece ε ⟨hε.1,
      hε.2.trans_le (pow_le_pow_left₀ (by positivity) (min_le_left _ _) ℓ)⟩
    have hsph_fin := (hausdorffMeasure_sphere_inter_slice hΩ_open hρ0).2.2.2
    have hball_fin : volume (Ω ∩ Metric.ball 0 ρ) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (Complex.volume_ball 0 ρ ▸ by finiteness)).ne
    have hρ_sq : ρ ^ 2 = ε ^ ((2 : ℝ) / ℓ) := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hε.1.le, Nat.cast_ofNat]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [measureReal_def]
      calc (μH[1] {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ = ε}).toReal
          ≤ (ENNReal.ofReal c₂ * μH[1] (Ω ∩ Metric.sphere 0 ρ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsph_fin) hpc.2.2.1
        _ = c₂ * (μH[1]).real (Ω ∩ Metric.sphere 0 ρ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₂.le, measureReal_def]
        _ ≤ c₂ * (α * ρ) := mul_le_mul_of_nonneg_left hL_ub hc₂.le
        _ = (c₂ * α) * ε ^ ((1 : ℝ) / ℓ) := by ring
    · rw [measureReal_def]
      calc (volume {z ∈ e.source ∩ Metric.ball 0 1 | ‖f z‖ < ε}).toReal
          ≤ (ENNReal.ofReal (c₂ ^ 2) * volume (Ω ∩ Metric.ball 0 ρ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_fin)
              hpc.2.2.2.2.2.2.1
        _ = c₂ ^ 2 * volume.real (Ω ∩ Metric.ball 0 ρ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c₂), measureReal_def]
        _ ≤ c₂ ^ 2 * (β * ρ ^ 2) := mul_le_mul_of_nonneg_left hA_ub (sq_nonneg c₂)
        _ = (c₂ ^ 2 * β) * ε ^ ((2 : ℝ) / ℓ) := by rw [hρ_sq]; ring

private lemma exists_pairwiseDisjoint_openBalls (S : Finset ℂ) (W : ℂ → Set ℂ)
    (hW : ∀ z ∈ S, IsOpen (W z) ∧ z ∈ W z) :
    ∃ r : ℂ → ℝ, (∀ z ∈ S, 0 < r z ∧ Metric.ball z (r z) ⊆ W z) ∧
      Set.Pairwise (S : Set ℂ)
        (fun z₁ z₂ ↦ Disjoint (Metric.ball z₁ (r z₁)) (Metric.ball z₂ (r z₂))) := by
  classical
  let d : ℂ → ℝ := fun z ↦
    if h : (S.erase z).Nonempty then (S.erase z).inf' h (fun w ↦ dist z w) else 1
  have hd_pos : ∀ z : ℂ, 0 < d z := fun z ↦ by
    by_cases h : (S.erase z).Nonempty
    · simp only [d, h, dite_true, Finset.lt_inf'_iff]
      exact fun w hw ↦ dist_pos.mpr (Finset.ne_of_mem_erase hw).symm
    · simp [d, h]
  have hr₀ : ∀ z : ℂ, ∃ r₀ > 0, z ∈ S → Metric.ball z r₀ ⊆ W z := fun z ↦ by
    by_cases hz : z ∈ S
    · obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp (hW z hz).1 z (hW z hz).2
      exact ⟨r₀, hr₀, fun _ ↦ hsub⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  choose r₀ hr₀_pos hr₀_sub using hr₀
  refine ⟨fun z ↦ min (r₀ z) (d z / 2), fun z hz ↦ ⟨lt_min (hr₀_pos z) (half_pos (hd_pos z)),
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₀_sub z hz)⟩,
    fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
  dsimp only
  rw [Set.disjoint_iff_forall_ne]
  rintro x hx₁ y hy₂ rfl
  have h₁ : dist z₁ x < d z₁ / 2 := (Metric.mem_ball'.mp hx₁).trans_le (min_le_right _ _)
  have h₂ : dist x z₂ < d z₂ / 2 := (Metric.mem_ball.mp hy₂).trans_le (min_le_right _ _)
  have hd₁ : d z₁ ≤ dist z₁ z₂ := by
    have hm : z₂ ∈ S.erase z₁ := Finset.mem_erase.mpr ⟨hne.symm, hz₂⟩
    have hne₁ : (S.erase z₁).Nonempty := ⟨z₂, hm⟩
    simp only [d, hne₁, dite_true]; exact Finset.inf'_le _ hm
  have hd₂ : d z₂ ≤ dist z₂ z₁ := by
    have hm : z₁ ∈ S.erase z₂ := Finset.mem_erase.mpr ⟨hne, hz₁⟩
    have hne₂ : (S.erase z₂).Nonempty := ⟨z₁, hm⟩
    simp only [d, hne₂, dite_true]; exact Finset.inf'_le _ hm
  have htri := dist_triangle z₁ x z₂
  rw [dist_comm z₂ z₁] at hd₂; linarith

private lemma pairwiseDisjoint_of_subset_ball {S U : Finset ℂ} {B A : ℂ → Set ℂ}
    (hSU : S ⊆ U) (hAB : ∀ z ∈ S, A z ⊆ B z)
    (hB : Set.Pairwise (U : Set ℂ) (fun z₁ z₂ ↦ Disjoint (B z₁) (B z₂))) :
    PairwiseDisjoint (S : Set ℂ) A := fun x hx y hy hne ↦
  (hB (hSU hx) (hSU hy) hne).mono (hAB x hx) (hAB y hy)

private lemma disjoint_biUnion_of_subset_ball {S₁ S₂ U : Finset ℂ} {B A₁ A₂ : ℂ → Set ℂ}
    (hS₁ : S₁ ⊆ U) (hS₂ : S₂ ⊆ U) (hS₁₂ : Disjoint S₁ S₂)
    (hA₁ : ∀ z ∈ S₁, A₁ z ⊆ B z) (hA₂ : ∀ z ∈ S₂, A₂ z ⊆ B z)
    (hB : Set.Pairwise (U : Set ℂ) (fun z₁ z₂ ↦ Disjoint (B z₁) (B z₂))) :
    Disjoint (⋃ z ∈ S₁, A₁ z) (⋃ z ∈ S₂, A₂ z) := by
  simp only [disjoint_iUnion_left, disjoint_iUnion_right]
  intro y hy x hx
  exact (hB (hS₁ hx) (hS₂ hy) fun heq ↦ Finset.disjoint_left.mp hS₁₂ hx (heq ▸ hy)).mono
    (hA₁ x hx) (hA₂ y hy)

private lemma theorem_level_set_asymptotics_and_upper_bounds
    {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0)
    {P Q : Finset ℂ} (hP : (P : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0})
    (hQ : (Q : Set ℂ) = {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0}) :
    (let c₀ : ℝ :=
      (∑ p ∈ P, (analyticOrderNatAt f p : ℝ)) +
        (1 / 2 : ℝ) * ∑ q ∈ Q, (analyticOrderNatAt f q : ℝ)
    (fun ε : ℝ ↦ (∫ z in levelSet f ε, ‖deriv f z‖ ∂μH[1]) - 2 * Real.pi * c₀ * ε) =o[𝓝[>] 0] id ∧
      (fun ε : ℝ ↦ (∫ z in sublevelSet f ε, ‖deriv f z‖ ^ 2) - Real.pi * c₀ * ε ^ 2) =o[𝓝[>] 0]
        (fun ε ↦ ε ^ 2)) ∧
    (∃ (C_int C_int' C_bd C_bd' : ℂ → ℝ),
      (∀ p ∈ P, 0 < C_int p ∧ 0 < C_int' p) ∧ (∀ q ∈ Q, 0 < C_bd q ∧ 0 < C_bd' q) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (μH[1]).real (levelSet f ε) ≤
          (∑ p ∈ P, C_int p * ε ^ ((1 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd q * ε ^ ((1 : ℝ) / analyticOrderNatAt f q)) ∧
        volume.real (sublevelSet f ε) ≤
          (∑ p ∈ P, C_int' p * ε ^ ((2 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd' q * ε ^ ((2 : ℝ) / analyticOrderNatAt f q))) := by
  classical
  let U₀ : Set ℂ := connectedComponentIn U 0
  have hcl_sub_U₀ : Metric.closedBall (0 : ℂ) 1 ⊆ U₀ :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (Metric.mem_closedBall_self zero_le_one) hU
  have hf_nz : ∃ z ∈ U₀, f z ≠ 0 := by obtain ⟨z, hz, hfz⟩ := hf0; exact ⟨z, hcl_sub_U₀ hz, hfz⟩
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hUo
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hUo.connectedComponentIn
    isPreconnected_connectedComponentIn (hf.mono (connectedComponentIn_subset U 0)) hf_nz
    (isCompact_closedBall (0 : ℂ) 1) hcl_sub_U₀
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro z hzP hzQ
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      have : z ∈ (P : Set ℂ) := hzP; rw [hP] at this; exact this.1
    have hz2 : z ∈ Metric.sphere (0 : ℂ) 1 := by
      have : z ∈ (Q : Set ℂ) := hzQ; rw [hQ] at this; exact this.1
    rw [Metric.mem_ball, dist_zero_right] at hz1; rw [Metric.mem_sphere, dist_zero_right] at hz2
    linarith
  have hP_spec : ∀ p ∈ P, p ∈ Metric.ball (0 : ℂ) 1 ∧ f p = 0 ∧
      0 < analyticOrderNatAt f p ∧ analyticOrderAt f p ≠ ⊤ := fun p hp ↦ by
    have hp' : p ∈ (P : Set ℂ) := hp; rw [hP] at hp'
    have h0 := hord p (hcl_sub_U₀ (ball_subset_closedBall hp'.1)) hp'.2
    exact ⟨hp'.1, hp'.2, h0.1, h0.2⟩
  have hQ_spec : ∀ q ∈ Q, q ∈ Metric.sphere (0 : ℂ) 1 ∧ f q = 0 ∧
      0 < analyticOrderNatAt f q ∧ analyticOrderAt f q ≠ ⊤ := fun q hq ↦ by
    have hq' : q ∈ (Q : Set ℂ) := hq; rw [hQ] at hq'
    have h0 := hord q (hcl_sub_U₀ (sphere_subset_closedBall hq'.1)) hq'.2
    exact ⟨hq'.1, hq'.2, h0.1, h0.2⟩
  let W : ℂ → Set ℂ := fun z ↦ if z ∈ P then Metric.ball (0 : ℂ) 1 else U
  have hW : ∀ z ∈ P ∪ Q, IsOpen (W z) ∧ z ∈ W z := fun z hz ↦ by
    by_cases hzP : z ∈ P
    · simp only [W, hzP, ite_true]; exact ⟨Metric.isOpen_ball, (hP_spec z hzP).1⟩
    · simp only [W, hzP, ite_false]
      exact ⟨hUo, hU (sphere_subset_closedBall
        (hQ_spec z ((Finset.mem_union.mp hz).resolve_left hzP)).1)⟩
  obtain ⟨rad, hrad, hball_disj⟩ := exists_pairwiseDisjoint_openBalls (P ∪ Q) W hW
  have hchart : ∀ z : ℂ,
      ∃ (r₀ : ℝ) (e : OpenPartialHomeomorph ℂ ℂ) (c₁ c₂ : ℝ), 0 < r₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
        (z ∈ P ∪ Q → z ∈ e.source ∧ e z = 0 ∧ e.source ⊆ Metric.ball z (rad z) ∧
          e.target = Metric.ball 0 r₀ ∧
          AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀) ∧
          (∀ w ∈ e.source, f w = e w ^ analyticOrderNatAt f z) ∧
          (∀ w ∈ Metric.ball 0 r₀, deriv e.symm w ≠ 0) ∧
          (∀ w ∈ Metric.ball 0 r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂)) := by
    intro z; by_cases hz : z ∈ P ∪ Q
    · have hzU : z ∈ U := by
        rcases Finset.mem_union.mp hz with hzP | hzQ
        · exact hU (ball_subset_closedBall (hP_spec z hzP).1)
        · exact hU (sphere_subset_closedBall (hQ_spec z hzQ).1)
      have hfz0 : f z = 0 := by
        rcases Finset.mem_union.mp hz with hzP | hzQ
        · exact (hP_spec z hzP).2.1
        · exact (hQ_spec z hzQ).2.1
      have hm : 0 < analyticOrderNatAt f z := by
        rcases Finset.mem_union.mp hz with hzP | hzQ
        · exact (hP_spec z hzP).2.2.1
        · exact (hQ_spec z hzQ).2.2.1
      have hntop : analyticOrderAt f z ≠ ⊤ := by
        rcases Finset.mem_union.mp hz with hzP | hzQ
        · exact (hP_spec z hzP).2.2.2
        · exact (hQ_spec z hzQ).2.2.2
      obtain ⟨r₀, e, hr₀, hz_src, hez, he_sub, he_tgt, he_an, hes_an, hpow, _, hds, c₁, c₂,
          hc₁, hc₁₂, _, hds_bd⟩ :=
        exists_openPartialHomeomorph_ball_pow (hfa z hzU) hm
          (Nat.cast_analyticOrderNatAt hntop).symm hfz0
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad z hz).1))
      exact ⟨r₀, e, c₁, c₂, hr₀, hc₁, hc₁.trans_le hc₁₂, fun _ ↦
        ⟨hz_src, hez, he_sub, he_tgt, he_an, hes_an, hpow, hds, hds_bd⟩⟩
    · exact ⟨1, OpenPartialHomeomorph.refl ℂ, 1, 1, one_pos, one_pos, one_pos, fun h ↦ absurd h hz⟩
  choose r₀_map e_map c₁_map c₂_map hr₀_map hc₁_map hc₂_map hchart_spec using hchart
  have hP_src_ball : ∀ p ∈ P, (e_map p).source ⊆ Metric.ball 0 1 := fun p hp z hz ↦ by
    have h1 := (hrad p (Finset.mem_union_left Q hp)).2
      ((hchart_spec p (Finset.mem_union_left Q hp)).2.2.1 hz)
    simpa only [W, hp, ite_true] using h1
  have hQ_src_U : ∀ q ∈ Q, (e_map q).source ⊆ U := fun q hq z hz ↦ by
    have h1 := (hrad q (Finset.mem_union_right P hq)).2
      ((hchart_spec q (Finset.mem_union_right P hq)).2.2.1 hz)
    simpa only [W, Finset.disjoint_right.mp hPQ_disj hq, ite_false] using h1
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ ((⋃ p ∈ P, (e_map p).source) ∪
    (⋃ q ∈ Q, (e_map q).source))
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_closedBall.sdiff ((isOpen_biUnion fun p _ ↦ (e_map p).open_source).union
      (isOpen_biUnion fun q _ ↦ (e_map q).open_source))) sdiff_subset
  have hK_nz : ∀ z ∈ K, f z ≠ 0 := fun z hz hfz ↦ by
    rcases (Metric.mem_closedBall.mp hz.1).lt_or_eq with hlt | heq
    · have hzP : z ∈ P := by rw [← Finset.mem_coe, hP]; exact ⟨Metric.mem_ball.mpr hlt, hfz⟩
      exact hz.2 (Or.inl (mem_iUnion₂.mpr
        ⟨z, hzP, (hchart_spec z (Finset.mem_union_left Q hzP)).1⟩))
    · have hzQ : z ∈ Q := by rw [← Finset.mem_coe, hQ]; exact ⟨Metric.mem_sphere.mpr heq, hfz⟩
      exact hz.2 (Or.inr (mem_iUnion₂.mpr
        ⟨z, hzQ, (hchart_spec z (Finset.mem_union_right P hzQ)).1⟩))
  obtain ⟨ε_K, hε_K_pos, hε_K_bd⟩ : ∃ ε_K > 0, ∀ z ∈ K, ε_K ≤ ‖f z‖ := by
    by_cases hKn : K.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ :=
        hK_compact.exists_isMinOn hKn (hf.continuousOn.mono (sdiff_subset.trans hU)).norm
      exact ⟨‖f z₀‖, norm_pos_iff.mpr (hK_nz z₀ hz₀), fun z hz ↦ hz₀_min hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKn
      exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hKn] at hz⟩
  let LP : ℂ → ℝ → Set ℂ := fun p ε ↦ {z ∈ (e_map p).source | ‖f z‖ = ε}
  let LQ : ℂ → ℝ → Set ℂ := fun q ε ↦ {z ∈ (e_map q).source ∩ Metric.ball 0 1 | ‖f z‖ = ε}
  let SP : ℂ → ℝ → Set ℂ := fun p ε ↦ {z ∈ (e_map p).source | ‖f z‖ < ε}
  let SQ : ℂ → ℝ → Set ℂ := fun q ε ↦ {z ∈ (e_map q).source ∩ Metric.ball 0 1 | ‖f z‖ < ε}
  have hdecomp : ∀ {ε : ℝ} {pred : ℝ → Prop}, (∀ r, pred r → r < ε_K) →
      {z ∈ Metric.ball (0 : ℂ) 1 | pred ‖f z‖} =
        (⋃ p ∈ P, {z ∈ (e_map p).source | pred ‖f z‖}) ∪
        (⋃ q ∈ Q, {z ∈ (e_map q).source ∩ Metric.ball 0 1 | pred ‖f z‖}) := by
    intro ε pred hpr; ext z
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_zero_right, mem_union, mem_iUnion]
    refine ⟨fun ⟨hz1, hfz⟩ ↦ ?_, ?_⟩
    · have hz_nK : z ∉ K := fun hzK ↦ (hε_K_bd z hzK).not_gt (hpr ‖f z‖ hfz)
      have hz_cov : z ∈ (⋃ p ∈ P, (e_map p).source) ∪ (⋃ q ∈ Q, (e_map q).source) := by
        by_contra hnc
        exact hz_nK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hz1.le, hnc⟩
      rcases hz_cov with hzP | hzQ
      · obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hzP; exact Or.inl ⟨p, hp, hzp, hfz⟩
      · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.mp hzQ
        exact Or.inr ⟨q, hq, ⟨hzq, by rw [Metric.mem_ball, dist_zero_right]; exact hz1⟩, hfz⟩
    · rintro (⟨p, hp, hz⟩ | ⟨q, _, hz⟩)
      · exact ⟨by simpa [Metric.mem_ball] using hP_src_ball p hp hz.1, hz.2⟩
      · exact ⟨by simpa [Metric.mem_ball] using hz.1.2, hz.2⟩
  have hL_decomp : ∀ {ε : ℝ}, ε < ε_K →
      levelSet f ε = (⋃ p ∈ P, LP p ε) ∪ (⋃ q ∈ Q, LQ q ε) := fun {ε} hε ↦ by
    simpa only [levelSet_def] using hdecomp (ε := ε) (pred := fun r ↦ r = ε) fun _ hr ↦ hr ▸ hε
  have hS_decomp : ∀ {ε : ℝ}, ε < ε_K →
      sublevelSet f ε = (⋃ p ∈ P, SP p ε) ∪ (⋃ q ∈ Q, SQ q ε) := fun {ε} hε ↦ by
    simpa only [sublevelSet_def] using
      hdecomp (ε := ε) (pred := fun r ↦ r < ε) fun _ hr ↦ hr.trans hε
  have hLP_sub : ∀ ε p, p ∈ P → LP p ε ⊆ Metric.ball p (rad p) := fun _ p hp _ hz ↦
    (hchart_spec p (Finset.mem_union_left Q hp)).2.2.1 hz.1
  have hLQ_sub : ∀ ε q, q ∈ Q → LQ q ε ⊆ Metric.ball q (rad q) := fun _ q hq _ hz ↦
    (hchart_spec q (Finset.mem_union_right P hq)).2.2.1 hz.1.1
  have hSP_sub : ∀ ε p, p ∈ P → SP p ε ⊆ Metric.ball p (rad p) := fun _ p hp _ hz ↦
    (hchart_spec p (Finset.mem_union_left Q hp)).2.2.1 hz.1
  have hSQ_sub : ∀ ε q, q ∈ Q → SQ q ε ⊆ Metric.ball q (rad q) := fun _ q hq _ hz ↦
    (hchart_spec q (Finset.mem_union_right P hq)).2.2.1 hz.1.1
  have hLP_disj : ∀ ε, PairwiseDisjoint (P : Set ℂ) (fun p ↦ LP p ε) := fun ε ↦
    pairwiseDisjoint_of_subset_ball Finset.subset_union_left (hLP_sub ε) hball_disj
  have hLQ_disj : ∀ ε, PairwiseDisjoint (Q : Set ℂ) (fun q ↦ LQ q ε) := fun ε ↦
    pairwiseDisjoint_of_subset_ball Finset.subset_union_right (hLQ_sub ε) hball_disj
  have hSP_disj : ∀ ε, PairwiseDisjoint (P : Set ℂ) (fun p ↦ SP p ε) := fun ε ↦
    pairwiseDisjoint_of_subset_ball Finset.subset_union_left (hSP_sub ε) hball_disj
  have hSQ_disj : ∀ ε, PairwiseDisjoint (Q : Set ℂ) (fun q ↦ SQ q ε) := fun ε ↦
    pairwiseDisjoint_of_subset_ball Finset.subset_union_right (hSQ_sub ε) hball_disj
  have hLPQ_disj : ∀ ε, Disjoint (⋃ p ∈ P, LP p ε) (⋃ q ∈ Q, LQ q ε) := fun ε ↦
    disjoint_biUnion_of_subset_ball Finset.subset_union_left Finset.subset_union_right hPQ_disj
      (hLP_sub ε) (hLQ_sub ε) hball_disj
  have hSPQ_disj : ∀ ε, Disjoint (⋃ p ∈ P, SP p ε) (⋃ q ∈ Q, SQ q ε) := fun ε ↦
    disjoint_biUnion_of_subset_ball Finset.subset_union_left Finset.subset_union_right hPQ_disj
      (hSP_sub ε) (hSQ_sub ε) hball_disj
  have hP_piece : ∀ p ∈ P, ∀ ε ∈ Ioo 0 ((r₀_map p) ^ analyticOrderNatAt f p),
      MeasurableSet (LP p ε) ∧ MeasurableSet (SP p ε) ∧ μH[1] (LP p ε) ≠ ⊤ ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖) (LP p ε) μH[1] ∧
      IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) (SP p ε) ∧
      ∫ z in LP p ε, ‖deriv f z‖ ∂μH[1] = 2 * Real.pi * (analyticOrderNatAt f p : ℝ) * ε ∧
      ∫ z in SP p ε, ‖deriv f z‖ ^ 2 = Real.pi * (analyticOrderNatAt f p : ℝ) * ε ^ 2 ∧
      (μH[1]).real (LP p ε) ≤ (2 * Real.pi * c₂_map p) * ε ^ ((1 : ℝ) / analyticOrderNatAt f p) ∧
      volume.real (SP p ε) ≤ (Real.pi * c₂_map p ^ 2) * ε ^ ((2 : ℝ) / analyticOrderNatAt f p) := by
    intro p hp; have hs := hchart_spec p (Finset.mem_union_left Q hp)
    exact interior_zero_piece (hP_spec p hp).2.2.1 (hr₀_map p) (hc₁_map p) (hc₂_map p)
      hs.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
      (fun w hw ↦ hf.differentiableAt (hUo.mem_nhds
        (hU (ball_subset_closedBall (hP_src_ball p hp hw)))))
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
  have hQ_piece : ∀ q ∈ Q,
      (∀ ε ∈ Ioo 0 ((r₀_map q) ^ analyticOrderNatAt f q),
        MeasurableSet (LQ q ε) ∧ MeasurableSet (SQ q ε) ∧ μH[1] (LQ q ε) ≠ ⊤ ∧
        IntegrableOn (fun z ↦ ‖deriv f z‖) (LQ q ε) μH[1] ∧
        IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) (SQ q ε)) ∧
      (fun ε : ℝ ↦ (∫ z in LQ q ε, ‖deriv f z‖ ∂μH[1]) -
        Real.pi * (analyticOrderNatAt f q : ℝ) * ε) =o[𝓝[>] 0] id ∧
      (fun ε : ℝ ↦ (∫ z in SQ q ε, ‖deriv f z‖ ^ 2) -
        (Real.pi / 2) * (analyticOrderNatAt f q : ℝ) * ε ^ 2) =o[𝓝[>] 0] (fun ε ↦ ε ^ 2) ∧
      (∃ δ₀ > 0, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ ε ∈ Ioo 0 δ₀,
        (μH[1]).real (LQ q ε) ≤ C * ε ^ ((1 : ℝ) / analyticOrderNatAt f q) ∧
        volume.real (SQ q ε) ≤ C' * ε ^ ((2 : ℝ) / analyticOrderNatAt f q)) := by
    intro q hq; have hs := hchart_spec q (Finset.mem_union_right P hq)
    exact boundary_zero_piece (mem_sphere_zero_iff_norm.mp (hQ_spec q hq).1)
      (hQ_spec q hq).2.2.1 (hr₀_map q) (hc₁_map q) (hc₂_map q) hs.2.2.2.1 hs.1 hs.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
      (fun w hw ↦ hf.differentiableAt (hUo.mem_nhds (hQ_src_U q hq hw)))
      hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
  let ε_thr : ℝ := min ε_K
    (if h : (P ∪ Q).Nonempty then
      (P ∪ Q).inf' h (fun z ↦ (r₀_map z) ^ analyticOrderNatAt f z) else 1)
  have hε_thr_pos : 0 < ε_thr := by
    refine lt_min hε_K_pos ?_
    by_cases h : (P ∪ Q).Nonempty
    · simp only [h, dite_true, Finset.lt_inf'_iff]; exact fun z _ ↦ pow_pos (hr₀_map z) _
    · simp [h]
  have hP_eps : ∀ {p ε}, p ∈ P → ε ∈ Ioo 0 ε_thr →
      ε ∈ Ioo 0 ((r₀_map p) ^ analyticOrderNatAt f p) := fun {p ε} hp hε ↦ ⟨hε.1, hε.2.trans_le
    ((min_le_right _ _).trans (by
      have h : (P ∪ Q).Nonempty := ⟨p, Finset.mem_union_left Q hp⟩
      simp only [h, dite_true]; exact Finset.inf'_le _ (Finset.mem_union_left Q hp)))⟩
  have hQ_eps : ∀ {q ε}, q ∈ Q → ε ∈ Ioo 0 ε_thr →
      ε ∈ Ioo 0 ((r₀_map q) ^ analyticOrderNatAt f q) := fun {q ε} hq hε ↦ ⟨hε.1, hε.2.trans_le
    ((min_le_right _ _).trans (by
      have h : (P ∪ Q).Nonempty := ⟨q, Finset.mem_union_right P hq⟩
      simp only [h, dite_true]; exact Finset.inf'_le _ (Finset.mem_union_right P hq)))⟩
  have h_sum_L : ∀ ε ∈ Ioo 0 ε_thr,
      ∫ z in levelSet f ε, ‖deriv f z‖ ∂μH[1] =
        (∑ p ∈ P, 2 * Real.pi * (analyticOrderNatAt f p : ℝ) * ε) +
        (∑ q ∈ Q, ∫ z in LQ q ε, ‖deriv f z‖ ∂μH[1]) := by
    intro ε hε; rw [hL_decomp (hε.2.trans_le (min_le_left _ _))]
    have hmP : ∀ p ∈ P, MeasurableSet (LP p ε) := fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε)).1
    have hmQ : ∀ q ∈ Q, MeasurableSet (LQ q ε) := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε)).1
    have hiP : ∀ p ∈ P, IntegrableOn (fun z ↦ ‖deriv f z‖) (LP p ε) μH[1] := fun p hp ↦
      (hP_piece p hp ε (hP_eps hp hε)).2.2.2.1
    have hiQ : ∀ q ∈ Q, IntegrableOn (fun z ↦ ‖deriv f z‖) (LQ q ε) μH[1] := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε)).2.2.2.1
    rw [setIntegral_union (hLPQ_disj ε) (Finset.measurableSet_biUnion Q hmQ)
        (integrableOn_finset_iUnion.mpr hiP) (integrableOn_finset_iUnion.mpr hiQ),
      integral_biUnion_finset P hmP (hLP_disj ε) hiP,
      integral_biUnion_finset Q hmQ (hLQ_disj ε) hiQ]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε)).2.2.2.2.2.1
  have h_sum_S : ∀ ε ∈ Ioo 0 ε_thr,
      ∫ z in sublevelSet f ε, ‖deriv f z‖ ^ 2 =
        (∑ p ∈ P, Real.pi * (analyticOrderNatAt f p : ℝ) * ε ^ 2) +
        (∑ q ∈ Q, ∫ z in SQ q ε, ‖deriv f z‖ ^ 2) := by
    intro ε hε; rw [hS_decomp (hε.2.trans_le (min_le_left _ _))]
    have hmP : ∀ p ∈ P, MeasurableSet (SP p ε) := fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε)).2.1
    have hmQ : ∀ q ∈ Q, MeasurableSet (SQ q ε) := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε)).2.1
    have hiP : ∀ p ∈ P, IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) (SP p ε) := fun p hp ↦
      (hP_piece p hp ε (hP_eps hp hε)).2.2.2.2.1
    have hiQ : ∀ q ∈ Q, IntegrableOn (fun z ↦ ‖deriv f z‖ ^ 2) (SQ q ε) := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε)).2.2.2.2
    rw [setIntegral_union (hSPQ_disj ε) (Finset.measurableSet_biUnion Q hmQ)
        (integrableOn_finset_iUnion.mpr hiP) (integrableOn_finset_iUnion.mpr hiQ),
      integral_biUnion_finset P hmP (hSP_disj ε) hiP,
      integral_biUnion_finset Q hmQ (hSQ_disj ε) hiQ]
    congr 1; exact Finset.sum_congr rfl fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε)).2.2.2.2.2.2.1
  constructor
  · dsimp only; constructor
    · refine (Asymptotics.IsLittleO.sum fun q hq ↦ (hQ_piece q hq).2.1).congr'
        ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hε_thr_pos] with ε hε
      simp only [Finset.sum_apply, Finset.sum_sub_distrib, h_sum_L ε hε,
        ← Finset.sum_mul, ← Finset.mul_sum]; ring
    · refine (Asymptotics.IsLittleO.sum fun q hq ↦ (hQ_piece q hq).2.2.1).congr'
        ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT hε_thr_pos] with ε hε
      simp only [Finset.sum_apply, Finset.sum_sub_distrib, h_sum_S ε hε,
        ← Finset.sum_mul, ← Finset.mul_sum]; ring
  · have hQ_bd : ∀ q : ℂ, ∃ δ₀ > 0, ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ (q ∈ Q → ∀ ε ∈ Ioo 0 δ₀,
        (μH[1]).real (LQ q ε) ≤ C * ε ^ ((1 : ℝ) / analyticOrderNatAt f q) ∧
        volume.real (SQ q ε) ≤ C' * ε ^ ((2 : ℝ) / analyticOrderNatAt f q)) := fun q ↦ by
      by_cases hq : q ∈ Q
      · obtain ⟨δ₀, hδ₀, C, C', hC, hC', hub⟩ := (hQ_piece q hq).2.2.2
        exact ⟨δ₀, hδ₀, C, C', hC, hC', fun _ ↦ hub⟩
      · exact ⟨1, one_pos, 1, 1, one_pos, one_pos, fun h ↦ absurd h hq⟩
    choose δ_Q hδ_Q C_bd C_bd' hC_bd_pos hC_bd'_pos hQ_ub using hQ_bd
    let ε₀ : ℝ := min ε_thr (if h : Q.Nonempty then Q.inf' h δ_Q else 1)
    have hε₀ : 0 < ε₀ := by
      refine lt_min hε_thr_pos ?_; by_cases h : Q.Nonempty
      · simp only [h, dite_true, Finset.lt_inf'_iff]; exact fun q _ ↦ hδ_Q q
      · simp [h]
    refine ⟨fun p ↦ 2 * Real.pi * c₂_map p, fun p ↦ Real.pi * c₂_map p ^ 2, C_bd, C_bd',
      fun p _ ↦ ⟨mul_pos Real.two_pi_pos (hc₂_map p), mul_pos Real.pi_pos (pow_pos (hc₂_map p) 2)⟩,
      fun q _ ↦ ⟨hC_bd_pos q, hC_bd'_pos q⟩, ε₀, hε₀, fun ε hε ↦ ?_⟩
    have hε_thr : ε ∈ Ioo 0 ε_thr := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hε_Q : ∀ q ∈ Q, ε ∈ Ioo 0 (δ_Q q) := fun q hq ↦
      ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (by
        have h : Q.Nonempty := ⟨q, hq⟩; simp only [h, dite_true]; exact Finset.inf'_le _ hq))⟩
    have hmLP : ∀ p ∈ P, MeasurableSet (LP p ε) := fun p hp ↦
      (hP_piece p hp ε (hP_eps hp hε_thr)).1
    have hmLQ : ∀ q ∈ Q, MeasurableSet (LQ q ε) := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε_thr)).1
    have hfLP : ∀ p ∈ P, μH[1] (LP p ε) ≠ ⊤ := fun p hp ↦
      (hP_piece p hp ε (hP_eps hp hε_thr)).2.2.1
    have hfLQ : ∀ q ∈ Q, μH[1] (LQ q ε) ≠ ⊤ := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε_thr)).2.2.1
    have hfUP : μH[1] (⋃ p ∈ P, LP p ε) ≠ ⊤ := ((measure_biUnion_finset_le P _).trans_lt
      (ENNReal.sum_lt_top.mpr fun p hp ↦ (hfLP p hp).lt_top)).ne
    have hfUQ : μH[1] (⋃ q ∈ Q, LQ q ε) ≠ ⊤ := ((measure_biUnion_finset_le Q _).trans_lt
      (ENNReal.sum_lt_top.mpr fun q hq ↦ (hfLQ q hq).lt_top)).ne
    have hmSP : ∀ p ∈ P, MeasurableSet (SP p ε) := fun p hp ↦
      (hP_piece p hp ε (hP_eps hp hε_thr)).2.1
    have hmSQ : ∀ q ∈ Q, MeasurableSet (SQ q ε) := fun q hq ↦
      ((hQ_piece q hq).1 ε (hQ_eps hq hε_thr)).2.1
    have hball_lt_top : volume (Metric.ball (0 : ℂ) 1) < ⊤ := by
      rw [Complex.volume_ball]; finiteness
    have hfSP : ∀ p ∈ P, volume (SP p ε) ≠ ⊤ := fun p hp ↦
      ((measure_mono fun z (hz : z ∈ SP p ε) ↦ hP_src_ball p hp hz.1).trans_lt hball_lt_top).ne
    have hfSQ : ∀ q ∈ Q, volume (SQ q ε) ≠ ⊤ := fun q hq ↦
      ((measure_mono fun _ (hz : _ ∈ SQ q ε) ↦ hz.1.2).trans_lt hball_lt_top).ne
    have hfUSP : volume (⋃ p ∈ P, SP p ε) ≠ ⊤ :=
      ((measure_mono (iUnion₂_subset fun p hp _ (hz : _ ∈ SP p ε) ↦ hP_src_ball p hp hz.1)).trans_lt
        hball_lt_top).ne
    have hfUSQ : volume (⋃ q ∈ Q, SQ q ε) ≠ ⊤ :=
      ((measure_mono (iUnion₂_subset fun q _ _ (hz : _ ∈ SQ q ε) ↦ hz.1.2)).trans_lt
        hball_lt_top).ne
    refine ⟨?_, ?_⟩
    · rw [hL_decomp (hε_thr.2.trans_le (min_le_left _ _)),
        measureReal_union (hLPQ_disj ε) (Finset.measurableSet_biUnion Q hmLQ) hfUP hfUQ,
        measureReal_biUnion_finset (hLP_disj ε) hmLP hfLP,
        measureReal_biUnion_finset (hLQ_disj ε) hmLQ hfLQ]
      exact add_le_add
        (Finset.sum_le_sum fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε_thr)).2.2.2.2.2.2.2.1)
        (Finset.sum_le_sum fun q hq ↦ (hQ_ub q hq ε (hε_Q q hq)).1)
    · rw [hS_decomp (hε_thr.2.trans_le (min_le_left _ _)),
        measureReal_union (hSPQ_disj ε) (Finset.measurableSet_biUnion Q hmSQ) hfUSP hfUSQ,
        measureReal_biUnion_finset (hSP_disj ε) hmSP hfSP,
        measureReal_biUnion_finset (hSQ_disj ε) hmSQ hfSQ]
      exact add_le_add
        (Finset.sum_le_sum fun p hp ↦ (hP_piece p hp ε (hP_eps hp hε_thr)).2.2.2.2.2.2.2.2)
        (Finset.sum_le_sum fun q hq ↦ (hQ_ub q hq ε (hε_Q q hq)).2)

end LocalHelpers

/-! ### Main level-set and sublevel-set theorems -/

section MainTheorems

/-- **Sharp level-set and sublevel-set energy asymptotics** (Theorem 1.1 of `arXiv:2609.02601`):
for a holomorphic function `f` on an open neighborhood `U` of the closed unit disk with interior
zeros `P` and boundary zeros `Q` (and not identically zero on `closedBall 0 1`), as `ε → 0⁺`,
`∫_{Γ_ε} ‖f'‖ dμH[1] = 2π c₀ ε + o(ε)` and `∫_{E_ε} ‖f'‖^2 dA = π c₀ ε^2 + o(ε^2)` where
`c₀ = ∑ p ∈ P, ord_p(f) + (1/2) ∑ q ∈ Q, ord_q(f)`. -/
theorem theorem_level_set_asymptotics
    {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0)
    {P Q : Finset ℂ} (hP : (P : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0})
    (hQ : (Q : Set ℂ) = {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0}) :
    let c₀ : ℝ :=
      (∑ p ∈ P, (analyticOrderNatAt f p : ℝ)) +
        (1 / 2 : ℝ) * ∑ q ∈ Q, (analyticOrderNatAt f q : ℝ)
    (fun ε : ℝ ↦ (∫ z in levelSet f ε, ‖deriv f z‖ ∂μH[1]) - 2 * Real.pi * c₀ * ε) =o[𝓝[>] 0] id ∧
      (fun ε : ℝ ↦ (∫ z in sublevelSet f ε, ‖deriv f z‖ ^ 2) - Real.pi * c₀ * ε ^ 2) =o[𝓝[>] 0]
        (fun ε ↦ ε ^ 2) :=
  (theorem_level_set_asymptotics_and_upper_bounds hUo hU hf hf0 hP hQ).1

/-- Connected-domain version of `theorem_level_set_asymptotics` assuming `IsPreconnected U` and
`∃ z ∈ U, f z ≠ 0`. -/
theorem theorem_level_set_asymptotics_of_isPreconnected
    {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hf0 : ∃ z ∈ U, f z ≠ 0)
    {P Q : Finset ℂ} (hP : (P : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0})
    (hQ : (Q : Set ℂ) = {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0}) :
    let c₀ : ℝ :=
      (∑ p ∈ P, (analyticOrderNatAt f p : ℝ)) +
        (1 / 2 : ℝ) * ∑ q ∈ Q, (analyticOrderNatAt f q : ℝ)
    (fun ε : ℝ ↦ (∫ z in levelSet f ε, ‖deriv f z‖ ∂μH[1]) - 2 * Real.pi * c₀ * ε) =o[𝓝[>] 0] id ∧
      (fun ε : ℝ ↦ (∫ z in sublevelSet f ε, ‖deriv f z‖ ^ 2) - Real.pi * c₀ * ε ^ 2) =o[𝓝[>] 0]
        (fun ε ↦ ε ^ 2) := by
  have hcl : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨w, hwU, hfw⟩ := hf0
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
      eventually_nhdsWithin_of_eventually_nhds
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
          fun z hz ↦ h z (ball_subset_closedBall hz))
    exact hfw ((hf.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc
      (hU (Metric.mem_closedBall_self zero_le_one)) hev.frequently hwU)
  exact theorem_level_set_asymptotics hUo hU hf hcl hP hQ

/-- **Unweighted level-set and sublevel-set upper bounds** (Theorem 1.2 of `arXiv:2609.02601`):
for sufficiently small `ε > 0`, `μH[1].real (Γ_ε) ≤ ∑ C_p ε^(1/k_p) + ∑ C_q ε^(1/ℓ_q)` and
`volume.real (E_ε) ≤ ∑ C'_p ε^(2/k_p) + ∑ C'_q ε^(2/ℓ_q)`. -/
theorem theorem_level_set_upper_bounds
    {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0)
    {P Q : Finset ℂ} (hP : (P : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0})
    (hQ : (Q : Set ℂ) = {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0}) :
    ∃ (C_int C_int' C_bd C_bd' : ℂ → ℝ),
      (∀ p ∈ P, 0 < C_int p ∧ 0 < C_int' p) ∧ (∀ q ∈ Q, 0 < C_bd q ∧ 0 < C_bd' q) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (μH[1]).real (levelSet f ε) ≤
          (∑ p ∈ P, C_int p * ε ^ ((1 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd q * ε ^ ((1 : ℝ) / analyticOrderNatAt f q)) ∧
        volume.real (sublevelSet f ε) ≤
          (∑ p ∈ P, C_int' p * ε ^ ((2 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd' q * ε ^ ((2 : ℝ) / analyticOrderNatAt f q)) :=
  (theorem_level_set_asymptotics_and_upper_bounds hUo hU hf hf0 hP hQ).2

/-- **Uniform multiplicity-controlled upper bounds** (Corollary 1.3 of `arXiv:2609.02601`):
when `P ∪ Q` is nonempty and `κ := (P ∪ Q).sup (analyticOrderNatAt f)`, there exist `C > 0` and
`ε₀ > 0` such that `μH[1].real (Γ_ε) ≤ C ε^(1/κ)` and `volume.real (E_ε) ≤ C ε^(2/κ)` for all
`ε ∈ (0, ε₀)`. -/
theorem corollary_uniform_level_set_bounds
    {U : Set ℂ} {f : ℂ → ℂ} (hUo : IsOpen U) (hU : Metric.closedBall (0 : ℂ) 1 ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hf0 : ∃ z ∈ Metric.closedBall (0 : ℂ) 1, f z ≠ 0)
    {P Q : Finset ℂ} (hP : (P : Set ℂ) = {z ∈ Metric.ball (0 : ℂ) 1 | f z = 0})
    (hQ : (Q : Set ℂ) = {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0})
    (hPQ : (P ∪ Q).Nonempty) :
    let κ : ℕ := (P ∪ Q).sup (analyticOrderNatAt f)
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      (μH[1]).real (levelSet f ε) ≤ C * ε ^ ((1 : ℝ) / κ) ∧
        volume.real (sublevelSet f ε) ≤ C * ε ^ ((2 : ℝ) / κ) := by
  intro κ
  obtain ⟨C_int, C_int', C_bd, C_bd', hC_int, hC_bd, ε₁, hε₁, h_ub⟩ :=
    theorem_level_set_upper_bounds hUo hU hf hf0 hP hQ
  let U₀ : Set ℂ := connectedComponentIn U 0
  have hcl_sub_U₀ : Metric.closedBall (0 : ℂ) 1 ⊆ U₀ :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (Metric.mem_closedBall_self zero_le_one) hU
  have hf_nz : ∃ z ∈ U₀, f z ≠ 0 := by obtain ⟨z, hz, hfz⟩ := hf0; exact ⟨z, hcl_sub_U₀ hz, hfz⟩
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hUo.connectedComponentIn
    isPreconnected_connectedComponentIn (hf.mono (connectedComponentIn_subset U 0)) hf_nz
    (isCompact_closedBall (0 : ℂ) 1) hcl_sub_U₀
  have h_pos_ord : ∀ z ∈ P ∪ Q, 0 < analyticOrderNatAt f z := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzP | hzQ
    · have hz' : z ∈ (P : Set ℂ) := hzP; rw [hP] at hz'
      exact (hord z (hcl_sub_U₀ (ball_subset_closedBall hz'.1)) hz'.2).1
    · have hz' : z ∈ (Q : Set ℂ) := hzQ; rw [hQ] at hz'
      exact (hord z (hcl_sub_U₀ (sphere_subset_closedBall hz'.1)) hz'.2).1
  let C : ℝ := (∑ p ∈ P, C_int p) + (∑ q ∈ Q, C_bd q) +
    (∑ p ∈ P, C_int' p) + (∑ q ∈ Q, C_bd' q)
  have hS1 : 0 ≤ ∑ p ∈ P, C_int p := Finset.sum_nonneg fun p hp ↦ (hC_int p hp).1.le
  have hS2 : 0 ≤ ∑ q ∈ Q, C_bd q := Finset.sum_nonneg fun q hq ↦ (hC_bd q hq).1.le
  have hS3 : 0 ≤ ∑ p ∈ P, C_int' p := Finset.sum_nonneg fun p hp ↦ (hC_int p hp).2.le
  have hS4 : 0 ≤ ∑ q ∈ Q, C_bd' q := Finset.sum_nonneg fun q hq ↦ (hC_bd q hq).2.le
  have hC_pos : 0 < C := by
    obtain ⟨z₀, hz₀⟩ := hPQ
    rcases Finset.mem_union.mp hz₀ with hzP | hzQ
    · have hp : 0 < ∑ p ∈ P, C_int p := lt_of_lt_of_le (hC_int z₀ hzP).1
        (Finset.single_le_sum (fun p hp ↦ (hC_int p hp).1.le) hzP)
      linarith
    · have hq : 0 < ∑ q ∈ Q, C_bd q := lt_of_lt_of_le (hC_bd z₀ hzQ).1
        (Finset.single_le_sum (fun q hq ↦ (hC_bd q hq).1.le) hzQ)
      linarith
  refine ⟨C, hC_pos, min ε₁ 1, lt_min hε₁ one_pos, fun ε hε ↦ ?_⟩
  obtain ⟨hL_ub, hS_ub⟩ := h_ub ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hrpow_le : ∀ {z : ℂ} (hz : z ∈ P ∪ Q) {a : ℝ} (ha : 0 ≤ a),
      ε ^ (a / analyticOrderNatAt f z) ≤ ε ^ (a / κ) := fun {z} hz {a} ha ↦
    Real.rpow_le_rpow_of_exponent_ge hε.1 (hε.2.trans_le (min_le_right _ _)).le
      (div_le_div_of_nonneg_left ha (Nat.cast_pos.mpr (h_pos_ord z hz))
        (Nat.cast_le.mpr (Finset.le_sup hz)))
  refine ⟨?_, ?_⟩
  · calc (μH[1]).real (levelSet f ε)
        ≤ (∑ p ∈ P, C_int p * ε ^ ((1 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd q * ε ^ ((1 : ℝ) / analyticOrderNatAt f q)) := hL_ub
      _ ≤ (∑ p ∈ P, C_int p * ε ^ ((1 : ℝ) / κ)) + (∑ q ∈ Q, C_bd q * ε ^ ((1 : ℝ) / κ)) :=
          add_le_add
            (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (hrpow_le (Finset.mem_union_left Q hp) zero_le_one) (hC_int p hp).1.le)
            (Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
              (hrpow_le (Finset.mem_union_right P hq) zero_le_one) (hC_bd q hq).1.le)
      _ = ((∑ p ∈ P, C_int p) + (∑ q ∈ Q, C_bd q)) * ε ^ ((1 : ℝ) / κ) := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ C * ε ^ ((1 : ℝ) / κ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.1.le _)
  · calc volume.real (sublevelSet f ε)
        ≤ (∑ p ∈ P, C_int' p * ε ^ ((2 : ℝ) / analyticOrderNatAt f p)) +
          (∑ q ∈ Q, C_bd' q * ε ^ ((2 : ℝ) / analyticOrderNatAt f q)) := hS_ub
      _ ≤ (∑ p ∈ P, C_int' p * ε ^ ((2 : ℝ) / κ)) + (∑ q ∈ Q, C_bd' q * ε ^ ((2 : ℝ) / κ)) :=
          add_le_add
            (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
              (hrpow_le (Finset.mem_union_left Q hp) zero_le_two) (hC_int p hp).2.le)
            (Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
              (hrpow_le (Finset.mem_union_right P hq) zero_le_two) (hC_bd q hq).2.le)
      _ = ((∑ p ∈ P, C_int' p) + (∑ q ∈ Q, C_bd' q)) * ε ^ ((2 : ℝ) / κ) := by
          simp only [← Finset.sum_mul]; ring
      _ ≤ C * ε ^ ((2 : ℝ) / κ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.1.le _)

/-- **Localized single-zero ball asymptotics**: on any disk `Metric.ball c R` whose closure
`Metric.closedBall c R ⊆ U` contains `c` as the unique zero of `f` (with multiplicity
`m := analyticOrderNatAt f c > 0`), `∫_{ball c R ∩ {|f|=ε}} ‖f'‖ dμH[1] = 2π m ε + o(ε)` and
`μH[1].real {z ∈ ball c R | ‖f z‖ = ε} ≤ C ε^(1/m)` for small `ε > 0`. -/
theorem theorem_level_set_ball_unique_zero
    {U : Set ℂ} {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hUo : IsOpen U)
    (hU : Metric.closedBall c R ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hfc : f c = 0) (huniq : ∀ z ∈ Metric.closedBall c R, f z = 0 → z = c) :
    let m : ℕ := analyticOrderNatAt f c
    (fun ε : ℝ ↦
        (∫ z in {z ∈ Metric.ball c R | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1]) -
          2 * Real.pi * (m : ℝ) * ε) =o[𝓝[>] 0] id ∧
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (μH[1]).real {z ∈ Metric.ball c R | ‖f z‖ = ε} ≤ C * ε ^ ((1 : ℝ) / m) := by
  intro m
  let φ : ℂ → ℂ := fun w ↦ c + (R : ℂ) * w
  let f_scaled : ℂ → ℂ := f ∘ φ
  let U' : Set ℂ := φ ⁻¹' U
  have hφ_cont : Continuous φ := continuous_const.add (continuous_const.mul continuous_id)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_const c).add ((differentiable_const (R : ℂ)).mul differentiable_id)
  have hφ_ball : ∀ w, w ∈ Metric.ball (0 : ℂ) 1 ↔ φ w ∈ Metric.ball c R := fun w ↦ by
    rw [Metric.mem_ball, dist_zero_right, Metric.mem_ball, dist_eq_norm]
    simp only [φ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact ⟨fun hw ↦ by nlinarith, fun hw ↦ by nlinarith⟩
  have hφ_cl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, φ w ∈ Metric.closedBall c R := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_eq_norm, show φ w - c = (R : ℂ) * w by simp [φ], norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have hU' : Metric.closedBall (0 : ℂ) 1 ⊆ U' := fun w hw ↦ hU (hφ_cl w hw)
  have hf' : DifferentiableOn ℂ f_scaled U' :=
    hf.comp hφ_diff.differentiableOn (mapsTo_preimage _ _)
  have hf'0 : ∃ w ∈ Metric.closedBall (0 : ℂ) 1, f_scaled w ≠ 0 := by
    refine ⟨1, by simp [Metric.mem_closedBall], fun h0 ↦ ?_⟩
    have hR0 : (R : ℂ) = 0 := by
      simpa [φ] using huniq (φ 1) (hφ_cl 1 (by simp [Metric.mem_closedBall])) h0
    exact hR.ne' (Complex.ofReal_eq_zero.mp hR0)
  have hP' : (({0} : Finset ℂ) : Set ℂ) = {w ∈ Metric.ball (0 : ℂ) 1 | f_scaled w = 0} := by
    ext w; simp only [Finset.coe_singleton, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨Metric.mem_ball_self one_pos, by simpa [f_scaled, φ] using hfc⟩
    · rintro ⟨hw1, hfw⟩
      have hRw : (R : ℂ) * w = 0 := by
        simpa [φ] using huniq (φ w) (hφ_cl w (ball_subset_closedBall hw1)) hfw
      exact (mul_eq_zero.mp hRw).resolve_left (Complex.ofReal_ne_zero.mpr hR.ne')
  have hQ' : ((∅ : Finset ℂ) : Set ℂ) = {w ∈ Metric.sphere (0 : ℂ) 1 | f_scaled w = 0} := by
    ext w; simp only [Finset.coe_empty, mem_empty_iff_false, mem_ofPred_eq, false_iff, not_and]
    intro hw1 hfw
    have hRw : (R : ℂ) * w = 0 := by
      simpa [φ] using huniq (φ w) (hφ_cl w (sphere_subset_closedBall hw1)) hfw
    have hw0 := (mul_eq_zero.mp hRw).resolve_left (Complex.ofReal_ne_zero.mpr hR.ne')
    rw [hw0, Metric.mem_sphere, dist_zero_right, norm_zero] at hw1; norm_num at hw1
  have hφ_deriv : ∀ w, HasDerivAt φ (R : ℂ) w := fun w ↦ by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id w).const_mul (R : ℂ)).const_add c
  have hord_eq : analyticOrderNatAt f_scaled 0 = m := by
    have h1 : analyticOrderAt f_scaled 0 = analyticOrderAt f c := by
      have h0 : φ 0 = c := by simp [φ]
      rw [← h0]
      exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := φ)
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
        (by rw [(hφ_deriv 0).deriv]; exact Complex.ofReal_ne_zero.mpr hR.ne')
    simp only [analyticOrderNatAt, h1, m]
  have hμ_scale : ∀ s : Set ℂ, μH[1] (φ '' s) = ENNReal.ofReal R * μH[1] s := fun s ↦ by
    have himg : φ '' s = (fun z ↦ c + z) '' ((R : ℝ) • s) := by
      ext y; simp only [mem_image, Set.mem_smul_set, φ, Complex.real_smul]
      exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨(R : ℂ) * w, ⟨w, hw, rfl⟩, h⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩
    rw [himg, (isometry_add_left c).hausdorffMeasure_image (Or.inl zero_le_one),
      Measure.hausdorffMeasure_smul₀ zero_le_one hR.ne', ENNReal.smul_def, smul_eq_mul,
      NNReal.rpow_one, Real.nnNorm_of_nonneg hR.le, ENNReal.ofReal_eq_coe_nnreal hR.le]
  let φ_homeo : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (R : ℂ) (Complex.ofReal_ne_zero.mpr hR.ne')).trans (Homeomorph.addLeft c)
  have hφ_homeo_coe : (φ_homeo : ℂ → ℂ) = φ := by ext w; simp [φ_homeo, φ]
  have hmap_μ : Measure.map φ (ENNReal.ofReal R • μH[1]) = μH[1] := by
    ext t ht; rw [Measure.map_apply hφ_cont.measurable ht, smul_apply, smul_eq_mul, ← hμ_scale,
      (by rw [← hφ_homeo_coe]; exact φ_homeo.surjective.image_preimage t : φ '' (φ ⁻¹' t) = t)]
  have h_set_img : ∀ ε : ℝ, φ '' levelSet f_scaled ε = {z ∈ Metric.ball c R | ‖f z‖ = ε} := by
    intro ε; ext z
    simp only [mem_image, mem_levelSet_iff, mem_ofPred_eq, f_scaled, Function.comp_apply]
    refine ⟨fun ⟨w, ⟨hw1, hfw⟩, h⟩ ↦ h ▸
        ⟨(hφ_ball w).mp (by simpa only [Metric.mem_ball, dist_zero_right] using hw1), hfw⟩,
      fun ⟨hz, hfz⟩ ↦ ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, φ w = z := by rw [← hφ_homeo_coe]; exact φ_homeo.surjective z
    exact ⟨w, ⟨by simpa only [Metric.mem_ball, dist_zero_right] using (hφ_ball w).mpr hz, hfz⟩, rfl⟩
  have h_int_eq : ∀ ε : ℝ,
      ∫ z in {z ∈ Metric.ball c R | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1] =
        ∫ w in levelSet f_scaled ε, ‖deriv f_scaled w‖ ∂μH[1] := by
    intro ε
    have hme : MeasurableEmbedding φ := by
      rw [← hφ_homeo_coe]; exact φ_homeo.toMeasurableEquiv.measurableEmbedding
    conv_lhs => rw [← hmap_μ]
    rw [← h_set_img ε, hme.setIntegral_map (fun z ↦ ‖deriv f z‖) (φ '' levelSet f_scaled ε),
      hme.injective.preimage_image, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal hR.le, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (by
      rw [levelSet_def]; exact measurableSet_norm_eq_of_isOpen Metric.isOpen_ball
        (hf'.continuousOn.mono (ball_subset_closedBall.trans hU')) ε) fun w hw ↦ ?_
    have hwU : φ w ∈ U := hU (ball_subset_closedBall ((hφ_ball w).mp
      (by simpa only [Metric.mem_ball, dist_zero_right] using (mem_levelSet_iff.mp hw).1)))
    have hd_comp : HasDerivAt f_scaled (deriv f (φ w) * (R : ℂ)) w :=
      (hf.differentiableAt (hUo.mem_nhds hwU)).hasDerivAt.comp w (hφ_deriv w)
    rw [hd_comp.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm]
  obtain ⟨hL_o, _⟩ := theorem_level_set_asymptotics (hUo.preimage hφ_cont) hU' hf' hf'0 hP' hQ'
  have hL_o' : (fun ε : ℝ ↦ (∫ z in {z ∈ Metric.ball c R | ‖f z‖ = ε}, ‖deriv f z‖ ∂μH[1]) -
      2 * Real.pi * (m : ℝ) * ε) =o[𝓝[>] 0] id :=
    hL_o.congr' (Eventually.of_forall fun ε ↦ by
      simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero, hord_eq, h_int_eq])
      EventuallyEq.rfl
  obtain ⟨C, hC, ε₀, hε₀, h_ub⟩ :=
    corollary_uniform_level_set_bounds (hUo.preimage hφ_cont) hU' hf' hf'0 hP' hQ' ⟨0, by simp⟩
  refine ⟨hL_o', R * C, mul_pos hR hC, ε₀, hε₀, fun ε hε ↦ ?_⟩
  rw [← h_set_img ε, measureReal_def, hμ_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hR.le, ← measureReal_def]
  have hbd := (h_ub ε hε).1; simp only [Finset.union_empty, Finset.sup_singleton, hord_eq] at hbd
  calc R * (μH[1]).real (levelSet f_scaled ε)
      ≤ R * (C * ε ^ ((1 : ℝ) / m)) := mul_le_mul_of_nonneg_left hbd hR.le
    _ = (R * C) * ε ^ ((1 : ℝ) / m) := by ring

end MainTheorems

end Papers.arxiv_2609_02601
