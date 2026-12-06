module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. L. O'Neil, F. M. Tangerman, J. J. P.
   Veerman, "Complete Expanding Interval Maps are Mixing", arXiv:2610.36292v1,
   https://arxiv.org/abs/2610.36292v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2610_36292.Distortion

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Existence, Uniqueness, and Ergodicity of the Invariant Measure

This module establishes existence, uniqueness, and ergodicity of the invariant probability measure
for complete expanding interval maps: existence
of a strictly positive Lipschitz-continuous invariant probability density via Cesàro averages of
the Ruelle–Perron–Frobenius operator and Arzelà–Ascoli compactness, ergodicity with respect to
Lebesgue measure and the invariant measure via the 1D Lebesgue density theorem and uniform
Rényi–Adler distortion, and Radon–Nikodym uniqueness of the absolutely continuous invariant
probability measure, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36292.FundamentalPartition.exists_invariant_density`: existence of a
  strictly positive Lipschitz-continuous fixed point of `transferOp` with unit integral.
* `Papers.arxiv_2610_36292.FundamentalPartition.invariantDensity`,
  `Papers.arxiv_2610_36292.FundamentalPartition.invariantMeasure`: invariant density and ACIP
  attached to a countable fundamental partition.
* `Papers.arxiv_2610_36292.FundamentalPartition.ergodic_invariantMeasure`: ergodicity of `T` with
  respect to `P.invariantMeasure`.
* `Papers.arxiv_2610_36292.existsUnique_invariant_measure`: existence and uniqueness of the
  ergodic invariant probability measure with positive bounded continuous density.
* `Papers.arxiv_2610_36292.IsCEIM.invariantMeasure`,
  `Papers.arxiv_2610_36292.IsCEIM.invariantDensity`,
  `Papers.arxiv_2610_36292.IsCEIM.eq_invariantMeasure_of_absolutelyContinuous`: canonical
  ergodic ACIP, continuous invariant density, and uniqueness on `IsCEIM`.

## Source correspondence

* `thm:mix-ergodic` in `arXiv:2610.36292v1` (`Mixing.tex`, lines 112–118):
  `existsUnique_invariant_measure`, `IsCEIM.invariantMeasure`, `IsCEIM.invariantDensity`,
  `IsCEIM.ergodic_invariantMeasure`, `IsCEIM.eq_invariantMeasure_of_absolutelyContinuous`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_36292

namespace FundamentalPartition

variable {T : unitInterval → unitInterval} {ι : Type*} (P : FundamentalPartition T ι)

/-! ### Existence, ergodicity, and uniqueness of the invariant density -/

/-- Cesàro average of the RPF iterates of `1` over `0, …, N`:
`cesaroDensity N y = ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), nthTransferOp k 1 y`. -/
private noncomputable def cesaroDensity (N : ℕ) (y : unitInterval) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), P.nthTransferOp k (fun _ ↦ 1) y

private theorem continuous_cesaroDensity [Countable ι] (N : ℕ) :
    Continuous (P.cesaroDensity N) :=
  continuous_const.mul <|
    continuous_finsetSum _ fun k _ ↦ P.continuous_nthTransferOp k continuous_const

private theorem cesaroDensity_bounds [Countable ι] (N : ℕ) (y : unitInterval) :
    P.distortionConst⁻¹ ≤ P.cesaroDensity N y ∧ P.cesaroDensity N y ≤ P.distortionConst := by
  have hN_pos : 0 < (N : ℝ) + 1 := by positivity
  have hk_bounds : ∀ k : ℕ,
      P.distortionConst⁻¹ ≤ P.nthTransferOp k (fun _ ↦ 1) y ∧
        P.nthTransferOp k (fun _ ↦ 1) y ≤ P.distortionConst := by
    intro k
    simpa [P.nthTransferOp_apply] using P.tsum_nthInvJac_bounds k y
  constructor
  · rw [cesaroDensity, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hN_pos]
    calc
      P.distortionConst⁻¹ * ((N : ℝ) + 1) =
          ∑ _k ∈ Finset.range (N + 1), P.distortionConst⁻¹ := by
        simp [Finset.card_range, mul_comm]
      _ ≤ ∑ k ∈ Finset.range (N + 1), P.nthTransferOp k (fun _ ↦ 1) y :=
        Finset.sum_le_sum fun k _ ↦ (hk_bounds k).1
  · rw [cesaroDensity, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hN_pos]
    calc
      ∑ k ∈ Finset.range (N + 1), P.nthTransferOp k (fun _ ↦ 1) y ≤
          ∑ _k ∈ Finset.range (N + 1), P.distortionConst :=
        Finset.sum_le_sum fun k _ ↦ (hk_bounds k).2
      _ = P.distortionConst * ((N : ℝ) + 1) := by
        simp [Finset.card_range, mul_comm]

private theorem abs_cesaroDensity_sub_le [Countable ι] (N : ℕ) (y y' : unitInterval) :
    |P.cesaroDensity N y - P.cesaroDensity N y'| ≤
      P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| := by
  have hN_pos : 0 < (N : ℝ) + 1 := by positivity
  rw [cesaroDensity, cesaroDensity, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hN_pos), inv_mul_le_iff₀ hN_pos]
  calc
    |∑ k ∈ Finset.range (N + 1),
        (P.nthTransferOp k (fun _ ↦ 1) y - P.nthTransferOp k (fun _ ↦ 1) y')| ≤
      ∑ k ∈ Finset.range (N + 1),
        |P.nthTransferOp k (fun _ ↦ 1) y - P.nthTransferOp k (fun _ ↦ 1) y'| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (N + 1), P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| :=
      Finset.sum_le_sum fun k _ ↦ P.abs_nthTransferOp_one_sub_le k y y'
    _ = ((N : ℝ) + 1) * (P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)|) := by
      simp [Finset.card_range]

private theorem integral_cesaroDensity [Countable ι] (N : ℕ) :
    ∫ y, P.cesaroDensity N y = 1 := by
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  unfold cesaroDensity
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [P.integral_nthTransferOp_one]
    simp [Finset.card_range, inv_mul_cancel₀ hN_ne]
  · intro k _
    exact (P.continuous_nthTransferOp k continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)


/-- Existence of a positive, Lipschitz-continuous fixed point `ρ` of `P.transferOp` with unit
integral, bounded between `distortionConst⁻¹` and `distortionConst`. -/
theorem exists_invariant_density [Countable ι] :
    ∃ ρ : C(unitInterval, ℝ),
      (∀ y, P.distortionConst⁻¹ ≤ ρ y ∧ ρ y ≤ P.distortionConst) ∧
      (∀ y y', |ρ y - ρ y'| ≤ P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)|) ∧
      (∫ y, ρ y = 1) ∧
      (∀ y, P.transferOp ρ y = ρ y) := by
  let F : ℕ → BoundedContinuousFunction unitInterval ℝ := fun N ↦
    BoundedContinuousFunction.mkOfCompact ⟨P.cesaroDensity N, P.continuous_cesaroDensity N⟩
  let A : Set (BoundedContinuousFunction unitInterval ℝ) := Set.range F
  have hA_in : ∀ (g : BoundedContinuousFunction unitInterval ℝ) (y : unitInterval),
      g ∈ A → g y ∈ Set.Icc P.distortionConst⁻¹ P.distortionConst := by
    rintro _ y ⟨N, rfl⟩; exact P.cesaroDensity_bounds N y
  have hA_equi : Equicontinuous (fun g : A ↦ (g.1 : unitInterval → ℝ)) := by
    refine Metric.equicontinuous_of_continuity_modulus
      (fun t ↦ P.distortionConst ^ 2 * t) ?_ _ ?_
    · have h0 := ((continuous_id (X := ℝ)).const_mul (P.distortionConst ^ 2)).tendsto 0
      simpa using h0
    · rintro y y' ⟨_, ⟨N, rfl⟩⟩
      simpa [F, BoundedContinuousFunction.mkOfCompact_apply, Real.dist_eq, Subtype.dist_eq] using
        P.abs_cesaroDensity_sub_le N y y'
  have hK_compact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc P.distortionConst⁻¹ P.distortionConst)
      isCompact_Icc A hA_in hA_equi
  obtain ⟨ρ_bcf, _, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq fun N ↦ subset_closure ⟨N, rfl⟩
  let ρ : C(unitInterval, ℝ) := ρ_bcf.toContinuousMap
  have hptwise : ∀ y : unitInterval, Tendsto (fun k ↦ P.cesaroDensity (φ k) y) atTop (𝓝 (ρ y)) :=
    fun y ↦ (BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto _ |>.comp hφ_lim
  have hρ_bounds : ∀ y, P.distortionConst⁻¹ ≤ ρ y ∧ ρ y ≤ P.distortionConst := fun y ↦
    ⟨ge_of_tendsto (hptwise y)
        (Filter.Eventually.of_forall fun _ ↦ (P.cesaroDensity_bounds _ y).1),
      le_of_tendsto (hptwise y)
        (Filter.Eventually.of_forall fun _ ↦ (P.cesaroDensity_bounds _ y).2)⟩
  have hρ_lip : ∀ y y', |ρ y - ρ y'| ≤ P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| :=
    fun y y' ↦ le_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp ((hptwise y).sub (hptwise y')))
      (Filter.Eventually.of_forall fun k ↦ P.abs_cesaroDensity_sub_le (φ k) y y')
  have hρ_int : ∫ y, ρ y = 1 := by
    have hlim_int : Tendsto (fun k ↦ ∫ y, P.cesaroDensity (φ k) y) atTop (𝓝 (∫ y, ρ y)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ P.distortionConst)
        (fun k ↦ (P.continuous_cesaroDensity (φ k)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
        (Filter.Eventually.of_forall hptwise)
      rw [Real.norm_eq_abs, abs_of_pos ((inv_pos.mpr P.distortionConst_pos).trans_le
        (P.cesaroDensity_bounds (φ k) y).1)]
      exact (P.cesaroDensity_bounds (φ k) y).2
    exact tendsto_nhds_unique hlim_int
      (tendsto_const_nhds.congr fun k ↦ (P.integral_cesaroDensity (φ k)).symm)
  have hρ_fix : ∀ y, P.transferOp ρ y = ρ y := by
    intro y
    have h_tannery :
        Tendsto (fun k ↦ P.transferOp (P.cesaroDensity (φ k)) y) atTop
          (𝓝 (P.transferOp ρ y)) := by
      simp_rw [P.transferOp_eq_nthTransferOp_one, P.nthTransferOp_apply]
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun w : Fin 1 → ι ↦ P.distortionConst * P.nthInvJac 1 w y)
        ((P.summable_nthInvJac 1 y).mul_left P.distortionConst)
        (fun w ↦ (hptwise (P.nthInvBranch 1 w y)).mul_const _)
        (Filter.Eventually.of_forall fun k w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nthInvJac_nonneg 1 w y),
        abs_of_pos ((inv_pos.mpr P.distortionConst_pos).trans_le
          (P.cesaroDensity_bounds (φ k) _).1)]
      exact mul_le_mul_of_nonneg_right (P.cesaroDensity_bounds (φ k) _).2
        (P.nthInvJac_nonneg 1 w y)
    have h_tele : ∀ N : ℕ,
        |P.transferOp (P.cesaroDensity N) y - P.cesaroDensity N y| ≤
          (2 * P.distortionConst) / ((N : ℝ) + 1) := by
      intro N
      have hN_pos : 0 < (N : ℝ) + 1 := by positivity
      have hL_ces : P.transferOp (P.cesaroDensity N) y =
          ((N : ℝ) + 1)⁻¹ *
            ∑ k ∈ Finset.range (N + 1), P.nthTransferOp (k + 1) (fun _ ↦ 1) y := by
        rw [P.transferOp_eq_nthTransferOp_one, P.nthTransferOp_apply]
        have h_term : ∀ w : Fin 1 → ι,
            P.cesaroDensity N (P.nthInvBranch 1 w y) * P.nthInvJac 1 w y =
              ((N : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1),
                P.nthTransferOp k (fun _ ↦ 1) (P.nthInvBranch 1 w y) *
                  P.nthInvJac 1 w y := by
          intro w
          simp [cesaroDensity, mul_assoc, Finset.sum_mul]
        simp_rw [h_term, tsum_mul_left]
        congr 1
        rw [Summable.tsum_finsetSum]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hiter_k := P.iterate_transferOp_eq_nthTransferOp k (f := fun _ ↦ 1) (B := 1)
            (fun _ ↦ by simp)
          have hiter_k1 := P.iterate_transferOp_eq_nthTransferOp (k + 1) (f := fun _ ↦ 1) (B := 1)
            (fun _ ↦ by simp)
          have hstep : P.nthTransferOp 1 (P.nthTransferOp k (fun _ ↦ 1)) =
              P.nthTransferOp (k + 1) (fun _ ↦ 1) := by
            rw [← P.transferOp_eq_nthTransferOp_one, ← hiter_k,
              ← Function.iterate_succ_apply' P.transferOp k, hiter_k1]
          exact congrFun hstep y
        · intro k _
          have hk_bdd : ∀ x, |P.nthTransferOp k (fun _ ↦ 1) x| ≤ P.distortionConst := by
            intro x
            simpa using P.abs_nthTransferOp_le k (B := 1) (fun _ ↦ by simp) x
          exact P.summable_nthTransferOp 1 hk_bdd y
      rw [hL_ces, cesaroDensity, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun k ↦ P.nthTransferOp k (fun _ ↦ 1) y) (N + 1),
        abs_mul, abs_of_pos (inv_pos.mpr hN_pos), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
      have hN1_le : |P.nthTransferOp (N + 1) (fun _ ↦ 1) y| ≤ P.distortionConst := by
        simpa using P.abs_nthTransferOp_le (N + 1) (B := 1) (fun _ ↦ by simp) y
      have h0_eq : P.nthTransferOp 0 (fun _ ↦ 1) y = 1 := by simp
      rw [h0_eq]
      have h1_le : (1 : ℝ) ≤ P.distortionConst := P.one_lt_distortionConst.le
      calc
        |P.nthTransferOp (N + 1) (fun _ ↦ 1) y - 1| ≤
            |P.nthTransferOp (N + 1) (fun _ ↦ 1) y| + |1| := abs_sub _ _
        _ ≤ P.distortionConst + P.distortionConst := by
          rw [abs_one]; linarith
        _ = 2 * P.distortionConst := (two_mul _).symm
    have h_diff_zero :
        Tendsto (fun k ↦ P.transferOp (P.cesaroDensity (φ k)) y - P.cesaroDensity (φ k) y)
          atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k ↦ (2 * P.distortionConst) / ((φ k : ℝ) + 1))
        (Filter.Eventually.of_forall fun k ↦ by
          simpa [Real.norm_eq_abs] using h_tele (φ k)) ?_
      have hinv : Tendsto (fun k ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using hinv.const_mul (2 * P.distortionConst)
    have h_lim_diff := h_tannery.sub (hptwise y)
    have h_zero := tendsto_nhds_unique h_lim_diff h_diff_zero
    exact sub_eq_zero.mp h_zero
  exact ⟨ρ, hρ_bounds, hρ_lip, hρ_int, hρ_fix⟩

/-- Chosen positive Lipschitz-continuous invariant density `ρ` for `P`. -/
@[nolint defsWithUnderscore]
noncomputable def invariantDensity [Countable ι] : C(unitInterval, ℝ) :=
  P.exists_invariant_density.choose

/-- Two-sided Rényi bounds `distortionConst⁻¹ ≤ invariantDensity y ≤ distortionConst`. -/
theorem invariantDensity_bounds [Countable ι] (y : unitInterval) :
    P.distortionConst⁻¹ ≤ P.invariantDensity y ∧ P.invariantDensity y ≤ P.distortionConst :=
  P.exists_invariant_density.choose_spec.1 y

/-- Strict positivity of `P.invariantDensity`. -/
theorem invariantDensity_pos [Countable ι] (y : unitInterval) :
    0 < P.invariantDensity y :=
  (inv_pos.mpr P.distortionConst_pos).trans_le (P.invariantDensity_bounds y).1

/-- Nonnegativity of `P.invariantDensity`. -/
theorem invariantDensity_nonneg [Countable ι] (y : unitInterval) :
    0 ≤ P.invariantDensity y :=
  (P.invariantDensity_pos y).le

/-- Lipschitz continuity of `P.invariantDensity` with constant `distortionConst ^ 2`. -/
theorem abs_invariantDensity_sub_le [Countable ι] (y y' : unitInterval) :
    |P.invariantDensity y - P.invariantDensity y'| ≤
      P.distortionConst ^ 2 * |(y : ℝ) - (y' : ℝ)| :=
  P.exists_invariant_density.choose_spec.2.1 y y'

/-- Unit-mass normalization `∫ y, P.invariantDensity y = 1`. -/
theorem integral_invariantDensity [Countable ι] :
    ∫ y, P.invariantDensity y = 1 :=
  P.exists_invariant_density.choose_spec.2.2.1

/-- Fixed-point equation `P.transferOp P.invariantDensity y = P.invariantDensity y`. -/
@[simp, grind =]
theorem transferOp_invariantDensity [Countable ι] (y : unitInterval) :
    P.transferOp P.invariantDensity y = P.invariantDensity y :=
  P.exists_invariant_density.choose_spec.2.2.2 y

/-- Absolutely continuous probability measure `μ = volume.withDensity (ofReal ∘ invariantDensity)`
associated to `P`. -/
@[nolint defsWithUnderscore]
noncomputable def invariantMeasure [Countable ι] : Measure unitInterval :=
  volume.withDensity fun y ↦ ENNReal.ofReal (P.invariantDensity y)

/-- `P.invariantMeasure` is a probability measure on `unitInterval`. -/
theorem isProbabilityMeasure_invariantMeasure [Countable ι] :
    IsProbabilityMeasure P.invariantMeasure := by
  constructor
  rw [invariantMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (P.invariantDensity.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall P.invariantDensity_nonneg),
    P.integral_invariantDensity, ENNReal.ofReal_one]

/-- `P.invariantMeasure` is `T`-invariant (`MeasurePreserving T`). -/
theorem measurePreserving_invariantMeasure [Countable ι] :
    MeasurePreserving T P.invariantMeasure P.invariantMeasure := by
  refine ⟨P.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply P.measurable hE, invariantMeasure,
    withDensity_apply _ (hE.preimage P.measurable), withDensity_apply _ hE]
  have hint_ρ : Integrable P.invariantDensity volume :=
    P.invariantDensity.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ.integrableOn
      (Filter.Eventually.of_forall P.invariantDensity_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hint_ρ.integrableOn
      (Filter.Eventually.of_forall P.invariantDensity_nonneg)]
  congr 1
  have h1 := P.setIntegral_nthTransferOp 1 P.invariantDensity.continuous.measurable
    (B := P.distortionConst)
    (fun x ↦ by
      rw [abs_of_pos (P.invariantDensity_pos x)]
      exact (P.invariantDensity_bounds x).2) hE
  have hfix : P.nthTransferOp 1 P.invariantDensity = P.invariantDensity := by
    rw [← P.transferOp_eq_nthTransferOp_one]
    ext y; exact P.transferOp_invariantDensity y
  rw [hfix, Function.iterate_one] at h1
  exact h1.symm

/-- Equivalence of `P.invariantMeasure` and Lebesgue `volume` on `unitInterval`
(`invariantMeasure ≪ volume` and `volume ≪ invariantMeasure`). -/
theorem absolutelyContinuous_invariantMeasure_iff [Countable ι] :
    P.invariantMeasure ≪ volume ∧ volume ≪ P.invariantMeasure := by
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  exact withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp P.invariantDensity.continuous.measurable).aemeasurable
    (Filter.Eventually.of_forall fun y ↦
      (ENNReal.ofReal_pos.mpr (P.invariantDensity_pos y)).ne')

/-- Knopp / Rényi / Lebesgue-density ergodicity theorem: `T` is pre-ergodic with respect to
Lebesgue `volume` on `unitInterval`. -/
theorem preErgodic_volume [Countable ι] (P : FundamentalPartition T ι) :
    PreErgodic T (volume : Measure unitInterval) := by
  have hqmp : QuasiMeasurePreserving T volume volume := by
    have hmp := P.measurePreserving_invariantMeasure
    obtain ⟨hac1, hac2⟩ := P.absolutelyContinuous_invariantMeasure_iff
    refine ⟨P.measurable.aemeasurable, ?_⟩
    exact ((Measure.AbsolutelyContinuous.map hac2 P.measurable).trans
      hmp.map_eq.absolutelyContinuous).trans hac1
  refine PreErgodic.of_preimage_eq hqmp fun E hE hTE_eq ↦ ?_
  obtain ⟨E₀, hE₀_meas, hE_ae⟩ := hE
  rw [eventuallyEmptyOrUniv_iff']
  by_contra h_neither
  push Not at h_neither
  obtain ⟨hE_ne_empty, hE_ne_univ⟩ := h_neither
  have hE₀_ne_empty : ¬ E₀ =ᵐ[volume] ∅ := fun h ↦ hE_ne_empty (hE_ae.trans h)
  have hE₀_ne_univ : ¬ E₀ =ᵐ[volume] univ := fun h ↦ hE_ne_univ (hE_ae.trans h)
  have hE₀_pos : 0 < volume E₀ := by
    by_contra h0
    apply hE₀_ne_empty
    rw [ae_eq_empty]
    exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hE₀c_pos : 0 < volume E₀ᶜ := by
    by_contra h0
    apply hE₀_ne_univ
    rw [ae_eq_univ]
    exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hE₀c_real_pos : 0 < volume.real E₀ᶜ :=
    ENNReal.toReal_pos hE₀c_pos.ne' (measure_ne_top _ _)
  have hE₀c_ae : E₀ᶜ =ᵐ[volume] Eᶜ := by
    filter_upwards [hE_ae] with x hx
    exact not_congr hx.symm
  have hpre_ae : ∀ {A B : Set unitInterval}, A =ᵐ[volume] B → T ⁻¹' A =ᵐ[volume] T ⁻¹' B := by
    intro A B hAB
    rw [ae_eq_set] at hAB ⊢
    exact ⟨hqmp.preimage_null hAB.1, hqmp.preimage_null hAB.2⟩
  have h_iter_pre : ∀ n : ℕ, T^[n] ⁻¹' E₀ᶜ =ᵐ[volume] E₀ᶜ := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, Set.preimage_id]
      rw [ae_eq_set]
      simp
    | succ m ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      refine (hpre_ae ih).trans ((hpre_ae hE₀c_ae).trans ?_)
      rw [Set.preimage_compl, hTE_eq]
      exact hE₀c_ae.symm
  have h_unif_compl : ∀ (n : ℕ) (w : Fin n → ι),
      P.distortionConst⁻¹ * volume.real E₀ᶜ * (P.nthRight n w - P.nthLeft n w) ≤
        volume.real (((Subtype.val : unitInterval → ℝ) ⁻¹' P.nthOpenInterval n w) ∩ E₀ᶜ) := by
    intro n w
    let O_w : Set unitInterval := (Subtype.val : unitInterval → ℝ) ⁻¹' P.nthOpenInterval n w
    have hOw_meas : MeasurableSet O_w := measurableSet_Ioo.preimage measurable_subtype_coe
    let ind : unitInterval → ℝ := O_w.indicator fun _ ↦ 1
    have hind_meas : Measurable ind := measurable_const.indicator hOw_meas
    have hind_bdd : ∀ x, |ind x| ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ O_w <;> simp [ind, hx]
    have h_cov := P.setIntegral_nthTransferOp n hind_meas hind_bdd hE₀_meas.compl
    rw [setIntegral_congr_set (h_iter_pre n)] at h_cov
    have hrhs_eq : ∫ x in E₀ᶜ, ind x = volume.real (O_w ∩ E₀ᶜ) := by
      rw [setIntegral_indicator hOw_meas, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
    have hlhs_ge : P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w) * volume.real E₀ᶜ ≤
        ∫ y in E₀ᶜ, P.nthTransferOp n ind y := by
      let Ec_open : Set unitInterval := E₀ᶜ ∩ {y : unitInterval | (y : ℝ) ∈ Set.Ioo (0 : ℝ) 1}
      have hEc_open_meas : MeasurableSet Ec_open :=
        hE₀_meas.compl.inter (measurableSet_Ioo.preimage measurable_subtype_coe)
      have hEc_diff_null : volume (E₀ᶜ \ Ec_open) = 0 := by
        have hsub : E₀ᶜ \ Ec_open ⊆ {(0 : unitInterval), 1} := by
          intro y ⟨hyEc, hynot⟩
          have hy_not_Ioo : (y : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hynot ⟨hyEc, h⟩
          rcases eq_or_lt_of_le y.2.1 with h0 | h0
          · left; exact Subtype.ext h0.symm
          · rcases eq_or_lt_of_le y.2.2 with h1 | h1
            · right; exact Subtype.ext h1
            · exact False.elim (hy_not_Ioo ⟨h0, h1⟩)
        exact (((Set.countable_singleton (1 : unitInterval)).insert 0).mono hsub).measure_zero
          volume
      have hEc_ae : (Ec_open : Set unitInterval) =ᵐ[volume] E₀ᶜ := by
        refine ae_eq_set.mpr ⟨?_, hEc_diff_null⟩
        have hemp : Ec_open \ E₀ᶜ = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2 hx.1.1
        rw [hemp, measure_empty]
      have h_int_eq : ∫ y in E₀ᶜ, P.nthTransferOp n ind y =
          ∫ y in Ec_open, P.nthTransferOp n ind y := (setIntegral_congr_set hEc_ae).symm
      have h_vol_eq : volume.real E₀ᶜ = volume.real Ec_open := by
        simp only [measureReal_def, measure_congr hEc_ae]
      rw [h_int_eq, h_vol_eq]
      have h_eq_jac : ∀ y ∈ Ec_open, P.nthTransferOp n ind y = P.nthInvJac n w y := by
        intro y ⟨_, hy01⟩
        have hw_mem : P.nthInvBranch n w y ∈ O_w := by
          change (P.nthInvBranch n w y : ℝ) ∈ P.nthOpenInterval n w
          rw [← P.image_nthInvBranch_Ioo n w]
          exact ⟨y, hy01, rfl⟩
        have hw'_not : ∀ w' : Fin n → ι, w' ≠ w → P.nthInvBranch n w' y ∉ O_w := by
          intro w' hw' hmem
          have hmem' : (P.nthInvBranch n w' y : ℝ) ∈ P.nthOpenInterval n w' := by
            rw [← P.image_nthInvBranch_Ioo n w']
            exact ⟨y, hy01, rfl⟩
          exact Set.disjoint_left.mp (P.pairwise_disjoint_nthOpenInterval n hw') hmem' hmem
        rw [P.nthTransferOp_apply, tsum_eq_single w]
        · simp [ind, hw_mem]
        · intro w' hw'; simp [ind, hw'_not w' hw']
      rw [setIntegral_congr_fun hEc_open_meas h_eq_jac]
      have hint_jac : IntegrableOn (P.nthInvJac n w) Ec_open volume :=
        ((P.continuous_nthInvJac n w).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn
      calc
        P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w) * volume.real Ec_open =
            ∫ _ in Ec_open, P.distortionConst⁻¹ * (P.nthRight n w - P.nthLeft n w) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Ec_open, P.nthInvJac n w y :=
          setIntegral_mono_on (integrable_const _) hint_jac hEc_open_meas fun y _ ↦
            P.inv_distortionConst_mul_length_le_nthInvJac n w y
    linarith [h_cov, hrhs_eq, hlhs_ge]
  let ER : Set ℝ := (Subtype.val : unitInterval → ℝ) '' E₀
  have hER_meas : MeasurableSet ER :=
    unitInterval.measurableEmbedding_coe.measurableSet_image' hE₀_meas
  have hER_pos : 0 < volume ER := by
    rwa [← unitInterval.volume_apply]
  let Bad : Set ℝ := ⋃ n : ℕ, (Set.Icc (0 : ℝ) 1 \ ⋃ w : Fin n → ι, P.nthOpenInterval n w)
  have hBad_null : volume Bad = 0 :=
    (Set.countable_iUnion fun n ↦ P.countable_sdiff_iUnion_nthOpenInterval n).measure_zero volume
  have h_dens_ae :=
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) ER 1
  rw [ae_restrict_iff' hER_meas] at h_dens_ae
  let Good : Set ℝ := {x : ℝ |
      ∀ (c δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ j in atTop, x ∈ Metric.closedBall (c j) (1 * δ j)) →
        Tendsto (fun j ↦ volume (ER ∩ Metric.closedBall (c j) (δ j)) /
          volume (Metric.closedBall (c j) (δ j))) atTop (𝓝 1)} \ Bad
  have h_good_pos : 0 < volume (ER ∩ Good) := by
    have h1 : ∀ᵐ x ∂volume, x ∉ Bad := compl_mem_ae_iff.mpr hBad_null
    have h_ae_good : ∀ᵐ x ∂volume, x ∈ ER → x ∈ Good := by
      filter_upwards [h_dens_ae, h1] with x hx_dens hx_bad hxE
      exact ⟨fun c δ hδ hmem ↦ hx_dens hxE c δ hδ hmem, hx_bad⟩
    have h_eq : volume (ER ∩ Good) = volume ER := by
      refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
      · have hemp : (ER ∩ Good) \ ER = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2 hx.1.1
        rw [hemp, measure_empty]
      · rw [ae_iff] at h_ae_good
        refine measure_mono_null (fun x ⟨hxE, hxnot⟩ ↦ ?_) h_ae_good
        exact fun h ↦ hxnot ⟨hxE, h hxE⟩
    rwa [h_eq]
  obtain ⟨z₀, hz₀E, hz₀_dens, hz₀_not_bad⟩ := nonempty_of_measure_ne_zero h_good_pos.ne'
  have h_ex_w : ∀ n : ℕ, ∃ w : Fin n → ι, z₀ ∈ P.nthOpenInterval n w := by
    intro n
    rcases hz₀E with ⟨x₀, _, rfl⟩
    by_contra hnone
    push Not at hnone
    apply hz₀_not_bad
    exact Set.mem_iUnion.mpr ⟨n, x₀.2, fun hmem ↦ by
      rcases Set.mem_iUnion.mp hmem with ⟨w, hw⟩
      exact hnone w hw⟩
  choose wn hwn using h_ex_w
  let c : ℕ → ℝ := fun n ↦ (P.nthLeft n (wn n) + P.nthRight n (wn n)) / 2
  let δ : ℕ → ℝ := fun n ↦ (P.nthRight n (wn n) - P.nthLeft n (wn n)) / 2
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦
    half_pos (sub_pos.mpr (P.nthLeft_lt_nthRight n (wn n)))
  have hball_eq : ∀ n, Metric.closedBall (c n) (δ n) = P.nthInterval n (wn n) := by
    intro n
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> simp [c, δ] <;> ring
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hδ_pos⟩
    refine squeeze_zero (fun n ↦ (hδ_pos n).le)
      (fun n ↦ half_le_self (sub_nonneg.mpr (P.nthLeft_le_nthRight n (wn n))) |>.trans
        (P.nthInterval_length_le n (wn n))) ?_
    have hinv_rate : Tendsto (fun n : ℕ ↦ (P.expRate⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr P.expRate_pos.le)
        (inv_lt_one_of_one_lt₀ P.one_lt_expRate)
    have h_eq_fn : (fun n : ℕ ↦ (P.expConst * P.expRate ^ n)⁻¹) =
        fun n : ℕ ↦ P.expConst⁻¹ * (P.expRate⁻¹) ^ n := by
      ext n; rw [mul_inv, inv_pow]
    rw [h_eq_fn]
    simpa using hinv_rate.const_mul P.expConst⁻¹
  have hz₀_in_ball : ∀ᶠ n in atTop, z₀ ∈ Metric.closedBall (c n) (1 * δ n) := by
    refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [one_mul, hball_eq n]
    exact Ioo_subset_Icc_self (hwn n)
  have h_tendsto_one := hz₀_dens c δ hδ_lim hz₀_in_ball
  have h_ratio_le : ∀ n : ℕ,
      (volume (ER ∩ Metric.closedBall (c n) (δ n)) /
          volume (Metric.closedBall (c n) (δ n))).toReal ≤
        1 - P.distortionConst⁻¹ * volume.real E₀ᶜ := by
    intro n
    rw [hball_eq n]
    let In := P.nthInterval n (wn n)
    let On := P.nthOpenInterval n (wn n)
    have hlen_n : 0 < P.nthRight n (wn n) - P.nthLeft n (wn n) :=
      sub_pos.mpr (P.nthLeft_lt_nthRight n (wn n))
    have hvol_In : volume In = ENNReal.ofReal (P.nthRight n (wn n) - P.nthLeft n (wn n)) :=
      Real.volume_Icc
    let Compl_n : Set ℝ :=
      (Subtype.val : unitInterval → ℝ) ''
        (((Subtype.val : unitInterval → ℝ) ⁻¹' On) ∩ E₀ᶜ)
    have hCompl_meas : MeasurableSet Compl_n :=
      unitInterval.measurableEmbedding_coe.measurableSet_image'
        ((measurableSet_Ioo.preimage measurable_subtype_coe).inter hE₀_meas.compl)
    have hCompl_sub : Compl_n ⊆ In := by
      rintro _ ⟨x, ⟨hxOn, _⟩, rfl⟩
      exact Ioo_subset_Icc_self hxOn
    have hDisj : Disjoint (ER ∩ In) Compl_n := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨x₁, hx₁E, h1⟩, _⟩ ⟨x₂, ⟨_, hx₂Ec⟩, h2⟩
      have hx12 : x₁ = x₂ := Subtype.ext (h1.trans h2.symm)
      exact hx₂Ec (hx12 ▸ hx₁E)
    have h_sum_le : volume (ER ∩ In) + volume Compl_n ≤ volume In := by
      rw [← measure_union hDisj hCompl_meas]
      exact measure_mono (union_subset inter_subset_right hCompl_sub)
    have hIn_fin : volume In ≠ ⊤ := by rw [hvol_In]; exact ENNReal.ofReal_ne_top
    have hCompl_real : volume.real Compl_n =
        volume.real (((Subtype.val : unitInterval → ℝ) ⁻¹' On) ∩ E₀ᶜ) := by
      simp only [Compl_n, measureReal_def, unitInterval.volume_apply]
    have hIn_real : volume.real In = P.nthRight n (wn n) - P.nthLeft n (wn n) := by
      rw [measureReal_def, hvol_In, ENNReal.toReal_ofReal hlen_n.le]
    have h_add_real :
        volume.real (ER ∩ In) + volume.real Compl_n ≤ volume.real In := by
      have h1_fin : volume (ER ∩ In) ≠ ⊤ :=
        ne_top_of_le_ne_top hIn_fin (measure_mono inter_subset_right)
      have h2_fin : volume Compl_n ≠ ⊤ :=
        ne_top_of_le_ne_top hIn_fin (measure_mono hCompl_sub)
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add h1_fin h2_fin]
      exact ENNReal.toReal_mono hIn_fin h_sum_le
    have h_compl_ge := h_unif_compl n (wn n)
    rw [← hCompl_real, ← hIn_real] at h_compl_ge
    have h_er_le :
        volume.real (ER ∩ In) ≤
          (1 - P.distortionConst⁻¹ * volume.real E₀ᶜ) * volume.real In := by
      nlinarith
    have hIn_real_pos : 0 < volume.real In := by linarith
    have h_toReal_div :
        (volume (ER ∩ In) / volume In).toReal =
          volume.real (ER ∩ In) / volume.real In := by
      rw [ENNReal.toReal_div, measureReal_def, measureReal_def]
    rw [h_toReal_div, div_le_iff₀ hIn_real_pos]
    exact h_er_le
  have h_lim_real :
      Tendsto (fun n ↦ (volume (ER ∩ Metric.closedBall (c n) (δ n)) /
          volume (Metric.closedBall (c n) (δ n))).toReal) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h_tendsto_one
  have h_one_le : (1 : ℝ) ≤ 1 - P.distortionConst⁻¹ * volume.real E₀ᶜ :=
    le_of_tendsto h_lim_real (Filter.Eventually.of_forall h_ratio_le)
  have h_pos_prod : 0 < P.distortionConst⁻¹ * volume.real E₀ᶜ :=
    mul_pos (inv_pos.mpr P.distortionConst_pos) hE₀c_real_pos
  linarith

/-- Ergodicity of `T` with respect to `P.invariantMeasure`. -/
theorem ergodic_invariantMeasure [Countable ι] : Ergodic T P.invariantMeasure := by
  refine ⟨P.measurePreserving_invariantMeasure, ⟨fun s hs hfs ↦ ?_⟩⟩
  obtain ⟨hac1, hac2⟩ := P.absolutelyContinuous_invariantMeasure_iff
  have hs_vol : NullMeasurableSet s volume := hs.mono_ac hac2
  have hfs_vol : T ⁻¹' s =ᵐ[volume] s :=
    ae_eq_set.mpr ⟨hac2 (ae_eq_set.mp hfs).1, hac2 (ae_eq_set.mp hfs).2⟩
  rcases P.preErgodic_volume.ae_empty_or_univ hs_vol hfs_vol with h0 | h1
  · exact eventuallyEmptyOrUniv_iff'.mpr
      (Or.inl (ae_eq_set.mpr ⟨hac1 (ae_eq_set.mp h0).1, hac1 (ae_eq_set.mp h0).2⟩))
  · exact eventuallyEmptyOrUniv_iff'.mpr
      (Or.inr (ae_eq_set.mpr ⟨hac1 (ae_eq_set.mp h1).1, hac1 (ae_eq_set.mp h1).2⟩))

/-- Uniqueness of the absolutely continuous `T`-invariant probability measure: any probability
measure `ν` on `unitInterval` with `MeasurePreserving T ν ν` and `ν ≪ volume` equals
`P.invariantMeasure`. -/
theorem eq_invariantMeasure_of_absolutelyContinuous [Countable ι]
    (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (hν_inv : MeasurePreserving T ν ν) (hν_ac : ν ≪ volume) :
    ν = P.invariantMeasure := by
  have := P.isProbabilityMeasure_invariantMeasure
  exact P.ergodic_invariantMeasure.eq_of_absolutelyContinuous hν_inv
    (hν_ac.trans P.absolutelyContinuous_invariantMeasure_iff.2)

/-- Dichotomy for any ergodic `T`-invariant probability measure `ν` on `unitInterval`: either
`ν = P.invariantMeasure` or `ν` is mutually singular with respect to Lebesgue `volume`. -/
theorem eq_invariantMeasure_or_mutuallySingular_of_ergodic [Countable ι]
    (ν : Measure unitInterval) [IsProbabilityMeasure ν] (hν : Ergodic T ν) :
    ν = P.invariantMeasure ∨ Measure.MutuallySingular ν (volume : Measure unitInterval) := by
  have := P.isProbabilityMeasure_invariantMeasure
  have hμ := P.ergodic_invariantMeasure
  obtain ⟨hac1, hac2⟩ := P.absolutelyContinuous_invariantMeasure_iff
  set μ_ac := P.invariantMeasure.withDensity (ν.rnDeriv P.invariantMeasure)
  set μ_s := ν.singularPart P.invariantMeasure
  have hdecomp : μ_ac + μ_s = ν := Measure.rnDeriv_add_singularPart ν P.invariantMeasure
  by_cases hac_zero : μ_ac Set.univ = 0
  · right
    have hμac_eq0 : μ_ac = 0 := Measure.measure_univ_eq_zero.mp hac_zero
    have hν_eq_s : ν = μ_s := by rw [← hdecomp, hμac_eq0, zero_add]
    rw [hν_eq_s]
    exact (ν.mutuallySingular_singularPart P.invariantMeasure).mono_ac
      Measure.AbsolutelyContinuous.rfl hac2
  · left
    have hmp_ac : MeasurePreserving T μ_ac μ_ac :=
      hν.toMeasurePreserving.withDensity_rnDeriv hμ.toMeasurePreserving
    have hμac_le_ν : μ_ac ≤ ν := by
      rw [← hdecomp]; exact Measure.le_add_right le_rfl
    have hμac_ac_ν : μ_ac ≪ ν := Measure.absolutelyContinuous_of_le hμac_le_ν
    have : IsFiniteMeasure μ_ac := isFiniteMeasure_of_le ν hμac_le_ν
    obtain ⟨c, hc⟩ := hν.eq_smul_of_absolutelyContinuous hmp_ac hμac_ac_ν
    have hc_ne0 : c ≠ 0 := by
      intro hc0
      apply hac_zero
      rw [hc, hc0, zero_smul, FunLike.coe_zero, Pi.zero_apply]
    have hc_ne_top : c ≠ ⊤ := by
      intro hctop
      have htop : μ_ac Set.univ = ⊤ := by
        rw [hc, hctop, smul_apply, measure_univ, smul_eq_mul, ENNReal.top_mul one_ne_zero]
      exact measure_ne_top μ_ac Set.univ htop
    have hν_ac_μ : ν ≪ P.invariantMeasure := by
      have h_inv : c⁻¹ • μ_ac = ν := by
        rw [hc, smul_smul, ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, one_smul]
      rw [← h_inv]
      exact (withDensity_absolutelyContinuous _ _).smul_left c⁻¹
    exact P.eq_invariantMeasure_of_absolutelyContinuous ν hν.toMeasurePreserving
      (hν_ac_μ.trans hac1)

/-- Uniqueness of the continuous invariant probability density: if `q : C(unitInterval, ℝ)` is
nonnegative with `∫ x, q x = 1` and `volume.withDensity (ofReal ∘ q)` is `T`-invariant, then
`q = P.invariantDensity`. -/
theorem eq_invariantDensity_of_continuous [Countable ι] (q : C(unitInterval, ℝ))
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : ∫ x, q x = 1)
    (hq_inv : MeasurePreserving T
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (q x))) :
    q = P.invariantDensity := by
  let ν : Measure unitInterval := volume.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall hq_nonneg),
      hq_int, ENNReal.ofReal_one]
  have hν_eq : ν = P.invariantMeasure :=
    P.eq_invariantMeasure_of_absolutelyContinuous ν hq_inv (withDensity_absolutelyContinuous _ _)
  have h_ae_enn :
      (fun x : unitInterval ↦ ENNReal.ofReal (q x)) =ᵐ[volume]
        fun x : unitInterval ↦ ENNReal.ofReal (P.invariantDensity x) :=
    (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp q.continuous.measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp P.invariantDensity.continuous.measurable).aemeasurable).mp
      hν_eq
  have h_ae_real : (q : unitInterval → ℝ) =ᵐ[volume] (P.invariantDensity : unitInterval → ℝ) := by
    filter_upwards [h_ae_enn] with x hx
    have h1 := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (hq_nonneg x),
      ENNReal.toReal_ofReal (P.invariantDensity_nonneg x)] at h1
  have : (volume : Measure unitInterval).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rcases hUne with ⟨x₀, hx₀⟩
    rcases isOpen_induced_iff.mp hU with ⟨W, hW_open, rfl⟩
    rcases Metric.isOpen_iff.mp hW_open (x₀ : ℝ) hx₀ with ⟨ε, hε, hball⟩
    have hx₀0 : 0 ≤ (x₀ : ℝ) := x₀.2.1
    have hx₀1 : (x₀ : ℝ) ≤ 1 := x₀.2.2
    set a := max (0 : ℝ) ((x₀ : ℝ) - ε / 2)
    set b := min (1 : ℝ) ((x₀ : ℝ) + ε / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have ha1 : a ≤ 1 := max_le zero_le_one (by linarith)
    have hb0 : 0 ≤ b := le_min zero_le_one (by linarith)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let ua : unitInterval := ⟨a, ha0, ha1⟩
    let ub : unitInterval := ⟨b, hb0, hb1⟩
    have hIcc_sub : Set.Icc ua ub ⊆ Subtype.val ⁻¹' W := by
      intro z hz
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hz1 : a ≤ (z : ℝ) := Subtype.coe_le_coe.mpr hz.1
      have hz2 : (z : ℝ) ≤ b := Subtype.coe_le_coe.mpr hz.2
      have ha_ge : (x₀ : ℝ) - ε / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ (x₀ : ℝ) + ε / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    intro hnull
    have hIcc_null := measure_mono_null hIcc_sub hnull
    rw [unitInterval.volume_Icc] at hIcc_null
    have hpos : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hpos.ne' hIcc_null
  ext x
  exact congrFun (Measure.eq_of_ae_eq h_ae_real q.continuous P.invariantDensity.continuous) x

end FundamentalPartition

/-! ### Main existence, uniqueness, and ergodicity theorem (`thm:mix-ergodic`) -/

/-- Existence and uniqueness of the ergodic invariant probability measure with positive bounded
continuous density for a complete expanding interval map `T : unitInterval → unitInterval`:
there is a unique `T`-invariant probability measure `m` on `unitInterval` having a continuous
density `μ : C(unitInterval, ℝ)` bounded away from zero and infinity (`K⁻¹ ≤ μ x ≤ K` for some
`K > 1`) and with respect to which `T` is ergodic. -/
theorem existsUnique_invariant_measure {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    ∃! m : Measure unitInterval,
      IsProbabilityMeasure m ∧
      MeasurePreserving T m m ∧
      (∃ μ : C(unitInterval, ℝ),
        (m = volume.withDensity fun x ↦ ENNReal.ofReal (μ x)) ∧
        ∃ K > 1, ∀ x : unitInterval, K⁻¹ ≤ μ x ∧ μ x ≤ K) ∧
      Ergodic T m := by
  rcases hT with ⟨ι, _, _, ⟨P⟩⟩
  refine ⟨P.invariantMeasure,
    ⟨P.isProbabilityMeasure_invariantMeasure,
      P.measurePreserving_invariantMeasure,
      ⟨P.invariantDensity, rfl, P.distortionConst, P.one_lt_distortionConst,
        P.invariantDensity_bounds⟩,
      P.ergodic_invariantMeasure⟩, ?_⟩
  rintro ν ⟨hν_prob, hν_inv, ⟨_, rfl, _⟩, _⟩
  exact P.eq_invariantMeasure_of_absolutelyContinuous _ hν_inv
    (withDensity_absolutelyContinuous _ _)

/-- Canonical absolutely continuous `T`-invariant probability measure of a complete expanding
interval map `T`. -/
@[nolint defsWithUnderscore]
noncomputable def IsCEIM.invariantMeasure {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    Measure unitInterval :=
  (existsUnique_invariant_measure hT).choose

/-- `hT.invariantMeasure` is a probability measure on `unitInterval`. -/
theorem IsCEIM.isProbabilityMeasure_invariantMeasure {T : unitInterval → unitInterval}
    (hT : IsCEIM T) :
    IsProbabilityMeasure hT.invariantMeasure :=
  (existsUnique_invariant_measure hT).choose_spec.1.1

/-- `hT.invariantMeasure` is `T`-invariant. -/
theorem IsCEIM.measurePreserving_invariantMeasure {T : unitInterval → unitInterval}
    (hT : IsCEIM T) :
    MeasurePreserving T hT.invariantMeasure hT.invariantMeasure :=
  (existsUnique_invariant_measure hT).choose_spec.1.2.1

/-- `T` is ergodic with respect to `hT.invariantMeasure`. -/
theorem IsCEIM.ergodic_invariantMeasure {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    Ergodic T hT.invariantMeasure :=
  (existsUnique_invariant_measure hT).choose_spec.1.2.2.2

/-- Canonical continuous invariant probability density `C(unitInterval, ℝ)` of a complete expanding
interval map `T`. -/
@[nolint defsWithUnderscore]
noncomputable def IsCEIM.invariantDensity {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    C(unitInterval, ℝ) :=
  (existsUnique_invariant_measure hT).choose_spec.1.2.2.1.choose

/-- `hT.invariantMeasure` equals `volume.withDensity (ofReal ∘ hT.invariantDensity)`. -/
theorem IsCEIM.invariantMeasure_eq_withDensity {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    hT.invariantMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (hT.invariantDensity x) :=
  (existsUnique_invariant_measure hT).choose_spec.1.2.2.1.choose_spec.1

/-- Two-sided uniform positive bounds on `hT.invariantDensity`. -/
theorem IsCEIM.exists_bounds_invariantDensity {T : unitInterval → unitInterval} (hT : IsCEIM T) :
    ∃ K > 1, ∀ x : unitInterval, K⁻¹ ≤ hT.invariantDensity x ∧ hT.invariantDensity x ≤ K :=
  (existsUnique_invariant_measure hT).choose_spec.1.2.2.1.choose_spec.2

/-- Strict positivity of `hT.invariantDensity`. -/
theorem IsCEIM.invariantDensity_pos {T : unitInterval → unitInterval} (hT : IsCEIM T)
    (x : unitInterval) :
    0 < hT.invariantDensity x := by
  obtain ⟨K, hK1, hK⟩ := hT.exists_bounds_invariantDensity
  exact (inv_pos.mpr (zero_lt_one.trans hK1)).trans_le (hK x).1

/-- Any `T`-invariant probability measure `ν` on `unitInterval` that is absolutely continuous with
respect to Lebesgue `volume` coincides with `hT.invariantMeasure`. -/
theorem IsCEIM.eq_invariantMeasure_of_absolutelyContinuous {T : unitInterval → unitInterval}
    (hT : IsCEIM T) (ν : Measure unitInterval) [IsProbabilityMeasure ν]
    (hν_inv : MeasurePreserving T ν ν) (hν_ac : ν ≪ volume) :
    ν = hT.invariantMeasure := by
  rcases hT with ⟨ι, _, _, ⟨P⟩⟩
  have h1 : ν = P.invariantMeasure :=
    P.eq_invariantMeasure_of_absolutelyContinuous ν hν_inv hν_ac
  have h2 : P.invariantMeasure =
      (existsUnique_invariant_measure ⟨ι, ‹_›, ‹_›, ⟨P⟩⟩).choose := by
    have := P.isProbabilityMeasure_invariantMeasure
    exact (existsUnique_invariant_measure ⟨ι, ‹_›, ‹_›, ⟨P⟩⟩).choose_spec.2 P.invariantMeasure
      ⟨P.isProbabilityMeasure_invariantMeasure, P.measurePreserving_invariantMeasure,
        ⟨P.invariantDensity, rfl, P.distortionConst, P.one_lt_distortionConst,
          P.invariantDensity_bounds⟩,
        P.ergodic_invariantMeasure⟩
  exact h1.trans h2

/-- Partition-independence of `invariantMeasure` and `invariantDensity`: for any countable
`FundamentalPartition P` of a CEIM `hT`, `P.invariantMeasure = hT.invariantMeasure` and
`P.invariantDensity = hT.invariantDensity`. -/
theorem IsCEIM.fundamentalPartition_invariant_eq {T : unitInterval → unitInterval} (hT : IsCEIM T)
    {ι : Type*} [Countable ι] (P : FundamentalPartition T ι) :
    P.invariantMeasure = hT.invariantMeasure ∧ P.invariantDensity = hT.invariantDensity := by
  have := P.isProbabilityMeasure_invariantMeasure
  have hmeas : P.invariantMeasure = hT.invariantMeasure :=
    (hT.eq_invariantMeasure_of_absolutelyContinuous P.invariantMeasure
      P.measurePreserving_invariantMeasure (P.absolutelyContinuous_invariantMeasure_iff).1)
  refine ⟨hmeas, (P.eq_invariantDensity_of_continuous hT.invariantDensity ?_ ?_ ?_).symm⟩
  · intro x; exact (hT.invariantDensity_pos x).le
  · have hprob := hT.isProbabilityMeasure_invariantMeasure
    rw [hT.invariantMeasure_eq_withDensity] at hprob
    have h1 := hprob.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (hT.invariantDensity.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall fun x ↦ (hT.invariantDensity_pos x).le)] at h1
    have h_int_nonneg : 0 ≤ ∫ x, hT.invariantDensity x :=
      integral_nonneg fun x ↦ (hT.invariantDensity_pos x).le
    have := congrArg ENNReal.toReal h1
    simpa [ENNReal.toReal_ofReal h_int_nonneg] using this
  · rw [← hT.invariantMeasure_eq_withDensity]
    exact hT.measurePreserving_invariantMeasure

end Papers.arxiv_2610_36292
