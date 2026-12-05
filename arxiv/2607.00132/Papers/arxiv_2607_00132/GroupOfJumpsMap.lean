module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Minchev, "On a moment determinacy
   conjecture of Bertoin and Yor", arXiv:2607.00132v1, https://arxiv.org/abs/2607.00132v1, DOI:
   https://doi.org/10.1214/26-ecp829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Frozen-Jump Map and Preimage Lebesgue Bound

Deterministic analysis for the group-of-jumps density lower bound (`fig:group`,
`eq:scale`, `eq:lipschitz`, and `eq:preimage`) in Martin Minchev,
*"On a moment determinacy conjecture of Bertoin and Yor"* (`arXiv:2607.00132`).

## Main declarations

* `Papers.«arxiv-2607.00132».scaleLevel` and `Papers.«arxiv-2607.00132».scaleInterval`:
  the geometric scales `ℓ_m = L * exp (-a * m)` and disjoint intervals
  `ℐ_m = (ℓ_m, ℓ_{m - 1}]` (`eq:scale`).
* `Papers.«arxiv-2607.00132».frozenJumpPart` and `Papers.«arxiv-2607.00132».frozenExpFunc`:
  the deterministic map `t ↦ F_m(t)` obtained by freezing the small-jump path `η`, the relative
  jump offsets `σ`, the selected jump sizes `z`, and the terminal exponential functional `I'`,
  varying only the first selected jump time `t`.
* `Papers.«arxiv-2607.00132».frozenExpFunc_mono`,
  `Papers.«arxiv-2607.00132».frozenExpFunc_lipschitz`,
  `Papers.«arxiv-2607.00132».frozenExpFunc_left_lt`, and
  `Papers.«arxiv-2607.00132».frozenExpFunc_right_gt`:
  monotonicity, `exp K * m`-Lipschitz continuity (`eq:lipschitz`), and endpoint crossing
  estimates across `ℐ_m`.
* `Papers.«arxiv-2607.00132».volume_preimage_frozenExpFunc_ge`:
  the preimage Lebesgue measure lower bound (`eq:preimage`) for all measurable
  `A ⊆ ℐ_m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_00132

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

section ScaleLevels

/-- The geometric scale `ℓ_m = L * exp (-a * m)` (`eq:scale`). -/
def scaleLevel (L a : ℝ) (m : ℕ) : ℝ := L * Real.exp (-a * (m : ℝ))

/-- Defining equation for `scaleLevel`. -/
theorem scaleLevel_def (L a : ℝ) (m : ℕ) :
    scaleLevel L a m = L * Real.exp (-a * (m : ℝ)) := (rfl)

/-- Every scale level is strictly positive when `0 < L`. -/
theorem scaleLevel_pos {L : ℝ} (hL : 0 < L) (a : ℝ) (m : ℕ) : 0 < scaleLevel L a m := by
  rw [scaleLevel_def]
  exact mul_pos hL (Real.exp_pos _)

/-- Relation `ℓ_{m - 1} = exp a * ℓ_m` for `m ≥ 1`. -/
theorem scaleLevel_pred_eq (L a : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    scaleLevel L a (m - 1) = Real.exp a * scaleLevel L a m := by
  simp only [scaleLevel_def, Nat.cast_pred hm]
  rw [show -a * ((m : ℝ) - 1) = a + -a * (m : ℝ) by ring, Real.exp_add]
  ring

/-- Strictly decreasing scale levels `ℓ_m < ℓ_{m - 1}` for `0 < L`, `0 < a`, `1 ≤ m`. -/
theorem scaleLevel_lt_pred {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    scaleLevel L a m < scaleLevel L a (m - 1) := by
  rw [scaleLevel_pred_eq L a hm]
  exact lt_mul_of_one_lt_left (scaleLevel_pos hL a m) (Real.one_lt_exp_iff.mpr ha)

/-- `scaleLevel L a` is antitone in `m` for `0 ≤ L` and `0 ≤ a`. -/
theorem scaleLevel_antitone {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) : Antitone (scaleLevel L a) :=
  fun _ _ hmn ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hmn) (neg_nonpos.mpr ha))) hL

/-- `scaleLevel L a m → 0` as `m → ∞` when `0 < a`. -/
theorem tendsto_scaleLevel_atTop (L : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (scaleLevel L a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ -a * (m : ℝ)) atTop atBot :=
    (tendsto_const_nhds (x := -a)).neg_mul_atTop (neg_neg_of_pos ha) tendsto_natCast_atTop_atTop
  rw [show scaleLevel L a = fun m : ℕ ↦ L * Real.exp (-a * (m : ℝ)) from
    funext (scaleLevel_def L a)]
  simpa using (tendsto_const_nhds (x := L)).mul (Real.tendsto_exp_atBot.comp h1)

/-- The half-open scale interval `ℐ_m = (ℓ_m, ℓ_{m - 1}]` (`eq:scale`). -/
def scaleInterval (L a : ℝ) (m : ℕ) : Set ℝ :=
  Set.Ioc (scaleLevel L a m) (scaleLevel L a (m - 1))

/-- Defining equation for `scaleInterval`. -/
theorem scaleInterval_def (L a : ℝ) (m : ℕ) :
    scaleInterval L a m = Set.Ioc (scaleLevel L a m) (scaleLevel L a (m - 1)) := (rfl)

/-- Every `scaleInterval L a m` is Borel measurable. -/
theorem measurableSet_scaleInterval (L a : ℝ) (m : ℕ) : MeasurableSet (scaleInterval L a m) :=
  measurableSet_Ioc

/-- The scale intervals `ℐ_m` (`m ≥ 1`) are pairwise disjoint. -/
theorem pairwiseDisjoint_scaleInterval {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint (scaleInterval L a) := by
  intro i hi j hj hij
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
  have h1 : scaleLevel L a (j - 1) ≤ scaleLevel L a i :=
    scaleLevel_antitone hL.le ha.le (Nat.le_pred_of_lt hlt)
  linarith [hyi.1, hyj.2]

/-- Every `y ∈ (0, ℓ_{m₀ - 1}]` belongs to the unique scale interval `ℐ_m` with
`m = ⌊log (L / y) / a⌋₊ + 1 ≥ m₀`. -/
theorem mem_scaleInterval_floor_of_mem_Ioc {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {m₀ : ℕ}
    (hm₀ : 1 ≤ m₀) {y : ℝ} (hy0 : 0 < y) (hy_le : y ≤ scaleLevel L a (m₀ - 1)) :
    m₀ ≤ ⌊Real.log (L / y) / a⌋₊ + 1 ∧ y ∈ scaleInterval L a (⌊Real.log (L / y) / a⌋₊ + 1) := by
  have hlog_ge : ((m₀ - 1 : ℕ) : ℝ) ≤ Real.log (L / y) / a := by
    rw [le_div_iff₀ ha, mul_comm]
    have hexp : Real.exp (a * ((m₀ - 1 : ℕ) : ℝ)) ≤ L / y := by
      rw [le_div_iff₀ hy0]
      calc Real.exp (a * ((m₀ - 1 : ℕ) : ℝ)) * y
          ≤ Real.exp (a * ((m₀ - 1 : ℕ) : ℝ)) * (L * Real.exp (-a * ((m₀ - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le
        _ = L := by
            rw [mul_left_comm, ← Real.exp_add,
              show a * ((m₀ - 1 : ℕ) : ℝ) + -a * ((m₀ - 1 : ℕ) : ℝ) = 0 by ring,
              Real.exp_zero, mul_one]
    calc a * ((m₀ - 1 : ℕ) : ℝ) = Real.log (Real.exp (a * ((m₀ - 1 : ℕ) : ℝ))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (L / y) := Real.log_le_log (Real.exp_pos _) hexp
  have hm_ge : m₀ - 1 ≤ ⌊Real.log (L / y) / a⌋₊ := Nat.le_floor hlog_ge
  let m := ⌊Real.log (L / y) / a⌋₊ + 1
  have hfl_nonneg : 0 ≤ Real.log (L / y) / a := (Nat.cast_nonneg _).trans hlog_ge
  have hlow : ((m - 1 : ℕ) : ℝ) ≤ Real.log (L / y) / a := by
    simpa [m] using Nat.floor_le hfl_nonneg
  have hhigh : Real.log (L / y) / a < (m : ℝ) := by
    simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.log (L / y) / a)
  rw [le_div_iff₀ ha, mul_comm] at hlow
  rw [div_lt_iff₀ ha, mul_comm] at hhigh
  have hLy_pos : 0 < L / y := div_pos hL hy0
  have hexp1 : Real.exp (a * ((m - 1 : ℕ) : ℝ)) ≤ L / y := by
    simpa [Real.exp_log hLy_pos] using Real.exp_le_exp.mpr hlow
  have hexp2 : L / y < Real.exp (a * (m : ℝ)) := by
    simpa [Real.exp_log hLy_pos] using Real.exp_lt_exp.mpr hhigh
  refine ⟨by omega, ?_, ?_⟩
  · change L * Real.exp (-a * (m : ℝ)) < y
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    rw [div_lt_iff₀ hy0] at hexp2
    linarith [mul_comm y (Real.exp (a * (m : ℝ)))]
  · change y ≤ L * Real.exp (-a * ((m - 1 : ℕ) : ℝ))
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    rw [le_div_iff₀ hy0] at hexp1
    linarith [mul_comm (Real.exp (a * ((m - 1 : ℕ) : ℝ))) y]

/-- If `y ∈ ℐ_m` (`1 ≤ m`), then `⌊log (L / y) / a⌋₊ + 1 = m`. -/
theorem floor_add_one_eq_of_mem_scaleInterval {L a : ℝ} (hL : 0 < L) (ha : 0 < a) {m : ℕ}
    (hm : 1 ≤ m) {y : ℝ} (hy : y ∈ scaleInterval L a m) :
    ⌊Real.log (L / y) / a⌋₊ + 1 = m := by
  have hy0 : 0 < y := (scaleLevel_pos hL a m).trans hy.1
  have hLy_pos : 0 < L / y := div_pos hL hy0
  have h1 : Real.exp (a * ((m - 1 : ℕ) : ℝ)) ≤ L / y := by
    rw [le_div_iff₀ hy0]
    have h2 : y ≤ L * (Real.exp (a * ((m - 1 : ℕ) : ℝ)))⁻¹ := by
      simpa [scaleLevel_def, Real.exp_neg, neg_mul] using hy.2
    simpa [mul_comm] using (le_mul_inv_iff₀ (Real.exp_pos _)).mp h2
  have h2 : L / y < Real.exp (a * (m : ℝ)) := by
    rw [div_lt_iff₀ hy0]
    have h3 : L * (Real.exp (a * (m : ℝ)))⁻¹ < y := by
      simpa [scaleLevel_def, Real.exp_neg, neg_mul] using hy.1
    simpa [mul_comm] using (inv_mul_lt_iff₀ (Real.exp_pos _)).mp (by rwa [mul_comm] at h3)
  have hfl1 : ((m - 1 : ℕ) : ℝ) ≤ Real.log (L / y) / a := by
    rw [le_div_iff₀ ha, mul_comm]
    calc a * ((m - 1 : ℕ) : ℝ) = Real.log (Real.exp (a * ((m - 1 : ℕ) : ℝ))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (L / y) := Real.log_le_log (Real.exp_pos _) h1
  have hfl2 : Real.log (L / y) / a < ((m - 1 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ ha, mul_comm, show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by
      rw [Nat.cast_pred hm]; ring]
    calc Real.log (L / y) < Real.log (Real.exp (a * (m : ℝ))) := Real.log_lt_log hLy_pos h2
      _ = a * (m : ℝ) := Real.log_exp _
  have hfl : ⌊Real.log (L / y) / a⌋₊ = m - 1 :=
    (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hfl1)).mpr ⟨hfl1, hfl2⟩
  omega

end ScaleLevels

section FrozenMap

/-- Deterministic jump contribution from `m` jumps with first jump at `t` and relative offsets
`σ j` (`j : Fin m`) with jump sizes `z j`. -/
def frozenJumpPart (m : ℕ) (σ z : Fin m → ℝ) (t s : ℝ) : ℝ :=
  ∑ j : Fin m, if t + σ j ≤ s then z j else 0

/-- Defining equation for `frozenJumpPart`. -/
theorem frozenJumpPart_def (m : ℕ) (σ z : Fin m → ℝ) (t s : ℝ) :
    frozenJumpPart m σ z t s = ∑ j : Fin m, if t + σ j ≤ s then z j else 0 := (rfl)

/-- `frozenJumpPart` is nonnegative when all jump sizes are nonnegative. -/
theorem frozenJumpPart_nonneg {m : ℕ} (σ : Fin m → ℝ) {z : Fin m → ℝ} (hz : ∀ j, 0 ≤ z j)
    (t s : ℝ) : 0 ≤ frozenJumpPart m σ z t s :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hz j; exact le_rfl]

/-- Delaying `t` only decreases `frozenJumpPart` pointwise. -/
theorem frozenJumpPart_antitone_t {m : ℕ} (σ : Fin m → ℝ) {z : Fin m → ℝ} (hz : ∀ j, 0 ≤ z j)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (s : ℝ) :
    frozenJumpPart m σ z t₂ s ≤ frozenJumpPart m σ z t₁ s :=
  Finset.sum_le_sum fun j _ ↦ by
    split_ifs with h2 h1
    · exact le_rfl
    · exact absurd (le_trans (by linarith) h2) h1
    · exact hz j
    · exact le_rfl

/-- `frozenJumpPart m σ z t` is measurable in `s`. -/
theorem measurable_frozenJumpPart (m : ℕ) (σ z : Fin m → ℝ) (t : ℝ) :
    Measurable (frozenJumpPart m σ z t) := by
  change Measurable fun s ↦ ∑ j : Fin m, if t + σ j ≤ s then z j else 0
  exact Finset.measurable_sum _ fun j _ ↦
    measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

/-- The deterministic map `t ↦ F_m(t)` obtained by freezing the small-jump path `η` on `[0, T]`,
offsets `σ`, jump sizes `z`, and terminal value `I'`. -/
def frozenExpFunc (T : ℝ) (η : ℝ → ℝ) (m : ℕ) (σ z : Fin m → ℝ) (I' t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..T, Real.exp (-(η s + frozenJumpPart m σ z t s))) +
    Real.exp (-(η T + ∑ j : Fin m, z j)) * I'

/-- Defining equation for `frozenExpFunc`. -/
theorem frozenExpFunc_def (T : ℝ) (η : ℝ → ℝ) (m : ℕ) (σ z : Fin m → ℝ) (I' t : ℝ) :
    frozenExpFunc T η m σ z I' t =
      (∫ s in (0 : ℝ)..T, Real.exp (-(η s + frozenJumpPart m σ z t s))) +
        Real.exp (-(η T + ∑ j : Fin m, z j)) * I' := (rfl)

/-- Integrability on `[0, T]` of the frozen integrand when `η` is bounded on `[0, T]` and
`exp (-η)` is `AEStronglyMeasurable` on `(0, T]`. -/
theorem intervalIntegrable_frozenExpFunc_integrand {T K : ℝ} (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s)) (volume.restrict (Set.Ioc 0 T)))
    (hη_bdd : ∀ s ∈ Set.Icc 0 T, |η s| ≤ K) {m : ℕ} (σ : Fin m → ℝ) {z : Fin m → ℝ}
    (hz : ∀ j, 0 ≤ z j) (t : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (-(η s + frozenJumpPart m σ z t s))) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hm : AEStronglyMeasurable
      (fun s ↦ Real.exp (-(η s + frozenJumpPart m σ z t s))) (volume.restrict (Set.Ioc 0 T)) := by
    have heq : (fun s ↦ Real.exp (-(η s + frozenJumpPart m σ z t s))) =
        fun s ↦ Real.exp (-η s) * Real.exp (-frozenJumpPart m σ z t s) := by
      ext s; rw [neg_add, Real.exp_add]
    exact heq ▸ hη_meas.mul
      ((Real.continuous_exp.measurable.comp
        (measurable_frozenJumpPart m σ z t).neg).aestronglyMeasurable)
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm (Real.exp K) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hηs := (abs_le.mp (hη_bdd s ⟨hs.1.le, hs.2⟩)).1
  have hJs := frozenJumpPart_nonneg σ hz t s
  linarith

/-- Monotonicity of `frozenExpFunc` in the first selected jump time `t`. -/
theorem frozenExpFunc_mono {T K : ℝ} (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s)) (volume.restrict (Set.Ioc 0 T)))
    (hη_bdd : ∀ s ∈ Set.Icc 0 T, |η s| ≤ K) {m : ℕ} (σ : Fin m → ℝ) {z : Fin m → ℝ}
    (hz : ∀ j, 0 ≤ z j) (I' : ℝ) :
    Monotone (frozenExpFunc T η m σ z I') := by
  intro t₁ t₂ ht
  simp only [frozenExpFunc_def]
  refine add_le_add ?_ le_rfl
  refine intervalIntegral.integral_mono_on hT
    (intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz t₁)
    (intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz t₂) fun s _ ↦ ?_
  exact Real.exp_le_exp.mpr (by linarith [frozenJumpPart_antitone_t σ hz ht s])

/-- `exp K * m`-Lipschitz upper bound for `frozenExpFunc` (`eq:lipschitz`). -/
theorem frozenExpFunc_lipschitz {T K : ℝ} (hT : 0 ≤ T) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s)) (volume.restrict (Set.Ioc 0 T)))
    (hη_bdd : ∀ s ∈ Set.Icc 0 T, |η s| ≤ K) {m : ℕ} (σ : Fin m → ℝ) {z : Fin m → ℝ}
    (hz : ∀ j, 0 ≤ z j) (I' : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    frozenExpFunc T η m σ z I' t₂ - frozenExpFunc T η m σ z I' t₁ ≤
      Real.exp K * (m : ℝ) * (t₂ - t₁) := by
  have hi1 := intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz t₁
  have hi2 := intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz t₂
  rw [frozenExpFunc_def, frozenExpFunc_def, add_sub_add_right_eq_sub,
    ← intervalIntegral.integral_sub hi2 hi1]
  let g (s : ℝ) : ℝ := ∑ j : Fin m, (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s
  have hg_int : ∀ j : Fin m,
      Integrable (fun s ↦ (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s)
        volume := fun j ↦ (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (hs := measure_Ico_lt_top.ne))
  have hg_sum_int : ∀ S : Finset (Fin m), Integrable (fun s ↦ ∑ j ∈ S,
      (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s) volume := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg_int a).add ih
  have hg_int_all : Integrable g volume := hg_sum_int Finset.univ
  have hg_interval : IntervalIntegrable g volume 0 T := hg_int_all.intervalIntegrable
  have hg_sum_eval : ∀ S : Finset (Fin m), (∫ s, ∑ j ∈ S,
      (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s) =
      ∑ j ∈ S, ∫ s, (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hg_int a) (hg_sum_int S), ih]
  have hpt : ∀ s ∈ Set.Icc 0 T,
      Real.exp (-(η s + frozenJumpPart m σ z t₂ s)) -
        Real.exp (-(η s + frozenJumpPart m σ z t₁ s)) ≤ g s := fun s hs ↦ by
    by_cases hex : ∃ j : Fin m, s ∈ Set.Ico (t₁ + σ j) (t₂ + σ j)
    · obtain ⟨j₀, hj₀⟩ := hex
      have hbd2 : Real.exp (-(η s + frozenJumpPart m σ z t₂ s)) ≤ Real.exp K :=
        Real.exp_le_exp.mpr <| by
          linarith [(abs_le.mp (hη_bdd s hs)).1, frozenJumpPart_nonneg σ hz t₂ s]
      have hsub : Real.exp (-(η s + frozenJumpPart m σ z t₂ s)) -
          Real.exp (-(η s + frozenJumpPart m σ z t₁ s)) ≤ Real.exp K := by
        linarith [Real.exp_pos (-(η s + frozenJumpPart m σ z t₁ s))]
      have hsingle : Real.exp K ≤ g s := by
        have hmem := Finset.mem_univ j₀
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤
            (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s :=
          fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos K).le) _
        calc Real.exp K
            = (Set.Ico (t₁ + σ j₀) (t₂ + σ j₀)).indicator (fun _ ↦ Real.exp K) s := by
              rw [Set.indicator_of_mem hj₀]
          _ ≤ ∑ j : Fin m, (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s :=
              Finset.single_le_sum hnonneg hmem
      exact hsub.trans hsingle
    · push Not at hex
      have hjump_eq : frozenJumpPart m σ z t₂ s = frozenJumpPart m σ z t₁ s := by
        simp only [frozenJumpPart_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hiff : t₂ + σ j ≤ s ↔ t₁ + σ j ≤ s := by
          refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
          by_contra! hlt
          exact hex j ⟨h, hlt⟩
        simp only [hiff]
      rw [hjump_eq, sub_self]
      exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos K).le) _
  have hint_le : ∫ s in (0 : ℝ)..T, (Real.exp (-(η s + frozenJumpPart m σ z t₂ s)) -
        Real.exp (-(η s + frozenJumpPart m σ z t₁ s))) ≤ ∫ s in (0 : ℝ)..T, g s :=
    intervalIntegral.integral_mono_on hT (hi2.sub hi1) hg_interval hpt
  have hg_le_full : ∫ s in (0 : ℝ)..T, g s ≤ ∫ s : ℝ, g s := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_le_integral hg_int_all
      (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos K).le) _)
  have hg_eval : ∫ s : ℝ, g s = Real.exp K * (m : ℝ) * (t₂ - t₁) := by
    dsimp only [g]
    rw [hg_sum_eval Finset.univ]
    have hterm (j : Fin m) :
        ∫ s : ℝ, (Set.Ico (t₁ + σ j) (t₂ + σ j)).indicator (fun _ ↦ Real.exp K) s =
          Real.exp K * (t₂ - t₁) := by
      rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
        show t₂ + σ j - (t₁ + σ j) = t₂ - t₁ by ring, max_eq_left (sub_nonneg.mpr ht),
        smul_eq_mul, mul_comm]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  exact hint_le.trans (hg_le_full.trans_eq hg_eval)

/-- Lower endpoint crossing bound `F_m(r₀ * ℓ_m) < ℓ_m` (`fig:group`). -/
theorem frozenExpFunc_left_lt {a K r₀ δ r₁ R M L : ℝ} {m : ℕ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hrr : r₀ ≤ r₁) (hR : R = r₁ + δ)
    (hM : 0 < M) (hL : 0 < L)
    (hc1 : Real.exp K * (r₀ + δ) < 1 / 4)
    (hc2 : Real.exp K * M ≤ L / 8)
    (hc3 : Real.exp (-a * (m : ℝ)) * (Real.exp K * R) < 1 / 4)
    {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s))
      (volume.restrict (Set.Ioc 0 (R * scaleLevel L a m))))
    (hη_bdd : ∀ s ∈ Set.Icc 0 (R * scaleLevel L a m), |η s| ≤ K)
    {σ z : Fin m → ℝ}
    (hσ : ∀ j, σ j ≤ δ * scaleLevel L a m)
    (hz : ∀ j, a ≤ z j)
    {I' : ℝ} (hI0 : 0 ≤ I') (hIM : I' ≤ M) :
    frozenExpFunc (R * scaleLevel L a m) η m σ z I' (r₀ * scaleLevel L a m) < scaleLevel L a m := by
  let ℓ := scaleLevel L a m
  let T := R * ℓ
  let u₀ := (r₀ + δ) * ℓ
  have hℓ : 0 < ℓ := scaleLevel_pos hL a m
  have hu0 : 0 ≤ u₀ := mul_nonneg (by linarith) hℓ.le
  have huT : u₀ ≤ T := mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  have hT : 0 ≤ T := hu0.trans huT
  have hz0 : ∀ j, 0 ≤ z j := fun j ↦ ha.le.trans (hz j)
  have hint := intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz0 (r₀ * ℓ)
  have hint1 := hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hu0, huT⟩)))
  have hint2 := hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hu0, huT⟩)))
  have hsplit : (∫ s in (0 : ℝ)..T, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s))) =
      (∫ s in (0 : ℝ)..u₀, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s))) +
        ∫ s in u₀..T, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpart1 :
      ∫ s in (0 : ℝ)..u₀, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s)) < ℓ / 4 := by
    have hbd1 : ∫ s in (0 : ℝ)..u₀, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s)) ≤
        ∫ _ in (0 : ℝ)..u₀, Real.exp K :=
      intervalIntegral.integral_mono_on hu0 hint1 intervalIntegrable_const fun s hs ↦
        Real.exp_le_exp.mpr <| by
          linarith [(abs_le.mp (hη_bdd s ⟨hs.1, hs.2.trans huT⟩)).1,
            frozenJumpPart_nonneg σ hz0 (r₀ * ℓ) s]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbd1
    calc ∫ s in (0 : ℝ)..u₀, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s))
        ≤ Real.exp K * u₀ := by linarith [hbd1]
      _ = (Real.exp K * (r₀ + δ)) * ℓ := by dsimp only [u₀]; ring
      _ < (1 / 4) * ℓ := mul_lt_mul_of_pos_right hc1 hℓ
      _ = ℓ / 4 := by ring
  have hpart2 : ∫ s in u₀..T, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s)) < ℓ / 4 := by
    have hsum_z : (m : ℝ) * a ≤ ∑ j : Fin m, z j := by
      calc (m : ℝ) * a = ∑ _ : Fin m, a := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin m, z j := Finset.sum_le_sum fun j _ ↦ hz j
    have hbd2 : ∫ s in u₀..T, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s)) ≤
        ∫ _ in u₀..T, Real.exp K * Real.exp (-a * (m : ℝ)) := by
      refine intervalIntegral.integral_mono_on huT hint2 intervalIntegrable_const fun s hs ↦ ?_
      have hj_eq : frozenJumpPart m σ z (r₀ * ℓ) s = ∑ j : Fin m, z j := by
        simp only [frozenJumpPart_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [show r₀ * ℓ + σ j ≤ s by have := hσ j; dsimp only [u₀] at hs; linarith [hs.1]]
      rw [hj_eq]
      calc Real.exp (-(η s + ∑ j : Fin m, z j))
          ≤ Real.exp (K - (m : ℝ) * a) := Real.exp_le_exp.mpr
            (by linarith [(abs_le.mp (hη_bdd s ⟨hu0.trans hs.1, hs.2⟩)).1, hsum_z])
        _ = Real.exp K * Real.exp (-a * (m : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, show -((m : ℝ) * a) = -a * (m : ℝ) by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd2
    calc ∫ s in u₀..T, Real.exp (-(η s + frozenJumpPart m σ z (r₀ * ℓ) s))
        ≤ (T - u₀) * (Real.exp K * Real.exp (-a * (m : ℝ))) := hbd2
      _ ≤ T * (Real.exp K * Real.exp (-a * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (sub_le_self T hu0) (by positivity)
      _ = (Real.exp (-a * (m : ℝ)) * (Real.exp K * R)) * ℓ := by dsimp only [T]; ring
      _ < (1 / 4) * ℓ := mul_lt_mul_of_pos_right hc3 hℓ
      _ = ℓ / 4 := by ring
  have hpart3 : Real.exp (-(η T + ∑ j : Fin m, z j)) * I' ≤ ℓ / 8 := by
    have hsum_z : (m : ℝ) * a ≤ ∑ j : Fin m, z j := by
      calc (m : ℝ) * a = ∑ _ : Fin m, a := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j : Fin m, z j := Finset.sum_le_sum fun j _ ↦ hz j
    have hT_mem : T ∈ Set.Icc 0 (R * scaleLevel L a m) := ⟨hT, le_rfl⟩
    calc Real.exp (-(η T + ∑ j : Fin m, z j)) * I'
        ≤ Real.exp (K + -a * (m : ℝ)) * M := mul_le_mul
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hη_bdd T hT_mem)).1, hsum_z]))
          hIM hI0 (Real.exp_pos _).le
      _ = (Real.exp K * M / L) * ℓ := by
          rw [Real.exp_add]; dsimp only [ℓ]; rw [scaleLevel_def]; field_simp [hL.ne']
      _ ≤ (1 / 8) * ℓ := by
          refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr ?_) hℓ.le
          linarith
      _ = ℓ / 8 := by ring
  rw [frozenExpFunc_def, hsplit]
  linarith

/-- Upper endpoint crossing bound `ℓ_{m - 1} < F_m(r₁ * ℓ_m)` (`fig:group`). -/
theorem frozenExpFunc_right_gt {a K δ r₁ R L : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hr₁ : 0 < r₁) (hR : R = r₁ + δ) (hL : 0 < L) (hm : 1 ≤ m)
    (hc : Real.exp a < Real.exp (-K) * r₁)
    {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s))
      (volume.restrict (Set.Ioc 0 (R * scaleLevel L a m))))
    (hη_bdd : ∀ s ∈ Set.Icc 0 (R * scaleLevel L a m), |η s| ≤ K)
    {σ z : Fin m → ℝ}
    (hσ : ∀ j, 0 ≤ σ j) (hz : ∀ j, 0 ≤ z j)
    {I' : ℝ} (hI0 : 0 ≤ I') :
    scaleLevel L a (m - 1) <
      frozenExpFunc (R * scaleLevel L a m) η m σ z I' (r₁ * scaleLevel L a m) := by
  let ℓ := scaleLevel L a m
  let T := R * ℓ
  let u₁ := r₁ * ℓ
  have hℓ : 0 < ℓ := scaleLevel_pos hL a m
  have hu1 : 0 ≤ u₁ := mul_nonneg hr₁.le hℓ.le
  have huT : u₁ ≤ T := mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  have hT : 0 ≤ T := hu1.trans huT
  have hint := intervalIntegrable_frozenExpFunc_integrand hT hη_meas hη_bdd σ hz (r₁ * ℓ)
  have hint1 := hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hu1, huT⟩)))
  have hint2 := hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hu1, huT⟩)))
  have hsplit : (∫ s in (0 : ℝ)..T, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s))) =
      (∫ s in (0 : ℝ)..u₁, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s))) +
        ∫ s in u₁..T, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s)) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpart2 : 0 ≤ ∫ s in u₁..T, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s)) :=
    intervalIntegral.integral_nonneg huT fun _ _ ↦ (Real.exp_pos _).le
  have hpart3 : 0 ≤ Real.exp (-(η T + ∑ j : Fin m, z j)) * I' :=
    mul_nonneg (Real.exp_pos _).le hI0
  have hpart1 : scaleLevel L a (m - 1) <
      ∫ s in (0 : ℝ)..u₁, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s)) := by
    have hlow : ∫ _ in (0 : ℝ)..u₁, Real.exp (-K) ≤
        ∫ s in (0 : ℝ)..u₁, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s)) := by
      rw [intervalIntegral.integral_of_le hu1, intervalIntegral.integral_of_le hu1]
      refine setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu1).mp hint1) ?_
      have hne : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 u₁)), s ≠ u₁ := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with s hs _ hsu
        exact hs hsu
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with s hs hs_ne
      have hs_lt : s < u₁ := lt_of_le_of_ne hs.2 hs_ne
      have hjump0 : frozenJumpPart m σ z (r₁ * ℓ) s = 0 := by
        simp only [frozenJumpPart_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          simp [show ¬ (r₁ * ℓ + σ j ≤ s) by linarith [hσ j, hs_lt]]
      rw [hjump0, add_zero]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hη_bdd s ⟨hs.1.le, hs.2.trans huT⟩)).2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    calc scaleLevel L a (m - 1) = Real.exp a * ℓ := scaleLevel_pred_eq L a hm
      _ < (Real.exp (-K) * r₁) * ℓ := mul_lt_mul_of_pos_right hc hℓ
      _ = u₁ * Real.exp (-K) := by dsimp only [u₁]; ring
      _ ≤ ∫ s in (0 : ℝ)..u₁, Real.exp (-(η s + frozenJumpPart m σ z (r₁ * ℓ) s)) := hlow
  rw [frozenExpFunc_def, hsplit]
  linarith

end FrozenMap

section PreimageBound

/-- General preimage Lebesgue lower bound for monotone Lipschitz crossing maps on `[t₀, t₁]`,
proving `eq:preimage` across open intervals, arbitrary open subsets of `(ℓ₁, ℓ₂)`, and
arbitrary measurable subsets of `(ℓ₁, ℓ₂]` via outer regularity. -/
theorem volume_preimage_Icc_ge_of_monotoneOn_lipschitz
    {F : ℝ → ℝ} {t₀ t₁ ℓ₁ ℓ₂ C : ℝ} (ht : t₀ ≤ t₁) (hC : 0 < C)
    (hmono : MonotoneOn F (Set.Icc t₀ t₁))
    (hlip : ∀ x ∈ Set.Icc t₀ t₁, ∀ y ∈ Set.Icc t₀ t₁, x ≤ y → F y - F x ≤ C * (y - x))
    (hleft : F t₀ < ℓ₁) (hright : ℓ₂ < F t₁)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Set.Ioc ℓ₁ ℓ₂) :
    ENNReal.ofReal C⁻¹ * volume A ≤ volume {t ∈ Set.Icc t₀ t₁ | F t ∈ A} := by
  let clamp (t : ℝ) : ℝ := max t₀ (min t₁ t)
  let Fc (t : ℝ) : ℝ := F (clamp t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc t₀ t₁ :=
    ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hclamp_mono : Monotone clamp := fun _ _ hxy ↦
    max_le_max_left t₀ (min_le_min_left t₁ hxy)
  have hclamp_eq (t : ℝ) (h : t ∈ Set.Icc t₀ t₁) : clamp t = t := by
    dsimp only [clamp]
    rw [min_eq_right h.2, max_eq_right h.1]
  have hclamp_diff {x y : ℝ} (hxy : x ≤ y) : clamp y - clamp x ≤ y - x := by
    dsimp only [clamp]
    cases le_total t₁ x <;> cases le_total t₁ y <;> cases le_total t₀ (min t₁ x) <;>
      cases le_total t₀ (min t₁ y) <;> simp_all <;> linarith
  have hFc_mono : Monotone Fc := fun _ _ hxy ↦
    hmono (hclamp_mem _) (hclamp_mem _) (hclamp_mono hxy)
  have hFc_lip_le {x y : ℝ} (hxy : x ≤ y) : Fc y - Fc x ≤ C * (y - x) :=
    (hlip _ (hclamp_mem x) _ (hclamp_mem y) (hclamp_mono hxy)).trans
      (mul_le_mul_of_nonneg_left (hclamp_diff hxy) hC.le)
  have hFc_dist (x y : ℝ) : dist (Fc x) (Fc y) ≤ C * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hFc_mono hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hFc_lip_le hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (hFc_mono hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hFc_lip_le hyx
  have hFc_cont : Continuous Fc :=
    LipschitzWith.of_dist_le_mul (K := Real.toNNReal C)
      (fun x y ↦ by simpa [Real.coe_toNNReal C hC.le] using hFc_dist x y) |>.continuous
  have hFc_pre {S : Set ℝ} (hS : S ⊆ Set.Ioc ℓ₁ ℓ₂) :
      Fc ⁻¹' S = {t ∈ Set.Icc t₀ t₁ | F t ∈ S} := by
    ext t; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun htS ↦ ?_, fun ⟨htI, hFt⟩ ↦ by simpa [Fc, hclamp_eq t htI] using hFt⟩
    have hIoc := hS htS
    have ht0 : t₀ ≤ t := by
      by_contra! hlt
      have heq : Fc t = F t₀ := by
        dsimp only [Fc, clamp]; rw [min_eq_right (hlt.le.trans ht), max_eq_left hlt.le]
      linarith [heq ▸ hIoc.1]
    have ht1 : t ≤ t₁ := by
      by_contra! hgt
      have heq : Fc t = F t₁ := by
        dsimp only [Fc, clamp]; rw [min_eq_left hgt.le, max_eq_right ht]
      linarith [heq ▸ hIoc.2]
    exact ⟨⟨ht0, ht1⟩, by simpa [Fc, hclamp_eq t ⟨ht0, ht1⟩] using htS⟩
  have hstep1 : ∀ u v : ℝ, ℓ₁ ≤ u → v ≤ ℓ₂ →
      ENNReal.ofReal C⁻¹ * volume (Set.Ioo u v) ≤ volume (Fc ⁻¹' Set.Ioo u v) := by
    intro u v hu hv
    rcases le_or_gt v u with hvu | huv
    · rw [Set.Ioo_eq_empty (not_lt.mpr hvu), measure_empty, mul_zero]; exact bot_le
    · let S_u : Set ℝ := {t ∈ Set.Icc t₀ t₁ | Fc t ≤ u}
      let S_v : Set ℝ := {t ∈ Set.Icc t₀ t₁ | v ≤ Fc t}
      have hSu_ne : S_u.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, by
        simpa [Fc, hclamp_eq t₀ ⟨le_rfl, ht⟩] using (hleft.trans_le hu).le⟩
      have hSu_bd : BddAbove S_u := ⟨t₁, fun _ h ↦ h.1.2⟩
      have hSu_cl : IsClosed S_u := isClosed_Icc.inter (isClosed_le hFc_cont continuous_const)
      have ha_mem : sSup S_u ∈ S_u := hSu_cl.csSup_mem hSu_ne hSu_bd
      let a := sSup S_u
      have ha_lt1 : a < t₁ := lt_of_le_of_ne ha_mem.1.2 fun h1 ↦ by
        have hF1 : Fc t₁ = F t₁ := by simp [Fc, hclamp_eq t₁ ⟨ht, le_rfl⟩]
        have ha_le := ha_mem.2
        change Fc a ≤ u at ha_le
        rw [h1, hF1] at ha_le
        linarith
      have ha_eq : Fc a = u := by
        refine le_antisymm ha_mem.2 (not_lt.mp fun hlt ↦ ?_)
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hFc_cont.continuousAt
          ((u - Fc a) / 2) (by linarith)
        let t' := min t₁ (a + δ / 2)
        have hat' : a < t' := lt_min ha_lt1 (by linarith)
        have ht'_mem : t' ∈ Set.Icc t₀ t₁ := ⟨ha_mem.1.1.trans hat'.le, min_le_left _ _⟩
        have hdist : dist t' a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hat')]
          linarith [min_le_right t₁ (a + δ / 2)]
        have hFt' : Fc t' ≤ u := by
          have := (Real.dist_eq (Fc t') (Fc a) ▸ hball hdist)
          linarith [(abs_lt.mp this).2]
        exact hat'.not_ge (le_csSup hSu_bd ⟨ht'_mem, hFt'⟩)
      have hSv_ne : S_v.Nonempty := ⟨t₁, ⟨ht, le_rfl⟩, by
        simpa [Fc, hclamp_eq t₁ ⟨ht, le_rfl⟩] using (hv.trans_lt hright).le⟩
      have hSv_bd : BddBelow S_v := ⟨t₀, fun _ h ↦ h.1.1⟩
      have hSv_cl : IsClosed S_v := isClosed_Icc.inter (isClosed_le continuous_const hFc_cont)
      have hb_mem : sInf S_v ∈ S_v := hSv_cl.csInf_mem hSv_ne hSv_bd
      let b := sInf S_v
      have hb_gt0 : t₀ < b := lt_of_le_of_ne hb_mem.1.1 fun h0 ↦ by
        have hF0 : Fc t₀ = F t₀ := by simp [Fc, hclamp_eq t₀ ⟨le_rfl, ht⟩]
        have hb_ge := hb_mem.2
        change v ≤ Fc b at hb_ge
        rw [← h0, hF0] at hb_ge
        linarith
      have hb_eq : Fc b = v := by
        refine le_antisymm (not_lt.mp fun hlt ↦ ?_) hb_mem.2
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hFc_cont.continuousAt
          ((Fc b - v) / 2) (by linarith)
        let t' := max t₀ (b - δ / 2)
        have ht'b : t' < b := max_lt hb_gt0 (by linarith)
        have ht'_mem : t' ∈ Set.Icc t₀ t₁ := ⟨le_max_left _ _, ht'b.le.trans hb_mem.1.2⟩
        have hdist : dist t' b < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht'b)]
          linarith [le_max_right t₀ (b - δ / 2)]
        have hFt' : v ≤ Fc t' := by
          have := (Real.dist_eq (Fc t') (Fc b) ▸ hball hdist)
          linarith [(abs_lt.mp this).1]
        exact ht'b.not_ge (csInf_le hSv_bd ⟨ht'_mem, hFt'⟩)
      have hab : a < b := by
        by_contra! hba
        linarith [hFc_mono hba, ha_eq, hb_eq, huv]
      have hsub : Set.Ioo a b ⊆ Fc ⁻¹' Set.Ioo u v := fun t ⟨hta, htb⟩ ↦ by
        have htI : t ∈ Set.Icc t₀ t₁ := ⟨ha_mem.1.1.trans hta.le, htb.le.trans hb_mem.1.2⟩
        have hu_t : u < Fc t := not_le.mp fun hle ↦ hta.not_ge (le_csSup hSu_bd ⟨htI, hle⟩)
        have hv_t : Fc t < v := not_le.mp fun hle ↦ htb.not_ge (csInf_le hSv_bd ⟨htI, hle⟩)
        exact ⟨hu_t, hv_t⟩
      have hdiff : C⁻¹ * (v - u) ≤ b - a := by
        rw [← ha_eq, ← hb_eq]
        have := hFc_lip_le hab.le
        rw [inv_mul_le_iff₀ hC]
        linarith
      calc ENNReal.ofReal C⁻¹ * volume (Set.Ioo u v)
          = ENNReal.ofReal C⁻¹ * ENNReal.ofReal (v - u) := by rw [Real.volume_Ioo]
        _ = ENNReal.ofReal (C⁻¹ * (v - u)) := (ENNReal.ofReal_mul (inv_nonneg.mpr hC.le)).symm
        _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hdiff
        _ = volume (Set.Ioo a b) := Real.volume_Ioo.symm
        _ ≤ volume (Fc ⁻¹' Set.Ioo u v) := measure_mono hsub
  have hstep2 : ∀ U : Set ℝ, IsOpen U → U ⊆ Set.Ioo ℓ₁ ℓ₂ →
      ENNReal.ofReal C⁻¹ * volume U ≤ volume (Fc ⁻¹' U) := by
    intro U hUo hUsub
    let Comp : Set (Set ℝ) := connectedComponentIn U '' U
    have hComp_sub : ∀ S ∈ Comp, S ⊆ U := by
      rintro S ⟨x, -, rfl⟩; exact connectedComponentIn_subset U x
    have hComp_open : ∀ S ∈ Comp, IsOpen S := by
      rintro S ⟨x, -, rfl⟩; exact hUo.connectedComponentIn
    have hComp_ne : ∀ S ∈ Comp, S.Nonempty := by
      rintro S ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩
    have hComp_disj : Comp.PairwiseDisjoint (fun S : Set ℝ ↦ S) := by
      rintro S₁ ⟨x₁, -, rfl⟩ S₂ ⟨x₂, -, rfl⟩ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hne_int
      exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)
    have hComp_cnt : Comp.Countable := hComp_disj.countable_of_nonempty_interior fun S hS ↦
      (hComp_open S hS).interior_eq.symm ▸ (hComp_ne S hS)
    have hU_eq : U = ⋃ S ∈ Comp, S := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · exact Set.mem_biUnion ⟨x, hx, rfl⟩ (mem_connectedComponentIn hx)
      · obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp hx
        exact hComp_sub S hS hxS
    have hpre_eq : Fc ⁻¹' U = ⋃ S ∈ Comp, Fc ⁻¹' S := by
      rw [hU_eq, Set.preimage_iUnion₂]
    have hpre_disj : Comp.PairwiseDisjoint (fun S ↦ Fc ⁻¹' S) :=
      fun S₁ hS₁ S₂ hS₂ hne ↦ (hComp_disj hS₁ hS₂ hne).preimage Fc
    have hcomp_bound : ∀ S ∈ Comp, ENNReal.ofReal C⁻¹ * volume S ≤ volume (Fc ⁻¹' S) := by
      intro S hS
      obtain ⟨x, hx, rfl⟩ := hS
      have hconn : IsConnected (connectedComponentIn U x) :=
        ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
      have hS_sub : connectedComponentIn U x ⊆ Set.Ioo ℓ₁ ℓ₂ :=
        (connectedComponentIn_subset U x).trans hUsub
      have hbb : BddBelow (connectedComponentIn U x) := ⟨ℓ₁, fun _ hy ↦ (hS_sub hy).1.le⟩
      have hba : BddAbove (connectedComponentIn U x) := ⟨ℓ₂, fun _ hy ↦ (hS_sub hy).2.le⟩
      have h1 : ℓ₁ ≤ sInf (connectedComponentIn U x) :=
        le_csInf hconn.nonempty fun _ hy ↦ (hS_sub hy).1.le
      have h2 : sSup (connectedComponentIn U x) ≤ ℓ₂ :=
        csSup_le hconn.nonempty fun _ hy ↦ (hS_sub hy).2.le
      have hSeq : connectedComponentIn U x =
          Set.Ioo (sInf (connectedComponentIn U x)) (sSup (connectedComponentIn U x)) := by
        refine Set.Subset.antisymm (fun z hz ↦ ?_) (hconn.Ioo_csInf_csSup_subset hbb hba)
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo.connectedComponentIn z hz
        have hz1 : z - ε / 2 ∈ connectedComponentIn U x := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
        have hz2 : z + ε / 2 ∈ connectedComponentIn U x := hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
        exact ⟨(csInf_le hbb hz1).trans_lt (by linarith),
          (le_csSup hba hz2).trans_lt' (by linarith)⟩
      rw [hSeq]
      exact hstep1 _ _ h1 h2
    calc ENNReal.ofReal C⁻¹ * volume U
        = ENNReal.ofReal C⁻¹ * ∑' S : Comp, volume (S : Set ℝ) := by
          conv_lhs => rw [hU_eq]
          rw [measure_biUnion hComp_cnt hComp_disj fun S hS ↦ (hComp_open S hS).measurableSet]
      _ = ∑' S : Comp, ENNReal.ofReal C⁻¹ * volume (S : Set ℝ) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' S : Comp, volume (Fc ⁻¹' (S : Set ℝ)) :=
          tsum_le_tsum fun (S : Comp) ↦ hcomp_bound S.1 S.2
      _ = volume (Fc ⁻¹' U) := by
          rw [hpre_eq, measure_biUnion hComp_cnt hpre_disj
            fun S hS ↦ hFc_cont.measurable (hComp_open S hS).measurableSet]
  let A' : Set ℝ := A ∩ Set.Ioo ℓ₁ ℓ₂
  have hA'_meas : MeasurableSet A' := hAm.inter measurableSet_Ioo
  have hA'_vol : volume A' = volume A := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hsub_diff : A \ A' ⊆ ({ℓ₂} : Set ℝ) := fun y ⟨hyA, hy_not⟩ ↦ by
      have hyI := hA hyA
      simp only [A', Set.mem_inter_iff, Set.mem_Ioo, not_and, not_lt] at hy_not
      exact Set.mem_singleton_iff.mpr (le_antisymm hyI.2 (hy_not hyA hyI.1))
    calc volume A ≤ volume (A' ∪ {ℓ₂}) := measure_mono fun y hy ↦ by
          by_cases hy' : y ∈ A'
          · exact Or.inl hy'
          · exact Or.inr (hsub_diff ⟨hy, hy'⟩)
      _ ≤ volume A' + volume ({ℓ₂} : Set ℝ) := measure_union_le _ _
      _ = volume A' := by simp
  let μ : Measure ℝ := (volume.restrict (Set.Icc t₀ t₁)).map Fc
  have hμ_fin : IsFiniteMeasure μ := by
    dsimp only [μ]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc t₀ t₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    infer_instance
  have hμ_apply (S : Set ℝ) (hSm : MeasurableSet S) (hS : S ⊆ Set.Ioc ℓ₁ ℓ₂) :
      μ S = volume (Fc ⁻¹' S) := by
    rw [Measure.map_apply hFc_cont.measurable hSm, Measure.restrict_apply (hFc_cont.measurable hSm),
      hFc_pre hS]
    exact congrArg volume (Set.inter_eq_left.mpr fun _ h ↦ h.1)
  have hbound_A' : ENNReal.ofReal C⁻¹ * volume A ≤ μ A' := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨U, hAU, hUo, hμU⟩ := Set.exists_isOpen_lt_add (μ := μ) A'
      (measure_ne_top μ A') (ENNReal.coe_ne_zero.mpr hε.ne')
    let U' : Set ℝ := U ∩ Set.Ioo ℓ₁ ℓ₂
    have hU'o : IsOpen U' := hUo.inter isOpen_Ioo
    have hU'_sub : U' ⊆ Set.Ioo ℓ₁ ℓ₂ := Set.inter_subset_right
    have hAU' : A' ⊆ U' := Set.subset_inter hAU Set.inter_subset_right
    calc ENNReal.ofReal C⁻¹ * volume A
        = ENNReal.ofReal C⁻¹ * volume A' := by rw [hA'_vol]
      _ ≤ ENNReal.ofReal C⁻¹ * volume U' :=
          mul_le_mul_of_nonneg_left (measure_mono hAU') bot_le
      _ ≤ volume (Fc ⁻¹' U') := hstep2 U' hU'o hU'_sub
      _ = μ U' := (hμ_apply U' hU'o.measurableSet (hU'_sub.trans Set.Ioo_subset_Ioc_self)).symm
      _ ≤ μ U := measure_mono Set.inter_subset_left
      _ ≤ μ A' + ε := hμU.le
  rw [← hFc_pre hA]
  calc ENNReal.ofReal C⁻¹ * volume A
      ≤ μ A' := hbound_A'
    _ = volume (Fc ⁻¹' A') := hμ_apply A' hA'_meas (Set.inter_subset_left.trans hA)
    _ ≤ volume (Fc ⁻¹' A) := measure_mono (Set.preimage_mono Set.inter_subset_left)

/-- Specialization of `volume_preimage_Icc_ge_of_monotoneOn_lipschitz` to `frozenExpFunc` on
`[r₀ * ℓ_m, r₁ * ℓ_m]` across `ℐ_m = (ℓ_m, ℓ_{m - 1}]` (`eq:preimage`). -/
theorem volume_preimage_frozenExpFunc_ge {a K r₀ δ r₁ R M L : ℝ} {m : ℕ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hr₁ : 0 < r₁)
    (hrr : r₀ ≤ r₁) (hR : R = r₁ + δ) (hM : 0 < M) (hL : 0 < L) (hm : 1 ≤ m)
    (hc1 : Real.exp K * (r₀ + δ) < 1 / 4)
    (hc2 : Real.exp K * M ≤ L / 8)
    (hc3 : Real.exp (-a * (m : ℝ)) * (Real.exp K * R) < 1 / 4)
    (hc4 : Real.exp a < Real.exp (-K) * r₁)
    {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable (fun s ↦ Real.exp (-η s))
      (volume.restrict (Set.Ioc 0 (R * scaleLevel L a m))))
    (hη_bdd : ∀ s ∈ Set.Icc 0 (R * scaleLevel L a m), |η s| ≤ K)
    {σ z : Fin m → ℝ}
    (hσ : ∀ j, 0 ≤ σ j ∧ σ j ≤ δ * scaleLevel L a m)
    (hz : ∀ j, a ≤ z j)
    {I' : ℝ} (hI0 : 0 ≤ I') (hIM : I' ≤ M)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ scaleInterval L a m) :
    ENNReal.ofReal (Real.exp (-K) * (m : ℝ)⁻¹) * volume A ≤
      volume {t ∈ Set.Icc (r₀ * scaleLevel L a m) (r₁ * scaleLevel L a m) |
        frozenExpFunc (R * scaleLevel L a m) η m σ z I' t ∈ A} := by
  let ℓ := scaleLevel L a m
  let T := R * ℓ
  have hℓ : 0 < ℓ := scaleLevel_pos hL a m
  have hT : 0 ≤ T := mul_nonneg (by linarith) hℓ.le
  have hz0 : ∀ j, 0 ≤ z j := fun j ↦ ha.le.trans (hz j)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hC : 0 < Real.exp K * (m : ℝ) := mul_pos (Real.exp_pos K) hm_pos
  have hinv : (Real.exp K * (m : ℝ))⁻¹ = Real.exp (-K) * (m : ℝ)⁻¹ := by
    rw [Real.exp_neg, mul_inv]
  rw [← hinv]
  refine volume_preimage_Icc_ge_of_monotoneOn_lipschitz
    (mul_le_mul_of_nonneg_right hrr hℓ.le) hC
    ((frozenExpFunc_mono hT hη_meas hη_bdd σ hz0 I').monotoneOn _)
    (fun x _ y _ hxy ↦ frozenExpFunc_lipschitz hT hη_meas hη_bdd σ hz0 I' hxy)
    (frozenExpFunc_left_lt ha hr₀ hδ hrr hR hM hL hc1 hc2 hc3 hη_meas hη_bdd
      (fun j ↦ (hσ j).2) hz hI0 hIM)
    (frozenExpFunc_right_gt hδ hr₁ hR hL hm hc4 hη_meas hη_bdd
      (fun j ↦ (hσ j).1) hz0 hI0)
    hAm hA

end PreimageBound

end Papers.arxiv_2607_00132
