module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.ReflectedHalfLineGenFun
public import Papers.arxiv_2610_36790.ReflectedHalfLineCanonical
public import Papers.arxiv_2610_36790.ChungLIL

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2610_36790.ChungLower
import Papers.arxiv_2610_36790.MonotoneInversion

/-!
# Half-Line Chung-Type Law of the Iterated Logarithm for Reflected ORRW

This module proves Remark 1.1 of `arXiv:2610.36790v1` for the once-reinforced
random walk reflected at `0` on `ℤ₊` for **every** reinforcement parameter `c > 0` (extending
Serlet's self-attractive regime `c ≥ 1` to all `c > 0`) under standard Lean axioms.

Combining the single-excursion spectral exit-time tail bound with the closed-form trigonometric
generating function `psiHalfLineClosedProd c n (μ / n)` on `0 < μ < π / 2`, we prove
`limsup_{n → ∞} T_n^+ / (n^2 log log n) = 8 / π^2` almost surely and invert via monotone
duality to obtain `liminf_{n → ∞} M_n / √(n / log log n) = π / √8` almost surely for both
`runningMax X n` and `rangeWalk X n`.

## Main declarations

* `IsReflectedOnceReinforcedWalk.measureReal_reflectedIncrement_ge_cos_pow`: single-increment
  cosine-power lower tail bound `(c / ((1 + c) * j)) * cos ((π / 2) / j) ^ (2 m)`.
* `IsReflectedOnceReinforcedWalk.le_limsup_ereal_reflectedHitTime`,
  `IsReflectedOnceReinforcedWalk.limsup_ereal_reflectedHitTime_le`,
  `IsReflectedOnceReinforcedWalk.limsup_reflectedHitTime_le`,
  `IsReflectedOnceReinforcedWalk.limsup_ereal_reflectedHitTime_eq`,
  `IsReflectedOnceReinforcedWalk.limsup_reflectedHitTime_eq`: exact Chung upper envelope
  `limsup_{k → ∞} T_k^+ / (k^2 log log k) = 8 / π^2` in `EReal` and `ℝ`.
* `IsReflectedOnceReinforcedWalk.halfLine_chung_lil_range`,
  `IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax`,
  `IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_ereal`,
  `IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_bounded`: Remark 1.1 half-line
  Chung LIL `liminf_{n → ∞} M_n / √(n / log log n) = π / √8` for every `c > 0`.
* `Papers.arxiv_2610_36790.serletBeta_pos_of_mem_Ioo`,
  `IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_of_serletBeta`,
  `Papers.arxiv_2610_36790.halfLine_chung_lil_canonical`: Serlet `β(r)` parametrization
  compatibility and canonical product-space realization for every `c > 0`.

## Source correspondence

* Section 1, Remark 1.1 (`\label{rem-1.1}`, `LIL-ORRW-Hu-Song-Wang-10-27.tex:190-201`),
  and Section 2, Remark 2.3 (`\label{rem-2.3}`, Equation `\eqref{2.6}`) of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Lower Chung bound for `reflectedHitTime` via spectral exit tails -/

section HalfLineChungLower

/-- Cosine-power lower tail bound for the reflected waiting-time increment `reflectedIncrement X j`:
for `1 ≤ j` and `m : ℕ`,
`(c / ((1 + c) * j)) * cos ((π / 2) / j) ^ (2 m)` is at most
`P.real {ω | 2 * m + 2 ≤ reflectedIncrement X j ω}`.
-/
theorem IsReflectedOnceReinforcedWalk.measureReal_reflectedIncrement_ge_cos_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    (c / ((1 + c) * (j : ℝ))) * (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * m) ≤
      P.real {ω | 2 * m + 2 ≤ reflectedIncrement X j ω} := by
  have hc : 0 < c := hX.pos_param
  have hc1 : 1 + c ≠ 0 := by linarith
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hc_div : 0 ≤ c / (1 + c) := by positivity
  have htail := ssrwMeasure_exitTime_tail_ge (by omega : 2 ≤ 2 * j) m
  have hcast : ((2 * j : ℕ) : ℝ) = 2 * (j : ℝ) := by push_cast; ring
  have harg : Real.pi / ((2 * j : ℕ) : ℝ) = (Real.pi / 2) / (j : ℝ) := by rw [hcast]; ring
  have hcoef : (c / (1 + c)) * ((2 : ℝ) / ((2 * j : ℕ) : ℝ)) = c / ((1 + c) * (j : ℝ)) := by
    rw [hcast]; field_simp [hc1, hj0]
  rw [harg] at htail
  calc (c / ((1 + c) * (j : ℝ))) * (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * m)
      = (c / (1 + c)) *
          ((2 : ℝ) / ((2 * j : ℕ) : ℝ) * (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * m)) := by
          rw [← hcoef]; ring
    _ ≤ (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime (2 * j) b} :=
        mul_le_mul_of_nonneg_left htail hc_div
    _ ≤ P.real {ω | 2 * m + 2 ≤ reflectedIncrement X j ω} :=
        hX.measureReal_reflectedIncrement_ge hj m

private lemma one_lt_log_of_ge_three_hc {t : ℝ} (ht : 3 ≤ t) : 1 < Real.log t := by
  have hexp : Real.exp 1 < t := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) ht
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]

private lemma ll_pos_of_ge_three_hc {t : ℝ} (ht : 3 ≤ t) : 0 < Real.log (Real.log t) :=
  Real.log_pos (one_lt_log_of_ge_three_hc ht)

private noncomputable def halfLineChungRadius (A : ℝ) (j : ℕ) : ℕ :=
  Nat.floor (A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) / 2)

private def halfLineChungEvent {Ω : Type*} (X : ℕ → Ω → ℤ) (A : ℝ) (j : ℕ) : Set Ω :=
  {ω | 2 * halfLineChungRadius A j + 2 ≤ reflectedIncrement X j ω}

private lemma halfLineChungRadius_bounds {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 3 ≤ j) :
    A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) < ((2 * halfLineChungRadius A j + 2 : ℕ) : ℝ) ∧
      ((2 * halfLineChungRadius A j : ℕ) : ℝ) ≤ A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) ∧
      A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) - 2 <
        ((2 * halfLineChungRadius A j : ℕ) : ℝ) := by
  set u : ℝ := A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) / 2
  have hj3 : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hll : 0 < Real.log (Real.log (j : ℝ)) := ll_pos_of_ge_three_hc hj3
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hfl_le : (halfLineChungRadius A j : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hlt_fl : u < (halfLineChungRadius A j : ℝ) + 1 := Nat.lt_floor_add_one u
  have hcast1 : ((2 * halfLineChungRadius A j + 2 : ℕ) : ℝ) =
      2 * (halfLineChungRadius A j : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((2 * halfLineChungRadius A j : ℕ) : ℝ) =
      2 * (halfLineChungRadius A j : ℝ) := by push_cast; ring
  rw [hcast1, hcast2]
  refine ⟨by dsimp only [u] at hlt_fl; linarith,
    by dsimp only [u] at hfl_le; linarith,
    by dsimp only [u] at hlt_fl; linarith⟩

private lemma measurableSet_halfLineChungEvent {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℤ} (hX : ∀ n : ℕ, Measurable (X n)) (A : ℝ) (j : ℕ) :
    MeasurableSet (halfLineChungEvent X A j) :=
  measurable_reflectedIncrement hX j
    (MeasurableSet.of_discrete (s := Set.Ici (2 * halfLineChungRadius A j + 2)))

private lemma iIndepSet_halfLineChungEvent_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsReflectedOnceReinforcedWalk P c X) (A : ℝ) :
    iIndepSet (fun k : ℕ ↦ halfLineChungEvent X A (k + 3)) P := by
  have hind : iIndepFun (fun k : ℕ ↦ reflectedIncrement X (k + 3)) P := by
    have hinj : Function.Injective (fun k : ℕ ↦ k + 2) := fun _ _ h ↦ by dsimp only at h; omega
    convert hX.iIndepFun_reflectedIncrement_succ.precomp hinj using 1
  rw [iIndepSet_iff_meas_biInter
    (fun k ↦ measurableSet_halfLineChungEvent hX.measurable_walk A (k + 3))]
  intro s
  exact hind.measure_inter_preimage_eq_mul s
    (sets := fun k ↦ Set.Ici (2 * halfLineChungRadius A (k + 3) + 2))
    (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma cos_halfPi_div_pos_and_le_one {j : ℕ} (hj : 4 ≤ j) :
    |(Real.pi / 2) / (j : ℝ)| ≤ 1 ∧ 0 < Real.cos ((Real.pi / 2) / (j : ℝ)) := by
  have hj4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hdiv_pos : 0 < (Real.pi / 2) / (j : ℝ) := by have := Real.pi_pos; positivity
  have hdiv_lt_one : (Real.pi / 2) / (j : ℝ) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith [Real.pi_lt_four])
  refine ⟨by rw [abs_of_pos hdiv_pos]; exact hdiv_lt_one.le,
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩⟩

private lemma tendsto_two_mul_halfLineChungRadius_mul_log_cos_div {A : ℝ} (hA : 0 < A) :
    Tendsto (fun j : ℕ ↦
      ((2 * halfLineChungRadius A j : ℕ) : ℝ) * Real.log (Real.cos ((Real.pi / 2) / (j : ℝ))) /
        Real.log (Real.log (j : ℝ)))
      atTop (𝓝 (-(A * (Real.pi / 2) ^ 2 / 2))) := by
  let S : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ))
  have hsq_top : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hdenom : Tendsto S atTop atTop :=
    hsq_top.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlo_lim :
      Tendsto (fun j : ℕ ↦ -(A * (Real.pi / 2) ^ 2 / 2) - A * (Real.pi / 2) ^ 4 / (j : ℝ) ^ 2)
        atTop (𝓝 (-(A * (Real.pi / 2) ^ 2 / 2))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsq_top) :
      Tendsto _ atTop (𝓝 (-(A * (Real.pi / 2) ^ 2 / 2) - 0)))
  have hhi_lim :
      Tendsto (fun j : ℕ ↦ -(A * (Real.pi / 2) ^ 2 / 2) + (Real.pi / 2) ^ 2 / S j)
        atTop (𝓝 (-(A * (Real.pi / 2) ^ 2 / 2))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hdenom) :
      Tendsto _ atTop (𝓝 (-(A * (Real.pi / 2) ^ 2 / 2) + 0)))
  have hall_top : Tendsto (fun j : ℕ ↦ A * S j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hA hdenom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with j hj4
    have hj3 : 3 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (j : ℝ)) :=
      ll_pos_of_ge_three_hc (by exact_mod_cast hj3)
    have hcos_b := (log_cos_bounds (cos_halfPi_div_pos_and_le_one hj4).1).1
    have hr_le := (halfLineChungRadius_bounds hA hj3).2.1
    have hneg_lo :
        -((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 - ((Real.pi / 2) / (j : ℝ)) ^ 4 ≤ 0 := by
      linarith [show 0 ≤ ((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 +
        ((Real.pi / 2) / (j : ℝ)) ^ 4 by positivity]
    rw [le_div_iff₀ hll_pos]
    calc (-(A * (Real.pi / 2) ^ 2 / 2) - A * (Real.pi / 2) ^ 4 / (j : ℝ) ^ 2) *
          Real.log (Real.log (j : ℝ))
        = (A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ))) *
            (-((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 - ((Real.pi / 2) / (j : ℝ)) ^ 4) := by
          field_simp [hj_pos.ne']
      _ ≤ ((2 * halfLineChungRadius A j : ℕ) : ℝ) *
            (-((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 - ((Real.pi / 2) / (j : ℝ)) ^ 4) :=
          mul_le_mul_of_nonpos_right hr_le hneg_lo
      _ ≤ ((2 * halfLineChungRadius A j : ℕ) : ℝ) *
            Real.log (Real.cos ((Real.pi / 2) / (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hcos_b (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 4, hall_top.eventually_ge_atTop 2] with j hj4 _
    have hj3 : 3 ≤ j := by omega
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (j : ℝ)) :=
      ll_pos_of_ge_three_hc (by exact_mod_cast hj3)
    have hcos_hi := (log_cos_bounds (cos_halfPi_div_pos_and_le_one hj4).1).2
    have hr_gt := (halfLineChungRadius_bounds hA hj3).2.2
    have hneg_hi : -((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 ≤ 0 := by
      linarith [show 0 ≤ ((Real.pi / 2) / (j : ℝ)) ^ 2 / 2 by positivity]
    rw [div_le_iff₀ hll_pos]
    calc ((2 * halfLineChungRadius A j : ℕ) : ℝ) *
          Real.log (Real.cos ((Real.pi / 2) / (j : ℝ)))
        ≤ ((2 * halfLineChungRadius A j : ℕ) : ℝ) *
            (-((Real.pi / 2) / (j : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcos_hi (Nat.cast_nonneg _)
      _ ≤ (A * (j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ)) - 2) *
            (-((Real.pi / 2) / (j : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonpos_right hr_gt.le hneg_hi
      _ = (-(A * (Real.pi / 2) ^ 2 / 2) + (Real.pi / 2) ^ 2 / S j) *
            Real.log (Real.log (j : ℝ)) := by
          dsimp only [S]; field_simp [hj_pos.ne', hll_pos.ne']; ring

private lemma eventually_measureReal_halfLineChungEvent_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A)
    (hA_lt : A < 8 / Real.pi ^ 2) :
    ∃ p : ℝ, p < 1 ∧ ∀ᶠ j : ℕ in atTop,
      (c / (1 + c)) * (1 / ((j : ℝ) * (Real.log (j : ℝ)) ^ p)) ≤
        P.real (halfLineChungEvent X A j) := by
  let α : ℝ := A * (Real.pi / 2) ^ 2 / 2
  have hα_lt : α < 1 := by
    dsimp only [α]
    have hpi2 : 0 < (Real.pi / 2) ^ 2 := by positivity
    have hA' : A < 2 / (Real.pi / 2) ^ 2 := by
      convert hA_lt using 1; field_simp [Real.pi_pos.ne']; norm_num
    linarith [(lt_div_iff₀ hpi2).mp hA']
  let p : ℝ := (α + 1) / 2
  refine ⟨p, by dsimp only [p]; linarith, ?_⟩
  have hev := (tendsto_order.mp (tendsto_two_mul_halfLineChungRadius_mul_log_cos_div hA_pos)).1
    (-p) (by dsimp only [p, α] at hα_lt ⊢; linarith)
  filter_upwards [eventually_ge_atTop 4, hev] with j hj4 hquo
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hlog_gt : 1 < Real.log (j : ℝ) :=
    one_lt_log_of_ge_three_hc (by exact_mod_cast (by omega : 3 ≤ j))
  have hlog_pos : 0 < Real.log (j : ℝ) := by linarith
  obtain ⟨_, hcos_pos⟩ := cos_halfPi_div_pos_and_le_one hj4
  have hexp_ge : -p * Real.log (Real.log (j : ℝ)) ≤
      ((2 * halfLineChungRadius A j : ℕ) : ℝ) *
        Real.log (Real.cos ((Real.pi / 2) / (j : ℝ))) :=
    ((lt_div_iff₀ (Real.log_pos hlog_gt)).mp hquo).le
  have hpow_ge : 1 / (Real.log (j : ℝ)) ^ p ≤
      (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * halfLineChungRadius A j) := by
    rw [one_div, ← Real.rpow_neg hlog_pos.le, Real.rpow_def_of_pos hlog_pos, mul_comm,
      show (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * halfLineChungRadius A j) =
        Real.exp (((2 * halfLineChungRadius A j : ℕ) : ℝ) *
          Real.log (Real.cos ((Real.pi / 2) / (j : ℝ)))) by
        rw [Real.exp_nat_mul, Real.exp_log hcos_pos]]
    exact Real.exp_le_exp.mpr hexp_ge
  have hc : 0 < c := hX.pos_param
  have hc1 : 1 + c ≠ 0 := by linarith
  have hrpow_ne : (Real.log (j : ℝ)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hlog_pos p).ne'
  calc (c / (1 + c)) * (1 / ((j : ℝ) * (Real.log (j : ℝ)) ^ p))
      = (c / ((1 + c) * (j : ℝ))) * (1 / (Real.log (j : ℝ)) ^ p) := by
          field_simp [hc1, hj_pos.ne', hrpow_ne]
    _ ≤ (c / ((1 + c) * (j : ℝ))) *
          (Real.cos ((Real.pi / 2) / (j : ℝ))) ^ (2 * halfLineChungRadius A j) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    _ ≤ P.real (halfLineChungEvent X A j) :=
        hX.measureReal_reflectedIncrement_ge_cos_pow (by omega) (halfLineChungRadius A j)

private lemma ae_frequently_halfLineChungEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A)
    (hA_lt : A < 8 / Real.pi ^ 2) :
    ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ halfLineChungEvent X A (k + 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E : ℕ → Set Ω := fun k ↦ halfLineChungEvent X A (k + 3)
  have hEm : ∀ k : ℕ, MeasurableSet (E k) :=
    fun k ↦ measurableSet_halfLineChungEvent hX.measurable_walk A (k + 3)
  have htsum_top : (∑' k : ℕ, P (E k)) = ⊤ := by
    by_contra hne_top
    have hsum_real : Summable (fun k : ℕ ↦ P.real (E k)) := ENNReal.summable_toReal hne_top
    obtain ⟨p, hp_lt, hev⟩ := eventually_measureReal_halfLineChungEvent_ge hX hA_pos hA_lt
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    have hsum_shift : Summable (fun m : ℕ ↦ P.real (E (m + N₀))) :=
      (summable_nat_add_iff N₀).mpr hsum_real
    have hc : 0 < c := hX.pos_param
    have hC : 0 < c / (1 + c) := by positivity
    have hcomp : Summable (fun m : ℕ ↦ (c / (1 + c)) *
        (1 / (((m + N₀ + 3 : ℕ) : ℝ) * (Real.log ((m + N₀ + 3 : ℕ) : ℝ)) ^ p))) := by
      refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ hN₀ (m + N₀ + 3) (by omega))
        hsum_shift
      have hm3 : (3 : ℝ) ≤ ((m + N₀ + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 (m + N₀)
      have hlog : 1 < Real.log ((m + N₀ + 3 : ℕ) : ℝ) := one_lt_log_of_ge_three_hc hm3
      have hrpow : 0 < (Real.log ((m + N₀ + 3 : ℕ) : ℝ)) ^ p :=
        Real.rpow_pos_of_pos (by linarith) p
      positivity
    have hcomp' : Summable (fun m : ℕ ↦
        1 / (((m + (N₀ + 3) : ℕ) : ℝ) * (Real.log ((m + (N₀ + 3) : ℕ) : ℝ)) ^ p)) := by
      convert hcomp.mul_left (c / (1 + c))⁻¹ using 1
      ext m; rw [Nat.add_assoc, inv_mul_cancel_left₀ hC.ne']
    exact not_summable_inv_mul_log_rpow_of_lt_one hp_lt ((summable_nat_add_iff (N₀ + 3)).mp hcomp')
  have hbc : P (Filter.limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEm (iIndepSet_halfLineChungEvent_shift hX A) htsum_top
  have hmeas_ls : MeasurableSet (Filter.limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ hEm j
  have hae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E atTop := by
    rw [ae_iff, show {ω | ω ∉ Filter.limsup E atTop} = (Filter.limsup E atTop)ᶜ from rfl,
      measure_compl hmeas_ls (measure_ne_top P _), measure_univ, hbc, tsub_self]
  exact hae.mono fun _ hω ↦ Filter.mem_limsup_iff_frequently_mem.mp hω

private lemma tendsto_halfLine_chung_scale_ratio :
    Tendsto (fun j : ℕ ↦
      ((j : ℝ) ^ 2 * Real.log (Real.log (j : ℝ))) /
        (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log (Real.log ((j + 1 : ℕ) : ℝ))))
      atTop (𝓝 1) := by
  have hsq : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / (j : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    have h2 : Tendsto (fun j : ℕ ↦ ((1 + 1 / (j : ℝ))⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using (h0.inv₀ one_ne_zero).pow 2
    refine h2.congr' ((eventually_ge_atTop 1).mono fun j hj1 ↦ ?_)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    push_cast; field_simp [hj_pos.ne']
  have hll : Tendsto (fun j : ℕ ↦
      Real.log (Real.log (j : ℝ)) / Real.log (Real.log ((j + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hlo : Tendsto (fun j : ℕ ↦ (1 : ℝ) - 1 / ((j : ℝ) * Real.log (Real.log 3)))
        atTop (𝓝 1) := by
      have hden := Filter.Tendsto.atTop_mul_const (ll_pos_of_ge_three_hc le_rfl)
        tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden) :
        Tendsto _ atTop (𝓝 ((1 : ℝ) - 0)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with j hj3
      have hj_r : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      have hlog_j : 1 < Real.log (j : ℝ) := one_lt_log_of_ge_three_hc hj_r
      have hll_next_ge : Real.log (Real.log 3) ≤ Real.log (Real.log ((j + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith [one_lt_log_of_ge_three_hc (le_rfl : (3 : ℝ) ≤ 3)])
          (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 ≤ j + 1)))
      have hll_next_pos : 0 < Real.log (Real.log ((j + 1 : ℕ) : ℝ)) :=
        lt_of_lt_of_le (ll_pos_of_ge_three_hc le_rfl) hll_next_ge
      have hlog1 : ∀ x : ℝ, 3 ≤ x → Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤
          1 / (x * Real.log x) := fun x hx ↦ by
        have hx0 : 0 < x := by linarith
        let g : ℝ → ℝ := fun u ↦ Real.log (Real.log u)
        let g' : ℝ → ℝ := fun u ↦ u⁻¹ / Real.log u
        have hd : ∀ u ∈ Set.Icc x (x + 1), HasDerivAt g (g' u) u := fun u hu ↦
          (Real.hasDerivAt_log (hx0.trans_le hu.1).ne').log
            (zero_lt_one.trans (one_lt_log_of_ge_three_hc (hx.trans hu.1))).ne'
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : x < x + 1)
          (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
          (fun u hu ↦ hd u (Set.Ioo_subset_Icc_self hu))
        have hslope' : Real.log (Real.log (x + 1)) - Real.log (Real.log x) = 1 / (ξ * Real.log ξ) :=
          by dsimp only [g, g'] at hslope; rw [show x + 1 - x = 1 by ring, div_one, inv_eq_one_div,
            div_div] at hslope; exact hslope.symm
        rw [hslope']
        have hlogx : 0 < Real.log x := by linarith [one_lt_log_of_ge_three_hc hx]
        have hlogξ : 0 < Real.log ξ := by
          linarith [one_lt_log_of_ge_three_hc (hx.trans hξ.1.le)]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul hξ.1.le (Real.log_le_log hx0 hξ.1.le) hlogx.le (by linarith [hξ.1]))
      have hdiff : Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ)) ≤
          1 / (j : ℝ) := by
        rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; rfl]
        exact (hlog1 (j : ℝ) hj_r).trans (one_div_le_one_div_of_le (by positivity)
          (by nlinarith [hlog_j]))
      have hll_pos3 : 0 < Real.log (Real.log 3) := ll_pos_of_ge_three_hc le_rfl
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hdiv_le : (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))) /
          Real.log (Real.log ((j + 1 : ℕ) : ℝ)) ≤ 1 / ((j : ℝ) * Real.log (Real.log 3)) :=
        ((div_le_div_of_nonneg_right hdiff hll_next_pos.le).trans_eq (div_div _ _ _)).trans
          (one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hll_next_ge hj_pos.le))
      have hident : Real.log (Real.log (j : ℝ)) / Real.log (Real.log ((j + 1 : ℕ) : ℝ)) =
          1 - (Real.log (Real.log ((j + 1 : ℕ) : ℝ)) - Real.log (Real.log (j : ℝ))) /
            Real.log (Real.log ((j + 1 : ℕ) : ℝ)) := by field_simp [hll_next_pos.ne']; ring
      linarith
    · filter_upwards [eventually_ge_atTop 3] with j hj3
      have hll_next_pos : 0 < Real.log (Real.log ((j + 1 : ℕ) : ℝ)) :=
        ll_pos_of_ge_three_hc (by exact_mod_cast (by omega : 3 ≤ j + 1))
      rw [div_le_one hll_next_pos]
      exact Real.log_le_log
        (by linarith [one_lt_log_of_ge_three_hc (by exact_mod_cast hj3 : (3 : ℝ) ≤ (j : ℝ))])
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ j))
  have hprod := hsq.mul hll; rw [mul_one] at hprod; exact hprod.congr fun _ ↦ by ring

private lemma coe_le_ereal_of_forall_pos_hc {a : ℝ} {e : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ e) : (a : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    linarith [EReal.coe_le_coe_iff.mp (h ε hε)]
  | top => exact le_top

private lemma ereal_le_coe_of_forall_pos_hc {e : EReal} {L : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → e ≤ ((L + ε : ℝ) : EReal)) : e ≤ (L : EReal) := by
  induction e using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))

/-- Almost-sure lower Chung bound for `reflectedHitTime` in `EReal`:
`8 / π^2 ≤ limsup_{k → ∞} T_k^+ / (k^2 log log k)` almost surely. -/
theorem IsReflectedOnceReinforcedWalk.le_limsup_ereal_reflectedHitTime
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ((8 / Real.pi ^ 2 : ℝ) : EReal) ≤ Filter.limsup
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop := by
  let S : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * Real.log (Real.log (k : ℝ))
  have hstep_A : ∀ {A : ℝ}, 0 < A → A < 8 / Real.pi ^ 2 →
      ∀ᵐ ω ∂P, (A : EReal) ≤ Filter.limsup
        (fun k : ℕ ↦
          (((reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
        atTop := fun {A} hA_pos hA_lt ↦ by
    have hratio_A : Tendsto (fun k : ℕ ↦ A * (S (k + 3) / S (k + 4))) atTop (𝓝 A) := by
      have hshift : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
        tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_add_right k 3) tendsto_id
      have hmul := (tendsto_halfLine_chung_scale_ratio.comp hshift).const_mul A
      rwa [mul_one] at hmul
    filter_upwards [hX.ae_reflectedHitTime_eq_one_add_sum,
      ae_frequently_halfLineChungEvent hX hA_pos hA_lt] with ω hsum hfreq
    refine coe_le_ereal_of_forall_pos_hc fun ε hε ↦ ?_
    have hev := (tendsto_order.mp hratio_A).1 (A - ε) (by linarith)
    have hfreq_k : ∃ᶠ k : ℕ in atTop,
        A - ε ≤ (reflectedHitTime X (k + 4) ω : ℝ) / S (k + 4) := by
      refine (hfreq.and_eventually hev).mono fun k ⟨hkF, hk_rat⟩ ↦ ?_
      let j : ℕ := k + 3
      have hmem : reflectedIncrement X j ω ≤
          ∑ i ∈ Finset.Ico 1 (j + 1), reflectedIncrement X i ω :=
        Finset.single_le_sum (f := fun i ↦ reflectedIncrement X i ω)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hT_gt : reflectedIncrement X j ω < reflectedHitTime X (j + 1) ω := by
        have hdecomp := hsum (j + 1) (by omega); omega
      have hT_gt_A : A * S j < (reflectedHitTime X (j + 1) ω : ℝ) := by
        have hcr := (halfLineChungRadius_bounds hA_pos (by omega : 3 ≤ j)).1
        have hnat : ((2 * halfLineChungRadius A j + 2 : ℕ) : ℝ) <
            (reflectedHitTime X (j + 1) ω : ℝ) := by
          exact_mod_cast lt_of_le_of_lt hkF hT_gt
        dsimp only [S]; linarith
      have hdenom_pos : 0 < S (j + 1) := by
        dsimp only [S]
        have hll_pos : 0 < Real.log (Real.log ((j + 1 : ℕ) : ℝ)) :=
          ll_pos_of_ge_three_hc (by exact_mod_cast (by omega : 3 ≤ j + 1))
        positivity
      have hdiv_gt :
          A * (S j / S (j + 1)) < (reflectedHitTime X (j + 1) ω : ℝ) / S (j + 1) := by
        rw [← mul_div_assoc]; exact (div_lt_div_iff_of_pos_right hdenom_pos).mpr hT_gt_A
      exact (hk_rat.trans hdiv_gt).le
    have hfreq_m : ∃ᶠ m : ℕ in atTop,
        ((A - ε : ℝ) : EReal) ≤
          (((reflectedHitTime X m ω : ℝ) / ((m : ℝ) ^ 2 * Real.log (Real.log m)) : ℝ) : EReal) :=
      by rw [Filter.frequently_atTop] at hfreq_k ⊢; intro M; obtain ⟨k, _, hk_le⟩ := hfreq_k M
         exact ⟨k + 4, by omega, EReal.coe_le_coe_iff.mpr hk_le⟩
    exact le_limsup_of_frequently_le hfreq_m
  let Aseq : ℕ → ℝ := fun n ↦ (8 / Real.pi ^ 2) * (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))
  have hpi2_pos : 0 < 8 / Real.pi ^ 2 := div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hA_pos : ∀ n : ℕ, 0 < Aseq n := fun n ↦ by dsimp only [Aseq]; positivity
  have hA_lt : ∀ n : ℕ, Aseq n < 8 / Real.pi ^ 2 := fun n ↦ by
    dsimp only [Aseq]
    have hfrac : (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)
    nlinarith
  filter_upwards [ae_all_iff.mpr fun n ↦ hstep_A (hA_pos n) (hA_lt n)] with ω hω
  refine coe_le_ereal_of_forall_pos_hc fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((8 / Real.pi ^ 2) / ε)
  have hn2 : (8 / Real.pi ^ 2) / ε < ((n + 2 : ℕ) : ℝ) :=
    hn.trans (by exact_mod_cast (by omega : n < n + 2))
  have hdiff_lt : (8 / Real.pi ^ 2) / ((n + 2 : ℕ) : ℝ) < ε :=
    (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hn2 |> fun h ↦ by linarith)
  have hle_A : 8 / Real.pi ^ 2 - ε ≤ Aseq n := by
    have hid : Aseq n = 8 / Real.pi ^ 2 - (8 / Real.pi ^ 2) / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [Aseq]; have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      push_cast; field_simp [hpos.ne']; ring
    linarith
  exact (EReal.coe_le_coe_iff.mpr hle_A).trans (hω n)

end HalfLineChungLower

/-! ### 2. Upper Chung bound and exact inverse law for `reflectedHitTime` -/

section HalfLineChungUpper

private lemma sq_mul_ll_mono_hc {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x ^ 2 * Real.log (Real.log x) ≤ y ^ 2 * Real.log (Real.log y) := by
  have hx_pos : 0 < x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := ll_pos_of_ge_three_hc hx
  have hll : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log hx_pos hxy)
  exact mul_le_mul (sq_le_sq' (by linarith) hxy) hll hll_pos.le (by positivity)

private lemma tendsto_floor_pow_atTop_hc {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ ⌊q ^ n⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hq)

private lemma monotone_floor_pow_hc {q : ℝ} (hq : 1 < q) : Monotone (fun n : ℕ ↦ ⌊q ^ n⌋₊) :=
  fun _ _ hmn ↦ Nat.floor_mono (pow_le_pow_right₀ hq.le hmn)

private lemma tendsto_floor_pow_succ_div_hc {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) atTop (𝓝 q) := by
  have hq_pos : 0 < q := by linarith
  have hinv_tend : Tendsto (fun n : ℕ ↦ q⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_of_pos (inv_pos.mpr hq_pos)]; exact inv_lt_one_of_one_lt₀ hq)
  have hlo : Tendsto (fun n : ℕ ↦ q - q⁻¹ ^ n) atTop (𝓝 q) := by
    simpa using tendsto_const_nhds.sub hinv_tend
  have hhi : Tendsto (fun n : ℕ ↦ q / (1 - q⁻¹ ^ n)) atTop (𝓝 q) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 - q⁻¹ ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv_tend
    rw [sub_zero] at hden
    simpa [div_eq_mul_inv] using (hden.inv₀ one_ne_zero).const_mul q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop 1] with n hn1
    have hkn_le : (⌊q ^ n⌋₊ : ℝ) ≤ q ^ n := Nat.floor_le (by positivity)
    have hkn1_gt : q ^ (n + 1) - 1 ≤ (⌊q ^ (n + 1)⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor (q ^ (n + 1))).le
    have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast hn1.le) : 1 ≤ ⌊q ^ n⌋₊)
    have hnum_nn : 0 ≤ q ^ (n + 1) - 1 := by linarith [one_le_pow₀ hq.le (n := n + 1)]
    calc q - q⁻¹ ^ n = (q ^ (n + 1) - 1) / q ^ n := by rw [inv_pow, pow_succ]; field_simp
      _ ≤ (q ^ (n + 1) - 1) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_left hnum_nn hkn_pos hkn_le
      _ ≤ (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_right hkn1_gt hkn_pos.le
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop 1] with n hn1
    have hqn_pos : 0 < q ^ n := by positivity
    have hqm1_pos : 0 < q ^ n - 1 := by linarith
    have hkn_ge : q ^ n - 1 ≤ (⌊q ^ n⌋₊ : ℝ) := (Nat.sub_one_lt_floor (q ^ n)).le
    have hkn1_le : (⌊q ^ (n + 1)⌋₊ : ℝ) ≤ q ^ (n + 1) := Nat.floor_le (by positivity)
    have hkn_pos : 0 < (⌊q ^ n⌋₊ : ℝ) := by linarith
    calc (⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)
        ≤ q ^ (n + 1) / (⌊q ^ n⌋₊ : ℝ) := div_le_div_of_nonneg_right hkn1_le hkn_pos.le
      _ ≤ q ^ (n + 1) / (q ^ n - 1) := div_le_div_of_nonneg_left (by positivity) hqm1_pos hkn_ge
      _ = q / (1 - q⁻¹ ^ n) := by
          rw [inv_pow, pow_succ]
          have h1 : 1 - (q ^ n)⁻¹ ≠ 0 := fun h0 ↦ by
            linarith [inv_eq_one.mp (by linarith : (q ^ n)⁻¹ = 1)]
          field_simp [hqn_pos.ne', hqm1_pos.ne', h1]

private lemma tendsto_ll_floor_pow_div_log_hc {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let r : ℕ → ℝ := fun n ↦ Real.log (⌊q ^ n⌋₊ : ℝ) / ((n : ℝ) * Real.log q)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ 1 - Real.log 2 / ((n : ℝ) * Real.log q)) atTop (𝓝 1) := by
      have hden := tendsto_natCast_atTop_atTop.atTop_mul_const hlogq
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1,
        (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop 2] with n hn1 _
      have hden_pos : 0 < (n : ℝ) * Real.log q := mul_pos (Nat.cast_pos.mpr hn1) hlogq
      have hkn_ge : q ^ n / 2 ≤ (⌊q ^ n⌋₊ : ℝ) := by linarith [Nat.sub_one_lt_floor (q ^ n)]
      have hlog_ge : (n : ℝ) * Real.log q - Real.log 2 ≤ Real.log (⌊q ^ n⌋₊ : ℝ) := by
        simpa [Real.log_div (by positivity : q ^ n ≠ 0) two_ne_zero, Real.log_pow] using
          Real.log_le_log (by linarith) hkn_ge
      calc 1 - Real.log 2 / ((n : ℝ) * Real.log q)
          = ((n : ℝ) * Real.log q - Real.log 2) / ((n : ℝ) * Real.log q) := by field_simp
        _ ≤ Real.log (⌊q ^ n⌋₊ : ℝ) / ((n : ℝ) * Real.log q) :=
            div_le_div_of_nonneg_right hlog_ge hden_pos.le
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hden_pos : 0 < (n : ℝ) * Real.log q := mul_pos (Nat.cast_pos.mpr hn1) hlogq
      have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by
        exact_mod_cast (Nat.le_floor (by exact_mod_cast one_le_pow₀ hq.le) : 1 ≤ ⌊q ^ n⌋₊)
      have hlog_le : Real.log (⌊q ^ n⌋₊ : ℝ) ≤ (n : ℝ) * Real.log q := by
        simpa [Real.log_pow] using Real.log_le_log hkn_pos (Nat.floor_le (by positivity))
      exact (div_le_one hden_pos).mpr hlog_le
  have hlog_r : Tendsto (fun n : ℕ ↦ Real.log (r n)) atTop (𝓝 0) := by
    rw [← Real.log_one]; exact (Real.continuousAt_log one_ne_zero).tendsto.comp hr_tend
  have hnum : Tendsto (fun n : ℕ ↦ Real.log (Real.log q) + Real.log (r n)) atTop
      (𝓝 (Real.log (Real.log q))) := by simpa using tendsto_const_nhds.add hlog_r
  have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmain : Tendsto
      (fun n : ℕ ↦ 1 + (Real.log (Real.log q) + Real.log (r n)) / Real.log (n : ℝ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (hnum.div_atTop hlog_top)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_order.mp hr_tend).1 (1 / 2) (by norm_num)] with n hn2 hr_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrn_pos : 0 < r n := by linarith
  have hid : Real.log (⌊q ^ n⌋₊ : ℝ) = (n : ℝ) * Real.log q * r n := by
    dsimp only [r]; field_simp [(mul_pos hn_pos hlogq).ne']
  rw [hid, Real.log_mul (mul_pos hn_pos hlogq).ne' hrn_pos.ne', Real.log_mul hn_pos.ne' hlogq.ne']
  field_simp [hlogn_pos.ne']; ring

private lemma tendsto_ll_floor_pow_succ_div_hc {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦
      Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))
      atTop (𝓝 1) := by
  have hlog_succ :
      Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhi : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      rw [one_le_div (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    · filter_upwards [eventually_ge_atTop 2] with n hn2
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      calc Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)
          ≤ Real.log (2 * (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 2 * n)))
              hlogn_pos.le
        _ = 1 + Real.log 2 / Real.log (n : ℝ) := by
            rw [Real.log_mul two_ne_zero (by positivity)]; field_simp [hlogn_pos.ne']; ring
  have h1 := (tendsto_ll_floor_pow_div_log_hc hq).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))⁻¹)
      atTop (𝓝 1) := by simpa using (tendsto_ll_floor_pow_div_log_hc hq).inv₀ one_ne_zero
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) *
        (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) *
        (Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) / Real.log (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (h1.mul hlog_succ).mul h3
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop_hc hq).eventually_ge_atTop 3] with n hn2 hkn3
  have hlogn : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlogn1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  have hll_pos : Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) ≠ 0 :=
    (ll_pos_of_ge_three_hc (by exact_mod_cast hkn3)).ne'
  field_simp [hlogn, hlogn1, hll_pos]

private noncomputable def geomBlockIdxHC (q : ℝ) (k : ℕ) : ℕ :=
  sInf {m : ℕ | k < ⌊q ^ m⌋₊} - 1

private lemma geomBlockIdxHC_spec {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    ⌊q ^ geomBlockIdxHC q k⌋₊ ≤ k ∧ k < ⌊q ^ (geomBlockIdxHC q k + 1)⌋₊ := by
  let S : Set ℕ := {m : ℕ | k < ⌊q ^ m⌋₊}
  have hne : S.Nonempty := ((tendsto_floor_pow_atTop_hc hq).eventually_gt_atTop k).exists
  have hm_mem : sInf S ∈ S := Nat.sInf_mem hne
  have h0_not : (0 : ℕ) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, pow_zero, Nat.floor_one, not_lt]; exact hk
  have hm_pos : 1 ≤ sInf S := by
    by_contra hlt; exact h0_not ((by omega : sInf S = 0) ▸ hm_mem)
  have hprev_not : geomBlockIdxHC q k ∉ S := fun hmem ↦ by
    have := Nat.sInf_le hmem; dsimp only [geomBlockIdxHC, S] at this hm_pos; omega
  exact ⟨not_lt.mp hprev_not, Nat.sub_add_cancel hm_pos ▸ hm_mem⟩

private lemma tendsto_geomBlockIdxHC_atTop {q : ℝ} (hq : 1 < q) :
    Tendsto (geomBlockIdxHC q) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  refine ⟨max 1 ⌊q ^ N⌋₊, fun k hk ↦ ?_⟩
  have hlt := (geomBlockIdxHC_spec hq ((le_max_left _ _).trans hk)).2
  have hkN : ⌊q ^ N⌋₊ ≤ k := (le_max_right _ _).trans hk
  by_contra hnot
  have hmono : ⌊q ^ (geomBlockIdxHC q k + 1)⌋₊ ≤ ⌊q ^ N⌋₊ := monotone_floor_pow_hc hq (by omega)
  omega

private lemma exists_psiHalfLine_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {μ : ℝ} (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 1 ≤ n₀ ∧ 0 < C ∧ ∀ n ≥ n₀,
      0 < μ / (n : ℝ) ∧
      μ / (n : ℝ) < Real.pi / 2 ∧
      Integrable (fun ω ↦ (Real.cos (μ / (n : ℝ)))⁻¹ ^ reflectedHitTime X n ω) P ∧
      ∫ ω, (Real.cos (μ / (n : ℝ)))⁻¹ ^ reflectedHitTime X n ω ∂P ≤ C := by
  obtain ⟨n₀, hn₀, C, hC, hbound⟩ := exists_psiHalfLineClosedProd_uniform_bound hX.pos_param hμ0 hμπ
  refine ⟨n₀, C, hn₀, hC, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hn₀.trans hn
  obtain ⟨hθ0, hθ_pik, hθ_pi2, htan_half, hleC⟩ := hbound n hn
  have hθ_lo : -(Real.pi / (2 * (n : ℝ))) < μ / (n : ℝ) := by
    have : 0 < Real.pi / (2 * (n : ℝ)) := by have := Real.pi_pos; positivity
    linarith
  have htan_lt : ∀ j ∈ Finset.Ico 1 n,
      c * Real.tan (μ / (n : ℝ)) * Real.tan ((j : ℝ) * (μ / (n : ℝ))) < 1 :=
    fun j hj ↦ lt_of_le_of_lt (htan_half j hj) (by norm_num)
  have hint := hX.integrable_inv_cos_pow_reflectedHitTime hn1 hθ_lo hθ_pik htan_lt
  simp_rw [one_div] at hint
  refine ⟨hθ0, hθ_pi2, hint, ?_⟩
  rwa [hX.integral_inv_cos_pow_reflectedHitTime_eq_psi hn1 hθ_lo hθ_pik htan_lt]

private lemma summable_measureReal_reflectedHitTime_floor_pow_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {q μ A : ℝ}
    (hq : 1 < q) (hμ0 : 0 < μ) (hμπ : μ < Real.pi / 2) (hA : 2 / μ ^ 2 < A) :
    Summable (fun n : ℕ ↦ P.real
      {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ)}) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨n₀, C, hn₀, hC_pos, hpsi⟩ := exists_psiHalfLine_le hX hμ0 hμπ
  have hA_pos : 0 < A := lt_trans (by positivity) hA
  have hexp_gt : 1 < A * μ ^ 2 / 2 := by linarith [(div_lt_iff₀ (sq_pos_of_pos hμ0)).mp hA]
  have hsum_dom : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(A * μ ^ 2 / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
  have hev : ∀ᶠ n : ℕ in atTop,
      P.real {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤
        (reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ)} ≤ C * (n : ℝ) ^ (-(A * μ ^ 2 / 2)) := by
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge μ
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop_hc hq).eventually_ge_atTop (max n₀ n₁)] with n hn2 hkn
    set kn : ℕ := ⌊q ^ n⌋₊
    have hkn_n0 : n₀ ≤ kn := (le_max_left _ _).trans hkn
    have hkn_pos : (0 : ℝ) < (kn : ℝ) := Nat.cast_pos.mpr (hn₀.trans hkn_n0)
    obtain ⟨hθ0, hθ_pi2, hint, hpsi_le⟩ := hpsi kn hkn_n0
    set θ : ℝ := μ / (kn : ℝ)
    have hθ_le_one : |θ| ≤ 1 := by
      rw [abs_of_pos hθ0]
      exact (div_le_one hkn_pos).mpr (hn₁.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hkn)))
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_pi2⟩
    have hr_ge_one : 1 ≤ (Real.cos θ)⁻¹ := (one_le_inv₀ hcos_pos).mpr (Real.cos_le_one θ)
    have hr_pos : 0 < (Real.cos θ)⁻¹ := inv_pos.mpr hcos_pos
    set t : ℝ := A * (kn : ℝ) ^ 2 * Real.log (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
    let E : Set Ω := {ω | t ≤ (reflectedHitTime X kn ω : ℝ)}
    let F : Set Ω := {ω | ((Real.cos θ)⁻¹) ^ t ≤ ((Real.cos θ)⁻¹) ^ reflectedHitTime X kn ω}
    have hEF : E ⊆ F := fun ω hω ↦ by
      change t ≤ (reflectedHitTime X kn ω : ℝ) at hω
      change ((Real.cos θ)⁻¹) ^ t ≤ ((Real.cos θ)⁻¹) ^ reflectedHitTime X kn ω
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr_ge_one hω
    have hmeas_le : ((Real.cos θ)⁻¹) ^ t * P.real E ≤ C :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hEF) (Real.rpow_nonneg hr_pos.le t)).trans <|
        (mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ by positivity) hint _).trans hpsi_le
    have hrpow_inv : (((Real.cos θ)⁻¹) ^ t)⁻¹ = Real.exp (t * Real.log (Real.cos θ)) := by
      rw [Real.rpow_def_of_pos hr_pos, Real.log_inv, neg_mul, Real.exp_neg, inv_inv, mul_comm]
    have hlog_cos : t * Real.log (Real.cos θ) ≤ -(A * μ ^ 2 / 2) * Real.log (n : ℝ) := by
      calc t * Real.log (Real.cos θ)
          ≤ t * (-θ ^ 2 / 2) := mul_le_mul_of_nonneg_left (log_cos_bounds hθ_le_one).2 ht_nn
        _ = -(A * μ ^ 2 / 2) * Real.log (n : ℝ) := by dsimp only [t, θ]; field_simp [hkn_pos.ne']
    calc P.real E
        ≤ C * (((Real.cos θ)⁻¹) ^ t)⁻¹ :=
          (le_mul_inv_iff₀' (Real.rpow_pos_of_pos hr_pos t)).mpr hmeas_le
      _ = C * Real.exp (t * Real.log (Real.cos θ)) := by rw [hrpow_inv]
      _ ≤ C * Real.exp (-(A * μ ^ 2 / 2) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_cos) hC_pos.le
      _ = C * (n : ℝ) ^ (-(A * μ ^ 2 / 2)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun m ↦ hN (m + N) (Nat.le_add_left N m)) ((summable_nat_add_iff N).mpr hsum_dom)

private lemma limsup_ereal_reflectedHitTime_floor_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {q : ℝ} (hq : 1 < q) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun n : ℕ ↦
        (((reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) : ℝ) : EReal))
      atTop ≤ ((8 / Real.pi ^ 2 : ℝ) : EReal) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlog_div : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) atTop (𝓝 1) := by
    have hinv := (tendsto_ll_floor_pow_div_log_hc hq).inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr' ((eventually_ge_atTop 2).mono fun _ _ ↦ inv_div _ _)
  have hstep_A : ∀ {μ A : ℝ}, 0 < μ → μ < Real.pi / 2 → 2 / μ ^ 2 < A →
      ∀ᵐ ω ∂P, Filter.limsup
        (fun n : ℕ ↦
          (((reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ) /
            ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) : ℝ) : EReal))
        atTop ≤ (A : EReal) := fun {μ A} hμ0 hμπ hA ↦ by
    have hA_pos : 0 < A := lt_trans (by positivity) hA
    let E : ℕ → Set Ω := fun n ↦
      {ω | A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ)}
    have hsum := summable_measureReal_reflectedHitTime_floor_pow_ge hX hq hμ0 hμπ hA
    have htsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ⊤ := by
      have heq : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) :=
        funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
    refine ereal_le_coe_of_forall_pos_hc fun ε hε ↦ limsup_le_of_le isCobounded_le_of_bot ?_
    have hratio := (tendsto_order.mp hlog_div).2 (1 + ε / A) (by linarith [div_pos hε hA_pos])
    filter_upwards [hω.mono fun _ hn ↦ by
        dsimp only [E] at hn; simpa only [Set.mem_ofPred_eq, not_le] using hn,
      hratio, eventually_ge_atTop 2,
      (tendsto_floor_pow_atTop_hc hq).eventually_ge_atTop 3] with n hn_lt hn_rat _ hkn3
    have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊q ^ n⌋₊)
    have hll_pos : 0 < Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) :=
      ll_pos_of_ge_three_hc (by exact_mod_cast hkn3)
    refine EReal.coe_le_coe_iff.mpr ?_
    calc (reflectedHitTime X ⌊q ^ n⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))
        ≤ (A * (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (n : ℝ)) /
            ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) :=
          div_le_div_of_nonneg_right hn_lt.le (by positivity)
      _ = A * (Real.log (n : ℝ) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) := by
          field_simp [hkn_pos.ne', hll_pos.ne']
      _ ≤ A * (1 + ε / A) := mul_le_mul_of_nonneg_left hn_rat.le hA_pos.le
      _ = A + ε := by field_simp [hA_pos.ne']
  let μseq : ℕ → ℝ := fun m ↦ (Real.pi / 2) * (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))
  let Aseq : ℕ → ℝ := fun m ↦ 2 / (μseq m) ^ 2 + 1 / ((m + 1 : ℕ) : ℝ)
  have hμ_pos : ∀ m : ℕ, 0 < μseq m := fun m ↦ by
    dsimp only [μseq]; have := Real.pi_pos; positivity
  have hμ_lt : ∀ m : ℕ, μseq m < Real.pi / 2 := fun m ↦ by
    dsimp only [μseq]
    have hfrac : (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self (m + 1))
    nlinarith [Real.pi_pos]
  have hA_gt : ∀ m : ℕ, 2 / (μseq m) ^ 2 < Aseq m := fun m ↦ by
    dsimp only [Aseq]; linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hμ_tend : Tendsto μseq atTop (𝓝 (Real.pi / 2)) := by
    have hrat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      rw [sub_zero] at h1
      refine h1.congr fun m ↦ ?_
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      push_cast; field_simp [hpos.ne']; ring
    simpa only [μseq, mul_one] using hrat.const_mul (Real.pi / 2)
  have hA_tend : Tendsto Aseq atTop (𝓝 (8 / Real.pi ^ 2)) := by
    have h2pi : 2 / (Real.pi / 2) ^ 2 = 8 / Real.pi ^ 2 := by
      field_simp [Real.pi_pos.ne']; ring
    have h1 : Tendsto (fun m : ℕ ↦ 2 / (μseq m) ^ 2) atTop (𝓝 (8 / Real.pi ^ 2)) :=
      h2pi ▸ tendsto_const_nhds.div (hμ_tend.pow 2) (sq_pos_of_pos (by positivity)).ne'
    have h2 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [Aseq, add_zero] using h1.add h2
  filter_upwards [ae_all_iff.mpr fun m ↦ hstep_A (hμ_pos m) (hμ_lt m) (hA_gt m)] with ω hω
  refine ereal_le_coe_of_forall_pos_hc fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hA_tend).2 (8 / Real.pi ^ 2 + ε) (by linarith)).exists
  exact (hω m).trans (EReal.coe_le_coe_iff.mpr hm.le)

private lemma limsup_ereal_reflectedHitTime_le_mul_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) {q : ℝ} (hq : 1 < q) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop ≤ ((q ^ 2 * (8 / Real.pi ^ 2) : ℝ) : EReal) := by
  have hratio_tend : Tendsto (fun n : ℕ ↦
      ((⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) ^ 2 *
        (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) /
          Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))) atTop (𝓝 (q ^ 2)) := by
    simpa using ((tendsto_floor_pow_succ_div_hc hq).pow 2).mul (tendsto_ll_floor_pow_succ_div_hc hq)
  filter_upwards [hX.ae_reflectedHitTime_eq_one_add_sum,
    limsup_ereal_reflectedHitTime_floor_pow_le hX hq] with ω hsum hsub_sup
  have hinv_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      reflectedHitTime X a ω ≤ reflectedHitTime X b ω := by
    intro a b ha hab; rw [hsum a ha, hsum b (ha.trans hab)]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hab)) 1
  have hcont : Continuous (fun δ : ℝ ↦ (q ^ 2 + δ) * (8 / Real.pi ^ 2 + δ)) := by fun_prop
  refine ereal_le_coe_of_forall_pos_hc fun ε hε ↦ ?_
  have hlim_δ : Tendsto (fun δ : ℝ ↦ (q ^ 2 + δ) * (8 / Real.pi ^ 2 + δ))
      (𝓝[>] 0) (𝓝 (q ^ 2 * (8 / Real.pi ^ 2))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ_lt, _⟩ :=
    (((tendsto_order.mp hlim_δ).2 (q ^ 2 * (8 / Real.pi ^ 2) + ε) (by linarith)).and
      self_mem_nhdsWithin).exists
  have hlt_sub := lt_of_le_of_lt hsub_sup
    (EReal.coe_lt_coe_iff.mpr (by linarith : 8 / Real.pi ^ 2 < 8 / Real.pi ^ 2 + δ))
  have hev_sub : ∀ᶠ n : ℕ in atTop,
      (reflectedHitTime X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
        ((⌊q ^ (n + 1)⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ))) ≤
      8 / Real.pi ^ 2 + δ :=
    (tendsto_add_atTop_nat 1).eventually
      ((eventually_lt_of_limsup_lt hlt_sub).mono fun _ hm ↦ (EReal.coe_lt_coe_iff.mp hm).le)
  have hev_n := hev_sub.and (((tendsto_order.mp hratio_tend).2 (q ^ 2 + δ) (by linarith)).and
    ((tendsto_floor_pow_atTop_hc hq).eventually_ge_atTop 3))
  refine limsup_le_of_le isCobounded_le_of_bot ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_geomBlockIdxHC_atTop hq).eventually hev_n] with k hk1 ⟨hsub_n, hrat_n, hkn3⟩
  set n : ℕ := geomBlockIdxHC q k
  rcases geomBlockIdxHC_spec hq hk1 with ⟨hkn_le_k, hk_lt_kn1⟩
  have hkn1_ge3 : 3 ≤ ⌊q ^ (n + 1)⌋₊ := hkn3.trans (monotone_floor_pow_hc hq (Nat.le_succ n))
  have hS_le : (reflectedHitTime X k ω : ℝ) ≤ (reflectedHitTime X ⌊q ^ (n + 1)⌋₊ ω : ℝ) := by
    exact_mod_cast hinv_mono hk1 hk_lt_kn1.le
  have hll_kn_pos : 0 < Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) :=
    ll_pos_of_ge_three_hc (by exact_mod_cast hkn3)
  have hll_kn1_pos : 0 < Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) :=
    ll_pos_of_ge_three_hc (by exact_mod_cast hkn1_ge3)
  have hkn_pos : (0 : ℝ) < (⌊q ^ n⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊q ^ n⌋₊)
  have hkn1_pos : (0 : ℝ) < (⌊q ^ (n + 1)⌋₊ : ℝ) := by
    exact_mod_cast (by omega : 0 < ⌊q ^ (n + 1)⌋₊)
  have hden_kn_pos : 0 < (⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)) := by positivity
  have hden_mono := sq_mul_ll_mono_hc (by exact_mod_cast hkn3 : (3 : ℝ) ≤ (⌊q ^ n⌋₊ : ℝ))
    (by exact_mod_cast hkn_le_k : (⌊q ^ n⌋₊ : ℝ) ≤ (k : ℝ))
  refine EReal.coe_le_coe_iff.mpr ?_
  calc (reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log (k : ℝ)))
      ≤ (reflectedHitTime X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
          ((⌊q ^ n⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ n⌋₊ : ℝ))) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_kn_pos hden_mono).trans
          (div_le_div_of_nonneg_right hS_le hden_kn_pos.le)
    _ = (((⌊q ^ (n + 1)⌋₊ : ℝ) / (⌊q ^ n⌋₊ : ℝ)) ^ 2 *
          (Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)) / Real.log (Real.log (⌊q ^ n⌋₊ : ℝ)))) *
        ((reflectedHitTime X ⌊q ^ (n + 1)⌋₊ ω : ℝ) /
          ((⌊q ^ (n + 1)⌋₊ : ℝ) ^ 2 * Real.log (Real.log (⌊q ^ (n + 1)⌋₊ : ℝ)))) := by
        field_simp [hkn_pos.ne', hkn1_pos.ne', hll_kn_pos.ne', hll_kn1_pos.ne']
    _ ≤ (q ^ 2 + δ) * (8 / Real.pi ^ 2 + δ) :=
        mul_le_mul hrat_n.le hsub_n (by positivity) (by positivity)
    _ ≤ q ^ 2 * (8 / Real.pi ^ 2) + ε := hδ_lt.le

/-- Almost-sure upper Chung bound for `reflectedHitTime` in `EReal`:
`limsup_{k → ∞} T_k^+ / (k^2 log log k) ≤ 8 / π^2` almost surely. -/
theorem IsReflectedOnceReinforcedWalk.limsup_ereal_reflectedHitTime_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop ≤ ((8 / Real.pi ^ 2 : ℝ) : EReal) := by
  let qseq : ℕ → ℝ := fun m ↦ 1 + 1 / ((m + 1 : ℕ) : ℝ)
  have hq_gt : ∀ m : ℕ, 1 < qseq m := fun m ↦ by
    dsimp only [qseq]; linarith [show (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) by positivity]
  have hq_tend : Tendsto (fun m : ℕ ↦ (qseq m) ^ 2 * (8 / Real.pi ^ 2)) atTop
      (𝓝 (8 / Real.pi ^ 2)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h1 : Tendsto qseq atTop (𝓝 1) := by simpa [qseq] using tendsto_const_nhds.add h0
    simpa using (h1.pow 2).mul_const (8 / Real.pi ^ 2)
  filter_upwards [ae_all_iff.mpr fun m ↦
    limsup_ereal_reflectedHitTime_le_mul_sq hX (hq_gt m)] with ω hω
  refine ereal_le_coe_of_forall_pos_hc fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hq_tend).2 (8 / Real.pi ^ 2 + ε) (by linarith)).exists
  exact (hω m).trans (EReal.coe_le_coe_iff.mpr hm.le)

/-- Almost-sure upper Chung bound for `reflectedHitTime` in `ℝ`:
`T_k^+ / (k^2 log log k)` is almost surely bounded above along `atTop` with real `limsup` at most
`8 / π^2`. -/
theorem IsReflectedOnceReinforcedWalk.limsup_reflectedHitTime_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≤ ·) atTop
        (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) ∧
      Filter.limsup
        (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))
        atTop ≤ 8 / Real.pi ^ 2 := by
  filter_upwards [hX.limsup_ereal_reflectedHitTime_le] with ω hω
  exact (ereal_limsup_le_coe_iff ((eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg
    (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
      (ll_pos_of_ge_three_hc (by exact_mod_cast hk3)).le))).mp hω

/-- Exact almost-sure Chung upper envelope for `reflectedHitTime` in `EReal`:
`limsup_{k → ∞} T_k^+ / (k^2 log log k) = 8 / π^2` almost surely. -/
theorem IsReflectedOnceReinforcedWalk.limsup_ereal_reflectedHitTime_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop = ((8 / Real.pi ^ 2 : ℝ) : EReal) := by
  filter_upwards [hX.limsup_ereal_reflectedHitTime_le, hX.le_limsup_ereal_reflectedHitTime]
    with _ hle hge
  exact le_antisymm hle hge

/-- Exact almost-sure Chung upper envelope for `reflectedHitTime` in `ℝ`:
`limsup_{k → ∞} T_k^+ / (k^2 log log k) = 8 / π^2` almost surely. -/
theorem IsReflectedOnceReinforcedWalk.limsup_reflectedHitTime_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (reflectedHitTime X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))
      atTop = 8 / Real.pi ^ 2 := by
  filter_upwards [hX.limsup_reflectedHitTime_le, hX.le_limsup_ereal_reflectedHitTime]
    with ω ⟨hbdd, hle⟩ hge_e
  refine le_antisymm hle (le_limsup_of_coe_le_ereal_limsup ?_ hbdd hge_e)
  exact (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sq_nonneg _) (ll_pos_of_ge_three_hc (by exact_mod_cast hk3)).le)

end HalfLineChungUpper

/-! ### 3. Remark 1.1: half-line Chung LIL for all `c > 0` and Serlet parametrization -/

section HalfLineChungRangeAndSerlet

private lemma eight_div_pi_sq_rpow_neg_half :
    (8 / Real.pi ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi / Real.sqrt 8 := by
  have hpos : 0 ≤ 8 / Real.pi ^ 2 := by positivity
  rw [Real.rpow_neg hpos, ← Real.inv_rpow hpos, inv_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]

private lemma ae_limsup_ereal_invRange_eq_halfLine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop = ((8 / Real.pi ^ 2 : ℝ) : EReal) := by
  filter_upwards [hX.limsup_ereal_reflectedHitTime_eq, hX.ae_reflectedHitTime_eq_invRange]
    with ω hlim heq
  simpa only [← heq] using hlim

private lemma ae_limsup_invRange_eq_halfLine
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))
      atTop = 8 / Real.pi ^ 2 := by
  filter_upwards [hX.limsup_reflectedHitTime_eq, hX.ae_reflectedHitTime_eq_invRange]
    with ω hlim heq
  simpa only [← heq] using hlim

/-- Remark 1.1 half-line Chung-type LIL for the range `R_n`: for any reflected once-reinforced
random walk on `ℤ₊` with reinforcement parameter `c > 0`, almost surely
`liminf_{n → ∞} R_n / √(n / log log n) = π / √8`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_chung_lil_range
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (rangeWalk X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 8 := by
  filter_upwards [liminf_rangeWalk_div_sqrt_div_of_limsup_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (ae_limsup_invRange_eq_halfLine hX)] with _ hω
  rwa [eight_div_pi_sq_rpow_neg_half] at hω

/-- Remark 1.1 half-line Chung-type LIL for the running maximum `M_n`: for every `c > 0`,
almost surely `liminf_{n → ∞} M_n / √(n / log log n) = π / √8`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 8 := by
  filter_upwards [hX.halfLine_chung_lil_range, hX.ae_rangeWalk_eq_runningMax] with ω hω heq
  simpa only [← heq, Int.cast_natCast] using hω

/-- Half-line Chung-type LIL in `EReal` for `runningMax X n` for every `c > 0`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_ereal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦
        (((runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)) : ℝ) : EReal))
      atTop = ((Real.pi / Real.sqrt 8 : ℝ) : EReal) := by
  filter_upwards [liminf_ereal_rangeWalk_div_sqrt_div_of_limsup_ereal_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (ae_limsup_ereal_invRange_eq_halfLine hX), hX.ae_rangeWalk_eq_runningMax] with ω hω heq
  rw [eight_div_pi_sq_rpow_neg_half] at hω
  simpa only [← heq, Int.cast_natCast] using hω

/-- Half-line Chung-type LIL in `ℝ` for `runningMax X n`, bundled with explicit boundedness below
and coboundedness below along `atTop`. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_bounded
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsReflectedOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P,
      IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n))) ∧
      Filter.liminf
        (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
        atTop = Real.pi / Real.sqrt 8 := by
  filter_upwards [liminf_rangeWalk_div_sqrt_div_bounded_of_limsup_ereal_invRange_of_ae
    hX.ae_isNearestNeighborPath (div_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (ae_limsup_ereal_invRange_eq_halfLine hX), hX.ae_rangeWalk_eq_runningMax]
    with ω ⟨hb, hc, hω⟩ heq
  rw [eight_div_pi_sq_rpow_neg_half] at hω
  simpa only [← heq, Int.cast_natCast] using ⟨hb, hc, hω⟩

/-- For `-1 < r < 1`, Serlet's parameter `serletBeta r = (1 + r) / (1 - r)` is positive
(extending Serlet's `r ∈ [0, 1)` self-attractive regime `serletBeta r ≥ 1` to all `c > 0`). -/
theorem serletBeta_pos_of_mem_Ioo {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) : 0 < serletBeta r := by
  rw [serletBeta_def]; exact div_pos (by linarith) (by linarith)

/-- Remark 1.1 under Serlet's parametrization `(1 - r) / 2 = 1 / (1 + serletBeta r)` for all
`r ∈ (-1, 1)` (covering both Serlet's `r ∈ [0, 1)` regime and `r ∈ (-1, 0)`):
`liminf_{n → ∞} M_n / √(n / log log n) = π / √8` almost surely. -/
theorem IsReflectedOnceReinforcedWalk.halfLine_chung_lil_runningMax_of_serletBeta
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℝ} {X : ℕ → Ω → ℤ}
    (_hr0 : -1 < r) (_hr1 : r < 1) (hX : IsReflectedOnceReinforcedWalk P (serletBeta r) X) :
    ∀ᵐ ω ∂P, Filter.liminf
      (fun n : ℕ ↦ (runningMax X n ω : ℝ) / Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 8 :=
  hX.halfLine_chung_lil_runningMax

/-- Canonical product-space specialization of the half-line Chung-type LIL (Remark 1.1) on
`(canonicalORRWMeasure c, canonicalReflectedORRWWalk)` for every `c > 0`. -/
theorem halfLine_chung_lil_canonical {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂canonicalORRWMeasure c, Filter.liminf
      (fun n : ℕ ↦
        (runningMax canonicalReflectedORRWWalk n ω : ℝ) /
          Real.sqrt ((n : ℝ) / Real.log (Real.log n)))
      atTop = Real.pi / Real.sqrt 8 :=
  (isReflectedOnceReinforcedWalk_canonical hc).halfLine_chung_lil_runningMax

end HalfLineChungRangeAndSerlet

end Papers.arxiv_2610_36790
