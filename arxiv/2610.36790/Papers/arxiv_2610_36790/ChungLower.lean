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

public import Papers.arxiv_2610_36790.InverseRangeDecomp
public import Papers.arxiv_2610_36790.ExitTimeSpectral
public import Papers.arxiv_2610_36790.AnalyticEstimates
public import Papers.arxiv_2610_36790.MonotoneInversion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lower Chung Bound for the Inverse Range

This module proves the lower Chung bound for the inverse range `S_k` of a once-reinforced random
walk on `ℤ` with reinforcement parameter `c > 0` unconditionally under standard Lean axioms.

Combining the spectral exit-time lower bound on the canonical simple symmetric random walk space
(`ssrwMeasure`, `ssrwExitTime`) with the excursion decomposition of the inverse range increments
`T_i = S_{i+1} - S_i`, we derive an explicit cosine-power lower bound on the upper tail of `T_i`.
Together with the quartic Taylor estimate for `log (cos (π / i))`, divergence of the logarithmic
harmonic series `∑ 1 / (i (log i)^p)` for `p ≤ 1`, and the second Borel-Cantelli lemma for
independent events, this yields the almost-sure lower bound
`2 / π^2 ≤ limsup_{k → ∞} S_k / (k^2 log log k)` in both `EReal` and `ℝ`.

## Main declarations

* `Papers.arxiv_2610_36790.ssrwMeasure_exitTime_tail_ge`: even-time exit-time tail lower bound
  for `ssrwExitTime` under `ssrwMeasure`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.measureReal_rangeIncrement_ge_cos_pow`: lower
  tail bound for `rangeIncrement X i` in terms of `cos (π / i) ^ (2 m)`.
* `Papers.arxiv_2610_36790.not_summable_inv_mul_log_rpow_of_le_one`,
  `Papers.arxiv_2610_36790.not_summable_inv_mul_log_rpow_of_lt_one`: divergence of
  `∑ 1 / (i * (log i) ^ p)` for `p ≤ 1` and `p < 1`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.le_limsup_ereal_invRange_of_lt`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.le_limsup_ereal_invRange`: almost-sure lower
  Chung bound for the inverse range in `EReal`.
* `Papers.arxiv_2610_36790.le_limsup_of_coe_le_ereal_limsup`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.le_limsup_invRange_of_isBoundedUnder`: real
  `limsup` extraction under `IsBoundedUnder`.

## Source correspondence

* Section 3.3, Lemma 3.4 (`\label{lem-3.4}`, Equation `\eqref{lem-3.4-a}`),
  Proposition 3.2 (`\label{pro-3.2}`, Equation `\eqref{pro-3.2-a}`), and Equations `\eqref{3.3}`,
  `\eqref{3.4}`, and `\eqref{3.4-1}` of `arXiv:2610.36790v1` (proved under standard Lean axioms).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Exit-time and increment tail lower bounds -/

section TailBounds

private lemma ssrwMeasure_real_eval_eq (k : ℕ) (v : Bool) :
    ssrwMeasure.real {b : ℕ → Bool | b k = v} = 1 / 2 := by
  have hpre : {b : ℕ → Bool | b k = v} = (fun b : ℕ → Bool ↦ b k) ⁻¹' {v} := rfl
  have hmap : ssrwMeasure.map (fun b : ℕ → Bool ↦ b k) = ssrwStepMeasure := by
    rw [ssrwMeasure_def]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ssrwStepMeasure) k
  rw [hpre, Measure.real,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton v), hmap]
  exact ssrwStepMeasure_real_singleton v

/-- Even-time exit-time tail lower bound on the simple symmetric random walk space: for `2 ≤ i`
and `m : ℕ`,
`(2 / i) * cos(π / i) ^ (2 * m) ≤ ssrwMeasure.real {b | 2 * m < ssrwExitTime i b}`. -/
theorem ssrwMeasure_exitTime_tail_ge {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    (2 : ℝ) / (i : ℝ) * (Real.cos (Real.pi / (i : ℝ))) ^ (2 * m) ≤
      ssrwMeasure.real {b | 2 * m < ssrwExitTime i b} := by
  let ξ : ℕ → (ℕ → Bool) → Bool := fun k b ↦ b k
  have hmeas : ∀ k : ℕ, Measurable (ξ k) := fun k ↦ measurable_pi_apply k
  have hind : iIndepFun ξ ssrwMeasure := by
    rw [ssrwMeasure_def]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ssrwStepMeasure)
      (X := fun _ (x : Bool) ↦ x) (fun _ ↦ measurable_id)
  have hp : ∀ k : ℕ, ssrwMeasure.real {b | ξ k b = true} = 1 / 2 :=
    fun k ↦ ssrwMeasure_real_eval_eq k true
  have hq : ∀ k : ℕ, ssrwMeasure.real {b | ξ k b = false} = 1 / 2 :=
    fun k ↦ ssrwMeasure_real_eval_eq k false
  have htail := ssrw_exitTime_tail_ge hmeas hind hp hq hi m
  dsimp only [ξ] at htail
  have heq : {b : ℕ → Bool |
      2 * m < sInf {t : ℕ |
        (∑ s ∈ Finset.range t, if b s then (1 : ℤ) else -1) = -1 ∨
          (∑ s ∈ Finset.range t, if b s then (1 : ℤ) else -1) = (i : ℤ) - 1}} =
      {b : ℕ → Bool | 2 * m < ssrwExitTime i b} := by
    ext b
    simp only [Set.mem_ofPred_eq, ssrwExitTime_def, ssrwWalk_def]
  rwa [heq] at htail

/-- Cosine-power lower tail bound for the inverse range increments of a once-reinforced random
walk: for `2 ≤ i` and `m : ℕ`,
`(2 * c / ((1 + c) * i)) * cos(π / i) ^ (2 * m) ≤ P.real {ω | 2 * m + 2 ≤ rangeIncrement X i ω}`.
-/
theorem IsOnceReinforcedWalk.measureReal_rangeIncrement_ge_cos_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {i : ℕ} (hi : 2 ≤ i) (m : ℕ) :
    (2 * c / ((1 + c) * (i : ℝ))) * (Real.cos (Real.pi / (i : ℝ))) ^ (2 * m) ≤
      P.real {ω | 2 * m + 2 ≤ rangeIncrement X i ω} := by
  have hc : 0 < c := hX.pos_param
  have hc1 : 1 + c ≠ 0 := by linarith
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hc_div : 0 ≤ c / (1 + c) := by positivity
  calc (2 * c / ((1 + c) * (i : ℝ))) * (Real.cos (Real.pi / (i : ℝ))) ^ (2 * m)
      = (c / (1 + c)) * ((2 : ℝ) / (i : ℝ) * (Real.cos (Real.pi / (i : ℝ))) ^ (2 * m)) := by
          field_simp [hc1, hi0]
    _ ≤ (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime i b} :=
        mul_le_mul_of_nonneg_left (ssrwMeasure_exitTime_tail_ge hi m) hc_div
    _ ≤ P.real {ω | 2 * m + 2 ≤ rangeIncrement X i ω} :=
        hX.measureReal_rangeIncrement_ge (by omega) m

end TailBounds

/-! ### 2. Divergence of logarithmic harmonic series -/

section LogHarmonicDivergence

private lemma one_lt_log_of_ge_three {t : ℝ} (ht : 3 ≤ t) : 1 < Real.log t := by
  have hexp : Real.exp 1 < t := lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) ht
  rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by linarith)]

private lemma log_log_pos_of_ge_three {t : ℝ} (ht : 3 ≤ t) : 0 < Real.log (Real.log t) :=
  Real.log_pos (one_lt_log_of_ge_three ht)

private lemma log_log_add_one_sub_bounds {t : ℝ} (ht : 3 ≤ t) :
    0 ≤ Real.log (Real.log (t + 1)) - Real.log (Real.log t) ∧
      Real.log (Real.log (t + 1)) - Real.log (Real.log t) ≤ 1 / (t * Real.log t) := by
  have ht_pos : 0 < t := by linarith
  have hlog_t : 1 < Real.log t := one_lt_log_of_ge_three ht
  have hmono : Real.log (Real.log t) ≤ Real.log (Real.log (t + 1)) :=
    Real.log_le_log (by linarith) (Real.log_le_log ht_pos (by linarith))
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  let g : ℝ → ℝ := fun x ↦ Real.log (Real.log x)
  let g' : ℝ → ℝ := fun x ↦ x⁻¹ / Real.log x
  have hderiv : ∀ x ∈ Set.Icc t (t + 1), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le ht_pos hx.1
    have hlog_x : 1 < Real.log x := one_lt_log_of_ge_three (ht.trans hx.1)
    exact (Real.hasDerivAt_log hx_pos.ne').log (by linarith)
  have hcont : ContinuousOn g (Set.Icc t (t + 1)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : t < t + 1)
    hcont (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
  have hslope' : Real.log (Real.log (t + 1)) - Real.log (Real.log t) = 1 / (ξ * Real.log ξ) := by
    have hd : t + 1 - t = 1 := by ring
    dsimp only [g, g'] at hslope
    rw [hd, div_one, inv_eq_one_div, div_div] at hslope
    exact hslope.symm
  rw [hslope']
  have hlog_ξ : Real.log t ≤ Real.log ξ := Real.log_le_log ht_pos hξ.1.le
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hξ.1.le hlog_ξ (by linarith) (by linarith [hξ.1]))

private lemma not_summable_shift_inv_mul_log :
    ¬ Summable (fun k : ℕ ↦ 1 / (((k + 3 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ))) := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 / (((k + 3 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ)) := fun k ↦ by
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
    have hlog : 1 < Real.log ((k + 3 : ℕ) : ℝ) := one_lt_log_of_ge_three hk3
    positivity
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]
  have hlower : ∀ N : ℕ,
      Real.log (Real.log ((N + 3 : ℕ) : ℝ)) - Real.log (Real.log 3) ≤
        ∑ k ∈ Finset.range N, 1 / (((k + 3 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ)) := fun N ↦ by
    have htel := Finset.sum_range_sub (fun k : ℕ ↦ Real.log (Real.log ((k + 3 : ℕ) : ℝ))) N
    simp only [Nat.zero_add, Nat.cast_ofNat] at htel
    rw [← htel]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
    have hcast : ((k + 1 + 3 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact (log_log_add_one_sub_bounds hk3).2
  have htend_arg : Tendsto (fun N : ℕ ↦ ((N + 3 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast Nat.le_add_right N 3
  have htend_ll : Tendsto
      (fun N : ℕ ↦ Real.log (Real.log ((N + 3 : ℕ) : ℝ)) - Real.log (Real.log 3))
      atTop atTop :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp htend_arg)).atTop_add
      tendsto_const_nhds
  exact tendsto_atTop_mono hlower htend_ll

/-- The series `∑ 1 / (i * (log i) ^ p)` diverges for every `p ≤ 1`. -/
theorem not_summable_inv_mul_log_rpow_of_le_one {p : ℝ} (hp : p ≤ 1) :
    ¬ Summable (fun i : ℕ ↦ 1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ p)) := by
  intro hsum
  have hshift : Summable
      (fun k : ℕ ↦ 1 / (((k + 3 : ℕ) : ℝ) * (Real.log ((k + 3 : ℕ) : ℝ)) ^ p)) :=
    (summable_nat_add_iff 3).mpr hsum
  refine not_summable_shift_inv_mul_log (Summable.of_nonneg_of_le ?_ ?_ hshift)
  · intro k
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
    have hlog : 1 < Real.log ((k + 3 : ℕ) : ℝ) := one_lt_log_of_ge_three hk3
    positivity
  · intro k
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
    have hlog : 1 < Real.log ((k + 3 : ℕ) : ℝ) := one_lt_log_of_ge_three hk3
    have hrpow_pos : 0 < (Real.log ((k + 3 : ℕ) : ℝ)) ^ p :=
      Real.rpow_pos_of_pos (by linarith) p
    have hrpow_le : (Real.log ((k + 3 : ℕ) : ℝ)) ^ p ≤ Real.log ((k + 3 : ℕ) : ℝ) := by
      calc (Real.log ((k + 3 : ℕ) : ℝ)) ^ p
          ≤ (Real.log ((k + 3 : ℕ) : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlog.le hp
        _ = Real.log ((k + 3 : ℕ) : ℝ) := Real.rpow_one _
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hrpow_le (by linarith))

/-- The series `∑ 1 / (i * (log i) ^ p)` diverges for every `p < 1`. -/
theorem not_summable_inv_mul_log_rpow_of_lt_one {p : ℝ} (hp : p < 1) :
    ¬ Summable (fun i : ℕ ↦ 1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ p)) :=
  not_summable_inv_mul_log_rpow_of_le_one hp.le

end LogHarmonicDivergence

/-! ### 3. Almost-sure lower Chung bound for the inverse range -/

section ChungLowerBound

private noncomputable def chungRadius (A : ℝ) (i : ℕ) : ℕ :=
  Nat.floor (A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) / 2)

private def chungIncrementEvent {Ω : Type*} (X : ℕ → Ω → ℤ) (A : ℝ) (i : ℕ) : Set Ω :=
  {ω | 2 * chungRadius A i + 2 ≤ rangeIncrement X i ω}

private lemma chungRadius_bounds {A : ℝ} (hA : 0 < A) {i : ℕ} (hi : 3 ≤ i) :
    A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) < ((2 * chungRadius A i + 2 : ℕ) : ℝ) ∧
      ((2 * chungRadius A i : ℕ) : ℝ) ≤ A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) ∧
      A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) - 2 < ((2 * chungRadius A i : ℕ) : ℝ) := by
  set u : ℝ := A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) / 2
  have hi3 : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hll : 0 < Real.log (Real.log (i : ℝ)) := log_log_pos_of_ge_three hi3
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hfl_le : (chungRadius A i : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hlt_fl : u < (chungRadius A i : ℝ) + 1 := Nat.lt_floor_add_one u
  have hcast1 : ((2 * chungRadius A i + 2 : ℕ) : ℝ) = 2 * (chungRadius A i : ℝ) + 2 := by
    push_cast; ring
  have hcast2 : ((2 * chungRadius A i : ℕ) : ℝ) = 2 * (chungRadius A i : ℝ) := by push_cast; ring
  rw [hcast1, hcast2]
  refine ⟨by dsimp only [u] at hlt_fl; linarith,
    by dsimp only [u] at hfl_le; linarith,
    by dsimp only [u] at hlt_fl; linarith⟩

private lemma measurableSet_chungIncrementEvent {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℤ} (hX : ∀ n : ℕ, Measurable (X n)) (A : ℝ) (i : ℕ) :
    MeasurableSet (chungIncrementEvent X A i) :=
  measurable_rangeIncrement hX i
    (MeasurableSet.of_discrete (s := Set.Ici (2 * chungRadius A i + 2)))

private lemma iIndepSet_chungIncrementEvent_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) (A : ℝ) :
    iIndepSet (fun k : ℕ ↦ chungIncrementEvent X A (k + 3)) P := by
  have hind : iIndepFun (fun k : ℕ ↦ rangeIncrement X (k + 3)) P := by
    have hinj : Function.Injective (fun k : ℕ ↦ k + 2) :=
      fun a b (h : a + 2 = b + 2) ↦ by omega
    convert hX.iIndepFun_rangeIncrement_succ.precomp hinj using 1
  rw [iIndepSet_iff_meas_biInter
    (fun k ↦ measurableSet_chungIncrementEvent hX.measurable_walk A (k + 3))]
  intro s
  exact hind.measure_inter_preimage_eq_mul s
    (sets := fun k ↦ Set.Ici (2 * chungRadius A (k + 3) + 2))
    (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma cos_pi_div_pos_and_le_one {i : ℕ} (hi : 4 ≤ i) :
    |Real.pi / (i : ℝ)| ≤ 1 ∧ 0 < Real.cos (Real.pi / (i : ℝ)) := by
  have hi4 : (4 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv_pos : 0 < Real.pi / (i : ℝ) := by positivity
  have hdiv_lt_one : Real.pi / (i : ℝ) < 1 :=
    (div_lt_one (by linarith)).mpr (Real.pi_lt_four.trans_le hi4)
  refine ⟨by rw [abs_of_pos hdiv_pos]; exact hdiv_lt_one.le,
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩⟩

private lemma tendsto_natCast_sq_atTop : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_two_mul_chungRadius_mul_log_cos_div {A : ℝ} (hA : 0 < A) :
    Tendsto (fun i : ℕ ↦
      ((2 * chungRadius A i : ℕ) : ℝ) * Real.log (Real.cos (Real.pi / (i : ℝ))) /
        Real.log (Real.log (i : ℝ)))
      atTop (𝓝 (-(A * Real.pi ^ 2 / 2))) := by
  let S : ℕ → ℝ := fun i ↦ (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ))
  have hdenom : Tendsto S atTop atTop :=
    tendsto_natCast_sq_atTop.atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlo_lim : Tendsto (fun i : ℕ ↦ -(A * Real.pi ^ 2 / 2) - A * Real.pi ^ 4 / (i : ℝ) ^ 2)
      atTop (𝓝 (-(A * Real.pi ^ 2 / 2))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_sq_atTop) :
      Tendsto _ atTop (𝓝 (-(A * Real.pi ^ 2 / 2) - 0)))
  have hhi_lim : Tendsto (fun i : ℕ ↦ -(A * Real.pi ^ 2 / 2) + Real.pi ^ 2 / S i)
      atTop (𝓝 (-(A * Real.pi ^ 2 / 2))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hdenom) :
      Tendsto _ atTop (𝓝 (-(A * Real.pi ^ 2 / 2) + 0)))
  have hall_top : Tendsto (fun i : ℕ ↦ A * S i) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hA hdenom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with i hi4
    have hi3 : 3 ≤ i := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (i : ℝ)) :=
      log_log_pos_of_ge_three (by exact_mod_cast hi3)
    have hcos_b := (log_cos_bounds (cos_pi_div_pos_and_le_one hi4).1).1
    have hr_le := (chungRadius_bounds hA hi3).2.1
    have hneg_lo : -(Real.pi / (i : ℝ)) ^ 2 / 2 - (Real.pi / (i : ℝ)) ^ 4 ≤ 0 := by
      linarith [show 0 ≤ (Real.pi / (i : ℝ)) ^ 2 / 2 + (Real.pi / (i : ℝ)) ^ 4 by positivity]
    rw [le_div_iff₀ hll_pos]
    calc (-(A * Real.pi ^ 2 / 2) - A * Real.pi ^ 4 / (i : ℝ) ^ 2) * Real.log (Real.log (i : ℝ))
        = (A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ))) *
            (-(Real.pi / (i : ℝ)) ^ 2 / 2 - (Real.pi / (i : ℝ)) ^ 4) := by field_simp [hi_pos.ne']
      _ ≤ ((2 * chungRadius A i : ℕ) : ℝ) *
            (-(Real.pi / (i : ℝ)) ^ 2 / 2 - (Real.pi / (i : ℝ)) ^ 4) :=
          mul_le_mul_of_nonpos_right hr_le hneg_lo
      _ ≤ ((2 * chungRadius A i : ℕ) : ℝ) * Real.log (Real.cos (Real.pi / (i : ℝ))) :=
          mul_le_mul_of_nonneg_left hcos_b (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 4, hall_top.eventually_ge_atTop 2] with i hi4 _
    have hi3 : 3 ≤ i := by omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
    have hll_pos : 0 < Real.log (Real.log (i : ℝ)) :=
      log_log_pos_of_ge_three (by exact_mod_cast hi3)
    have hcos_hi := (log_cos_bounds (cos_pi_div_pos_and_le_one hi4).1).2
    have hr_gt := (chungRadius_bounds hA hi3).2.2
    have hneg_hi : -(Real.pi / (i : ℝ)) ^ 2 / 2 ≤ 0 := by
      linarith [show 0 ≤ (Real.pi / (i : ℝ)) ^ 2 / 2 by positivity]
    rw [div_le_iff₀ hll_pos]
    calc ((2 * chungRadius A i : ℕ) : ℝ) * Real.log (Real.cos (Real.pi / (i : ℝ)))
        ≤ ((2 * chungRadius A i : ℕ) : ℝ) * (-(Real.pi / (i : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hcos_hi (Nat.cast_nonneg _)
      _ ≤ (A * (i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ)) - 2) *
            (-(Real.pi / (i : ℝ)) ^ 2 / 2) :=
          mul_le_mul_of_nonpos_right hr_gt.le hneg_hi
      _ = (-(A * Real.pi ^ 2 / 2) + Real.pi ^ 2 / S i) * Real.log (Real.log (i : ℝ)) := by
          dsimp only [S]; field_simp [hi_pos.ne', hll_pos.ne']; ring

private lemma eventually_measureReal_chungIncrementEvent_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A) (hA_lt : A < 2 / Real.pi ^ 2) :
    ∃ p : ℝ, p < 1 ∧ ∀ᶠ i : ℕ in atTop,
      (2 * c / (1 + c)) * (1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ p)) ≤
        P.real (chungIncrementEvent X A i) := by
  let α : ℝ := A * Real.pi ^ 2 / 2
  have hα_lt : α < 1 := by
    dsimp only [α]; linarith [(lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mp hA_lt]
  let p : ℝ := (α + 1) / 2
  refine ⟨p, by dsimp only [p]; linarith, ?_⟩
  have hev := (tendsto_order.mp (tendsto_two_mul_chungRadius_mul_log_cos_div hA_pos)).1 (-p)
    (by dsimp only [p, α] at hα_lt ⊢; linarith)
  filter_upwards [eventually_ge_atTop 4, hev] with i hi4 hquo
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have hlog_gt : 1 < Real.log (i : ℝ) :=
    one_lt_log_of_ge_three (by exact_mod_cast (by omega : 3 ≤ i))
  have hlog_pos : 0 < Real.log (i : ℝ) := by linarith
  obtain ⟨_, hcos_pos⟩ := cos_pi_div_pos_and_le_one hi4
  have hexp_ge : -p * Real.log (Real.log (i : ℝ)) ≤
      ((2 * chungRadius A i : ℕ) : ℝ) * Real.log (Real.cos (Real.pi / (i : ℝ))) :=
    ((lt_div_iff₀ (Real.log_pos hlog_gt)).mp hquo).le
  have hpow_ge : 1 / (Real.log (i : ℝ)) ^ p ≤
      (Real.cos (Real.pi / (i : ℝ))) ^ (2 * chungRadius A i) := by
    rw [one_div, ← Real.rpow_neg hlog_pos.le, Real.rpow_def_of_pos hlog_pos, mul_comm,
      show (Real.cos (Real.pi / (i : ℝ))) ^ (2 * chungRadius A i) =
        Real.exp (((2 * chungRadius A i : ℕ) : ℝ) * Real.log (Real.cos (Real.pi / (i : ℝ)))) by
        rw [Real.exp_nat_mul, Real.exp_log hcos_pos]]
    exact Real.exp_le_exp.mpr hexp_ge
  have hc : 0 < c := hX.pos_param
  have hc1 : 1 + c ≠ 0 := by linarith
  have hrpow_ne : (Real.log (i : ℝ)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hlog_pos p).ne'
  calc (2 * c / (1 + c)) * (1 / ((i : ℝ) * (Real.log (i : ℝ)) ^ p))
      = (2 * c / ((1 + c) * (i : ℝ))) * (1 / (Real.log (i : ℝ)) ^ p) := by
          field_simp [hc1, hi_pos.ne', hrpow_ne]
    _ ≤ (2 * c / ((1 + c) * (i : ℝ))) *
          (Real.cos (Real.pi / (i : ℝ))) ^ (2 * chungRadius A i) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    _ ≤ P.real (chungIncrementEvent X A i) :=
        hX.measureReal_rangeIncrement_ge_cos_pow (by omega) (chungRadius A i)

private lemma tsum_chungIncrementEvent_shift_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A) (hA_lt : A < 2 / Real.pi ^ 2) :
    (∑' k : ℕ, P (chungIncrementEvent X A (k + 3))) = ⊤ := by
  by_contra hne_top
  have hsum_real : Summable (fun k : ℕ ↦ P.real (chungIncrementEvent X A (k + 3))) :=
    ENNReal.summable_toReal hne_top
  obtain ⟨p, hp_lt, hev⟩ := eventually_measureReal_chungIncrementEvent_ge hX hA_pos hA_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hsum_shift : Summable (fun m : ℕ ↦ P.real (chungIncrementEvent X A (m + N₀ + 3))) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff N₀).mpr hsum_real
  have hc : 0 < c := hX.pos_param
  have hC : 0 < 2 * c / (1 + c) := by positivity
  have hcomp : Summable (fun m : ℕ ↦ (2 * c / (1 + c)) *
      (1 / (((m + N₀ + 3 : ℕ) : ℝ) * (Real.log ((m + N₀ + 3 : ℕ) : ℝ)) ^ p))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ hN₀ (m + N₀ + 3) (by omega)) hsum_shift
    have hm3 : (3 : ℝ) ≤ ((m + N₀ + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 (m + N₀)
    have hlog : 1 < Real.log ((m + N₀ + 3 : ℕ) : ℝ) := one_lt_log_of_ge_three hm3
    have hrpow : 0 < (Real.log ((m + N₀ + 3 : ℕ) : ℝ)) ^ p :=
      Real.rpow_pos_of_pos (by linarith) p
    positivity
  have hcomp' : Summable (fun m : ℕ ↦
      1 / (((m + (N₀ + 3) : ℕ) : ℝ) * (Real.log ((m + (N₀ + 3) : ℕ) : ℝ)) ^ p)) := by
    convert hcomp.mul_left (2 * c / (1 + c))⁻¹ using 1
    ext m; rw [Nat.add_assoc, inv_mul_cancel_left₀ hC.ne']
  exact not_summable_inv_mul_log_rpow_of_lt_one hp_lt ((summable_nat_add_iff (N₀ + 3)).mp hcomp')

private lemma ae_frequently_chungIncrementEvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A) (hA_lt : A < 2 / Real.pi ^ 2) :
    ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ chungIncrementEvent X A (k + 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let E : ℕ → Set Ω := fun k ↦ chungIncrementEvent X A (k + 3)
  have hEm : ∀ k : ℕ, MeasurableSet (E k) :=
    fun k ↦ measurableSet_chungIncrementEvent hX.measurable_walk A (k + 3)
  have hbc : P (Filter.limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hEm (iIndepSet_chungIncrementEvent_shift hX A)
      (tsum_chungIncrementEvent_shift_eq_top hX hA_pos hA_lt)
  have hmeas_ls : MeasurableSet (Filter.limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hEm i
  have hae : ∀ᵐ ω ∂P, ω ∈ Filter.limsup E atTop := by
    rw [ae_iff, show {ω | ω ∉ Filter.limsup E atTop} = (Filter.limsup E atTop)ᶜ from rfl,
      measure_compl hmeas_ls (measure_ne_top P _), measure_univ, hbc, tsub_self]
  filter_upwards [hae] with ω hω
  exact Filter.mem_limsup_iff_frequently_mem.mp hω

private lemma tendsto_chung_scale_ratio :
    Tendsto (fun i : ℕ ↦
      ((i : ℝ) ^ 2 * Real.log (Real.log (i : ℝ))) /
        (((i + 1 : ℕ) : ℝ) ^ 2 * Real.log (Real.log ((i + 1 : ℕ) : ℝ))))
      atTop (𝓝 1) := by
  have hsq : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ 2 / ((i + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun i : ℕ ↦ (1 : ℝ) + 1 / (i : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    have h2 : Tendsto (fun i : ℕ ↦ ((1 + 1 / (i : ℝ))⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using (h0.inv₀ one_ne_zero).pow 2
    refine h2.congr' ((eventually_ge_atTop 1).mono fun i hi1 ↦ ?_)
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    push_cast; field_simp [hi_pos.ne']
  have hll : Tendsto (fun i : ℕ ↦
      Real.log (Real.log (i : ℝ)) / Real.log (Real.log ((i + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun i : ℕ ↦ (1 : ℝ) - 1 / ((i : ℝ) * Real.log (Real.log 3)))
        atTop (𝓝 1) := by
      have hdenom : Tendsto (fun i : ℕ ↦ (i : ℝ) * Real.log (Real.log 3)) atTop atTop :=
        Filter.Tendsto.atTop_mul_const (log_log_pos_of_ge_three le_rfl)
          tendsto_natCast_atTop_atTop
      have h0 : Tendsto (fun i : ℕ ↦ (1 : ℝ) - 1 / ((i : ℝ) * Real.log (Real.log 3)))
          atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hdenom)
      simpa only [sub_zero] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with i hi3
      have hi3_r : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
      have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
      have hlog_i : 1 < Real.log (i : ℝ) := one_lt_log_of_ge_three hi3_r
      have hll3_pos : 0 < Real.log (Real.log 3) := log_log_pos_of_ge_three le_rfl
      have hll_next_ge : Real.log (Real.log 3) ≤ Real.log (Real.log ((i + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith [one_lt_log_of_ge_three (le_rfl : (3 : ℝ) ≤ 3)])
          (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 ≤ i + 1)))
      have hll_next_pos : 0 < Real.log (Real.log ((i + 1 : ℕ) : ℝ)) :=
        lt_of_lt_of_le hll3_pos hll_next_ge
      have hdiff : Real.log (Real.log ((i + 1 : ℕ) : ℝ)) - Real.log (Real.log (i : ℝ)) ≤
          1 / (i : ℝ) := by
        rw [show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by push_cast; rfl]
        calc Real.log (Real.log ((i : ℝ) + 1)) - Real.log (Real.log (i : ℝ))
            ≤ 1 / ((i : ℝ) * Real.log (i : ℝ)) := (log_log_add_one_sub_bounds hi3_r).2
          _ ≤ 1 / ((i : ℝ) * 1) := one_div_le_one_div_of_le (by linarith)
                (mul_le_mul_of_nonneg_left hlog_i.le hi_pos.le)
          _ = 1 / (i : ℝ) := by ring
      have hdiv_le : (Real.log (Real.log ((i + 1 : ℕ) : ℝ)) - Real.log (Real.log (i : ℝ))) /
          Real.log (Real.log ((i + 1 : ℕ) : ℝ)) ≤ 1 / ((i : ℝ) * Real.log (Real.log 3)) := by
        calc (Real.log (Real.log ((i + 1 : ℕ) : ℝ)) - Real.log (Real.log (i : ℝ))) /
                Real.log (Real.log ((i + 1 : ℕ) : ℝ))
            ≤ (1 / (i : ℝ)) / Real.log (Real.log ((i + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hdiff hll_next_pos.le
          _ = 1 / ((i : ℝ) * Real.log (Real.log ((i + 1 : ℕ) : ℝ))) := by rw [div_div]
          _ ≤ 1 / ((i : ℝ) * Real.log (Real.log 3)) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hll_next_ge hi_pos.le)
      have hident : Real.log (Real.log (i : ℝ)) / Real.log (Real.log ((i + 1 : ℕ) : ℝ)) =
          1 - (Real.log (Real.log ((i + 1 : ℕ) : ℝ)) - Real.log (Real.log (i : ℝ))) /
            Real.log (Real.log ((i + 1 : ℕ) : ℝ)) := by field_simp [hll_next_pos.ne']; ring
      linarith
    · filter_upwards [eventually_ge_atTop 3] with i hi3
      have hi3_r : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi3
      have hll_next_pos : 0 < Real.log (Real.log ((i + 1 : ℕ) : ℝ)) :=
        log_log_pos_of_ge_three (by exact_mod_cast (by omega : 3 ≤ i + 1))
      rw [div_le_one hll_next_pos]
      exact Real.log_le_log (by linarith [one_lt_log_of_ge_three hi3_r])
        (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ i))
  have hprod := hsq.mul hll
  rw [mul_one] at hprod
  exact hprod.congr fun _ ↦ by ring

private lemma ereal_coe_le_of_forall_pos {a : ℝ} {e : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ e) : (a : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => exact absurd (h 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe r =>
    refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    linarith [EReal.coe_le_coe_iff.mp (h ε hε)]
  | top => exact le_top

/-- Almost-sure lower bound `(A : EReal) ≤ limsup S_k / (k^2 log log k)` for every
`0 < A < 2 / π^2`. -/
theorem IsOnceReinforcedWalk.le_limsup_ereal_invRange_of_lt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) {A : ℝ} (hA_pos : 0 < A) (hA_lt : A < 2 / Real.pi ^ 2) :
    ∀ᵐ ω ∂P, (A : EReal) ≤ Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop := by
  let S : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2 * Real.log (Real.log (k : ℝ))
  have hratio_A : Tendsto (fun k : ℕ ↦ A * (S (k + 3) / S (k + 4))) atTop (𝓝 A) := by
    have hshift : Tendsto (fun k : ℕ ↦ k + 3) atTop atTop :=
      tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_add_right k 3) tendsto_id
    have hmul := (tendsto_chung_scale_ratio.comp hshift).const_mul A
    rwa [mul_one] at hmul
  filter_upwards [hX.ae_invRange_eq_one_add_sum,
    ae_frequently_chungIncrementEvent hX hA_pos hA_lt] with ω hsum hfreq
  refine ereal_coe_le_of_forall_pos fun ε hε ↦ ?_
  have hev := (tendsto_order.mp hratio_A).1 (A - ε) (by linarith)
  have hfreq_k : ∃ᶠ k : ℕ in atTop, A - ε ≤ (invRange X (k + 4) ω : ℝ) / S (k + 4) := by
    refine (hfreq.and_eventually hev).mono fun k ⟨hkF, hk_rat⟩ ↦ ?_
    let i : ℕ := k + 3
    have hmem : rangeIncrement X i ω ≤ ∑ j ∈ Finset.Ico 1 (i + 1), rangeIncrement X j ω :=
      Finset.single_le_sum (f := fun j ↦ rangeIncrement X j ω) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hS_gt_T : rangeIncrement X i ω < invRange X (i + 1) ω := by
      have hdecomp := hsum (i + 1) (by omega); omega
    have hS_gt_A : A * S i < (invRange X (i + 1) ω : ℝ) := by
      have hcr := (chungRadius_bounds hA_pos (by omega : 3 ≤ i)).1
      have hnat : ((2 * chungRadius A i + 2 : ℕ) : ℝ) < (invRange X (i + 1) ω : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hkF hS_gt_T
      dsimp only [S]; linarith
    have hdenom_pos : 0 < S (i + 1) := by
      dsimp only [S]
      have hll_pos : 0 < Real.log (Real.log ((i + 1 : ℕ) : ℝ)) :=
        log_log_pos_of_ge_three (by exact_mod_cast (by omega : 3 ≤ i + 1))
      positivity
    have hdiv_gt : A * (S i / S (i + 1)) < (invRange X (i + 1) ω : ℝ) / S (i + 1) := by
      rw [← mul_div_assoc]; exact (div_lt_div_iff_of_pos_right hdenom_pos).mpr hS_gt_A
    exact (hk_rat.trans hdiv_gt).le
  have hfreq_m : ∃ᶠ m : ℕ in atTop,
      ((A - ε : ℝ) : EReal) ≤
        (((invRange X m ω : ℝ) / ((m : ℝ) ^ 2 * Real.log (Real.log m)) : ℝ) : EReal) := by
    rw [Filter.frequently_atTop] at hfreq_k ⊢
    intro M
    obtain ⟨k, _, hk_le⟩ := hfreq_k M
    exact ⟨k + 4, by omega, EReal.coe_le_coe_iff.mpr hk_le⟩
  exact le_limsup_of_frequently_le hfreq_m

/-- Almost-sure lower Chung bound for the inverse range of a once-reinforced random walk in
`EReal`: `2 / π^2 ≤ limsup_{k → ∞} S_k / (k^2 log log k)` almost surely. -/
theorem IsOnceReinforcedWalk.le_limsup_ereal_invRange
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ((2 / Real.pi ^ 2 : ℝ) : EReal) ≤ Filter.limsup
      (fun k : ℕ ↦
        (((invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)) : ℝ) : EReal))
      atTop := by
  let Aseq : ℕ → ℝ := fun n ↦ (2 / Real.pi ^ 2) * (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ))
  have hpi2_pos : 0 < 2 / Real.pi ^ 2 := div_pos two_pos (sq_pos_of_pos Real.pi_pos)
  have hA_pos : ∀ n : ℕ, 0 < Aseq n := fun n ↦ by dsimp only [Aseq]; positivity
  have hA_lt : ∀ n : ℕ, Aseq n < 2 / Real.pi ^ 2 := fun n ↦ by
    dsimp only [Aseq]
    have hfrac : (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self (n + 1)
    nlinarith
  have hall := ae_all_iff.mpr fun n ↦ hX.le_limsup_ereal_invRange_of_lt (hA_pos n) (hA_lt n)
  filter_upwards [hall] with ω hω
  refine ereal_coe_le_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 / Real.pi ^ 2) / ε)
  have hn2 : (2 / Real.pi ^ 2) / ε < ((n + 2 : ℕ) : ℝ) :=
    hn.trans (by exact_mod_cast (by omega : n < n + 2))
  have hdiff_lt : (2 / Real.pi ^ 2) / ((n + 2 : ℕ) : ℝ) < ε :=
    (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hn2 |> fun h ↦ by linarith)
  have hle_A : 2 / Real.pi ^ 2 - ε ≤ Aseq n := by
    have hid : Aseq n = 2 / Real.pi ^ 2 - (2 / Real.pi ^ 2) / ((n + 2 : ℕ) : ℝ) := by
      dsimp only [Aseq]
      have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      push_cast; field_simp [hpos.ne']; ring
    linarith
  exact (EReal.coe_le_coe_iff.mpr hle_A).trans (hω n)

/-- Deterministic extraction of a real `limsup` lower bound from an `EReal` `limsup` lower bound
for an eventually nonnegative sequence bounded above along `atTop`. -/
theorem le_limsup_of_coe_le_ereal_limsup {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ᶠ k : ℕ in atTop, 0 ≤ u k) (hbdd : IsBoundedUnder (· ≤ ·) atTop u)
    (hE : (a : EReal) ≤ Filter.limsup (fun k : ℕ ↦ (u k : EReal)) atTop) :
    a ≤ Filter.limsup u atTop := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := IsBoundedUnder.isCoboundedUnder_le ⟨0, hu⟩
  rwa [ereal_limsup_eq_coe_of_bounded hbdd hcob, EReal.coe_le_coe_iff] at hE

/-- Almost-sure real lower Chung bound for the inverse range `S_k` of a once-reinforced random
walk whenever `S_k / (k^2 log log k)` is almost surely bounded above along `atTop`. -/
theorem IsOnceReinforcedWalk.le_limsup_invRange_of_isBoundedUnder
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ}
    (hX : IsOnceReinforcedWalk P c X)
    (hbdd : ∀ᵐ ω ∂P, IsBoundedUnder (· ≤ ·) atTop
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k)))) :
    ∀ᵐ ω ∂P, 2 / Real.pi ^ 2 ≤ Filter.limsup
      (fun k : ℕ ↦ (invRange X k ω : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log k))) atTop := by
  filter_upwards [hX.le_limsup_ereal_invRange, hbdd] with ω hE hω_bdd
  refine le_limsup_of_coe_le_ereal_limsup ?_ hω_bdd hE
  refine (eventually_ge_atTop 3).mono fun k hk3 ↦ div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sq_nonneg _) (log_log_pos_of_ge_three (by exact_mod_cast hk3)).le)

end ChungLowerBound

end Papers.arxiv_2610_36790
