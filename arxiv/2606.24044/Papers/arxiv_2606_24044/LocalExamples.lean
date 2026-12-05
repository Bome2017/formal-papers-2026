module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24044.Characterization
public import Papers.arxiv_2606_24044.LocalSufficiency

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counterexample to Necessity and Copson's Weighted Discrete Hardy Inequality

Formalization under standard Lean axioms of the geometric counterexample demonstrating
non-necessity of the local sufficient condition, together with Copson's weighted discrete Hardy
inequality and the sharp classical discrete Hardy specialization recovered from the local
sufficient condition.

## Main declarations

- `Papers.«arxiv-2606.24044».exists_rem_counter_example_params`: existence of parameters
  `α, β > 1` satisfying `β / p + 1 / (α p') = 1` for every `1 < p < ∞`.
- `Papers.«arxiv-2606.24044».rem_counter_example`: geometric weight counterexample on
  `(ℕ, Measure.count)` with `M_n = α^{n+1}` and `m_n = β^{-(n+1)}` where `localConditionExpr`
  equals `β / p' > 0` at `n = 0` and vanishes identically at `n + 1`, ruling out any finite local
  constant `ρ > 0` while `weightBradleyConst` is bounded above by
  `((α^p - 1)^{1/p} (β^{p'} - 1)^{1/p'})⁻¹ < ∞` and yields the corresponding `ℓ^p` Hardy bound.
- `Papers.«arxiv-2606.24044».copson_weighted_hardy_example` and
  `Papers.«arxiv-2606.24044».copson_weighted_hardy_series_le`: Copson's weighted discrete Hardy
  inequality on `(ℕ, Measure.count)` with `m_n = b_n > 0` and `M_n = ∑_{k ≤ n} b_k`, achieving
  constant `p / (p - 1)` at norm level and `(p / (p - 1)) ^ p` at series level.
- `Papers.«arxiv-2606.24044».classical_discrete_hardy_sharp_example`,
  `Papers.«arxiv-2606.24044».classical_discrete_hardy_sharp_series_le`, and
  `Papers.«arxiv-2606.24044».vincentSohaniConst_classical_eq_top`: specialization `b_k ≡ 1`
  recovering the sharp classical discrete Hardy constant `p / (p - 1)` while the cumulative-sum
  sufficient constant `vincentSohaniConst` diverges to `∞`.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 3, Remark 4 and Particular Case 1 (Copson's weighted discrete Hardy inequality).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Private Helpers on Counting Measure and Geometric Tails -/

private lemma setIntegral_finset_count {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (s : Finset X) (f : X → ℂ) :
    ∫ x in (s : Set X), f x ∂Measure.count = ∑ x ∈ s, f x := by
  have hint : IntegrableOn f (s : Set X) Measure.count := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_finset s (fun x ↦ ‖f x‖ₑ)]
    exact ENNReal.sum_lt_top.mpr fun x _ ↦ by simp [eNorm_lt_top]
  rw [MeasureTheory.setIntegral_finset s hint]
  simp [Measure.real]

private lemma summable_and_tsum_le_of_tsum_ofReal_le {ι : Type*} {g : ι → ℝ} {R : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hR : 0 ≤ R)
    (hle : ∑' i, ENNReal.ofReal (g i) ≤ ENNReal.ofReal R) :
    Summable g ∧ ∑' i, g i ≤ R := by
  have hfin (u : Finset ι) : ∑ i ∈ u, g i ≤ R := by
    refine (ENNReal.ofReal_le_ofReal_iff hR).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg i]
    exact (sum_le_tsum u).trans hle
  exact ⟨summable_of_sum_le hg hfin, Real.tsum_le_of_sum_le hg hfin⟩

private lemma tsum_ofReal_inv_pow_rpow {c s : ℝ} (hc : 1 < c) (hs : 0 < s) :
    ∑' n : ℕ, ENNReal.ofReal (((c ^ s)⁻¹) ^ (n + 1)) =
      ENNReal.ofReal (1 / (c ^ s - 1)) := by
  have hcs_gt1 : 1 < c ^ s := Real.one_lt_rpow hc hs
  have hcs_pos : 0 < c ^ s := zero_lt_one.trans hcs_gt1
  have hr_nonneg : 0 ≤ (c ^ s)⁻¹ := inv_nonneg.mpr hcs_pos.le
  have hr_lt1 : (c ^ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcs_gt1
  have hgeom : HasSum (fun n : ℕ ↦ ((c ^ s)⁻¹) ^ (n + 1))
      ((c ^ s)⁻¹ * (1 - (c ^ s)⁻¹)⁻¹) :=
    ((hasSum_geometric_of_lt_one hr_nonneg hr_lt1).mul_left (c ^ s)⁻¹).congr_fun
      fun n ↦ pow_succ' _ n
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hr_nonneg _) hgeom.summable,
    hgeom.tsum_eq]
  congr 1
  have hsub_ne : c ^ s - 1 ≠ 0 := (sub_pos.mpr hcs_gt1).ne'
  have h1sub_ne : 1 - (c ^ s)⁻¹ ≠ 0 := (sub_pos.mpr hr_lt1).ne'
  field_simp [hcs_pos.ne', hsub_ne, h1sub_ne]

/-! ### Non-Necessity of the Local Sufficient Condition -/

/-- For every exponent `1 < p < ∞`, there exist real parameters `α > 1` and `β > 1` satisfying
`β / p.toReal + 1 / (α * (ENNReal.conjExponent p).toReal) = 1`. -/
theorem exists_rem_counter_example_params {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ α β : ℝ, 1 < α ∧ 1 < β ∧
      β / p.toReal + 1 / (α * (ENNReal.conjExponent p).toReal) = 1 := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  set p'r := (ENNReal.conjExponent p).toReal
  have hcr : p.toReal.HolderConjugate p'r :=
    (ENNReal.HolderConjugate.conjExponent hp1.le).toReal hpr
  have hp'0 : 0 < p'r := hcr.symm.pos
  have hinv : 1 / p.toReal + 1 / p'r = 1 := by
    simpa [one_div] using hcr.inv_add_inv_eq_one
  refine ⟨2, p.toReal * (1 - 1 / (2 * p'r)), by norm_num, ?_, ?_⟩
  · have hβ_eq : p.toReal * (1 - 1 / (2 * p'r)) = 1 + p.toReal / (2 * p'r) := by
      have h1 : 1 - 1 / (2 * p'r) = 1 / p.toReal + 1 / (2 * p'r) := by
        have hhalf : 1 / p'r = 1 / (2 * p'r) + 1 / (2 * p'r) := by
          field_simp [hp'0.ne']
          ring
        linarith
      rw [h1, mul_add, mul_one_div_cancel hp0.ne']
      ring
    have hquot_pos : 0 < p.toReal / (2 * p'r) := by positivity
    linarith
  · rw [mul_div_cancel_left₀ _ hp0.ne']
    ring

/-- On `(ℕ, Measure.count)` with singleton blocks `X_n = {n}`, `1 < p < ∞`, unit outer weights
`b_n = 1`, geometric cumulative weights `M_n = α^{n+1}`, and multiplier `m_n = β^{-(n+1)}` where
`α, β > 1` satisfy `β / p + 1 / (α p') = 1`, the local difference expression equals `β / p' > 0`
at `n = 0` and `0` at every `n + 1`, so no finite local constant `ρ > 0` exists; nevertheless,
`weightBradleyConst` is bounded above by `((α^p - 1)^{1/p} (β^{p'} - 1)^{1/p'})⁻¹ < ∞` and the
weighted nested-average Hardy inequality holds on `ℓ^p(ℕ)`. -/
theorem rem_counter_example {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hαβ : β / p.toReal + 1 / (α * (ENNReal.conjExponent p).toReal) = 1) :
    let X_set : ℕ → Set ℕ := fun n ↦ {n}
    let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (α ^ (n + 1))
    let m : ℕ → ℂ := fun n ↦ ((β ^ (-(n + 1 : ℝ)) : ℝ) : ℂ)
    let C : ℝ := 1 / ((α ^ p.toReal - 1) ^ (1 / p.toReal) *
      (β ^ (ENNReal.conjExponent p).toReal - 1) ^ (1 / (ENNReal.conjExponent p).toReal))
    localConditionExpr Measure.count X_set 1 M p p m 0 =
      β / (ENNReal.conjExponent p).toReal ∧
    0 < localConditionExpr Measure.count X_set 1 M p p m 0 ∧
    (∀ n : ℕ, localConditionExpr Measure.count X_set 1 M p p m (n + 1) = 0) ∧
    (¬ ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, 1 / ρ ≤ localConditionExpr Measure.count X_set 1 M p p m n) ∧
    weightBradleyConst Measure.count X_set 1 M p p m ≤ ENNReal.ofReal C ∧
    weightBradleyConst Measure.count X_set 1 M p p m < ∞ ∧
    ∀ a : ℕ → ℂ,
      eHardyMeasureLHS Measure.count X_set 1 M p m a ≤
        discreteHardyFactor p p * ENNReal.ofReal C * eLpNorm a p Measure.count := by
  intro X_set M m C
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  set p' := ENNReal.conjExponent p
  have hc : p.HolderConjugate p' := .conjExponent hp1.le
  have hcr : p.toReal.HolderConjugate p'.toReal := hc.toReal hpr
  have hp'0 : 0 < p'.toReal := hcr.symm.pos
  have hinv : 1 / p.toReal + 1 / p'.toReal = 1 := by
    simpa [one_div] using hcr.inv_add_inv_eq_one
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  let w : ℕ → ℝ := fun n ↦ β ^ (-(n + 1 : ℝ))
  have hw_eq_pow (n : ℕ) : w n = (β⁻¹) ^ (n + 1) := by
    dsimp only [w]
    have hexp : -(n + 1 : ℝ) = -(((n + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [hexp, Real.rpow_neg hβ0.le, Real.rpow_natCast, inv_pow]
  have hw_pos (n : ℕ) : 0 < w n := by
    rw [hw_eq_pow]
    positivity
  have hweight (n : ℕ) : weightSeq Measure.count X_set m p n = ENNReal.ofReal (w n) :=
    weightSeq_count_singleton hp1 hw_pos n
  have hγ (n : ℕ) : localGamma Measure.count X_set 1 p p m n = β ^ (n + 1) := by
    rw [localGamma_eq_div, hweight n, ENNReal.toReal_ofReal (hw_pos n).le, hw_eq_pow]
    simp only [Pi.one_apply, ENNReal.toReal_one, Real.one_rpow, inv_pow, one_div, inv_inv]
  have hMr (n : ℕ) : (M n).toReal = α ^ (n + 1) :=
    ENNReal.toReal_ofReal (pow_nonneg hα0.le _)
  have hloc0 : localConditionExpr Measure.count X_set 1 M p p m 0 = β / p'.toReal := by
    rw [localConditionExpr_zero, hMr 0, hγ 0, hγ 1]
    simp only [Pi.one_apply, ENNReal.toReal_one, div_one, zero_add, pow_one]
    have hrel : (1 / p.toReal) * (1 - β) + 1 / p'.toReal = 1 / (α * p'.toReal) := by
      have h1 : (1 / p.toReal) * (1 - β) + 1 / p'.toReal =
          (1 / p.toReal + 1 / p'.toReal) - β / p.toReal := by ring
      linarith
    calc (1 / p.toReal) * (α * (β - β ^ 2)) + (1 / p'.toReal) * (β * α)
        = α * β * ((1 / p.toReal) * (1 - β) + 1 / p'.toReal) := by ring
      _ = α * β * (1 / (α * p'.toReal)) := by rw [hrel]
      _ = β / p'.toReal := by
          field_simp [hα0.ne', hp'0.ne']
  have hloc0_pos : 0 < localConditionExpr Measure.count X_set 1 M p p m 0 := by
    rw [hloc0]
    exact div_pos hβ0 hp'0
  have hloc_succ (n : ℕ) : localConditionExpr Measure.count X_set 1 M p p m (n + 1) = 0 := by
    rw [localConditionExpr_succ, hMr (n + 1), hMr n, hγ (n + 1), hγ (n + 2)]
    simp only [Pi.one_apply, ENNReal.toReal_one, div_one]
    have hrel : (1 / p.toReal) * (1 - β) + (1 / p'.toReal) * (1 - 1 / α) = 0 := by
      have h1 : (1 / p.toReal) * (1 - β) + (1 / p'.toReal) * (1 - 1 / α) =
          (1 / p.toReal + 1 / p'.toReal) - (β / p.toReal + 1 / (α * p'.toReal)) := by
        field_simp [hα0.ne', hp0.ne', hp'0.ne']
        ring
      linarith
    calc (1 / p.toReal) * (α ^ (n + 2) * (β ^ (n + 2) - β ^ (n + 3))) +
          (1 / p'.toReal) * (β ^ (n + 2) * (α ^ (n + 2) - α ^ (n + 1)))
        = α ^ (n + 2) * β ^ (n + 2) *
            ((1 / p.toReal) * (1 - β) + (1 / p'.toReal) * (1 - 1 / α)) := by
            have hα_pow : α ^ (n + 2) = α ^ (n + 1) * α := by rw [pow_succ]
            have hβ_pow : β ^ (n + 3) = β ^ (n + 2) * β := by rw [pow_succ]
            rw [hα_pow, hβ_pow]
            field_simp [hα0.ne']
      _ = 0 := by rw [hrel, mul_zero]
  have hno_rho :
      ¬ ∃ ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, 1 / ρ ≤ localConditionExpr Measure.count X_set 1 M p p m n := by
    rintro ⟨ρ, hρ, hloc⟩
    have h1 := hloc 1
    rw [hloc_succ 0] at h1
    linarith [one_div_pos.mpr hρ]
  have hB_le : weightBradleyConst Measure.count X_set 1 M p p m ≤ ENNReal.ofReal C := by
    rw [weightBradleyConst_eq_tsum Measure.count X_set (b := 1) (M := M)
      (fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩) hp1 le_rfl hp_top hp_top m]
    have hαp_sub : 0 < α ^ p.toReal - 1 := sub_pos.mpr (Real.one_lt_rpow hα hp0)
    have hβp'_sub : 0 < β ^ p'.toReal - 1 := sub_pos.mpr (Real.one_lt_rpow hβ hp'0)
    refine iSup_le fun N ↦ ?_
    have hfac1 : (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ p.toReal else 0) ^ (1 / p.toReal) ≤
        ENNReal.ofReal (1 / (α ^ p.toReal - 1) ^ (1 / p.toReal)) := by
      have htsum_le : (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ p.toReal else 0) ≤
          ∑' n : ℕ, ENNReal.ofReal (((α ^ p.toReal)⁻¹) ^ (n + 1)) := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hn : N ≤ n
        · simp only [hn, ↓reduceIte, M]
          have hpow_pos : 0 < α ^ (n + 1) := pow_pos hα0 _
          have hrpow_eq : (α ^ (n + 1)) ^ p.toReal = (α ^ p.toReal) ^ (n + 1) := by
            rw [← Real.rpow_natCast α (n + 1), ← Real.rpow_mul hα0.le,
              mul_comm, Real.rpow_mul hα0.le, Real.rpow_natCast]
          rw [ENNReal.ofReal_rpow_of_pos hpow_pos, hrpow_eq, one_div,
            ← ENNReal.ofReal_inv_of_pos (pow_pos (Real.rpow_pos_of_pos hα0 _) _), inv_pow]
        · simp [hn]
      calc (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ p.toReal else 0) ^ (1 / p.toReal)
          ≤ (∑' n : ℕ, ENNReal.ofReal (((α ^ p.toReal)⁻¹) ^ (n + 1))) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow htsum_le (one_div_pos.mpr hp0).le
        _ = (ENNReal.ofReal (1 / (α ^ p.toReal - 1))) ^ (1 / p.toReal) := by
            rw [tsum_ofReal_inv_pow_rpow hα hp0]
        _ = ENNReal.ofReal (1 / (α ^ p.toReal - 1) ^ (1 / p.toReal)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (one_div_pos.mpr hαp_sub).le
              (one_div_pos.mpr hp0).le, Real.div_rpow zero_le_one hαp_sub.le, Real.one_rpow]
    have hfac2 : (∑ k ∈ Finset.Iic N, weightSeq Measure.count X_set m p k ^ p'.toReal /
          (1 : ℝ≥0∞) ^ (p'.toReal / p.toReal)) ^ (1 / p'.toReal) ≤
        ENNReal.ofReal (1 / (β ^ p'.toReal - 1) ^ (1 / p'.toReal)) := by
      have hsum_le : (∑ k ∈ Finset.Iic N, weightSeq Measure.count X_set m p k ^ p'.toReal /
            (1 : ℝ≥0∞) ^ (p'.toReal / p.toReal)) ≤
          ∑' k : ℕ, ENNReal.ofReal (((β ^ p'.toReal)⁻¹) ^ (k + 1)) := by
        refine (sum_le_tsum (Finset.Iic N)).trans (tsum_le_tsum fun k ↦ ?_)
        rw [ENNReal.one_rpow, div_one, hweight k, hw_eq_pow,
          ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hβ0) _)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [← Real.rpow_natCast (β⁻¹) (k + 1), ← Real.rpow_mul (inv_nonneg.mpr hβ0.le),
          mul_comm, Real.rpow_mul (inv_nonneg.mpr hβ0.le), Real.rpow_natCast,
          Real.inv_rpow hβ0.le]
      calc (∑ k ∈ Finset.Iic N, weightSeq Measure.count X_set m p k ^ p'.toReal /
              (1 : ℝ≥0∞) ^ (p'.toReal / p.toReal)) ^ (1 / p'.toReal)
          ≤ (∑' k : ℕ, ENNReal.ofReal (((β ^ p'.toReal)⁻¹) ^ (k + 1))) ^ (1 / p'.toReal) :=
            ENNReal.rpow_le_rpow hsum_le (one_div_pos.mpr hp'0).le
        _ = (ENNReal.ofReal (1 / (β ^ p'.toReal - 1))) ^ (1 / p'.toReal) := by
            rw [tsum_ofReal_inv_pow_rpow hβ hp'0]
        _ = ENNReal.ofReal (1 / (β ^ p'.toReal - 1) ^ (1 / p'.toReal)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (one_div_pos.mpr hβp'_sub).le
              (one_div_pos.mpr hp'0).le, Real.div_rpow zero_le_one hβp'_sub.le, Real.one_rpow]
    calc (∑' n : ℕ, if N ≤ n then (1 : ℝ≥0∞) / M n ^ p.toReal else 0) ^ (1 / p.toReal) *
          (∑ k ∈ Finset.Iic N, weightSeq Measure.count X_set m p k ^ p'.toReal /
            (1 : ℝ≥0∞) ^ (p'.toReal / p.toReal)) ^ (1 / p'.toReal)
        ≤ ENNReal.ofReal (1 / (α ^ p.toReal - 1) ^ (1 / p.toReal)) *
            ENNReal.ofReal (1 / (β ^ p'.toReal - 1) ^ (1 / p'.toReal)) :=
          mul_le_mul' hfac1 hfac2
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          dsimp only [C]
          congr 1
          ring
  have hB_lt_top : weightBradleyConst Measure.count X_set 1 M p p m < ∞ :=
    hB_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hloc0, hloc0_pos, hloc_succ, hno_rho, hB_le, hB_lt_top, fun a ↦ ?_⟩
  have hM_pos_fin (n : ℕ) : 0 < M n ∧ M n < ∞ :=
    ⟨ENNReal.ofReal_pos.mpr (pow_pos hα0 _), ENNReal.ofReal_lt_top⟩
  have hchar := (cor_charac_b_one Measure.count hp1.le le_rfl
    (fun _ ↦ measurableSet_singleton _) (fun i j hij ↦ by simp [hij])
    (by ext x; simp) M hM_pos_fin
    Measurable.of_discrete.aestronglyMeasurable).2.2 hB_lt_top
    a Measurable.of_discrete.aestronglyMeasurable
  exact hchar.trans (by gcongr)

/-! ### Copson's Weighted Discrete Hardy Inequality and Sharp Classical Case -/

/-- Copson's weighted discrete Hardy inequality recovered from the local sufficient condition: on
`(ℕ, Measure.count)` with singleton blocks `X_n = {n}`, `1 < p < ∞`, positive weights `b : ℕ → ℝ`,
`m_n = b_n`, and cumulative weights `M_n = ∑_{k ≤ n} b_k`, the block weight sequence satisfies
`w_n = b_n`, `localGamma` is identically `1`, `localConditionExpr` is identically `(p - 1) / p`,
and the weighted Hardy operator is bounded with constant `p / (p - 1)`. -/
theorem copson_weighted_hardy_example {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    let X_set : ℕ → Set ℕ := fun n ↦ {n}
    let bE : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (b n)
    let m : ℕ → ℂ := fun n ↦ (b n : ℂ)
    let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.Iic n, b k)
    (∀ n : ℕ, weightSeq Measure.count X_set m p n = bE n) ∧
    (∀ n : ℕ, localGamma Measure.count X_set bE p p m n = 1) ∧
    (∀ n : ℕ, localConditionExpr Measure.count X_set bE M p p m n =
      (p.toReal - 1) / p.toReal) ∧
    (∀ (n : ℕ) {ρ : ℝ}, 0 < ρ →
      (1 / ρ ≤ localConditionExpr Measure.count X_set bE M p p m n ↔
        p.toReal / (p.toReal - 1) ≤ ρ)) ∧
    ∀ f : ℕ → ℂ,
      eHardyMeasureLHS Measure.count X_set bE M p m f ≤
        ENNReal.ofReal (p.toReal / (p.toReal - 1)) *
          eHardyMeasureRHS Measure.count X_set bE p f := by
  intro X_set bE m M
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  have hp_sub : 0 < p.toReal - 1 := sub_pos.mpr hpr
  set p' := ENNReal.conjExponent p
  have hcr : p.toReal.HolderConjugate p'.toReal :=
    (ENNReal.HolderConjugate.conjExponent hp1.le).toReal hpr
  have hinv : 1 / p.toReal + 1 / p'.toReal = 1 := by
    simpa [one_div] using hcr.inv_add_inv_eq_one
  have hw (n : ℕ) : weightSeq Measure.count X_set m p n = bE n :=
    weightSeq_count_singleton hp1 hb n
  have hγ (n : ℕ) : localGamma Measure.count X_set bE p p m n = 1 := by
    rw [localGamma_eq_div, hw n]
    simp only [bE, ENNReal.toReal_ofReal (hb n).le]
    rw [hinv, Real.rpow_one, div_self (hb n).ne']
  have hS_pos (n : ℕ) : 0 < ∑ k ∈ Finset.Iic n, b k :=
    Finset.sum_pos (fun k _ ↦ hb k) ⟨0, by simp⟩
  have hloc (n : ℕ) :
      localConditionExpr Measure.count X_set bE M p p m n = (p.toReal - 1) / p.toReal := by
    have hM_diff :
        (M n).toReal - (if n = 0 then (0 : ℝ) else (M (n - 1)).toReal) = b n := by
      cases n with
      | zero =>
          simp only [M, ↓reduceIte, sub_zero, ENNReal.toReal_ofReal (hS_pos 0).le]
          have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
          rw [hIic0, Finset.sum_singleton]
      | succ k =>
          simp only [M, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            ENNReal.toReal_ofReal (hS_pos (k + 1)).le, ENNReal.toReal_ofReal (hS_pos k).le]
          have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
            ext j
            simp [Nat.le_succ_iff, or_comm]
          rw [hIic, Finset.sum_insert (by simp)]
          ring
    rw [localConditionExpr_def, hγ n, hγ (n + 1), sub_self, mul_zero, zero_div, mul_zero,
      zero_add, hM_diff]
    simp only [bE, ENNReal.toReal_ofReal (hb n).le, one_mul, div_self (hb n).ne', mul_one]
    have hconj_eq : 1 / p'.toReal = 1 - 1 / p.toReal := by linarith
    rw [hconj_eq]
    field_simp [hp0.ne']
  have hiff (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
      1 / ρ ≤ localConditionExpr Measure.count X_set bE M p p m n ↔
        p.toReal / (p.toReal - 1) ≤ ρ := by
    rw [hloc n, div_le_div_iff₀ hρ hp0, one_mul, ← div_le_iff₀' hp_sub]
  refine ⟨hw, hγ, hloc, hiff, fun f ↦ ?_⟩
  have hρ_pos : 0 < p.toReal / (p.toReal - 1) := div_pos hp0 hp_sub
  exact thm_main Measure.count hp1 le_rfl hp_top
    (fun _ ↦ measurableSet_singleton _) (fun i j hij ↦ by simp [hij])
    (fun n ↦ ⟨ENNReal.ofReal_pos.mpr (hb n), ENNReal.ofReal_lt_top⟩)
    (fun n ↦ ⟨ENNReal.ofReal_pos.mpr (hS_pos n), ENNReal.ofReal_lt_top⟩)
    Measurable.of_discrete.aestronglyMeasurable
    (fun n ↦ by rw [hw n]; exact ENNReal.ofReal_pos.mpr (hb n))
    hρ_pos (fun n ↦ (hiff n hρ_pos).mpr le_rfl)
    Measurable.of_discrete.aestronglyMeasurable

/-- Series form of Copson's weighted discrete Hardy inequality: for `1 < p`, positive weights
`b : ℕ → ℝ`, and `a : ℕ → ℂ` with `∑' n, b n * ‖a n‖ ^ p < ∞`, the weighted averages are
`ℓ^p(b)`-summable and bounded by `(p / (p - 1)) ^ p * ∑' n, b n * ‖a n‖ ^ p`. -/
theorem copson_weighted_hardy_series_le {p : ℝ} (hp : 1 < p)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {a : ℕ → ℂ}
    (hsumm : Summable fun n : ℕ ↦ b n * ‖a n‖ ^ p) :
    Summable (fun n : ℕ ↦
      b n * (‖∑ k ∈ Finset.Iic n, (b k : ℂ) * a k‖ / ∑ k ∈ Finset.Iic n, b k) ^ p) ∧
    ∑' n : ℕ,
      b n * (‖∑ k ∈ Finset.Iic n, (b k : ℂ) * a k‖ / ∑ k ∈ Finset.Iic n, b k) ^ p ≤
        (p / (p - 1)) ^ p * ∑' n : ℕ, b n * ‖a n‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  set pe : ℝ≥0∞ := ENNReal.ofReal p
  have hpe_toReal : pe.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpe1 : 1 < pe := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  have hpe_top : pe ≠ ∞ := ENNReal.ofReal_ne_top
  have hpe0 : pe ≠ 0 := (zero_lt_one.trans hpe1).ne'
  let X_set : ℕ → Set ℕ := fun n ↦ {n}
  let bE : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (b n)
  let m : ℕ → ℂ := fun n ↦ (b n : ℂ)
  let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.Iic n, b k)
  have hbound := (copson_weighted_hardy_example hpe1 hpe_top hb).2.2.2.2 a
  rw [hpe_toReal] at hbound
  have hS_pos (n : ℕ) : 0 < ∑ k ∈ Finset.Iic n, b k :=
    Finset.sum_pos (fun k _ ↦ hb k) ⟨0, by simp⟩
  have heLp (n : ℕ) :
      eLpNorm a pe (Measure.count.restrict (X_set n)) = ENNReal.ofReal ‖a n‖ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 hpe_top
      Measurable.of_discrete.aestronglyMeasurable, hpe_toReal]
    simp only [X_set, lintegral_singleton, Measure.count_singleton, mul_one]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← ofReal_norm]
  have hRHS : eHardyMeasureRHS Measure.count X_set bE pe a ^ p =
      ENNReal.ofReal (∑' n : ℕ, b n * ‖a n‖ ^ p) := by
    rw [eHardyMeasureRHS_def, weightedSeqELpNorm_of_ne_top _ _ hpe_top, hpe_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hb n).le (Real.rpow_nonneg (norm_nonneg _) _)) hsumm]
    refine tsum_congr fun n ↦ ?_
    rw [heLp n, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (hb n).le]
  have hLHS : eHardyMeasureLHS Measure.count X_set bE M pe m a ^ p =
      ∑' n : ℕ, ENNReal.ofReal
        (b n * (‖∑ k ∈ Finset.Iic n, (b k : ℂ) * a k‖ / ∑ k ∈ Finset.Iic n, b k) ^ p) := by
    rw [eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ hpe_top, hpe_toReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    refine tsum_congr fun n ↦ ?_
    have hnu : nestedUnion X_set n = (Finset.Iic n : Set ℕ) := by
      ext k
      simp [nestedUnion_def, X_set]
    have hint : ∫ x in nestedUnion X_set n, m x * a x ∂Measure.count =
        ∑ k ∈ Finset.Iic n, (b k : ℂ) * a k := by
      rw [hnu, setIntegral_finset_count]
    rw [hint, ← ofReal_norm]
    simp only [bE, M]
    rw [← ENNReal.ofReal_inv_of_pos (hS_pos n),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (hS_pos n).le), inv_mul_eq_div,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg (norm_nonneg _) (hS_pos n).le) hp0.le,
      ← ENNReal.ofReal_mul (hb n).le]
  have hrpow := ENNReal.rpow_le_rpow hbound hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hLHS, hRHS,
    ENNReal.ofReal_rpow_of_nonneg (div_pos hp0 hp_sub).le hp0.le,
    ← ENNReal.ofReal_mul (by positivity)] at hrpow
  exact summable_and_tsum_le_of_tsum_ofReal_le
    (fun n ↦ mul_nonneg (hb n).le (Real.rpow_nonneg
      (div_nonneg (norm_nonneg _) (hS_pos n).le) _))
    (mul_nonneg (by positivity)
      (tsum_nonneg fun n ↦ mul_nonneg (hb n).le (Real.rpow_nonneg (norm_nonneg _) _)))
    hrpow

/-- Sharp classical discrete Hardy inequality at `ℓ^p` seminorm level (`b_k ≡ 1`, `m_k ≡ 1`,
`M_n = n + 1`): for `1 < p < ∞` and any `a : ℕ → ℂ`, the Cesàro operator on `(ℕ, Measure.count)`
is bounded by `p / (p - 1)`. -/
theorem classical_discrete_hardy_sharp_example {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (a : ℕ → ℂ) :
    eHardyMeasureLHS Measure.count (fun n ↦ {n}) 1
        (fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)) p (fun _ ↦ (1 : ℂ)) a ≤
      ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm a p Measure.count := by
  have hcop := (copson_weighted_hardy_example hp1 hp_top (b := fun _ : ℕ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one)).2.2.2.2 a
  have hbE : (fun _ : ℕ ↦ ENNReal.ofReal (1 : ℝ)) = (1 : ℕ → ℝ≥0∞) := by
    ext n
    simp
  have hM : (fun n : ℕ ↦ ENNReal.ofReal (∑ _k ∈ Finset.Iic n, (1 : ℝ))) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) := by
    ext n
    rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]
  have hm : (fun _ : ℕ ↦ ((1 : ℝ) : ℂ)) = fun _ : ℕ ↦ (1 : ℂ) := by
    ext n
    simp
  rw [hbE, hM, hm, eHardyMeasureRHS_one_eq_eLpNorm Measure.count
    (fun _ ↦ measurableSet_singleton _) (fun i j hij ↦ by simp [hij])
    (by ext x; simp) hp1.le Measurable.of_discrete.aestronglyMeasurable] at hcop
  exact hcop

/-- Sharp classical discrete Hardy inequality in series form (`b_k ≡ 1`): for `1 < p` and any
`a : ℕ → ℂ` with `∑' n, ‖a n‖ ^ p < ∞`, the unweighted Cesàro averages satisfy
`∑' n, (‖∑_{k ≤ n} a k‖ / (n + 1)) ^ p ≤ (p / (p - 1)) ^ p * ∑' n, ‖a n‖ ^ p`. -/
theorem classical_discrete_hardy_sharp_series_le {p : ℝ} (hp : 1 < p) {a : ℕ → ℂ}
    (hsumm : Summable fun n : ℕ ↦ ‖a n‖ ^ p) :
    Summable (fun n : ℕ ↦ (‖∑ k ∈ Finset.Iic n, a k‖ / ((n + 1 : ℕ) : ℝ)) ^ p) ∧
    ∑' n : ℕ, (‖∑ k ∈ Finset.Iic n, a k‖ / ((n + 1 : ℕ) : ℝ)) ^ p ≤
      (p / (p - 1)) ^ p * ∑' n : ℕ, ‖a n‖ ^ p := by
  have hcop := copson_weighted_hardy_series_le hp (b := fun _ : ℕ ↦ (1 : ℝ))
    (fun _ ↦ zero_lt_one) (by simpa using hsumm)
  simpa [Nat.card_Iic] using hcop

/-- On the unweighted classical discrete Hardy setup (`w_k ≡ 1`, `M_k = k + 1`), the background
cumulative-sum sufficient constant `vincentSohaniConst` diverges to `∞` for every `1 < p < ∞` due
to divergence of the harmonic series. -/
theorem vincentSohaniConst_classical_eq_top {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    vincentSohaniConst (fun _ ↦ 1) (fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)) p = ∞ := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  rw [vincentSohaniConst_def]
  have htsum_top : (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹)) = ∞ := by
    by_contra hne_top
    have hsumm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
      (ENNReal.summable_toReal hne_top).congr fun k ↦ ENNReal.toReal_ofReal (by positivity)
    have hharm : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
      (summable_nat_add_iff 1).mp (hsumm.congr fun k ↦ by push_cast; rfl)
    exact Real.not_summable_natCast_inv hharm
  have hsup_top : (⨆ n : ℕ, (1 : ℝ≥0∞) * ∑' k : ℕ,
      if n ≤ k then (∑ _j ∈ Finset.Iic k, (1 : ℝ≥0∞)) ^ (p.toReal - 1) /
        ((k + 1 : ℕ) : ℝ≥0∞) ^ p.toReal else 0) = ∞ := by
    refine top_unique (le_trans ?_ (le_iSup (fun n : ℕ ↦ (1 : ℝ≥0∞) * ∑' k : ℕ,
      if n ≤ k then (∑ _j ∈ Finset.Iic k, (1 : ℝ≥0∞)) ^ (p.toReal - 1) /
        ((k + 1 : ℕ) : ℝ≥0∞) ^ p.toReal else 0) 0))
    have hterm (k : ℕ) :
        (if 0 ≤ k then (∑ _j ∈ Finset.Iic k, (1 : ℝ≥0∞)) ^ (p.toReal - 1) /
          ((k + 1 : ℕ) : ℝ≥0∞) ^ p.toReal else 0) =
          ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le k) h,
        Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, mul_one]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← ENNReal.ofReal_natCast (k + 1), ENNReal.ofReal_rpow_of_pos hk1,
        ENNReal.ofReal_rpow_of_pos hk1,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hk1 _),
        ← Real.rpow_sub hk1, show p.toReal - 1 - p.toReal = -1 by ring, Real.rpow_neg_one]
    rw [one_mul]
    simp_rw [hterm]
    exact htsum_top.ge
  rw [hsup_top, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]

end Papers.arxiv_2606_24044
