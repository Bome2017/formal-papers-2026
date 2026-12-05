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

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2606_24044.LocalDivergence

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dyadic and Exponential Constant-Comparison Examples

Concrete comparison examples between the local sufficient-condition bound and the global discrete
bound for nested-average Hardy inequalities under standard Lean axioms:

1. **Dyadic partition on `ℕ+` (`p = q = 2`, `b ≡ 1`, `X_n = {2^n, …, 2^{n+1} - 1}`)**:
   refutation of the claimed constant `4 / (6 - √2)` both on the local expression at `n = 0`
   (`(8 - √2) / 8 < (6 - √2) / 4`) and directly on the Hardy operator applied to the unit-norm
   basis vector `δ_1`, followed by the sharp repaired bound `4 (8 + √2) / 31` for all `a : ℕ+ → ℂ`.
2. **Exponential weights `w_n = 2^{n+1}` on `(ℕ, Measure.count)` for `1 < p ≤ 5 / 4`**:
   exact evaluation of both sufficient constants showing that the global constant
   `(∑_{k ≥ 0} (2^{k+1} - 1)⁻¹)^{1/p}` strictly improves upon the local constant
   `1 / (1 - 1 / (2 p)) ≥ 5 / 3`.

## Main declarations

- `Papers.«arxiv-2606.24044».dyadicPartition`,
  `Papers.«arxiv-2606.24044».dyadicPartition_pairwiseDisjoint`,
  `Papers.«arxiv-2606.24044».dyadicPartition_iUnion`,
  `Papers.«arxiv-2606.24044».dyadicPartition_card`: dyadic block partition of `ℕ+`.
- `Papers.«arxiv-2606.24044».dyadicMultiplier`,
  `Papers.«arxiv-2606.24044».dyadicWeightReal`,
  `Papers.«arxiv-2606.24044».dyadicCumWeight`,
  `Papers.«arxiv-2606.24044».weightSeq_dyadic`: dyadic block multiplier and exact `ℓ^2` block
  weights `w_k = (k + 1) 2^{k/2}`.
- `Papers.«arxiv-2606.24044».bouthat2023_example1_erratum_counterexample`,
  `Papers.«arxiv-2606.24044».bouthat2023_example1_repaired`: counterexample to `4 / (6 - √2)` and
  sharp repaired inequality with constant `4 (8 + √2) / 31`.
- `Papers.«arxiv-2606.24044».example_bouthat2023_sharper`: exponential regime `1 < p ≤ 5 / 4`
  where `vincentSohaniConst` is strictly smaller than `5 / 3` and the local sufficient constant.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 3, Particular Case 3 (dyadic comparison) and Example 4 (exponential comparison).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Dyadic Partition and Block Weights on `ℕ+` -/

/-- Dyadic partition block `X_n = {j ∈ ℕ+ | 2^n ≤ j < 2^{n+1}}` of `ℕ+`. -/
def dyadicPartition (n : ℕ) : Set ℕ+ :=
  {j : ℕ+ | 2 ^ n ≤ (j : ℕ) ∧ (j : ℕ) < 2 ^ (n + 1)}

theorem dyadicPartition_def (n : ℕ) :
    dyadicPartition n = {j : ℕ+ | 2 ^ n ≤ (j : ℕ) ∧ (j : ℕ) < 2 ^ (n + 1)} := by rfl

/-- Membership characterization for `dyadicPartition n`. -/
@[simp] theorem mem_dyadicPartition {n : ℕ} {j : ℕ+} :
    j ∈ dyadicPartition n ↔ 2 ^ n ≤ (j : ℕ) ∧ (j : ℕ) < 2 ^ (n + 1) := by
  rw [dyadicPartition_def]; rfl

private lemma mem_dyadicPartition_iff_log {n : ℕ} {j : ℕ+} :
    j ∈ dyadicPartition n ↔ Nat.log 2 (j : ℕ) = n := by
  rw [mem_dyadicPartition, ← Nat.log_eq_iff (Or.inr ⟨by decide, j.pos.ne'⟩)]

/-- The dyadic blocks `dyadicPartition n` are pairwise disjoint. -/
theorem dyadicPartition_pairwiseDisjoint :
    Pairwise fun i k ↦ Disjoint (dyadicPartition i) (dyadicPartition k) := by
  intro i k hik
  rw [Set.disjoint_left]
  intro j hji hjk
  exact hik ((mem_dyadicPartition_iff_log.mp hji).symm.trans (mem_dyadicPartition_iff_log.mp hjk))

/-- The dyadic blocks `dyadicPartition n` cover all of `ℕ+`. -/
theorem dyadicPartition_iUnion : ⋃ n : ℕ, dyadicPartition n = univ := by
  ext j
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨Nat.log 2 (j : ℕ), mem_dyadicPartition_iff_log.mpr rfl⟩

private def dyadicFinset (n : ℕ) : Finset ℕ+ :=
  (Finset.Ico (2 ^ n) (2 ^ (n + 1))).attach.map
    ⟨fun (x : {m : ℕ // m ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1))}) ↦
        ⟨x.1, (Nat.two_pow_pos n).trans_le (Finset.mem_Ico.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩

private lemma coe_dyadicFinset (n : ℕ) : (dyadicFinset n : Set ℕ+) = dyadicPartition n := by
  ext j
  simp only [dyadicFinset, Finset.coe_map, Finset.coe_attach, image_univ, mem_range,
    Subtype.exists, Finset.mem_Ico, mem_dyadicPartition]
  exact ⟨fun ⟨m, hm, hjm⟩ ↦ congrArg PNat.val hjm ▸ hm, fun hj ↦ ⟨(j : ℕ), hj, Subtype.ext rfl⟩⟩

/-- Counting measure of the `n`-th dyadic block `dyadicPartition n` equals `2^n`. -/
theorem dyadicPartition_card (n : ℕ) :
    Measure.count (dyadicPartition n) = (2 : ℝ≥0∞) ^ n := by
  rw [← coe_dyadicFinset n, Measure.count_apply_finset]
  have hcard : (dyadicFinset n).card = 2 ^ n := by
    simp only [dyadicFinset, Finset.card_map, Finset.card_attach, Nat.card_Ico]
    rw [pow_succ, Nat.mul_two, Nat.add_sub_cancel]
  rw [hcard, Nat.cast_pow, Nat.cast_two]

/-- Dyadic block multiplier taking the constant value `n + 1` on `dyadicPartition n`. -/
def dyadicMultiplier (x : ℕ+) : ℂ :=
  (((Nat.log 2 (x : ℕ) + 1 : ℕ) : ℝ) : ℂ)

theorem dyadicMultiplier_def (x : ℕ+) :
    dyadicMultiplier x = (((Nat.log 2 (x : ℕ) + 1 : ℕ) : ℝ) : ℂ) := by rfl

/-- On `dyadicPartition n`, `dyadicMultiplier` takes the constant value `n + 1`. -/
theorem dyadicMultiplier_of_mem_dyadicPartition {n : ℕ} {x : ℕ+}
    (hx : x ∈ dyadicPartition n) :
    dyadicMultiplier x = (((n + 1 : ℕ) : ℝ) : ℂ) := by
  rw [dyadicMultiplier_def, mem_dyadicPartition_iff_log.mp hx]

/-- Real dyadic block `ℓ^2` weight `w_k = (k + 1) 2^{k/2}`. -/
noncomputable def dyadicWeightReal (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)

theorem dyadicWeightReal_def (k : ℕ) :
    dyadicWeightReal k = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by rfl

private lemma dyadicWeightReal_pos (k : ℕ) : 0 < dyadicWeightReal k := by
  rw [dyadicWeightReal_def]; positivity

/-- Cumulative dyadic weight `M_n = ∑_{k ≤ n} (k + 1) 2^{k/2}` in `ℝ≥0∞`. -/
noncomputable def dyadicCumWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ k ∈ Finset.Iic n, dyadicWeightReal k)

theorem dyadicCumWeight_def (n : ℕ) :
    dyadicCumWeight n = ENNReal.ofReal (∑ k ∈ Finset.Iic n, dyadicWeightReal k) := by rfl

private lemma conjExponent_two_toReal : (ENNReal.conjExponent 2).toReal = 2 := by
  have hc : (2 : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent 2) := .conjExponent (by norm_num)
  have hcr := hc.toReal (by norm_num)
  have hinv := hcr.inv_add_inv_eq_one
  norm_num at hinv
  have hq0 : (ENNReal.conjExponent 2).toReal ≠ 0 := hcr.symm.pos.ne'
  field_simp [hq0] at hinv
  linarith

/-- On `(ℕ+, Measure.count)` at `p = 2`, `weightSeq` on `dyadicPartition` with `dyadicMultiplier`
equals `ENNReal.ofReal (dyadicWeightReal k)`. -/
theorem weightSeq_dyadic (k : ℕ) :
    weightSeq Measure.count dyadicPartition dyadicMultiplier 2 k =
      ENNReal.ofReal (dyadicWeightReal k) := by
  have hm : AEStronglyMeasurable dyadicMultiplier
      (Measure.count.restrict (dyadicPartition k)) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [weightSeq_of_one_lt Measure.count dyadicPartition (by norm_num) hm, conjExponent_two_toReal]
  have hconst : ∫⁻ x in dyadicPartition k, ‖dyadicMultiplier x‖ₑ ^ (2 : ℝ) ∂Measure.count =
      (ENNReal.ofReal ((k + 1 : ℕ) : ℝ)) ^ (2 : ℝ) * Measure.count (dyadicPartition k) := by
    have hcongr : ∫⁻ x in dyadicPartition k, ‖dyadicMultiplier x‖ₑ ^ (2 : ℝ) ∂Measure.count =
        ∫⁻ _x in dyadicPartition k,
          (ENNReal.ofReal ((k + 1 : ℕ) : ℝ)) ^ (2 : ℝ) ∂Measure.count := by
      refine setLIntegral_congr_fun MeasurableSet.of_discrete fun x hx ↦ ?_
      rw [dyadicMultiplier_of_mem_dyadicPartition hx, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcongr, setLIntegral_const]
  rw [hconst, dyadicPartition_card k]
  have h2pow : ((2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
  have hk_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  rw [h2pow, ENNReal.ofReal_rpow_of_nonneg hk_nn (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  have hsq : ((dyadicWeightReal k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = dyadicWeightReal k := by
    rw [← Real.rpow_mul (dyadicWeightReal_pos k).le]; norm_num
  rw [← hsq]
  congr 1
  rw [dyadicWeightReal_def, Real.mul_rpow hk_nn (by positivity),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (k : ℝ) / 2 * 2 = (k : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-! ### Dyadic Counterexample to `4 / (6 - √2)` and Sharp Repair -/

private lemma localConditionExpr_dyadic_zero :
    localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2 dyadicMultiplier 0 =
      (8 - Real.sqrt 2) / 8 := by
  have hγ0 : localGamma Measure.count dyadicPartition 1 2 2 dyadicMultiplier 0 = 1 := by
    rw [localGamma_eq_div, weightSeq_dyadic 0, dyadicWeightReal_def]; norm_num
  have hγ1 : localGamma Measure.count dyadicPartition 1 2 2 dyadicMultiplier 1 =
      Real.sqrt 2 / 4 := by
    rw [localGamma_eq_div, weightSeq_dyadic 1, dyadicWeightReal_def]
    simp only [Pi.one_apply, ENNReal.toReal_one, Real.one_rpow, Nat.reduceAdd, Nat.cast_ofNat,
      Nat.cast_one]
    have hsqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    rw [hsqrt, ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpos.ne']
    rw [hsq]; ring
  have hM0 : (dyadicCumWeight 0).toReal = 1 := by
    rw [dyadicCumWeight_def]
    have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
    rw [hIic0, Finset.sum_singleton, dyadicWeightReal_def]; norm_num
  rw [localConditionExpr_zero, conjExponent_two_toReal, hγ0, hγ1, hM0]
  simp only [Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- Counterexample refuting the claimed lower bound `(6 - √2) / 4` and Hardy constant
`4 / (6 - √2)` on the dyadic partition of `ℕ+`:
1. at `n = 0`, `localConditionExpr` equals `(8 - √2) / 8 < (6 - √2) / 4`;
2. for the unit-norm indicator sequence `f = Pi.single 1 1`, the Hardy left-hand side is at least
   `1`, so the inequality with constant `4 / (6 - √2) < 1` fails. -/
theorem bouthat2023_example1_erratum_counterexample :
    let f : ℕ+ → ℂ := Pi.single (1 : ℕ+) (1 : ℂ)
    localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2 dyadicMultiplier 0 =
        (8 - Real.sqrt 2) / 8 ∧
      localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2 dyadicMultiplier 0 <
        (6 - Real.sqrt 2) / 4 ∧
      eLpNorm f 2 Measure.count = 1 ∧
      1 ≤ eHardyMeasureLHS Measure.count dyadicPartition 1 dyadicCumWeight 2 dyadicMultiplier f ∧
      ¬ (eHardyMeasureLHS Measure.count dyadicPartition 1 dyadicCumWeight 2 dyadicMultiplier f ≤
          ENNReal.ofReal (4 / (6 - Real.sqrt 2)) * eLpNorm f 2 Measure.count) := by
  intro f
  have hsqrt_lt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h0_eq := localConditionExpr_dyadic_zero
  have h0_lt : localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2
      dyadicMultiplier 0 < (6 - Real.sqrt 2) / 4 := by rw [h0_eq]; linarith
  have hf_norm : eLpNorm f 2 Measure.count = 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hind : (fun x : ℕ+ ↦ ‖f x‖ₑ ^ (2 : ℝ)) =
        ({(1 : ℕ+)} : Set ℕ+).indicator (fun _ ↦ 1) := by
      ext x
      by_cases hx : x = 1
      · subst hx; simp [f]
      · simp [f, hx]
    rw [hind, lintegral_indicator MeasurableSet.of_discrete, setLIntegral_one,
      Measure.count_singleton, ENNReal.one_rpow]
  have hLHS_ge1 : 1 ≤ eHardyMeasureLHS Measure.count dyadicPartition 1 dyadicCumWeight 2
      dyadicMultiplier f := by
    rw [eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Pi.one_apply, one_mul]
    have hterm0 : ((dyadicCumWeight 0)⁻¹ *
        ‖∫ x in nestedUnion dyadicPartition 0, dyadicMultiplier x * f x ∂Measure.count‖ₑ) ^
          (2 : ℝ) = 1 := by
      have hM0 : dyadicCumWeight 0 = 1 := by
        rw [dyadicCumWeight_def]
        have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
        rw [hIic0, Finset.sum_singleton, dyadicWeightReal_def]; norm_num
      have hU0 : nestedUnion dyadicPartition 0 = ({(1 : ℕ+)} : Set ℕ+) := by
        ext j
        simp only [nestedUnion_def, Finset.mem_Iic, Nat.le_zero, mem_iUnion, exists_prop,
          exists_eq_left, mem_dyadicPartition, pow_zero, mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
        · norm_num at h2
          exact PNat.eq (by change (j : ℕ) = 1; omega)
        · rintro rfl
          exact ⟨le_rfl, by decide⟩
      have hint0 : ∫ x in ({(1 : ℕ+)} : Set ℕ+), dyadicMultiplier x * f x ∂Measure.count = 1 := by
        rw [Measure.restrict_singleton, Measure.count_singleton, one_smul, integral_dirac]
        have h1mem : (1 : ℕ+) ∈ dyadicPartition 0 := by simp [mem_dyadicPartition]
        rw [dyadicMultiplier_of_mem_dyadicPartition h1mem]; simp [f]
      rw [hM0, hU0, hint0]; simp
    have hle := le_tsum (fun n ↦ ((dyadicCumWeight n)⁻¹ *
      ‖∫ x in nestedUnion dyadicPartition n, dyadicMultiplier x * f x ∂Measure.count‖ₑ) ^
        (2 : ℝ)) 0
    rw [hterm0] at hle
    simpa using ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hnot_le : ¬ (eHardyMeasureLHS Measure.count dyadicPartition 1 dyadicCumWeight 2
      dyadicMultiplier f ≤
        ENNReal.ofReal (4 / (6 - Real.sqrt 2)) * eLpNorm f 2 Measure.count) := by
    rw [hf_norm, mul_one]
    have hconst_lt1 : ENNReal.ofReal (4 / (6 - Real.sqrt 2)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        ((div_lt_one (by linarith)).mpr (by linarith))
    exact not_le.mpr (hconst_lt1.trans_le hLHS_ge1)
  exact ⟨h0_eq, h0_lt, hf_norm, hLHS_ge1, hnot_le⟩

private lemma dyadicWeightReal_eq_pow_sqrt (k : ℕ) :
    dyadicWeightReal k = ((k + 1 : ℕ) : ℝ) * (Real.sqrt 2) ^ k := by
  rw [dyadicWeightReal_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 2; ring

private lemma dyadicCumSum_closed_form (n : ℕ) :
    ∑ k ∈ Finset.Iic n, dyadicWeightReal k =
      (3 + 2 * Real.sqrt 2) *
        ((((n + 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1) - 1) * (Real.sqrt 2) ^ (n + 1) + 1) := by
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero =>
      have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
      rw [hIic0, Finset.sum_singleton, dyadicWeightReal_eq_pow_sqrt]
      push_cast
      linear_combination (1 - 2 * Real.sqrt 2) * hr2
  | succ n ih =>
      have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext j; simp [Nat.le_succ_iff, or_comm]
      rw [hIic, Finset.sum_insert (by simp), ih, dyadicWeightReal_eq_pow_sqrt]
      push_cast
      rw [pow_succ (Real.sqrt 2) (n + 1)]
      linear_combination
        ((n : ℝ) + 2) * (Real.sqrt 2) ^ (n + 1) * (1 - 2 * Real.sqrt 2) * hr2

/-- Uniform lower bound `(8 - √2) / 8` on the dyadic local-condition sequence for all `n : ℕ`. -/
theorem dyadic_localConditionExpr_ge (n : ℕ) :
    (8 - Real.sqrt 2) / 8 ≤
      localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2
        dyadicMultiplier n := by
  set r := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_gt1 : 1 < r := by nlinarith
  have hr_lt2 : r < 2 := by nlinarith
  have hγ (k : ℕ) :
      localGamma Measure.count dyadicPartition 1 2 2 dyadicMultiplier k =
        1 / (((k + 1 : ℕ) : ℝ) * r ^ k) := by
    rw [localGamma_eq_div, weightSeq_dyadic k,
      ENNReal.toReal_ofReal (dyadicWeightReal_pos k).le, dyadicWeightReal_eq_pow_sqrt]
    simp [r]
  have hS_nn (k : ℕ) : 0 ≤ ∑ j ∈ Finset.Iic k, dyadicWeightReal j :=
    Finset.sum_nonneg fun j _ ↦ (dyadicWeightReal_pos j).le
  have hM_diff :
      (dyadicCumWeight n).toReal -
          (if n = 0 then (0 : ℝ) else (dyadicCumWeight (n - 1)).toReal) =
        ((n + 1 : ℕ) : ℝ) * r ^ n := by
    cases n with
    | zero =>
        simp only [↓reduceIte, sub_zero, dyadicCumWeight_def, ENNReal.toReal_ofReal (hS_nn 0)]
        have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
        rw [hIic0, Finset.sum_singleton, dyadicWeightReal_eq_pow_sqrt]
    | succ k =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, dyadicCumWeight_def,
          ENNReal.toReal_ofReal (hS_nn (k + 1)), ENNReal.toReal_ofReal (hS_nn k)]
        have hIic : Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) := by
          ext j; simp [Nat.le_succ_iff, or_comm]
        rw [hIic, Finset.sum_insert (by simp), dyadicWeightReal_eq_pow_sqrt]
        ring
  rw [localConditionExpr_def, conjExponent_two_toReal, hγ n, hγ (n + 1), hM_diff]
  rw [dyadicCumWeight_def, ENNReal.toReal_ofReal (hS_nn n), dyadicCumSum_closed_form n]
  simp only [Pi.one_apply, ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
  set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm_def
  have hm_pos : 0 < m := by positivity
  have hm1_pos : 0 < m + 1 := by linarith
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  have hrn1_pos : 0 < r ^ (n + 1) := pow_pos hr_pos (n + 1)
  have hn2 : ((n + 2 : ℕ) : ℝ) = m + 1 := by rw [hm_def]; push_cast; ring
  rw [hn2]
  have hcancel : 1 / (m * r ^ n) * (m * r ^ n) = 1 :=
    one_div_mul_cancel (mul_pos hm_pos hrn_pos).ne'
  rw [hcancel]
  have hdiff_frac : 1 / (m * r ^ n) - 1 / ((m + 1) * r ^ (n + 1)) =
      ((m + 1) * r - m) / (m * (m + 1) * r ^ (n + 1)) := by
    rw [pow_succ r n]
    field_simp [hm_pos.ne', hm1_pos.ne', hr_pos.ne', hrn_pos.ne']
  change (8 - r) / 8 ≤
    1 / 2 * ((3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) *
      (1 / (m * r ^ n) - 1 / ((m + 1) * r ^ (n + 1)))) + 1 / 2 * 1
  rw [hdiff_frac]
  suffices hnum : (1 - r / 4) * (m * (m + 1) * r ^ (n + 1)) ≤
      (3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) * ((m + 1) * r - m) by
    have hdiv_le : 1 - r / 4 ≤
        (3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) * ((m + 1) * r - m) /
          (m * (m + 1) * r ^ (n + 1)) :=
      (le_div_iff₀ (mul_pos (mul_pos hm_pos hm1_pos) hrn1_pos)).mpr hnum
    linarith [show (3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) *
        (((m + 1) * r - m) / (m * (m + 1) * r ^ (n + 1))) =
      (3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) * ((m + 1) * r - m) /
        (m * (m + 1) * r ^ (n + 1)) by ring]
  have hident : (3 + 2 * r) * ((m * (r - 1) - 1) * r ^ (n + 1) + 1) * ((m + 1) * r - m) -
      (1 - r / 4) * (m * (m + 1) * r ^ (n + 1)) =
      (m * (m + 1) * (r / 4) - (4 + 3 * r)) * r ^ (n + 1) + (m * (1 + r) + (4 + 3 * r)) := by
    linear_combination
      (((m ^ 2 + m) * (2 * r - 1) - 2) * r ^ (n + 1) + (2 * m + 2)) * hr2
  suffices hnn : 0 ≤ (m * (m + 1) * (r / 4) - (4 + 3 * r)) * r ^ (n + 1) +
      (m * (1 + r) + (4 + 3 * r)) by linarith
  rcases n with _ | _ | _ | _ | k
  · rw [hm_def]; norm_num; nlinarith
  · rw [hm_def, show (0 + 1 + 1 : ℕ) = 2 from rfl, hr2]; norm_num; linarith
  · have hr3 : r ^ 3 = 2 * r := by linear_combination r * hr2
    rw [hm_def, show (0 + 1 + 1 + 1 : ℕ) = 3 from rfl, hr3]; norm_num; nlinarith
  · have hr4 : r ^ 4 = 4 := by linear_combination (r ^ 2 + 2) * hr2
    rw [hm_def, show (0 + 1 + 1 + 1 + 1 : ℕ) = 4 from rfl, hr4]; norm_num; linarith
  · have hm5 : 5 ≤ m := by rw [hm_def]; exact_mod_cast (by omega : 5 ≤ k + 4 + 1)
    have hm_prod : 30 ≤ m * (m + 1) := by nlinarith
    have hcoef_nn : 0 ≤ m * (m + 1) * (r / 4) - (4 + 3 * r) := by nlinarith
    have hpos_rem : 0 ≤ m * (1 + r) + (4 + 3 * r) := by positivity
    exact add_nonneg (mul_nonneg hcoef_nn hrn1_pos.le) hpos_rem

/-- Repaired dyadic Hardy inequality on `(ℕ+, Measure.count)` with `p = q = 2`, `b ≡ 1`,
`X_n = dyadicPartition n`, `m = dyadicMultiplier`, and `M = dyadicCumWeight`:
the local expression satisfies `(8 - √2) / 8 ≤ localConditionExpr ... n` for all `n` (sharp at
`n = 0`), yielding the valid constant `8 / (8 - √2) = 4 (8 + √2) / 31` for all `a : ℕ+ → ℂ`. -/
theorem bouthat2023_example1_repaired :
    (∀ n : ℕ, (8 - Real.sqrt 2) / 8 ≤
      localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2 dyadicMultiplier n) ∧
    1 / ((8 - Real.sqrt 2) / 8) = 4 * (8 + Real.sqrt 2) / 31 ∧
    (∀ a : ℕ+ → ℂ,
      eHardyMeasureLHS Measure.count dyadicPartition 1 dyadicCumWeight 2 dyadicMultiplier a ≤
        ENNReal.ofReal (4 * (8 + Real.sqrt 2) / 31) * eLpNorm a 2 Measure.count) := by
  have hr2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by nlinarith
  have hrec : 1 / ((8 - Real.sqrt 2) / 8) = 4 * (8 + Real.sqrt 2) / 31 := by
    have hne : 8 - Real.sqrt 2 ≠ 0 := by linarith
    field_simp [hne]
    linear_combination 4 * hr2
  refine ⟨dyadic_localConditionExpr_ge, hrec, fun a ↦ ?_⟩
  have hM : ∀ n : ℕ, 0 < dyadicCumWeight n ∧ dyadicCumWeight n < ∞ := fun n ↦ by
    rw [dyadicCumWeight_def]
    exact ⟨ENNReal.ofReal_pos.mpr
      (Finset.sum_pos (fun k _ ↦ dyadicWeightReal_pos k) Finset.nonempty_Iic),
      ENNReal.ofReal_lt_top⟩
  have hw_pos : ∀ n : ℕ, 0 < weightSeq Measure.count dyadicPartition dyadicMultiplier 2 n :=
    fun n ↦ by rw [weightSeq_dyadic n]; exact ENNReal.ofReal_pos.mpr (dyadicWeightReal_pos n)
  have hρ_pos : 0 < 4 * (8 + Real.sqrt 2) / 31 := by positivity
  have hloc : ∀ n : ℕ, 1 / (4 * (8 + Real.sqrt 2) / 31) ≤
      localConditionExpr Measure.count dyadicPartition 1 dyadicCumWeight 2 2
        dyadicMultiplier n := by
    have hinv : 1 / (4 * (8 + Real.sqrt 2) / 31) = (8 - Real.sqrt 2) / 8 := by
      rw [← hrec, one_div_one_div]
    intro n
    rw [hinv]
    exact dyadic_localConditionExpr_ge n
  exact thm_main_b_one Measure.count (by norm_num) le_rfl (by norm_num)
    (fun _ ↦ MeasurableSet.of_discrete) dyadicPartition_pairwiseDisjoint dyadicPartition_iUnion
    hM Measurable.of_discrete.aestronglyMeasurable hw_pos hρ_pos hloc
    Measurable.of_discrete.aestronglyMeasurable

/-! ### Exponential Regime Where the Global Bound Beats the Local Bound -/

private lemma sum_two_pow_succ_Iic (n : ℕ) :
    ∑ k ∈ Finset.Iic n, (2 : ℝ) ^ (k + 1) = 2 * ((2 : ℝ) ^ (n + 1) - 1) := by
  induction n with
  | zero =>
      have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := rfl
      rw [hIic0, Finset.sum_singleton]
      norm_num
  | succ n ih =>
      have hIic : Finset.Iic (n + 1) = insert (n + 1) (Finset.Iic n) := by
        ext j
        simp [Nat.le_succ_iff, or_comm]
      rw [hIic, Finset.sum_insert (by simp), ih]
      ring

private lemma two_pow_succ_sub_one_pos (k : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
  have hk : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma summable_inv_two_pow_sub_one :
    Summable (fun k : ℕ ↦ 1 / ((2 : ℝ) ^ (k + 1) - 1)) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg zero_le_one (two_pow_succ_sub_one_pos k).le)
    (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) - 1 := by
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    linarith
  have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hden
  rwa [← one_div_pow] at hle

private lemma bouthat2023DivergenceConst_two_pow_succ :
    bouthat2023DivergenceConst (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1)) =
      ENNReal.ofReal (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) := by
  let g : ℕ → ℝ := fun k ↦ 1 / ((2 : ℝ) ^ (k + 1) - 1)
  have hg_pos := two_pow_succ_sub_one_pos
  have hg_nn (k : ℕ) : 0 ≤ g k := div_nonneg zero_le_one (hg_pos k).le
  have hsumm : Summable g := summable_inv_two_pow_sub_one
  rw [bouthat2023DivergenceConst_def]
  simp_rw [sum_two_pow_succ_Iic]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    let fn : ℕ → ℝ := fun j ↦
      if n ≤ j then (2 : ℝ) ^ (n + 1) / (2 * ((2 : ℝ) ^ (j + 1) - 1)) else 0
    have hfn_nn (j : ℕ) : 0 ≤ fn j := by
      by_cases hnj : n ≤ j
      · simp only [fn, hnj, ↓reduceIte]
        exact div_nonneg (by positivity) (mul_pos zero_lt_two (hg_pos j)).le
      · simp [fn, hnj]
    have hterm_eq (j : ℕ) :
        ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
            (if n ≤ j then (ENNReal.ofReal (2 * ((2 : ℝ) ^ (j + 1) - 1)))⁻¹ else 0) =
          ENNReal.ofReal (fn j) := by
      by_cases hnj : n ≤ j
      · simp only [fn, hnj, ↓reduceIte]
        rw [← ENNReal.ofReal_inv_of_pos (mul_pos zero_lt_two (hg_pos j)),
          ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
      · simp [fn, hnj]
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hfn_nn j]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : Finset.range N ⊆ Finset.range (n + N) := Finset.range_mono (by omega)
    calc ∑ j ∈ Finset.range N, fn j
        ≤ ∑ j ∈ Finset.range (n + N), fn j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hfn_nn j
      _ = ∑ j ∈ Finset.range n, fn j + ∑ k ∈ Finset.range N, fn (n + k) :=
          Finset.sum_range_add fn n N
      _ = ∑ k ∈ Finset.range N, (2 : ℝ) ^ (n + 1) / (2 * ((2 : ℝ) ^ (n + k + 1) - 1)) := by
          have hfirst : ∑ j ∈ Finset.range n, fn j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hnle : ¬ n ≤ j := not_le.mpr (Finset.mem_range.mp hj)
            simp [fn, hnle]
          have hsecond : ∑ k ∈ Finset.range N, fn (n + k) =
              ∑ k ∈ Finset.range N, (2 : ℝ) ^ (n + 1) / (2 * ((2 : ℝ) ^ (n + k + 1) - 1)) :=
            Finset.sum_congr rfl fun k _ ↦ by simp [fn]
          rw [hfirst, zero_add, hsecond]
      _ ≤ ∑ k ∈ Finset.range N, g k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [g]
          rw [div_le_div_iff₀ (mul_pos zero_lt_two (hg_pos (n + k))) (hg_pos k), one_mul]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hpow : (2 : ℝ) ^ (n + k + 1) = (2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1) := by
            rw [← pow_add, Nat.add_assoc]
          have hpow1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
          rw [hpow, hpow1]
          linarith
      _ ≤ ∑' k : ℕ, g k := hsumm.sum_le_tsum (Finset.range N) fun k _ ↦ hg_nn k
  · refine le_trans ?_ (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) *
      ∑' j : ℕ, if n ≤ j then (ENNReal.ofReal (2 * ((2 : ℝ) ^ (j + 1) - 1)))⁻¹ else 0) 0)
    rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hg_nn hsumm]
    refine le_of_eq (tsum_congr fun j ↦ ?_)
    simp only [Nat.zero_le, ↓reduceIte, zero_add, pow_one]
    rw [← ENNReal.ofReal_inv_of_pos (mul_pos zero_lt_two (hg_pos j)),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [g]
    have hne : (2 : ℝ) ^ (j + 1) - 1 ≠ 0 := (hg_pos j).ne'
    field_simp [hne]

private lemma tsum_inv_two_pow_sub_one_bounds :
    1 < (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ∧
      (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ≤ 34 / 21 := by
  let g : ℕ → ℝ := fun k ↦ 1 / ((2 : ℝ) ^ (k + 1) - 1)
  have hg_nn (k : ℕ) : 0 ≤ g k := div_nonneg zero_le_one (two_pow_succ_sub_one_pos k).le
  have hsumm : Summable g := summable_inv_two_pow_sub_one
  refine ⟨?_, ?_⟩
  · have h2 : ∑ k ∈ Finset.range 2, g k ≤ ∑' k : ℕ, g k :=
      hsumm.sum_le_tsum (Finset.range 2) fun k _ ↦ hg_nn k
    have hval : ∑ k ∈ Finset.range 2, g k = 4 / 3 := by
      norm_num [g, Finset.sum_range_succ]
    rw [hval] at h2
    exact (by norm_num : (1 : ℝ) < 4 / 3).trans_le h2
  · refine Real.tsum_le_of_sum_range_le hg_nn fun N ↦ ?_
    match N with
    | 0 => norm_num
    | 1 => norm_num [g]
    | 2 => norm_num [g, Finset.sum_range_succ]
    | 3 => norm_num [g, Finset.sum_range_succ]
    | M + 3 =>
        rw [Nat.add_comm M 3, Finset.sum_range_add g 3 M]
        have hhead : ∑ k ∈ Finset.range 3, g k = 31 / 21 := by
          norm_num [g, Finset.sum_range_succ]
        have htail_term (j : ℕ) : g (3 + j) ≤ (1 / 14 : ℝ) * (1 / 2 : ℝ) ^ j := by
          simp only [g]
          have hpow : (2 : ℝ) ^ (3 + j + 1) = 16 * (2 : ℝ) ^ j := by
            rw [show 3 + j + 1 = 4 + j by omega, pow_add]; norm_num
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          have hden : 14 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (3 + j + 1) - 1 := by linarith
          have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 14 * (2 : ℝ) ^ j) hden
          have hrew : 1 / (14 * (2 : ℝ) ^ j) = (1 / 14 : ℝ) * (1 / 2 : ℝ) ^ j := by
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            rw [one_div_pow]; field_simp [h2j]
          exact hle.trans_eq hrew
        have hgeom : ∑ j ∈ Finset.range M, ((1 / 14 : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 1 / 7 := by
          rw [← Finset.mul_sum]
          have heq : ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ M) := by
            induction M with
            | zero => norm_num
            | succ M ih => rw [Finset.sum_range_succ, ih]; ring
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
          rw [heq]; linarith
        have htail : ∑ j ∈ Finset.range M, g (3 + j) ≤ 1 / 7 :=
          (Finset.sum_le_sum fun j _ ↦ htail_term j).trans hgeom
        linarith

/-- Exponential comparison example on `(ℕ, Measure.count)` for `1 < p ≤ 5 / 4` with singleton
blocks `{n}`, `b ≡ 1`, multiplier `m_n = 2^{n+1}`, and cumulative sum `M_n = 2 (2^{n+1} - 1)`:
the local condition evaluates to `1 - 1 / (p 2^{n+1})` with optimal local constant
`ρ_local = 1 / (1 - 1 / (2 p)) ≥ 5 / 3`, whereas `vincentSohaniConst` equals
`(∑_{k ≥ 0} (2^{k+1} - 1)⁻¹)^{1/p} < 5 / 3 ≤ ρ_local`. -/
theorem example_bouthat2023_sharper {p : ℝ≥0∞} (hp1 : 1 < p) (hp54 : p ≤ 5 / 4) :
    let X_set : ℕ → Set ℕ := fun n ↦ {n}
    let m : ℕ → ℂ := fun n ↦ (((2 : ℝ) ^ (n + 1) : ℝ) : ℂ)
    let w : ℕ → ℝ≥0∞ := weightSeq Measure.count X_set m p
    let M : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * ((2 : ℝ) ^ (n + 1) - 1))
    let ρ_local : ℝ := 1 / (1 - 1 / (2 * p.toReal))
    (∀ n : ℕ, w n = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∧
        M n = ∑ k ∈ Finset.Iic n, w k) ∧
      (∀ n : ℕ, localConditionExpr Measure.count X_set 1 M p p m n =
          1 - 1 / (p.toReal * (2 : ℝ) ^ (n + 1)) ∧
        1 - 1 / (2 * p.toReal) ≤ localConditionExpr Measure.count X_set 1 M p p m n) ∧
      5 / 3 ≤ ρ_local ∧
      (∀ a : ℕ → ℂ,
        eHardyMeasureLHS Measure.count X_set 1 M p m a ≤
          ENNReal.ofReal ρ_local * eLpNorm a p Measure.count) ∧
      vincentSohaniConst w M p =
        ENNReal.ofReal ((∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ^ (1 / p.toReal)) ∧
      (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ≤ 34 / 21 ∧
      (vincentSohaniConst w M p < ENNReal.ofReal (5 / 3) ∧
        vincentSohaniConst w M p < ENNReal.ofReal ρ_local) := by
  intro X_set m w M ρ_local
  have h54_top : (5 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top h54_top hp54
  set pr := p.toReal
  have hpr1 : 1 < pr := by simpa [pr] using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < pr := zero_lt_one.trans hpr1
  have hpr54 : pr ≤ 5 / 4 := by
    have htr := ENNReal.toReal_mono h54_top hp54
    have h54 : (5 / 4 : ℝ≥0∞).toReal = 5 / 4 := by rw [ENNReal.toReal_div]; norm_num
    rwa [h54] at htr
  have hw_real_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hw_eq (n : ℕ) : w n = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) :=
    weightSeq_count_singleton hp1 hw_real_pos n
  have hM_sum (n : ℕ) : M n = ∑ k ∈ Finset.Iic n, w k := by
    simp only [M, ← sum_two_pow_succ_Iic n]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (hw_real_pos k).le]
    exact Finset.sum_congr rfl fun k _ ↦ (hw_eq k).symm
  have hM_ofReal : M = fun n ↦ ENNReal.ofReal (∑ k ∈ Finset.Iic n, (2 : ℝ) ^ (k + 1)) := by
    ext n; simp only [M, sum_two_pow_succ_Iic]
  have hloc_eval (n : ℕ) : localConditionExpr Measure.count X_set 1 M p p m n =
      1 - 1 / (pr * (2 : ℝ) ^ (n + 1)) := by
    rw [hM_ofReal, localConditionExpr_eq_reduced hp1 hp_top hw_real_pos n,
      reducedLocalExpr_def, sum_two_pow_succ_Iic]
    dsimp only [pr] at hp0 ⊢
    have hpow_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := (hw_real_pos n).ne'
    have hpow_succ : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
    rw [hpow_succ]
    field_simp [hp0.ne', hpow_ne]
    ring
  have hloc_min (n : ℕ) : 1 - 1 / (2 * pr) ≤
      localConditionExpr Measure.count X_set 1 M p p m n := by
    rw [hloc_eval n]
    have h2le : 2 * pr ≤ pr * (2 : ℝ) ^ (n + 1) := by
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hinv_le : 1 / (pr * (2 : ℝ) ^ (n + 1)) ≤ 1 / (2 * pr) :=
      one_div_le_one_div_of_le (by positivity) h2le
    linarith
  have hden_pos : 0 < 1 - 1 / (2 * pr) := by
    have hlt : 1 / (2 * pr) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hρ_ge : 5 / 3 ≤ ρ_local := by
    dsimp only [ρ_local]
    change 5 / 3 ≤ 1 / (1 - 1 / (2 * pr))
    have hden_le : 1 - 1 / (2 * pr) ≤ 3 / 5 := by
      have h2pr : 2 * pr ≤ 5 / 2 := by linarith
      have hinv_ge : 2 / 5 ≤ 1 / (2 * pr) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    calc (5 / 3 : ℝ) = 1 / (3 / 5) := by norm_num
      _ ≤ 1 / (1 - 1 / (2 * pr)) := one_div_le_one_div_of_le hden_pos hden_le
  have hhardy (a : ℕ → ℂ) :
      eHardyMeasureLHS Measure.count X_set 1 M p m a ≤
        ENNReal.ofReal ρ_local * eLpNorm a p Measure.count := by
    have hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j) := fun i j hij ↦
      Set.disjoint_singleton.mpr hij
    have hXu : ⋃ k : ℕ, X_set k = univ := by ext k; simp [X_set]
    have hM_fin : ∀ n : ℕ, 0 < M n ∧ M n < ∞ := fun n ↦ by
      simp only [M]
      have hpos : (0 : ℝ) < 2 * ((2 : ℝ) ^ (n + 1) - 1) :=
        mul_pos zero_lt_two (two_pow_succ_sub_one_pos n)
      exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_lt_top⟩
    have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by
      rw [hw_eq n]; exact ENNReal.ofReal_pos.mpr (hw_real_pos n)
    have hρ_pos : 0 < ρ_local := by linarith
    have hloc_bound : ∀ n : ℕ, 1 / ρ_local ≤
        localConditionExpr Measure.count X_set 1 M p p m n := fun n ↦ by
      dsimp only [ρ_local]; rw [one_div_one_div]; exact hloc_min n
    exact thm_main_b_one Measure.count hp1 le_rfl hp_top
      (fun _ ↦ MeasurableSet.of_discrete) hXd hXu hM_fin
      Measurable.of_discrete.aestronglyMeasurable hw_pos hρ_pos hloc_bound
      Measurable.of_discrete.aestronglyMeasurable
  have hvs_eq : vincentSohaniConst w M p =
      ENNReal.ofReal ((∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ^ (1 / pr)) := by
    have hw_fun : w = fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) := funext hw_eq
    have hM_fun : M = fun j ↦ ∑ k ∈ Finset.Iic j, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
      ext j; rw [hM_sum j, hw_fun]
    rw [hw_fun, hM_fun, vincentSohaniConst_eq_bouthat2023DivergenceConst_rpow p hw_real_pos,
      bouthat2023DivergenceConst_two_pow_succ]
    obtain ⟨hgt1, _⟩ := tsum_inv_two_pow_sub_one_bounds
    exact ENNReal.ofReal_rpow_of_nonneg (zero_lt_one.trans hgt1).le (one_div_pos.mpr hp0).le
  obtain ⟨hS_gt1, hS_le⟩ := tsum_inv_two_pow_sub_one_bounds
  have hpow_lt : (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ^ (1 / pr) < 5 / 3 := by
    have hexp_lt1 : 1 / pr < 1 := (div_lt_one hp0).mpr hpr1
    calc (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ^ (1 / pr)
        < (∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1)) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hS_gt1 hexp_lt1
      _ = ∑' k : ℕ, 1 / ((2 : ℝ) ^ (k + 1) - 1) := Real.rpow_one _
      _ ≤ 34 / 21 := hS_le
      _ < 5 / 3 := by norm_num
  have hvs_lt_53 : vincentSohaniConst w M p < ENNReal.ofReal (5 / 3) := by
    rw [hvs_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hpow_lt
  have hvs_lt_ρ : vincentSohaniConst w M p < ENNReal.ofReal ρ_local :=
    hvs_lt_53.trans_le (ENNReal.ofReal_le_ofReal hρ_ge)
  exact ⟨fun n ↦ ⟨hw_eq n, hM_sum n⟩, fun n ↦ ⟨hloc_eval n, hloc_min n⟩,
    hρ_ge, hhardy, hvs_eq, hS_le, ⟨hvs_lt_53, hvs_lt_ρ⟩⟩

end Papers.arxiv_2606_24044
