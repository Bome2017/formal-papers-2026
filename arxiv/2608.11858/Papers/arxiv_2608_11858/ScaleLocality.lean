module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_11858.EntropyBounds

/-!
# Scale Locality for a Single Group Test

Formalizes Section 3.3 (Lemma 5) of `arXiv:2608.11858`: across all
dyadic defective scales `d_j = 4 * ℓ * 2 ^ j` (`0 ≤ j ≤ m = ⌊log₂(n / ℓ)⌋ - 4`), any single fixed
group test `Q ⊆ Fin n` contributes at most an absolute constant (`21`) bits of total entropy.

## Main results

- `Papers.arxiv_2608_11858.prob_testResult_true_le`: union bound
  `Pr[T_{I}(Q) = 1] ≤ |Q| * d / n`.
- `Papers.arxiv_2608_11858.prob_testResult_false_le_exp`: negative-test tail bound
  `Pr[T_{I}(Q) = 0] ≤ exp(-|Q| * d / n)`.
- `Papers.arxiv_2608_11858.lemma_scale_locality`:
  `∑ j ∈ Finset.range (maxScaleIndex n ℓ + 1), H(T_{I_j}(Q)) ≤ 21`.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

/-! ### Test-outcome probability bounds under `uniformSubset` -/

/-- Exact probability that a single fixed item belongs to a uniform `d`-subset of `Fin n`. -/
theorem prob_mem_uniformSubset {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (a : Fin n) :
    ((uniformSubset n d hdn).toOuterMeasure {I | a ∈ I}).toReal = (d : ℝ) / (n : ℝ) := by
  classical
  rw [toOuterMeasure_uniformSubset_toReal]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard d).filter (· ∈ {I : Finset (Fin n) | a ∈ I}) =
        ((Finset.univ : Finset (Fin n)).powersetCard d).filter ({a} ⊆ ·) := by
    ext I
    simp
  rw [hfilt, card_powersetCard_filter_superset hd1 {a} (Finset.card_singleton a)]
  have hratio := choose_div_choose_sub_eq hd1 hdn
  simp only [Nat.choose_one_right] at hratio
  have hpos_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hpos_sub : (0 : ℝ) < ((n - 1).choose (d - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hdn 1))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_div_iff hpos_nd.ne' hn_pos.ne']
  rw [div_eq_div_iff hpos_sub.ne' hd_pos.ne'] at hratio
  linarith

/-- Union / Markov upper bound on the positive probability of a fixed test `Q`:
`Pr[Q ∩ I ≠ ∅] ≤ |Q| * d / n`. -/
theorem prob_testResult_true_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (Q : Finset (Fin n)) :
    (((uniformSubset n d hdn).map (fun I ↦ testResult I Q)) true).toReal ≤
      (Q.card : ℝ) * (d : ℝ) / (n : ℝ) := by
  classical
  have hmap :
      (((uniformSubset n d hdn).map (fun I ↦ testResult I Q)) true).toReal =
        ((uniformSubset n d hdn).toOuterMeasure {I | testResult I Q = true}).toReal := by
    congr 1
    rw [← PMF.toOuterMeasure_apply_singleton ((uniformSubset n d hdn).map _) true,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, toOuterMeasure_uniformSubset_toReal]
  have hsub :
      ((Finset.univ : Finset (Fin n)).powersetCard d).filter
          (· ∈ {I : Finset (Fin n) | testResult I Q = true}) ⊆
        Q.biUnion fun a ↦
          ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ a ∈ I) := by
    intro I hI
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_biUnion] at hI ⊢
    obtain ⟨a, haQ, haI⟩ := (testResult_eq_true_iff_exists I Q).mp hI.2
    exact ⟨a, haQ, hI.1, haI⟩
  have hcard_le :
      (((Finset.univ : Finset (Fin n)).powersetCard d).filter
          (· ∈ {I : Finset (Fin n) | testResult I Q = true})).card ≤
        Q.card * (n - 1).choose (d - 1) := by
    calc (((Finset.univ : Finset (Fin n)).powersetCard d).filter
            (· ∈ {I : Finset (Fin n) | testResult I Q = true})).card
        ≤ (Q.biUnion fun a ↦
            ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ a ∈ I)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Q,
            (((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ a ∈ I)).card :=
          Finset.card_biUnion_le
      _ = ∑ _a ∈ Q, (n - 1).choose (d - 1) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hfilt :
              ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ a ∈ I) =
                ((Finset.univ : Finset (Fin n)).powersetCard d).filter ({a} ⊆ ·) := by
            ext I; simp
          rw [hfilt, card_powersetCard_filter_superset hd1 {a} (Finset.card_singleton a)]
      _ = Q.card * (n - 1).choose (d - 1) := by simp
  have hpos_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
  have hratio := choose_div_choose_sub_eq hd1 hdn
  simp only [Nat.choose_one_right] at hratio
  have hpos_sub : (0 : ℝ) < ((n - 1).choose (d - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hdn 1))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_div : ((n - 1).choose (d - 1) : ℝ) / (n.choose d : ℝ) = (d : ℝ) / (n : ℝ) := by
    rw [div_eq_div_iff hpos_nd.ne' hn_pos.ne']
    rw [div_eq_div_iff hpos_sub.ne' hd_pos.ne'] at hratio
    linarith
  calc ((((Finset.univ : Finset (Fin n)).powersetCard d).filter
          (· ∈ {I : Finset (Fin n) | testResult I Q = true})).card : ℝ) / (n.choose d : ℝ)
      ≤ ((Q.card * (n - 1).choose (d - 1) : ℕ) : ℝ) / (n.choose d : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hpos_nd.le
    _ = (Q.card : ℝ) * (((n - 1).choose (d - 1) : ℝ) / (n.choose d : ℝ)) := by
        push_cast; ring
    _ = (Q.card : ℝ) * (d : ℝ) / (n : ℝ) := by rw [hsub_div]; ring

/-- Ratio inequality `choose (n - k) d / choose n d ≤ (1 - k / n)^d`. -/
private theorem choose_sub_div_choose_le_pow {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ∀ {d : ℕ}, d ≤ n →
      ((n - k).choose d : ℝ) / (n.choose d : ℝ) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ d
  | 0, _ => by simp
  | d + 1, hd => by
    by_cases hdk : d + 1 ≤ n - k
    · have hd_le : d ≤ n := Nat.le_of_succ_le hd
      have ih := choose_sub_div_choose_le_pow hn hk hd_le
      have hpos_nd : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd_le)
      have hpos_nd1 : (0 : ℝ) < (n.choose (d + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
      have hnd_pos : (0 : ℝ) < ((n - d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd)
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hstep_n : ((d + 1 : ℕ) : ℝ) * (n.choose (d + 1) : ℝ) =
          ((n - d : ℕ) : ℝ) * (n.choose d : ℝ) := by
        have h := Nat.choose_succ_right_eq n d
        exact_mod_cast (by linarith : (d + 1) * n.choose (d + 1) = (n - d) * n.choose d)
      have hstep_nk : ((d + 1 : ℕ) : ℝ) * ((n - k).choose (d + 1) : ℝ) =
          ((n - k - d : ℕ) : ℝ) * ((n - k).choose d : ℝ) := by
        have h := Nat.choose_succ_right_eq (n - k) d
        exact_mod_cast (by linarith :
          (d + 1) * (n - k).choose (d + 1) = (n - k - d) * (n - k).choose d)
      have hratio : ((n - k).choose (d + 1) : ℝ) / (n.choose (d + 1) : ℝ) =
          (((n - k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ)) *
            (((n - k).choose d : ℝ) / (n.choose d : ℝ)) := by
        have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos_nd1.ne', hnd_pos.ne', hpos_nd.ne']
        calc ((n - k).choose (d + 1) : ℝ) * ((n - d : ℕ) : ℝ) * (n.choose d : ℝ)
            = ((n - k).choose (d + 1) : ℝ) * (((d + 1 : ℕ) : ℝ) * (n.choose (d + 1) : ℝ)) := by
                rw [mul_assoc, hstep_n]
          _ = (((d + 1 : ℕ) : ℝ) * ((n - k).choose (d + 1) : ℝ)) * (n.choose (d + 1) : ℝ) := by
                ring
          _ = ((n - k - d : ℕ) : ℝ) * ((n - k).choose d : ℝ) * (n.choose (d + 1) : ℝ) := by
                rw [hstep_nk]
          _ = (n.choose (d + 1) : ℝ) * ((n - k - d : ℕ) : ℝ) * ((n - k).choose d : ℝ) := by
                ring
      have hfrac : ((n - k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ) ≤ 1 - (k : ℝ) / (n : ℝ) := by
        have h1 : 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
          field_simp [hn_posR.ne']
        rw [h1, div_le_div_iff₀ hnd_pos hn_posR]
        have hsub1 : ((n - k - d : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (d : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hk]
        have hsub2 : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := Nat.cast_sub hd_le
        rw [hsub1, hsub2]
        nlinarith
      have h1k_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        rw [sub_nonneg, div_le_one hn_posR]
        exact Nat.cast_le.mpr hk
      rw [pow_succ, hratio, mul_comm (((n - k - d : ℕ) : ℝ) / ((n - d : ℕ) : ℝ))]
      exact mul_le_mul ih hfrac (by positivity) (pow_nonneg h1k_nonneg d)
    · have hzero : (n - k).choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, Nat.cast_zero, zero_div]
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1k_nonneg : 0 ≤ 1 - (k : ℝ) / (n : ℝ) := by
        rw [sub_nonneg, div_le_one hn_posR]
        exact Nat.cast_le.mpr hk
      exact pow_nonneg h1k_nonneg (d + 1)

/-- Negative-test probability upper bound:
`Pr[Q ∩ I = ∅] ≤ exp(-|Q| * d / n)`. -/
theorem prob_testResult_false_le_exp {n d : ℕ} (hn : 0 < n) (hdn : d ≤ n) (Q : Finset (Fin n)) :
    (((uniformSubset n d hdn).map (fun I ↦ testResult I Q)) false).toReal ≤
      Real.exp (-((Q.card : ℝ) * (d : ℝ) / (n : ℝ))) := by
  classical
  have hmap :
      (((uniformSubset n d hdn).map (fun I ↦ testResult I Q)) false).toReal =
        ((uniformSubset n d hdn).toOuterMeasure {I | testResult I Q = false}).toReal := by
    congr 1
    rw [← PMF.toOuterMeasure_apply_singleton ((uniformSubset n d hdn).map _) false,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap, toOuterMeasure_uniformSubset_toReal]
  have hfilt :
      ((Finset.univ : Finset (Fin n)).powersetCard d).filter
          (· ∈ {I : Finset (Fin n) | testResult I Q = false}) =
        ((Finset.univ : Finset (Fin n)) \ Q).powersetCard d := by
    ext I
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, testResult_eq_false_iff, Finset.subset_sdiff, disjoint_comm]
    tauto
  rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
    Finset.card_univ, Fintype.card_fin]
  have hk_le : Q.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ Q
  have hpow := choose_sub_div_choose_le_pow hn hk_le hdn
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1k_nonneg : 0 ≤ 1 - (Q.card : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_posR]
    exact Nat.cast_le.mpr hk_le
  have hexp1 : 1 - (Q.card : ℝ) / (n : ℝ) ≤ Real.exp (-((Q.card : ℝ) / (n : ℝ))) := by
    linarith [Real.add_one_le_exp (-((Q.card : ℝ) / (n : ℝ)))]
  have hexp_pow : (1 - (Q.card : ℝ) / (n : ℝ)) ^ d ≤
      Real.exp (-((Q.card : ℝ) * (d : ℝ) / (n : ℝ))) := by
    calc (1 - (Q.card : ℝ) / (n : ℝ)) ^ d
        ≤ (Real.exp (-((Q.card : ℝ) / (n : ℝ)))) ^ d :=
          pow_le_pow_left₀ h1k_nonneg hexp1 d
      _ = Real.exp ((d : ℝ) * -((Q.card : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (-((Q.card : ℝ) * (d : ℝ) / (n : ℝ))) := by ring_nf
  exact hpow.trans hexp_pow

/-! ### Elementary geometric series and binary-entropy helpers -/

private theorem sum_inv_two_pow_le (N : ℕ) :
    ∑ r ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ r ≤ 2 := by
  have hexact : ∀ m : ℕ, ∑ r ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ r = 2 - 2 * ((2 : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hexact N]
  have : 0 ≤ 2 * ((2 : ℝ)⁻¹) ^ N := by positivity
  linarith

private theorem sum_mul_inv_two_pow_le (N : ℕ) :
    ∑ r ∈ Finset.range N, (r : ℝ) * ((2 : ℝ)⁻¹) ^ r ≤ 2 := by
  have hexact : ∀ m : ℕ,
      ∑ r ∈ Finset.range m, (r : ℝ) * ((2 : ℝ)⁻¹) ^ r =
        2 - (2 * (m : ℝ) + 2) * ((2 : ℝ)⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [hexact N]
  have : 0 ≤ (2 * (N : ℝ) + 2) * ((2 : ℝ)⁻¹) ^ N := by positivity
  linarith

private theorem mul_logb_inv_le_one {x : ℝ} (hx : 0 < x) :
    x * Real.logb 2 (1 / x) ≤ 1 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hu_pos : 0 < 1 / (Real.exp 1 * x) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hu_pos
  have hlog_eq : Real.log (1 / (Real.exp 1 * x)) = Real.log (1 / x) - 1 := by
    rw [one_div, Real.log_inv, Real.log_mul hexp_pos.ne' hx.ne', Real.log_exp, one_div,
      Real.log_inv]
    ring
  rw [hlog_eq] at hlog
  have hmul : x * Real.log (1 / x) ≤ (Real.exp 1)⁻¹ := by
    have h1 : x * Real.log (1 / x) ≤ x * (1 / (Real.exp 1 * x)) :=
      mul_le_mul_of_nonneg_left (by linarith) hx.le
    have h2 : x * (1 / (Real.exp 1 * x)) = (Real.exp 1)⁻¹ := by
      field_simp [hx.ne', hexp_pos.ne']
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv_e : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hexp_pos (by norm_num)]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, ← mul_div_assoc, div_le_one hlog2_pos]
  linarith

private theorem entropy_bool_le_binEntropyBits_of_true_le (q : PMF Bool) {x : ℝ}
    (hx : (q true).toReal ≤ x) (hx_half : x ≤ 1 / 2) :
    entropy q ≤ Real.binEntropy x / Real.log 2 := by
  rw [entropy_bool]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
  refine hmono ?_ ?_ hx
  · exact ⟨ENNReal.toReal_nonneg, by linarith⟩
  · exact ⟨le_trans ENNReal.toReal_nonneg hx, by linarith⟩

private theorem entropy_bool_le_binEntropyBits_of_false_le (q : PMF Bool) {x : ℝ}
    (hx : (q false).toReal ≤ x) (hx_half : x ≤ 1 / 2) :
    entropy q ≤ Real.binEntropy x / Real.log 2 := by
  rw [entropy_bool, toReal_true_eq_one_sub, Real.binEntropy_one_sub]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
  refine hmono ?_ ?_ hx
  · exact ⟨ENNReal.toReal_nonneg, by linarith⟩
  · exact ⟨le_trans ENNReal.toReal_nonneg hx, by linarith⟩

private theorem nat_add_one_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ r
  | 0 => by norm_num
  | r + 1 => by
    have ih := nat_add_one_le_two_pow r
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

/-! ### Lemma 5 (`lem:scale-locality`): Scale locality for one test -/

/-- **Lemma 5 (`lem:scale-locality`)**: for `1 ≤ ℓ`, `16 * ℓ ≤ n`, and any fixed group test
`Q ⊆ Fin n`, the sum of entropies of `T_{I_j}(Q)` across all dyadic scales `j = 0, …, m`
(`d_j = 4 * ℓ * 2 ^ j`, `m = ⌊log₂(n/ℓ)⌋ - 4`) is bounded by the absolute constant `21`. -/
theorem lemma_scale_locality {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : 16 * ℓ ≤ n) (Q : Finset (Fin n)) :
    ∑ j ∈ (Finset.range (maxScaleIndex n ℓ + 1)).attach,
      entropy ((uniformSubset n (scaleDefectiveCount ℓ j.1)
        (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
        (fun I ↦ testResult I Q)) ≤ 21 := by
  classical
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let S := (Finset.range (maxScaleIndex n ℓ + 1)).attach
  let B : ∀ j : {x // x ∈ Finset.range (maxScaleIndex n ℓ + 1)}, PMF Bool := fun j ↦
    (uniformSubset n (scaleDefectiveCount ℓ j.1)
      (scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)))).map
      (fun I ↦ testResult I Q)
  change ∑ j ∈ S, entropy (B j) ≤ 21
  rcases Nat.eq_zero_or_pos Q.card with hQ0 | hQpos
  · have hQempty : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hzero : ∀ j ∈ S, entropy (B j) = 0 := by
      intro j _
      have hconst : B j = PMF.pure false := by
        simp [B, hQempty, Function.const_def]
      rw [hconst, entropy_pure]
    rw [Finset.sum_eq_zero hzero]
    norm_num
  -- Positive test size k = |Q| ≥ 1; define x_j = k * d_j / n.
  let x : ℕ → ℝ := fun j ↦ (Q.card : ℝ) * (scaleDefectiveCount ℓ j : ℝ) / (n : ℝ)
  have hx_pos : ∀ j, 0 < x j := by
    intro j
    have hd_pos : 0 < scaleDefectiveCount ℓ j := scaleDefectiveCount_pos hℓ
    positivity
  have hx_pow : ∀ a b : ℕ, x (a + b) = x a * (2 : ℝ) ^ b := by
    intro a b
    simp only [x, scaleDefectiveCount_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  -- Split S into Small (x_j ≤ 1/2), Mid (1/2 < x_j < 2), and Large (2 ≤ x_j).
  let Ssmall := S.filter fun j ↦ x j.1 ≤ 1 / 2
  let Smid := S.filter fun j ↦ 1 / 2 < x j.1 ∧ x j.1 < 2
  let Slarge := S.filter fun j ↦ 2 ≤ x j.1
  have hsplit : ∑ j ∈ S, entropy (B j) =
      (∑ j ∈ Ssmall, entropy (B j)) + (∑ j ∈ Smid, entropy (B j)) +
        (∑ j ∈ Slarge, entropy (B j)) := by
    have h1 : S = Ssmall ∪ (Smid ∪ Slarge) := by
      ext j
      simp only [Ssmall, Smid, Slarge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hj
        by_cases h1 : x j.1 ≤ 1 / 2
        · exact Or.inl ⟨hj, h1⟩
        · by_cases h2 : x j.1 < 2
          · exact Or.inr (Or.inl ⟨hj, lt_of_not_ge h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hj, le_of_not_gt h2⟩)
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
    have hd1 : Disjoint Ssmall (Smid ∪ Slarge) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Ssmall, Smid, Slarge, Finset.mem_union, Finset.mem_filter] at hj1 hj2
      rcases hj2 with ⟨_, hlt, _⟩ | ⟨_, hge⟩ <;> linarith [hj1.2]
    have hd2 : Disjoint Smid Slarge := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Smid, Slarge, Finset.mem_filter] at hj1 hj2
      linarith [hj1.2.2, hj2.2]
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
  -- Range 1: Small scales (x_j ≤ 1 / 2) contribute at most 9 bits.
  have hsmall_le : ∑ j ∈ Ssmall, entropy (B j) ≤ 9 := by
    by_cases hne : Ssmall.Nonempty
    · let SsmallNat := Ssmall.image Subtype.val
      have hneNat : SsmallNat.Nonempty := hne.image Subtype.val
      let jMax := SsmallNat.max' hneNat
      have hjMax_mem : jMax ∈ SsmallNat := Finset.max'_mem SsmallNat hneNat
      obtain ⟨jMaxSub, hjMaxSub_mem, hjMax_eq⟩ := Finset.mem_image.mp hjMax_mem
      have hxMax_le : x jMax ≤ 1 / 2 := by
        rw [← hjMax_eq]
        exact (Finset.mem_filter.mp hjMaxSub_mem).2
      have hxMax_pos : 0 < x jMax := hx_pos jMax
      have hterm : ∀ j ∈ Ssmall,
          entropy (B j) ≤
            3 * (((2 : ℝ)⁻¹) ^ (jMax - j.1) +
              (1 / 2 : ℝ) * ((jMax - j.1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (jMax - j.1)) := by
        intro j hj
        have hxj_le : x j.1 ≤ 1 / 2 := (Finset.mem_filter.mp hj).2
        have hj_le_max : j.1 ≤ jMax := Finset.le_max' SsmallNat j.1
          (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have hd1 : 1 ≤ scaleDefectiveCount ℓ j.1 := scaleDefectiveCount_pos hℓ
        have hdn : scaleDefectiveCount ℓ j.1 ≤ n :=
          scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
        have hp_le : (B j true).toReal ≤ x j.1 := prob_testResult_true_le hd1 hdn Q
        have hH1 : entropy (B j) ≤ 3 * x j.1 * Real.logb 2 (1 / x j.1) :=
          (entropy_bool_le_binEntropyBits_of_true_le (B j) hp_le hxj_le).trans
            (binEntropyBits_le_three_mul_logb (hx_pos j.1) hxj_le)
        set r := jMax - j.1
        have hadd : j.1 + r = jMax := Nat.add_sub_of_le hj_le_max
        have hx_rel : x j.1 = x jMax * ((2 : ℝ)⁻¹) ^ r := by
          have hpow := hx_pow j.1 r
          rw [hadd] at hpow
          have h2pow_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
          rw [inv_pow]
          field_simp [h2pow_ne]
          linarith
        have hlog_rel : Real.logb 2 (1 / x j.1) = Real.logb 2 (1 / x jMax) + (r : ℝ) := by
          rw [hx_rel, one_div, mul_inv, ← one_div, inv_pow, inv_inv,
            Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
            Real.logb_self_eq_one (by norm_num), mul_one]
        have hmul1 : x jMax * Real.logb 2 (1 / x jMax) ≤ 1 := mul_logb_inv_le_one hxMax_pos
        have hprod :
            x j.1 * Real.logb 2 (1 / x j.1) ≤
              ((2 : ℝ)⁻¹) ^ r + (1 / 2 : ℝ) * (r : ℝ) * ((2 : ℝ)⁻¹) ^ r := by
          rw [hlog_rel, hx_rel]
          have hpow_nn : 0 ≤ ((2 : ℝ)⁻¹) ^ r := by positivity
          have hr_nn : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
          have hexp :
              x jMax * ((2 : ℝ)⁻¹) ^ r * (Real.logb 2 (1 / x jMax) + (r : ℝ)) =
                (x jMax * Real.logb 2 (1 / x jMax)) * ((2 : ℝ)⁻¹) ^ r +
                  x jMax * ((r : ℝ) * ((2 : ℝ)⁻¹) ^ r) := by ring
          rw [hexp]
          have hrpow_nn : 0 ≤ (r : ℝ) * ((2 : ℝ)⁻¹) ^ r := mul_nonneg hr_nn hpow_nn
          nlinarith
        linarith
      have hsum1 : ∑ j ∈ Ssmall, entropy (B j) ≤
          ∑ j ∈ Ssmall,
            3 * (((2 : ℝ)⁻¹) ^ (jMax - j.1) +
              (1 / 2 : ℝ) * ((jMax - j.1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (jMax - j.1)) :=
        Finset.sum_le_sum hterm
      let g : ℕ → ℝ := fun r ↦
        3 * (((2 : ℝ)⁻¹) ^ r + (1 / 2 : ℝ) * (r : ℝ) * ((2 : ℝ)⁻¹) ^ r)
      -- Reindex Ssmall injectively into Finset.range (jMax + 1) via j ↦ jMax - j.1.
      have hsum_reindex :
          (∑ j ∈ Ssmall, g (jMax - j.1)) ≤ ∑ r ∈ Finset.range (jMax + 1), g r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (s := Ssmall.image (fun j ↦ jMax - j.1))
          (t := Finset.range (jMax + 1)) ?_ ?_ |>.trans' ?_
        · intro r hr
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le jMax j.1))
        · intro r _ _
          dsimp only [g]
          positivity
        · rw [Finset.sum_image]
          intro a ha b hb hab
          have ha_le : a.1 ≤ jMax := Finset.le_max' SsmallNat a.1
            (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          have hb_le : b.1 ≤ jMax := Finset.le_max' SsmallNat b.1
            (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
          dsimp only at hab
          exact Subtype.ext (by omega)
      have hsum_range : ∑ r ∈ Finset.range (jMax + 1), g r ≤ 9 := by
        have hrewrite :
            ∑ r ∈ Finset.range (jMax + 1), g r =
              3 * (∑ r ∈ Finset.range (jMax + 1), ((2 : ℝ)⁻¹) ^ r) +
                (3 / 2 : ℝ) * (∑ r ∈ Finset.range (jMax + 1), (r : ℝ) * ((2 : ℝ)⁻¹) ^ r) := by
          simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [hrewrite]
        linarith [sum_inv_two_pow_le (jMax + 1), sum_mul_inv_two_pow_le (jMax + 1)]
      exact hsum1.trans (hsum_reindex.trans hsum_range)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  -- Range 2: Middle scales (1/2 < x_j < 2) have at most 2 indices, each ≤ 1 bit.
  have hmid_le : ∑ j ∈ Smid, entropy (B j) ≤ 2 := by
    by_cases hne : Smid.Nonempty
    · let SmidNat := Smid.image Subtype.val
      have hneNat : SmidNat.Nonempty := hne.image Subtype.val
      let jMin := SmidNat.min' hneNat
      have hjMin_mem : jMin ∈ SmidNat := Finset.min'_mem SmidNat hneNat
      obtain ⟨jMinSub, hjMinSub_mem, hjMin_eq⟩ := Finset.mem_image.mp hjMin_mem
      have hxMin_gt : 1 / 2 < x jMin := by
        rw [← hjMin_eq]
        exact (Finset.mem_filter.mp hjMinSub_mem).2.1
      have hsub_two : SmidNat ⊆ {jMin, jMin + 1} := by
        intro a ha
        obtain ⟨aSub, haSub_mem, rfl⟩ := Finset.mem_image.mp ha
        have ha_ge : jMin ≤ aSub.1 := Finset.min'_le SmidNat aSub.1 ha
        have hx_lt : x aSub.1 < 2 := (Finset.mem_filter.mp haSub_mem).2.2
        have hdiff_lt : aSub.1 - jMin < 2 := by
          by_contra hge2
          push Not at hge2
          have hpow := hx_pow jMin (aSub.1 - jMin)
          rw [Nat.add_sub_of_le ha_ge] at hpow
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (aSub.1 - jMin) := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (aSub.1 - jMin) :=
                pow_le_pow_right₀ (by norm_num) hge2
          nlinarith
        have hcases : aSub.1 = jMin ∨ aSub.1 = jMin + 1 := by omega
        simpa [Finset.mem_insert, Finset.mem_singleton] using hcases
      have hcard_mid : Smid.card ≤ 2 := by
        have h1 : Smid.card = SmidNat.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]
        rw [h1]
        exact (Finset.card_le_card hsub_two).trans (by simp)
      have heach : ∀ j ∈ Smid, entropy (B j) ≤ 1 := by
        intro j _
        simpa using entropy_le_log_card (B j)
      calc ∑ j ∈ Smid, entropy (B j)
          ≤ ∑ _j ∈ Smid, (1 : ℝ) := Finset.sum_le_sum heach
        _ = (Smid.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hcard_mid
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  -- Range 3: Large scales (x_j ≥ 2) contribute at most 10 bits.
  have hlarge_le : ∑ j ∈ Slarge, entropy (B j) ≤ 10 := by
    by_cases hne : Slarge.Nonempty
    · let SlargeNat := Slarge.image Subtype.val
      have hneNat : SlargeNat.Nonempty := hne.image Subtype.val
      let jMin := SlargeNat.min' hneNat
      let jMax := SlargeNat.max' hneNat
      have hjMin_mem : jMin ∈ SlargeNat := Finset.min'_mem SlargeNat hneNat
      obtain ⟨jMinSub, hjMinSub_mem, hjMin_eq⟩ := Finset.mem_image.mp hjMin_mem
      have hxMin_ge : 2 ≤ x jMin := by
        rw [← hjMin_eq]
        exact (Finset.mem_filter.mp hjMinSub_mem).2
      have hterm : ∀ j ∈ Slarge, entropy (B j) ≤ 5 * ((2 : ℝ)⁻¹) ^ (j.1 - jMin) := by
        intro j hj
        have hxj_ge : 2 ≤ x j.1 := (Finset.mem_filter.mp hj).2
        have hj_ge_min : jMin ≤ j.1 := Finset.min'_le SlargeNat j.1
          (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have hdn : scaleDefectiveCount ℓ j.1 ≤ n :=
          scaleDefectiveCount_le hℓ hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))
        have hr_le : (B j false).toReal ≤ Real.exp (-x j.1) :=
          prob_testResult_false_le_exp hn_pos hdn Q
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_half : Real.exp (-x j.1) ≤ 1 / 2 := by
          have h1 : Real.exp (-x j.1) ≤ Real.exp (-2) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp (-2 : ℝ) = ((Real.exp 1) ^ (2 : ℕ))⁻¹ := by
            rw [Real.exp_neg, ← Real.exp_nat_mul]
            norm_num
          rw [h2] at h1
          have h4 : (4 : ℝ) ≤ (Real.exp 1) ^ (2 : ℕ) := by nlinarith
          have hinv : ((Real.exp 1) ^ (2 : ℕ))⁻¹ ≤ 1 / 4 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hH1 : entropy (B j) ≤
            3 * Real.exp (-x j.1) * Real.logb 2 (1 / Real.exp (-x j.1)) :=
          (entropy_bool_le_binEntropyBits_of_false_le (B j) hr_le hexp_half).trans
            (binEntropyBits_le_three_mul_logb (Real.exp_pos _) hexp_half)
        have hlog_exp : Real.logb 2 (1 / Real.exp (-x j.1)) = x j.1 / Real.log 2 := by
          rw [one_div, ← Real.exp_neg, neg_neg, Real.logb, Real.log_exp]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h3_div_log2 : (3 : ℝ) / Real.log 2 ≤ 5 := by
          rw [div_le_iff₀ hlog2_pos]
          linarith [Real.log_two_gt_d9]
        have hH2 : entropy (B j) ≤ 5 * (x j.1 * Real.exp (-x j.1)) := by
          rw [hlog_exp] at hH1
          have hrew : 3 * Real.exp (-x j.1) * (x j.1 / Real.log 2) =
              (3 / Real.log 2) * (x j.1 * Real.exp (-x j.1)) := by ring
          rw [hrew] at hH1
          have hnn : 0 ≤ x j.1 * Real.exp (-x j.1) := by positivity
          exact hH1.trans (mul_le_mul_of_nonneg_right h3_div_log2 hnn)
        set r := j.1 - jMin
        have hxj_eq : x j.1 = x jMin * (2 : ℝ) ^ r := by
          have hpow := hx_pow jMin r
          rwa [Nat.add_sub_of_le hj_ge_min] at hpow
        have hxj_ge_2r : 2 * ((r : ℝ) + 1) ≤ x j.1 := by
          have hr_pow : ((r : ℝ) + 1) ≤ (2 : ℝ) ^ r := by
            exact_mod_cast nat_add_one_le_two_pow r
          rw [hxj_eq]
          nlinarith
        have hx_le_2exp : x j.1 ≤ 2 * Real.exp (x j.1 / 2) := by
          have h := Real.add_one_le_exp (x j.1 / 2)
          linarith
        have hxe_le : x j.1 * Real.exp (-x j.1) ≤ ((2 : ℝ)⁻¹) ^ r := by
          have hsplit_exp :
              Real.exp (-x j.1) = Real.exp (-(x j.1 / 2)) * Real.exp (-(x j.1 / 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hcancel : Real.exp (x j.1 / 2) * Real.exp (-(x j.1 / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : x j.1 * Real.exp (-x j.1) ≤ 2 * Real.exp (-(x j.1 / 2)) := by
            rw [hsplit_exp]
            calc x j.1 * (Real.exp (-(x j.1 / 2)) * Real.exp (-(x j.1 / 2)))
                ≤ (2 * Real.exp (x j.1 / 2)) *
                    (Real.exp (-(x j.1 / 2)) * Real.exp (-(x j.1 / 2))) :=
                  mul_le_mul_of_nonneg_right hx_le_2exp (by positivity)
              _ = 2 * (Real.exp (x j.1 / 2) * Real.exp (-(x j.1 / 2))) *
                    Real.exp (-(x j.1 / 2)) := by ring
              _ = 2 * Real.exp (-(x j.1 / 2)) := by rw [hcancel, mul_one]
          have h2 : Real.exp (-(x j.1 / 2)) ≤ Real.exp (-((r + 1 : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            push_cast
            linarith
          have h3 : Real.exp (-((r + 1 : ℕ) : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ (r + 1) := by
            rw [Real.exp_neg, ← mul_one ((r + 1 : ℕ) : ℝ), Real.exp_nat_mul, ← inv_pow]
            exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h2e) (r + 1)
          have h4 : 2 * ((2 : ℝ)⁻¹) ^ (r + 1) = ((2 : ℝ)⁻¹) ^ r := by
            rw [pow_succ]; ring
          linarith
        linarith
      have hsum1 : ∑ j ∈ Slarge, entropy (B j) ≤
          ∑ j ∈ Slarge, 5 * ((2 : ℝ)⁻¹) ^ (j.1 - jMin) :=
        Finset.sum_le_sum hterm
      have hsum_reindex :
          (∑ j ∈ Slarge, 5 * ((2 : ℝ)⁻¹) ^ (j.1 - jMin)) ≤
            ∑ r ∈ Finset.range (jMax - jMin + 1), 5 * ((2 : ℝ)⁻¹) ^ r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (s := Slarge.image (fun j ↦ j.1 - jMin))
          (t := Finset.range (jMax - jMin + 1)) ?_ ?_ |>.trans' ?_
        · intro r hr
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
          have hj_le : j.1 ≤ jMax := Finset.le_max' SlargeNat j.1
            (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right hj_le jMin))
        · intro r _ _; positivity
        · rw [Finset.sum_image]
          intro a ha b hb hab
          have ha_ge : jMin ≤ a.1 := Finset.min'_le SlargeNat a.1
            (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
          have hb_ge : jMin ≤ b.1 := Finset.min'_le SlargeNat b.1
            (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
          dsimp only at hab
          exact Subtype.ext (by omega)
      have hsum_range : ∑ r ∈ Finset.range (jMax - jMin + 1), 5 * ((2 : ℝ)⁻¹) ^ r ≤ 10 := by
        rw [← Finset.mul_sum]
        linarith [sum_inv_two_pow_le (jMax - jMin + 1)]
      exact hsum1.trans (hsum_reindex.trans hsum_range)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      norm_num
  linarith

end Papers.arxiv_2608_11858
