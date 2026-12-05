module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Multiset.Range
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.Defs

import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block System, Interval Disjointness, Parameter Hierarchy, and Modular Shifts

This module formalizes the combinatorial block numbers, real and discrete block intervals,
fixed parameter hierarchy, and modular residue shift sets for Shi-Qiang Chen's construction of
strongly minimal asymptotic bases of order `h` in `arXiv:2609.38865` under standard Lean axioms:

1. **Block numbers and `h`-fold sum rigidity**: constructs `geomSumB`, `scaleM`, `blockH`,
   `blockO`, `blockC`, `blockZ`, and `blockSet`, proving strict ordering, distinctness of
   `blockO`, and uniqueness of `h`-term representations of `blockZ` from `{0} ∪ blockSet`.
2. **Real and discrete block intervals**: defines `blockOmega`, `blockAlpha`, `blockRealInterval`,
   `blockIntInterval`, `windowJ`, and `windowK`, proving interval disjointness and sum rigidity.
3. **Fixed parameter hierarchy**: defines `paramTau`, `paramEps`, `paramMu`, `paramW`,
   `paramDelta`, `paramLambda`, `paramU`, `paramV`, `paramW0`, `paramD0`, `paramCE`, `paramCJ`,
   `paramCg`, and `FixedParamBounds`, deriving margin positivity, interval inclusions, uniform
   residue-avoidance margins, and explicit existence for every `h ≥ 2`.
4. **Modular shift sets modulo `q`**: defines `shiftBase`, `resR`, `resT`, `resRq`, `stepMq`, and
   `resBq`, proving `resRq` memberships, `0 ∉ resBq`, full coverage `h • resBq = ZMod q`, and
   modulo-`q` separation from `t` for mixed sums of `1 ≤ s ≤ h - 1` terms from `resBq` and `h - s`
   terms from `resRq`.

## Main declarations

- `Papers.arxiv_2609_38865.geomSumB`, `scaleM`, `blockH`, `blockO`, `blockC`, `blockZ`,
  `blockSet`, `mem_blockSet`, `blockC_add_sum_blockO`, `lem31`, `blockZ_pos`,
  `le_blockH_of_mem_blockSet`, `sum_fin_eq_add_sum_of_compl_singleton`, `lem31_coord_cases`,
  `lem31_sum_cases`.
- `Papers.arxiv_2609_38865.blockOmega`, `blockAlpha`, `paramTau`, `paramEps`,
  `blockRealInterval`, `blockIntInterval`, `mem_blockIntInterval`, `windowJ`, `windowK`,
  `windowK_subset_windowJ`, `lem32`, `lem32_int`.
- `Papers.arxiv_2609_38865.paramMu`, `paramW`, `paramDelta`, `paramLambda`, `paramU`, `paramV`,
  `paramW0`, `paramD0`, `paramCE`, `paramCJ`, `paramCg`, `eta_rpow_bounds_eq`, `FixedParamBounds`,
  `FixedParamBounds.derived_bounds`, `blockIntInterval_subset_delta_one`,
  `FixedParamBounds.lem28_margins`, `exists_fixedParamBounds`.
- `Papers.arxiv_2609_38865.shiftBase`, `resR`, `resT`, `resRq`, `stepMq`, `resBq`,
  `card_resBq_le`, `FixedParamBounds.ten_mul_sq_shiftBase_lt_q0`, `lem33_target_modEq`,
  `lem33_pair_subset_resRq`, `lem33_orderTwo_subset_resRq`, `lem33_stepMq_bounds`,
  `lem33_nsmul_resBq_eq_image`, `lem33_mem_nsmul_resBq`, `lem33_nsmul_resBq_eq_univ`,
  `lem33_deviation`, `lem33_sum_not_modEq`, `lem33`.

## Source correspondence

Corresponds to `Chen20260930.tex`, Section 3 (lines 1448–1920):

- , ,  (lines 1450–1607): `geomSumB`, `geomSumB_def`,
  `geomSumB_pos`, `pow_le_geomSumB`, `scaleM`, `scaleM_def`, `blockH`, `blockH_def`, `blockO`,
  `blockO_def`, `blockC`, `blockC_def`, `blockZ`, `blockZ_def`, `blockZ_pos`, `blockSet`,
  `blockSet_def`, `mem_blockSet`, `blockC_add_sum_blockO`, `lem31`, `le_blockH_of_mem_blockSet`,
  `sum_fin_eq_add_sum_of_compl_singleton`, `lem31_coord_cases`, `lem31_sum_cases`.
- –,  (lines 1609–1700, 1941, 1961): `blockOmega`,
  `blockOmega_def`, `blockOmega_eq`, `blockOmega_pos`, `blockAlpha`, `blockAlpha_def`,
  `blockAlpha_pos`, `blockAlpha_mul_blockZ`, `blockAlpha_mul_blockH`,
  `blockAlpha_blockC_add_sum_blockO`, `paramTau`, `paramTau_def`, `paramEps`, `paramEps_def`,
  `blockRealInterval`, `blockRealInterval_def`, `mem_blockRealInterval`, `blockIntInterval`,
  `blockIntInterval_def`, `mem_blockIntInterval`, `windowJ`, `windowJ_def`, `mem_windowJ`,
  `windowK`, `windowK_def`, `mem_windowK`, `windowK_subset_windowJ`, `lem32`, `lem32_int`.
- – (lines 1702–1782): `paramMu`, `paramMu_def`, `paramW`,
  `paramW_def`, `paramDelta`, `paramDelta_def`, `paramLambda`, `paramLambda_def`, `paramU`,
  `paramU_def`, `paramV`, `paramV_def`, `paramW0`, `paramW0_def`, `paramD0`, `paramD0_def`,
  `paramCE`, `paramCE_def`, `paramCJ`, `paramCJ_def`, `paramCg`, `paramCg_def`,
  `eta_rpow_bounds_eq`, `FixedParamBounds`, `fixedParamBounds_def`, `fixedParamBounds_iff`,
  `FixedParamBounds.derived_bounds`, `blockIntInterval_subset_delta_one`,
  `FixedParamBounds.blockIntInterval_subset_delta_one`, `FixedParamBounds.lem28_margins`,
  `exists_fixedParamBounds`.
- –,  (lines 1802–1919): `shiftBase`, `shiftBase_def`,
  `resR`, `resR_def`, `resT`, `resT_def`, `resT_eq`, `resRq`, `resRq_def`, `mem_resRq`, `stepMq`,
  `stepMq_def`, `resBq`, `resBq_def`, `mem_resBq`, `card_resBq_le`,
  `FixedParamBounds.ten_mul_sq_shiftBase_lt_q0`, `lem33_target_modEq`, `lem33_pair_subset_resRq`,
  `lem33_orderTwo_subset_resRq`, `lem33_stepMq_bounds`, `lem33_nsmul_resBq_eq_image`,
  `lem33_mem_nsmul_resBq`, `lem33_nsmul_resBq_eq_univ`, `lem33_deviation`, `lem33_sum_not_modEq`,
  `lem33`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Block Numbers and Sum Representation Rigidity -/

/-- Geometric sum `S_b = ∑_{0 ≤ i < h - 1} b^i` used to define the base-`b` block system. -/
def geomSumB (h b : ℕ) : ℕ := ∑ i ∈ Finset.range (h - 1), b ^ i

/-- Definitional unfolding of `geomSumB`. -/
theorem geomSumB_def (h b : ℕ) : geomSumB h b = ∑ i ∈ Finset.range (h - 1), b ^ i := by rfl

/-- Each power `b ^ i` with `i < h - 1` is bounded above by `geomSumB h b`. -/
theorem pow_le_geomSumB {h b i : ℕ} (hi : i < h - 1) : b ^ i ≤ geomSumB h b :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)

/-- For `h ≥ 2`, the geometric sum `geomSumB h b` is strictly positive. -/
theorem geomSumB_pos {h b : ℕ} (hh : 2 ≤ h) : 0 < geomSumB h b :=
  Nat.lt_of_lt_of_le (by simp) (pow_le_geomSumB (h := h) (b := b) (i := 0) (by omega))

/-- Large block scale `M_b = 10 * h * geomSumB h b`. -/
def scaleM (h b : ℕ) : ℕ := 10 * h * geomSumB h b

/-- Definitional unfolding of `scaleM`. -/
theorem scaleM_def (h b : ℕ) : scaleM h b = 10 * h * geomSumB h b := by rfl

/-- Upper block weight `H = h * scaleM h b`. -/
def blockH (h b : ℕ) : ℕ := h * scaleM h b

/-- Definitional unfolding of `blockH`. -/
theorem blockH_def (h b : ℕ) : blockH h b = h * scaleM h b := by rfl

/-- Indexed intermediate block weight `O_i = (h - 1) * scaleM h b + b ^ i`. -/
def blockO (h b i : ℕ) : ℕ := (h - 1) * scaleM h b + b ^ i

/-- Definitional unfolding of `blockO`. -/
theorem blockO_def (h b i : ℕ) : blockO h b i = (h - 1) * scaleM h b + b ^ i := by rfl

/-- Compensating lower block weight `C = (h - 1) * scaleM h b - geomSumB h b`. -/
def blockC (h b : ℕ) : ℕ := (h - 1) * scaleM h b - geomSumB h b

/-- Definitional unfolding of `blockC`. -/
theorem blockC_def (h b : ℕ) : blockC h b = (h - 1) * scaleM h b - geomSumB h b := by rfl

/-- Target `h`-fold block sum `Z = h * (h - 1) * scaleM h b`. -/
def blockZ (h b : ℕ) : ℕ := h * (h - 1) * scaleM h b

/-- Definitional unfolding of `blockZ`. -/
theorem blockZ_def (h b : ℕ) : blockZ h b = h * (h - 1) * scaleM h b := by rfl

/-- Finite set `{H, C, O_0, ..., O_{h - 2}}` of positive block weights. -/
def blockSet (h b : ℕ) : Finset ℕ :=
  insert (blockH h b) (insert (blockC h b) ((Finset.range (h - 1)).image (blockO h b)))

/-- Definitional unfolding of `blockSet`. -/
theorem blockSet_def (h b : ℕ) : blockSet h b =
    insert (blockH h b) (insert (blockC h b) ((Finset.range (h - 1)).image (blockO h b))) := by rfl

/-- Membership characterization for `blockSet`. -/
@[simp, grind =] theorem mem_blockSet {h b d : ℕ} :
    d ∈ blockSet h b ↔ d = blockH h b ∨ d = blockC h b ∨ ∃ i < h - 1, blockO h b i = d := by
  simp [blockSet]

private lemma multiset_eq_sum_replicate_count {m : Multiset ℕ} {U : Finset ℕ}
    (hm : ∀ a ∈ m, a ∈ U) : m = ∑ u ∈ U, Multiset.replicate (Multiset.count u m) u := by
  ext a; rw [Multiset.count_sum']
  rw [Finset.sum_congr rfl fun u _ ↦ by rw [Multiset.count_replicate, eq_comm], Finset.sum_ite_eq']
  split_ifs with haU
  · rfl
  · exact Multiset.count_eq_zero_of_notMem fun ham ↦ haU (hm a ham)

private lemma eq_zero_of_sum_pow_eq_zero :
    ∀ {p : ℕ} {b : ℤ} {c : ℕ → ℤ},
      (∀ i < p, |c i| < b) → ∑ i ∈ Finset.range p, c i * b ^ i = 0 → ∀ i < p, c i = 0
  | 0, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | m + 1, b, c, hb, hsum, i, hi => by
    have hb_pos : 0 < b := lt_of_le_of_lt (abs_nonneg (c 0)) (hb 0 (Nat.zero_lt_succ m))
    have hsplit : (∑ j ∈ Finset.range m, c (j + 1) * b ^ j) * b + c 0 = 0 := by
      have hrw := Finset.sum_range_succ' (fun j ↦ c j * b ^ j) m
      have hfac : ∑ j ∈ Finset.range m, c (j + 1) * b ^ (j + 1) =
          (∑ j ∈ Finset.range m, c (j + 1) * b ^ j) * b := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rwa [hrw, hfac, pow_zero, mul_one] at hsum
    have hc0 : c 0 = 0 := by
      let q : ℤ := -(∑ j ∈ Finset.range m, c (j + 1) * b ^ j)
      have hcq : c 0 = q * b := by dsimp [q]; linarith
      have h1 : |c 0| < b := hb 0 (Nat.zero_lt_succ m)
      rw [hcq, abs_mul, abs_of_pos hb_pos] at h1
      have hlt1 : |q| < 1 := lt_of_mul_lt_mul_right (by linarith : |q| * b < 1 * b) hb_pos.le
      have hq_nn : 0 ≤ |q| := abs_nonneg q
      have hq0 : q = 0 := abs_eq_zero.mp (by omega)
      rw [hcq, hq0, zero_mul]
    rw [hc0, add_zero] at hsplit
    rcases i with _ | j
    · exact hc0
    · exact eq_zero_of_sum_pow_eq_zero (fun k hk ↦ hb (k + 1) (Nat.succ_lt_succ hk))
        ((mul_eq_zero.mp hsplit).resolve_right hb_pos.ne') j (Nat.lt_of_succ_lt_succ hi)

/-- The sum of `blockC h b` and all `blockO h b i` for `0 ≤ i < h - 1` equals `blockZ h b`. -/
theorem blockC_add_sum_blockO {h b : ℕ} (hh : 2 ≤ h) :
    blockC h b + ∑ i ∈ Finset.range (h - 1), blockO h b i = blockZ h b := by
  have hS_le : geomSumB h b ≤ (h - 1) * scaleM h b := by
    rw [scaleM_def]; simpa only [one_mul, mul_assoc] using Nat.mul_le_mul_right (geomSumB h b)
      (Nat.mul_le_mul (by omega : 1 ≤ h - 1) (by omega : 1 ≤ 10 * h))
  have hsumO : ∑ i ∈ Finset.range (h - 1), blockO h b i =
      (h - 1) * ((h - 1) * scaleM h b) + geomSumB h b := by
    simp only [blockO_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, geomSumB_def]
  rw [blockC_def, hsumO, blockZ_def]
  calc (h - 1) * scaleM h b - geomSumB h b + ((h - 1) * ((h - 1) * scaleM h b) + geomSumB h b)
      = ((h - 1) * scaleM h b - geomSumB h b + geomSumB h b) +
          (h - 1) * ((h - 1) * scaleM h b) := by ring
    _ = (h - 1 + 1) * (h - 1) * scaleM h b := by rw [Nat.sub_add_cancel hS_le]; ring
    _ = h * (h - 1) * scaleM h b := by rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]

private lemma finset_sum_singleton_multiset (f : ℕ → ℕ) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, ({f i} : Multiset ℕ) = (Multiset.range k).map f
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, finset_sum_singleton_multiset f k, Multiset.range_succ,
      Multiset.map_cons, add_comm, Multiset.singleton_add]

/-- Ordering, injectivity, and `h`-fold sum-representation rigidity for the block weights:
`0 < C < O_i < H`, `O_i ≠ O_j` for distinct `i, j < h - 1`, and an `h`-tuple from
`{0} ∪ blockSet h b` sums to `Z` if and only if its multiset is either `{0, H, ..., H}` or
`{C, O_0, ..., O_{h - 2}}`. -/
theorem lem31 {h b : ℕ} (hh : 2 ≤ h) (hb : 4 * h < b) :
    (0 < blockC h b ∧ (∀ i < h - 1, blockC h b < blockO h b i ∧ blockO h b i < blockH h b) ∧
      (∀ i < h - 1, ∀ j < h - 1, i ≠ j → blockO h b i ≠ blockO h b j)) ∧
    (∀ d : Fin h → ℕ, (∀ ν : Fin h, d ν ∈ insert 0 (blockSet h b)) →
      (∑ ν : Fin h, d ν = blockZ h b ↔
        (List.ofFn d : Multiset ℕ) = (0 ::ₘ Multiset.replicate (h - 1) (blockH h b)) ∨
          (List.ofFn d : Multiset ℕ) =
            (blockC h b ::ₘ (Multiset.range (h - 1)).map (blockO h b)))) := by
  let S := geomSumB h b
  let M := scaleM h b
  have hS_pos : 0 < S := geomSumB_pos hh
  have hS_lt_M : S < M := by
    dsimp [M]; rw [scaleM_def]
    simpa only [one_mul, mul_assoc] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < 10 * h) hS_pos
  have hS_lt_pM : S < (h - 1) * M :=
    lt_of_lt_of_le ((one_mul M).symm ▸ hS_lt_M) (Nat.mul_le_mul_right M (by omega : 1 ≤ h - 1))
  have hC_pos : 0 < blockC h b := by rw [blockC_def]; exact Nat.sub_pos_of_lt hS_lt_pM
  have hO_bounds : ∀ i < h - 1, blockC h b < blockO h b i ∧ blockO h b i < blockH h b := by
    intro i hi
    have hbi_pos : 0 < b ^ i := Nat.pow_pos (by omega)
    have hbi_le_S : b ^ i ≤ S := pow_le_geomSumB hi
    refine ⟨by rw [blockC_def, blockO_def]; change (h - 1) * M - S < (h - 1) * M + b ^ i; omega, ?_⟩
    rw [blockO_def, blockH_def]
    calc (h - 1) * M + b ^ i ≤ (h - 1) * M + S := Nat.add_le_add_left hbi_le_S _
      _ < (h - 1) * M + M := Nat.add_lt_add_left hS_lt_M _
      _ = (h - 1 + 1) * M := by ring
      _ = h * M := by rw [Nat.sub_add_cancel (by omega)]
  have hO_inj : ∀ i < h - 1, ∀ j < h - 1, i ≠ j → blockO h b i ≠ blockO h b j := by
    intro i _ j _ hij heq; rw [blockO_def, blockO_def] at heq
    exact hij (Nat.pow_right_injective (by omega : 2 ≤ b) (Nat.add_left_cancel heq))
  refine ⟨⟨hC_pos, hO_bounds, hO_inj⟩, fun d hd ↦ ⟨fun hsum ↦ ?_, fun hcases ↦ ?_⟩⟩
  · let m : Multiset ℕ := (List.ofFn d : Multiset ℕ)
    let Oset : Finset ℕ := (Finset.range (h - 1)).image (blockO h b)
    let U : Finset ℕ := insert 0 (blockSet h b)
    have hm_mem : ∀ a ∈ m, a ∈ U := fun a ha ↦ by
      obtain ⟨ν, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha); exact hd ν
    have h0_not_bs : 0 ∉ blockSet h b := by
      rw [mem_blockSet]; rintro (h0H | h0C | ⟨i, hi, h0O⟩)
      · have := (hO_bounds 0 (by omega)).2; omega
      · omega
      · have := (hO_bounds i hi).1; omega
    have hH_not_CO : blockH h b ∉ insert (blockC h b) Oset := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, Oset]
      rintro (hHC | ⟨i, hi, hOH⟩)
      · have := hO_bounds 0 (by omega); omega
      · have := (hO_bounds i hi).2; omega
    have hC_not_O : blockC h b ∉ Oset := by
      simp only [Finset.mem_image, Finset.mem_range, Oset]
      rintro ⟨i, hi, hOC⟩; have := (hO_bounds i hi).1; omega
    have hO_injOn : Set.InjOn (blockO h b) (Finset.range (h - 1) : Set ℕ) := by
      intro i hi j hj hij; by_contra hne
      exact hO_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hne hij
    have hm_decomp : m = Multiset.replicate (Multiset.count 0 m) 0 +
        (Multiset.replicate (Multiset.count (blockH h b) m) (blockH h b) +
          (Multiset.replicate (Multiset.count (blockC h b) m) (blockC h b) +
            ∑ i ∈ Finset.range (h - 1),
              Multiset.replicate (Multiset.count (blockO h b i) m) (blockO h b i))) := by
      have h1 := multiset_eq_sum_replicate_count hm_mem; dsimp only [U] at h1
      rwa [Finset.sum_insert h0_not_bs, blockSet_def, Finset.sum_insert hH_not_CO,
        Finset.sum_insert hC_not_O, Finset.sum_image hO_injOn] at h1
    let x0 := Multiset.count 0 m
    let x := Multiset.count (blockH h b) m
    let z := Multiset.count (blockC h b) m
    let n : ℕ → ℕ := fun i ↦ Multiset.count (blockO h b i) m
    let y : ℕ := z + ∑ i ∈ Finset.range (h - 1), n i
    have hm_card : h = x0 + x + y := by
      have hc := congrArg Multiset.card hm_decomp
      have hmlen : m.card = h := by simp [m]
      rw [hmlen, Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_replicate,
        Multiset.card_replicate, Multiset.card_replicate, Multiset.card_sum] at hc
      have hnsum : (Finset.range (h - 1)).sum
          (fun i ↦ (Multiset.replicate (n i) (blockO h b i)).card) =
          ∑ i ∈ Finset.range (h - 1), n i :=
        Finset.sum_congr rfl fun i _ ↦ Multiset.card_replicate _ _
      change h = x0 + (x + (z + (Finset.range (h - 1)).sum
        (fun i ↦ (Multiset.replicate (n i) (blockO h b i)).card))) at hc
      rw [hnsum] at hc; dsimp [y]; omega
    have hm_sum : blockZ h b =
        x * blockH h b + z * blockC h b + ∑ i ∈ Finset.range (h - 1), n i * blockO h b i := by
      have hs := congrArg Multiset.sum hm_decomp
      have hmsum : m.sum = blockZ h b := by simpa [m, List.sum_ofFn] using hsum
      rw [hmsum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
        Multiset.sum_replicate, Multiset.sum_replicate, Multiset.sum_sum] at hs
      have hnsum : (Finset.range (h - 1)).sum
          (fun i ↦ (Multiset.replicate (n i) (blockO h b i)).sum) =
          ∑ i ∈ Finset.range (h - 1), n i * blockO h b i :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      simp only [smul_eq_mul, mul_zero, zero_add] at hs
      change blockZ h b = x * blockH h b +
        (z * blockC h b + (Finset.range (h - 1)).sum
          (fun i ↦ (Multiset.replicate (n i) (blockO h b i)).sum)) at hs
      rwa [hnsum, ← add_assoc] at hs
    have hint_eq :
        (((h : ℤ) * (x : ℤ) + ((h - 1 : ℕ) : ℤ) * (y : ℤ) - (h : ℤ) * ((h - 1 : ℕ) : ℤ)) *
          (M : ℤ)) + ∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i = 0 := by
      have hz_cast : (blockZ h b : ℤ) =
          (x : ℤ) * (blockH h b : ℤ) + (z : ℤ) * (blockC h b : ℤ) +
            ∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (blockO h b i : ℤ) := by exact_mod_cast hm_sum
      have hC_cast : (blockC h b : ℤ) = ((h - 1 : ℕ) : ℤ) * (M : ℤ) - (S : ℤ) := by
        rw [blockC_def, Nat.cast_sub hS_lt_pM.le, Nat.cast_mul]
      have hH_cast : (blockH h b : ℤ) = (h : ℤ) * (M : ℤ) := by rw [blockH_def, Nat.cast_mul]
      have hZ_cast : (blockZ h b : ℤ) = (h : ℤ) * ((h - 1 : ℕ) : ℤ) * (M : ℤ) := by
        rw [blockZ_def, Nat.cast_mul, Nat.cast_mul]
      have hO_cast : ∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (blockO h b i : ℤ) =
          (∑ i ∈ Finset.range (h - 1), (n i : ℤ)) * (((h - 1 : ℕ) : ℤ) * (M : ℤ)) +
            ∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (b : ℤ) ^ i := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [blockO_def]; push_cast; ring
      have hzS : (z : ℤ) * (S : ℤ) = ∑ i ∈ Finset.range (h - 1), (z : ℤ) * (b : ℤ) ^ i := by
        dsimp [S]; rw [geomSumB_def]; push_cast; rw [Finset.mul_sum]
      have hy_cast : (y : ℤ) = (z : ℤ) + ∑ i ∈ Finset.range (h - 1), (n i : ℤ) := by
        dsimp [y]; push_cast; rfl
      have hsub_sum : ∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i =
          (∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (b : ℤ) ^ i) - (z : ℤ) * (S : ℤ) := by
        rw [hzS, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hZ_cast, hH_cast, hC_cast, hO_cast] at hz_cast
      rw [hy_cast, hsub_sum]
      have hid1 :
          (((h : ℤ) * (x : ℤ) +
            ((h - 1 : ℕ) : ℤ) * ((z : ℤ) + ∑ i ∈ Finset.range (h - 1), (n i : ℤ)) -
            (h : ℤ) * ((h - 1 : ℕ) : ℤ)) * (M : ℤ)) +
            ((∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (b : ℤ) ^ i) - (z : ℤ) * (S : ℤ)) =
          ((x : ℤ) * ((h : ℤ) * (M : ℤ)) + (z : ℤ) * (((h - 1 : ℕ) : ℤ) * (M : ℤ) - (S : ℤ)) +
            ((∑ i ∈ Finset.range (h - 1), (n i : ℤ)) * (((h - 1 : ℕ) : ℤ) * (M : ℤ)) +
              ∑ i ∈ Finset.range (h - 1), (n i : ℤ) * (b : ℤ) ^ i)) -
            (h : ℤ) * ((h - 1 : ℕ) : ℤ) * (M : ℤ) := by ring
      rw [hid1, ← hz_cast, sub_self]
    have hdiff_le : ∀ i < h - 1, |(n i : ℤ) - (z : ℤ)| ≤ (h : ℤ) := fun i hi ↦ by
      have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)
      rw [abs_le]; constructor <;> omega
    have hrem_abs :
        |∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i| ≤ (h : ℤ) * (S : ℤ) := by
      calc |∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i|
          ≤ ∑ i ∈ Finset.range (h - 1), |(n i : ℤ) - (z : ℤ)| * (b : ℤ) ^ i :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (b : ℤ) ^ i)])
        _ ≤ ∑ i ∈ Finset.range (h - 1), (h : ℤ) * (b : ℤ) ^ i :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
              (hdiff_le i (Finset.mem_range.mp hi)) (by positivity)
        _ = (h : ℤ) * (S : ℤ) := by dsimp [S]; rw [geomSumB_def]; push_cast; rw [Finset.mul_sum]
    let K : ℤ := (h : ℤ) * (x : ℤ) + ((h - 1 : ℕ) : ℤ) * (y : ℤ) - (h : ℤ) * ((h - 1 : ℕ) : ℤ)
    have hK_zero : K = 0 := by
      have heqK : K * (M : ℤ) =
          -(∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i) := by linarith
      have hKM : |K * (M : ℤ)| ≤ (h : ℤ) * (S : ℤ) := by rwa [heqK, abs_neg]
      have hM_eq : (M : ℤ) = 10 * (h : ℤ) * (S : ℤ) := by
        dsimp [M, S]; rw [scaleM_def]; push_cast; ring
      have hM_pos : (0 : ℤ) < (M : ℤ) := by
        have hS_posZ : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS_pos
        rw [hM_eq]; exact mul_pos (by omega) hS_posZ
      rw [abs_mul, abs_of_pos hM_pos] at hKM
      have hK1 : |K| < 1 := lt_of_mul_lt_mul_right (by linarith : |K| * (M : ℤ) < 1 * (M : ℤ))
        hM_pos.le
      have := abs_nonneg K; exact abs_eq_zero.mp (by omega)
    have hx_py_nat : h * x + (h - 1) * y = h * (h - 1) := by exact_mod_cast sub_eq_zero.mp hK_zero
    have hx0_cases : (x0 = 1 ∧ x = h - 1 ∧ y = 0) ∨ (x0 = 0 ∧ x = 0 ∧ y = h) := by
      have hrel : h * x0 + y = h := by
        have hcZ : (h : ℤ) * (h : ℤ) = (h : ℤ) * ((x0 : ℤ) + (x : ℤ) + (y : ℤ)) := by
          congr 1; exact_mod_cast hm_card
        have hpZ : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
        have hxyZ := sub_eq_zero.mp hK_zero; rw [hpZ] at hxyZ
        have hid : ((h : ℤ) * (x0 : ℤ) + (y : ℤ)) +
            ((h : ℤ) * (x : ℤ) + ((h : ℤ) - 1) * (y : ℤ)) =
            (h : ℤ) * ((x0 : ℤ) + (x : ℤ) + (y : ℤ)) := by ring
        have hid2 : (h : ℤ) + (h : ℤ) * ((h : ℤ) - 1) = (h : ℤ) * (h : ℤ) := by ring
        exact_mod_cast (by linarith : (h : ℤ) * (x0 : ℤ) + (y : ℤ) = (h : ℤ))
      rcases x0 with _ | _ | k
      · right; have hyh : y = h := by omega
        rw [hyh, mul_comm (h - 1) h] at hx_py_nat
        exact ⟨rfl, (Nat.mul_eq_zero.mp (by omega : h * x = 0)).resolve_left (by omega), hyh⟩
      · left; have hy0 : y = 0 := by omega
        rw [hy0, mul_zero, add_zero] at hx_py_nat
        exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) hx_py_nat, hy0⟩
      · exact False.elim (by have := Nat.mul_le_mul_left h (by omega : 2 ≤ k + 1 + 1); omega)
    rcases hx0_cases with ⟨hx0, hx, hy⟩ | ⟨hx0, hx, hy⟩
    · left; have hz0 : z = 0 := by dsimp [y] at hy; omega
      have hn0 : ∀ i ∈ Finset.range (h - 1), Multiset.replicate (n i) (blockO h b i) = 0 := by
        intro i hi; have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) hi
        have hni0 : n i = 0 := by dsimp [y] at hy; omega
        simp [hni0]
      change m = 0 ::ₘ Multiset.replicate (h - 1) (blockH h b); rw [hm_decomp]
      change Multiset.replicate x0 0 + (Multiset.replicate x (blockH h b) +
        (Multiset.replicate z (blockC h b) +
          ∑ i ∈ Finset.range (h - 1), Multiset.replicate (n i) (blockO h b i))) = _
      rw [hx0, hx, hz0, Finset.sum_eq_zero hn0]; simp
    · right
      have hsum_pow : ∑ i ∈ Finset.range (h - 1), ((n i : ℤ) - (z : ℤ)) * (b : ℤ) ^ i = 0 := by
        change K * (M : ℤ) + _ = 0 at hint_eq; rwa [hK_zero, zero_mul, zero_add] at hint_eq
      have hcz : ∀ i < h - 1, (n i : ℤ) - (z : ℤ) = 0 :=
        eq_zero_of_sum_pow_eq_zero (fun i hi ↦ lt_of_le_of_lt (hdiff_le i hi) (by omega)) hsum_pow
      have hnz : ∀ i ∈ Finset.range (h - 1), n i = z := fun i hi ↦ by
        have := hcz i (Finset.mem_range.mp hi); omega
      have hz1 : z = 1 := by
        have hy_eq : y = h * z := by
          dsimp [y]; rw [Finset.sum_congr rfl hnz, Finset.sum_const, Finset.card_range, smul_eq_mul]
          calc z + (h - 1) * z = (h - 1 + 1) * z := by ring
            _ = h * z := by rw [Nat.sub_add_cancel (by omega)]
        rw [hy] at hy_eq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) (by omega : h * z = h * 1)
      have hn_rep : ∑ i ∈ Finset.range (h - 1), Multiset.replicate (n i) (blockO h b i) =
          (Multiset.range (h - 1)).map (blockO h b) := by
        have h1 : ∑ i ∈ Finset.range (h - 1), Multiset.replicate (n i) (blockO h b i) =
            ∑ i ∈ Finset.range (h - 1), ({blockO h b i} : Multiset ℕ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hnz i hi, hz1]; simp
        rw [h1, finset_sum_singleton_multiset]
      change m = blockC h b ::ₘ (Multiset.range (h - 1)).map (blockO h b); rw [hm_decomp]
      change Multiset.replicate x0 0 + (Multiset.replicate x (blockH h b) +
        (Multiset.replicate z (blockC h b) +
          ∑ i ∈ Finset.range (h - 1), Multiset.replicate (n i) (blockO h b i))) = _
      rw [hx0, hx, hz1, hn_rep]; simp
  · have hmsum : (List.ofFn d : Multiset ℕ).sum = ∑ ν : Fin h, d ν := by simp [List.sum_ofFn]
    rw [← hmsum]; rcases hcases with hm1 | hm2
    · rw [hm1, Multiset.sum_cons, zero_add, Multiset.sum_replicate, smul_eq_mul,
        blockH_def, blockZ_def]; ring
    · rw [hm2, Multiset.sum_cons]; exact blockC_add_sum_blockO hh

/-- For `h ≥ 2`, the target block sum `blockZ h b` is strictly positive. -/
theorem blockZ_pos {h b : ℕ} (hh : 2 ≤ h) : 0 < blockZ h b := by
  rw [blockZ_def, scaleM_def]
  have := geomSumB_pos (b := b) hh; have : 0 < h - 1 := by omega
  positivity

/-- Every `d ∈ blockSet h b` satisfies `0 < d ≤ blockH h b` when `2 ≤ h` and `4 * h < b`. -/
theorem le_blockH_of_mem_blockSet {h b d : ℕ} (hh : 2 ≤ h) (hb : 4 * h < b)
    (hd : d ∈ blockSet h b) : 0 < d ∧ d ≤ blockH h b := by
  obtain ⟨hC_pos, hO_bounds, _⟩ := (lem31 hh hb).1
  have h0_bounds := hO_bounds 0 (by omega)
  rcases mem_blockSet.mp hd with rfl | rfl | ⟨i, hi, rfl⟩
  · exact ⟨by omega, le_rfl⟩
  · exact ⟨hC_pos, by omega⟩
  · have hi_bounds := hO_bounds i hi; exact ⟨by omega, hi_bounds.2.le⟩

private lemma count_ofFn_eq_card_filter :
    ∀ {n : ℕ} (d : Fin n → ℕ) (a : ℕ),
      Multiset.count a (List.ofFn d : Multiset ℕ) = #{ν : Fin n | d ν = a}
  | 0, _, _ => by simp
  | n + 1, d, a => by
    rw [List.ofFn_succ, ← Multiset.cons_coe, Multiset.count_cons,
      count_ofFn_eq_card_filter (fun i ↦ d i.succ) a, Fin.univ_succ, Finset.filter_cons]
    by_cases h0 : d 0 = a
    · simp [h0, Finset.filter_map, add_comm]
    · simp [h0, Ne.symm h0, Finset.filter_map]

/-- Reindexing formula splitting `∑ ν : Fin h, f ν` into `f νC + ∑ i : Fin (h - 1), f (νO i)`
when `νO` injects into `(Fin h) \ {νC}` and covers the complement of `{νC}`. -/
theorem sum_fin_eq_add_sum_of_compl_singleton {M : Type*} [AddCommMonoid M] {h : ℕ}
    {νC : Fin h} {νO : Fin (h - 1) → Fin h} (hnotMem : νC ∉ Set.range νO)
    (hinj : Function.Injective νO) (hcov : ∀ ν : Fin h, ν = νC ∨ ν ∈ Set.range νO)
    (f : Fin h → M) : ∑ ν : Fin h, f ν = f νC + ∑ i : Fin (h - 1), f (νO i) := by
  have huniv : (Finset.univ : Finset (Fin h)) = insert νC (Finset.univ.image νO) := by
    ext ν; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact (hcov ν).imp id fun ⟨i, hi⟩ ↦ ⟨i, hi⟩
  have hnotImg : νC ∉ Finset.univ.image νO := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact fun ⟨i, hi⟩ ↦ hnotMem ⟨i, hi⟩
  rw [huniv, Finset.sum_insert hnotImg, Finset.sum_image fun _ _ _ _ hij ↦ hinj hij]

/-- Coordinate-level reformulation of `lem31`: any `d : Fin h → ℕ` in `{0} ∪ blockSet h b` summing
to `blockZ h b` either vanishes at a single index `ν₀` and equals `blockH h b` elsewhere, or takes
`blockC h b` at some `νC` and bijects `Fin (h - 1)` onto `(Fin h) \ {νC}` via `d (νO i) = O_i`. -/
theorem lem31_coord_cases {h b : ℕ} (hh : 2 ≤ h) (hb : 4 * h < b) {d : Fin h → ℕ}
    (hd : ∀ ν, d ν ∈ insert 0 (blockSet h b)) (hsum : ∑ ν, d ν = blockZ h b) :
    (∃ ν₀ : Fin h, d ν₀ = 0 ∧ ∀ ν : Fin h, ν ≠ ν₀ → d ν = blockH h b) ∨
    (∃ (νC : Fin h) (νO : Fin (h - 1) → Fin h),
      d νC = blockC h b ∧ (∀ i : Fin (h - 1), d (νO i) = blockO h b i.val) ∧
      νC ∉ Set.range νO ∧ Function.Injective νO ∧ ∀ ν : Fin h, ν = νC ∨ ν ∈ Set.range νO) := by
  obtain ⟨⟨_, hO_bounds, hO_inj⟩, hrig⟩ := lem31 hh hb
  rcases (hrig d hd).mp hsum with hm1 | hm2
  · left
    have hH_pos : 0 < blockH h b := (le_blockH_of_mem_blockSet hh hb (by simp [blockSet])).1
    have hcnt : #{ν : Fin h | d ν = 0} = 1 := by
      rw [← count_ofFn_eq_card_filter d 0, hm1, Multiset.count_cons_self, Multiset.count_replicate]
      simp [hH_pos.ne']
    obtain ⟨ν₀, hν₀_set⟩ := Finset.card_eq_one.mp hcnt
    have hmem0 : ν₀ ∈ ({ν : Fin h | d ν = 0} : Finset (Fin h)) := by simp [hν₀_set]
    refine ⟨ν₀, (Finset.mem_filter.mp hmem0).2, fun ν hν ↦ ?_⟩
    have hd_mem : d ν ∈ (0 ::ₘ Multiset.replicate (h - 1) (blockH h b) : Multiset ℕ) :=
      hm1 ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨ν, rfl⟩)
    rcases Multiset.mem_cons.mp hd_mem with hd0 | hdH
    · have hmem : ν ∈ ({u : Fin h | d u = 0} : Finset (Fin h)) := by simp [hd0]
      rw [hν₀_set, Finset.mem_singleton] at hmem; exact absurd hmem hν
    · exact (Multiset.mem_replicate.mp hdH).2
  · right
    have hC_mem : blockC h b ∈ (List.ofFn d : Multiset ℕ) := hm2 ▸ Multiset.mem_cons_self _ _
    obtain ⟨νC, hνC_eq⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hC_mem)
    have hO_exists : ∀ i : Fin (h - 1), ∃ ν : Fin h, d ν = blockO h b i.val := fun i ↦
      List.mem_ofFn.mp (Multiset.mem_coe.mp (hm2 ▸ Multiset.mem_cons_of_mem
        (Multiset.mem_map.mpr ⟨i.val, Multiset.mem_range.mpr i.2, rfl⟩)))
    let νO : Fin (h - 1) → Fin h := fun i ↦ (hO_exists i).choose
    have hνO_spec : ∀ i : Fin (h - 1), d (νO i) = blockO h b i.val :=
      fun i ↦ (hO_exists i).choose_spec
    have hνC_not_range : νC ∉ Set.range νO := fun ⟨i, hi⟩ ↦
      (hO_bounds i.val i.2).1.ne' (by rw [← hνO_spec i, hi, hνC_eq])
    have hνO_inj : Function.Injective νO := fun i j hij ↦ Fin.ext <| by
      by_contra hne
      exact hO_inj i.val i.2 j.val j.2 hne (by rw [← hνO_spec i, ← hνO_spec j, hij])
    have hcov : ∀ ν : Fin h, ν = νC ∨ ν ∈ Set.range νO := by
      let S : Finset (Fin h) := insert νC (Finset.univ.image νO)
      have hnotImg : νC ∉ Finset.univ.image νO := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact fun ⟨i, hi⟩ ↦ hνC_not_range ⟨i, hi⟩
      have hcardS : #S = Fintype.card (Fin h) := by
        dsimp [S]
        rw [Finset.card_insert_of_notMem hnotImg, Finset.card_image_of_injective _ hνO_inj,
          Finset.card_fin, Fintype.card_fin]
        omega
      intro ν
      rcases Finset.mem_insert.mp (Finset.eq_univ_of_card S hcardS ▸ Finset.mem_univ ν) with
        rfl | himg
      · exact Or.inl rfl
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg; exact Or.inr ⟨i, rfl⟩
    exact ⟨νC, νO, hνC_eq, hνO_spec, hνC_not_range, hνO_inj, hcov⟩

/-- Coordinate and sum-splitting corollary of `lem31_coord_cases` decomposing any sum
`∑ ν : Fin h, f ν` according to the two rigid block-sum configurations. -/
theorem lem31_sum_cases {M : Type*} [AddCommMonoid M] {h b : ℕ} (hh : 2 ≤ h) (hb : 4 * h < b)
    {d : Fin h → ℕ} (hd : ∀ ν, d ν ∈ insert 0 (blockSet h b)) (hsum : ∑ ν, d ν = blockZ h b)
    (f : Fin h → M) :
    (∃ ν₀ : Fin h, d ν₀ = 0 ∧ (∀ ν : Fin h, ν ≠ ν₀ → d ν = blockH h b) ∧
      ∑ ν : Fin h, f ν = f ν₀ + ∑ ν ∈ Finset.univ.erase ν₀, f ν) ∨
    (∃ (νC : Fin h) (νO : Fin (h - 1) → Fin h),
      d νC = blockC h b ∧ (∀ i : Fin (h - 1), d (νO i) = blockO h b i.val) ∧
      νC ∉ Set.range νO ∧ Function.Injective νO ∧ (∀ ν : Fin h, ν = νC ∨ ν ∈ Set.range νO) ∧
      ∑ ν : Fin h, f ν = f νC + ∑ i : Fin (h - 1), f (νO i)) := by
  rcases lem31_coord_cases hh hb hd hsum with ⟨ν₀, hd0, hdH⟩ |
      ⟨νC, νO, hdC, hdO, hnotMem, hinj, hcov⟩
  · exact Or.inl ⟨ν₀, hd0, hdH, (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ν₀)).symm⟩
  · exact Or.inr ⟨νC, νO, hdC, hdO, hnotMem, hinj, hcov,
      sum_fin_eq_add_sum_of_compl_singleton hnotMem hinj hcov f⟩

/-! ### 2. Real and Discrete Block Intervals, Windows `J` and `K`, and Interval Disjointness -/

/-- Centering weight `ω = 1 / 4` for the target sum window. -/
noncomputable def blockOmega : ℝ := 1 / 4

/-- Definitional unfolding of `blockOmega`. -/
theorem blockOmega_def : blockOmega = 1 / 4 := by rfl

/-- Reciprocal form `blockOmega = 4⁻¹`. -/
theorem blockOmega_eq : blockOmega = (4 : ℝ)⁻¹ := by norm_num [blockOmega]

/-- Strict positivity of `blockOmega`. -/
theorem blockOmega_pos : 0 < blockOmega := by norm_num [blockOmega]

/-- Block scaling ratio `α = ω / Z`. -/
noncomputable def blockAlpha (h b : ℕ) : ℝ := blockOmega / (blockZ h b : ℝ)

/-- Definitional unfolding of `blockAlpha`. -/
theorem blockAlpha_def (h b : ℕ) : blockAlpha h b = blockOmega / (blockZ h b : ℝ) := by rfl

/-- For `h ≥ 2`, the block scaling ratio `blockAlpha h b` is strictly positive. -/
theorem blockAlpha_pos {h b : ℕ} (hh : 2 ≤ h) : 0 < blockAlpha h b :=
  div_pos blockOmega_pos (Nat.cast_pos.mpr (blockZ_pos hh))

/-- Identity `α * Z = ω` for `h ≥ 2`. -/
theorem blockAlpha_mul_blockZ {h b : ℕ} (hh : 2 ≤ h) :
    blockAlpha h b * (blockZ h b : ℝ) = blockOmega :=
  div_mul_cancel₀ blockOmega (Nat.cast_ne_zero.mpr (blockZ_pos hh).ne')

/-- Identity `α * H = ω / (h - 1)` for `h ≥ 2`. -/
theorem blockAlpha_mul_blockH {h b : ℕ} (hh : 2 ≤ h) :
    blockAlpha h b * (blockH h b : ℝ) = blockOmega / ((h - 1 : ℕ) : ℝ) := by
  rw [blockAlpha_def, blockZ_def, blockH_def]
  have hM_pos : (0 : ℝ) < (scaleM h b : ℝ) := by
    rw [scaleM_def]; have := geomSumB_pos (b := b) hh; positivity
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  push_cast; field_simp

/-- Identity `α * C + ∑_{0 ≤ i < h - 1} α * O_i = ω` for `h ≥ 2`. -/
theorem blockAlpha_blockC_add_sum_blockO {h b : ℕ} (hh : 2 ≤ h) :
    blockAlpha h b * (blockC h b : ℝ) +
      ∑ i ∈ Finset.range (h - 1), blockAlpha h b * (blockO h b i : ℝ) = blockOmega := by
  rw [← Finset.mul_sum, ← mul_add]
  have hsum : (blockC h b : ℝ) + ∑ i ∈ Finset.range (h - 1), (blockO h b i : ℝ) =
      (blockZ h b : ℝ) := by exact_mod_cast blockC_add_sum_blockO hh
  rw [hsum, blockAlpha_mul_blockZ hh]

/-- Lower-interval width parameter `τ = 2 * ρ`. -/
noncomputable def paramTau (ρ : ℝ) : ℝ := 2 * ρ

/-- Definitional unfolding of `paramTau`. -/
theorem paramTau_def (ρ : ℝ) : paramTau ρ = 2 * ρ := by rfl

/-- Window half-width parameter `ε = ρ / 100`. -/
noncomputable def paramEps (ρ : ℝ) : ℝ := ρ / 100

/-- Definitional unfolding of `paramEps`. -/
theorem paramEps_def (ρ : ℝ) : paramEps ρ = ρ / 100 := by rfl

/-- Closed real block interval `B_d(L) = [α d L - ρ L, α d L + ρ L]`. -/
noncomputable def blockRealInterval (h b : ℕ) (ρ L : ℝ) (d : ℕ) : Set ℝ :=
  Set.Icc (blockAlpha h b * (d : ℝ) * L - ρ * L) (blockAlpha h b * (d : ℝ) * L + ρ * L)

/-- Definitional unfolding of `blockRealInterval`. -/
theorem blockRealInterval_def (h b : ℕ) (ρ L : ℝ) (d : ℕ) : blockRealInterval h b ρ L d =
    Set.Icc (blockAlpha h b * (d : ℝ) * L - ρ * L) (blockAlpha h b * (d : ℝ) * L + ρ * L) := by rfl

/-- Membership characterization for `blockRealInterval`. -/
@[simp, grind =] theorem mem_blockRealInterval {h b d : ℕ} {ρ L x : ℝ} :
    x ∈ blockRealInterval h b ρ L d ↔
      blockAlpha h b * (d : ℝ) * L - ρ * L ≤ x ∧ x ≤ blockAlpha h b * (d : ℝ) * L + ρ * L := by
  simp [blockRealInterval]

/-- Discrete integer block interval `B_d(L) ∩ ℤ`. -/
noncomputable def blockIntInterval (h b : ℕ) (ρ L : ℝ) (d : ℕ) : Finset ℤ :=
  intInterval (blockAlpha h b * (d : ℝ) * L - ρ * L) (blockAlpha h b * (d : ℝ) * L + ρ * L)

/-- Definitional unfolding of `blockIntInterval`. -/
theorem blockIntInterval_def (h b : ℕ) (ρ L : ℝ) (d : ℕ) : blockIntInterval h b ρ L d =
    intInterval (blockAlpha h b * (d : ℝ) * L - ρ * L) (blockAlpha h b * (d : ℝ) * L + ρ * L) := by
  rfl

/-- Membership characterization for `blockIntInterval`. -/
@[simp, grind =] theorem mem_blockIntInterval {h b d : ℕ} {ρ L : ℝ} {z : ℤ} :
    z ∈ blockIntInterval h b ρ L d ↔ blockAlpha h b * (d : ℝ) * L - ρ * L ≤ (z : ℝ) ∧
      (z : ℝ) ≤ blockAlpha h b * (d : ℝ) * L + ρ * L := by simp [blockIntInterval]

/-- Outer discrete target window `J = [(ω - ε) L, (ω + ε) L] ∩ ℤ`. -/
noncomputable def windowJ (ρ L : ℝ) : Finset ℤ :=
  intInterval ((blockOmega - paramEps ρ) * L) ((blockOmega + paramEps ρ) * L)

/-- Definitional unfolding of `windowJ`. -/
theorem windowJ_def (ρ L : ℝ) : windowJ ρ L =
    intInterval ((blockOmega - paramEps ρ) * L) ((blockOmega + paramEps ρ) * L) := by rfl

/-- Membership characterization for `windowJ`. -/
@[simp, grind =] theorem mem_windowJ {ρ L : ℝ} {z : ℤ} : z ∈ windowJ ρ L ↔
    (blockOmega - paramEps ρ) * L ≤ (z : ℝ) ∧ (z : ℝ) ≤ (blockOmega + paramEps ρ) * L := by
  simp [windowJ]

/-- Inner discrete target window `K = [(ω - ε / 4) L, (ω + ε / 4) L] ∩ ℤ`. -/
noncomputable def windowK (ρ L : ℝ) : Finset ℤ :=
  intInterval ((blockOmega - paramEps ρ / 4) * L) ((blockOmega + paramEps ρ / 4) * L)

/-- Definitional unfolding of `windowK`. -/
theorem windowK_def (ρ L : ℝ) : windowK ρ L =
    intInterval ((blockOmega - paramEps ρ / 4) * L) ((blockOmega + paramEps ρ / 4) * L) := by rfl

/-- Membership characterization for `windowK`. -/
@[simp, grind =] theorem mem_windowK {ρ L : ℝ} {z : ℤ} : z ∈ windowK ρ L ↔
    (blockOmega - paramEps ρ / 4) * L ≤ (z : ℝ) ∧ (z : ℝ) ≤ (blockOmega + paramEps ρ / 4) * L := by
  simp [windowK]

/-- For nonnegative `ρ` and `L`, the inner window `windowK ρ L` is contained in `windowJ ρ L`. -/
theorem windowK_subset_windowJ {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) : windowK ρ L ⊆ windowJ ρ L := by
  have heps : 0 ≤ paramEps ρ := by rw [paramEps_def]; linarith
  exact intInterval_subset_intInterval (mul_le_mul_of_nonneg_right (by linarith) hL)
    (mul_le_mul_of_nonneg_right (by linarith) hL)

/-- Pairwise disjointness of `[0, τ L]` and real block intervals `B_d(L)` (`d ∈ blockSet h b`),
with sum-representation rigidity for `∑ i, x i ∈ [(ω - ε) L, (ω + ε) L]`. -/
theorem lem32 {h b : ℕ} {ρ L : ℝ} (hh : 2 ≤ h) (hb : 4 * h < b) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < min (blockAlpha h b / (100 * (h : ℝ)))
      (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ)))) (hL : 0 < L) :
    (∀ d ∈ blockSet h b, Disjoint (Set.Icc 0 (paramTau ρ * L)) (blockRealInterval h b ρ L d)) ∧
    (∀ d ∈ blockSet h b, ∀ d' ∈ blockSet h b, d ≠ d' →
      Disjoint (blockRealInterval h b ρ L d) (blockRealInterval h b ρ L d')) ∧
    (∀ (d : Fin h → ℕ) (x : Fin h → ℝ), (∀ i, d i ∈ insert 0 (blockSet h b)) →
      (∀ i, x i ∈ if d i = 0 then Set.Icc 0 (paramTau ρ * L) else blockRealInterval h b ρ L (d i)) →
      ∑ i, x i ∈ Set.Icc ((blockOmega - paramEps ρ) * L) ((blockOmega + paramEps ρ) * L) →
      ∑ i, d i = blockZ h b ∧
        ((List.ofFn d : Multiset ℕ) = 0 ::ₘ Multiset.replicate (h - 1) (blockH h b) ∨
          (List.ofFn d : Multiset ℕ) =
            blockC h b ::ₘ (Multiset.range (h - 1)).map (blockO h b))) := by
  have hα_pos : 0 < blockAlpha h b := blockAlpha_pos hh
  have hh_ge2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have h100h_ρ : (100 * (h : ℝ)) * ρ < blockAlpha h b :=
    (lt_div_iff₀' (by linarith)).mp (lt_min_iff.mp hρ_lt).1
  have h3ρ_lt_α : 3 * ρ < blockAlpha h b :=
    lt_trans (mul_lt_mul_of_pos_right (by linarith : (3 : ℝ) < 100 * (h : ℝ)) hρ_pos) h100h_ρ
  have hsep : ∀ {u v : ℕ}, u < v →
      Disjoint (blockRealInterval h b ρ L u) (blockRealInterval h b ρ L v) := by
    intro u v huv; rw [Set.disjoint_left]; intro y hyu hyv
    have := mul_le_mul_of_nonneg_left (by exact_mod_cast huv : (u : ℝ) + 1 ≤ (v : ℝ)) hα_pos.le
    have := mul_lt_mul_of_pos_right (by linarith :
      blockAlpha h b * (u : ℝ) + ρ < blockAlpha h b * (v : ℝ) - ρ) hL
    linarith [(mem_blockRealInterval.mp hyu).2, (mem_blockRealInterval.mp hyv).1]
  refine ⟨?_, fun d _ d' _ hne ↦ ?_, ?_⟩
  · intro d hd; rw [Set.disjoint_left]; intro y hy0 hyd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_blockH_of_mem_blockSet hh hb hd).1
    have := le_mul_of_one_le_right hα_pos.le hd1
    have hgap : paramTau ρ < blockAlpha h b * (d : ℝ) - ρ := by rw [paramTau_def]; linarith
    have := mul_lt_mul_of_pos_right hgap hL
    linarith [hy0.2, (mem_blockRealInterval.mp hyd).1]
  · rcases Nat.lt_trichotomy d d' with hlt | rfl | hgt
    · exact hsep hlt
    · exact (hne rfl).elim
    · exact (hsep hgt).symm
  · intro d x hd hx hsumx
    have hx_err : ∀ i : Fin h, |blockAlpha h b * (d i : ℝ) * L - x i| ≤ paramTau ρ * L := by
      intro i; have hxi := hx i
      by_cases hdi : d i = 0
      · simp only [hdi, ↓reduceIte, Set.mem_Icc, Nat.cast_zero, mul_zero, zero_mul] at hxi ⊢
        rw [zero_sub, abs_neg, abs_of_nonneg hxi.1]; exact hxi.2
      · simp only [hdi, ↓reduceIte, mem_blockRealInterval] at hxi
        have : ρ * L ≤ paramTau ρ * L := by
          rw [paramTau_def]; exact mul_le_mul_of_nonneg_right (by linarith) hL.le
        rw [abs_le]; exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
    have hsumx_err :
        |(∑ i : Fin h, x i) - blockAlpha h b * (blockZ h b : ℝ) * L| ≤ paramEps ρ * L := by
      rw [blockAlpha_mul_blockZ hh, abs_le]
      rcases Set.mem_Icc.mp hsumx with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
    let Dsum : ℕ := ∑ i : Fin h, d i
    have hid : blockAlpha h b * ((Dsum : ℝ) - (blockZ h b : ℝ)) * L =
        (∑ i : Fin h, (blockAlpha h b * (d i : ℝ) * L - x i)) +
          ((∑ i : Fin h, x i) - blockAlpha h b * (blockZ h b : ℝ) * L) := by
      have hD : (Dsum : ℝ) = ∑ i : Fin h, (d i : ℝ) := by dsimp [Dsum]; push_cast; rfl
      have hsum_α : ∑ i : Fin h, (blockAlpha h b * (d i : ℝ) * L - x i) =
          blockAlpha h b * (∑ i : Fin h, (d i : ℝ)) * L - ∑ i : Fin h, x i := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [hD, hsum_α]; ring
    have habs_tot : |blockAlpha h b * ((Dsum : ℝ) - (blockZ h b : ℝ)) * L| ≤
        ((h : ℝ) * paramTau ρ + paramEps ρ) * L := by
      rw [hid]
      calc |(∑ i : Fin h, (blockAlpha h b * (d i : ℝ) * L - x i)) +
            ((∑ i : Fin h, x i) - blockAlpha h b * (blockZ h b : ℝ) * L)|
          ≤ (∑ i : Fin h, |blockAlpha h b * (d i : ℝ) * L - x i|) + paramEps ρ * L :=
            (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) hsumx_err)
        _ ≤ (∑ _ : Fin h, paramTau ρ * L) + paramEps ρ * L :=
            add_le_add (Finset.sum_le_sum fun i _ ↦ hx_err i) le_rfl
        _ = ((h : ℝ) * paramTau ρ + paramEps ρ) * L := by simp [Finset.sum_const]; ring
    have hcoeff_lt : (h : ℝ) * paramTau ρ + paramEps ρ < blockAlpha h b / 2 := by
      rw [paramTau_def, paramEps_def]
      have := mul_lt_mul_of_pos_right (by linarith : 2 * (h : ℝ) + (1 : ℝ) / 100 < 50 * (h : ℝ))
        hρ_pos
      linarith
    have habs_lt_half : |(Dsum : ℝ) - (blockZ h b : ℝ)| < 1 / 2 := by
      have hltL := lt_of_le_of_lt habs_tot (mul_lt_mul_of_pos_right hcoeff_lt hL)
      rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_pos hL] at hltL
      have hαL_pos : 0 < blockAlpha h b * L := mul_pos hα_pos hL
      exact lt_of_mul_lt_mul_right (by linarith :
        |(Dsum : ℝ) - (blockZ h b : ℝ)| * (blockAlpha h b * L) < (1 / 2) * (blockAlpha h b * L))
        hαL_pos.le
    have hD_eq : Dsum = blockZ h b := by
      let Δ : ℤ := (Dsum : ℤ) - (blockZ h b : ℤ)
      have hΔ_real : |(Δ : ℝ)| < 1 / 2 := by
        have hcast : (Δ : ℝ) = (Dsum : ℝ) - (blockZ h b : ℝ) := by dsimp [Δ]; push_cast; rfl
        rwa [hcast]
      have h2Δ : (2 * |Δ| : ℤ) < 1 := by
        exact_mod_cast (by push_cast; linarith : ((2 * |Δ| : ℤ) : ℝ) < (1 : ℝ))
      have hΔ_nn : 0 ≤ |Δ| := abs_nonneg Δ
      have hΔ0 : Δ = 0 := abs_eq_zero.mp (by omega)
      dsimp [Δ] at hΔ0; omega
    exact ⟨hD_eq, ((lem31 hh hb).2 d hd).mp hD_eq⟩

/-- Discrete integer specialization of `lem32` on `intInterval`, `blockIntInterval`, `windowJ`. -/
theorem lem32_int {h b : ℕ} {ρ L : ℝ} (hh : 2 ≤ h) (hb : 4 * h < b) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < min (blockAlpha h b / (100 * (h : ℝ)))
      (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ)))) (hL : 0 < L) :
    (∀ d ∈ blockSet h b, Disjoint (intInterval 0 (paramTau ρ * L)) (blockIntInterval h b ρ L d)) ∧
    (∀ d ∈ blockSet h b, ∀ d' ∈ blockSet h b, d ≠ d' →
      Disjoint (blockIntInterval h b ρ L d) (blockIntInterval h b ρ L d')) ∧
    (∀ (d : Fin h → ℕ) (x : Fin h → ℤ), (∀ i, d i ∈ insert 0 (blockSet h b)) →
      (∀ i, x i ∈ if d i = 0 then intInterval 0 (paramTau ρ * L)
        else blockIntInterval h b ρ L (d i)) → ∑ i, x i ∈ windowJ ρ L →
      ∑ i, d i = blockZ h b ∧
        ((List.ofFn d : Multiset ℕ) = 0 ::ₘ Multiset.replicate (h - 1) (blockH h b) ∨
          (List.ofFn d : Multiset ℕ) =
            blockC h b ::ₘ (Multiset.range (h - 1)).map (blockO h b))) := by
  obtain ⟨hdisj0, hdisj, hrig⟩ := lem32 hh hb hρ_pos hρ_lt hL
  refine ⟨fun d hd ↦ Finset.disjoint_left.mpr fun _ hz0 hzd ↦
      Set.disjoint_left.mp (hdisj0 d hd) (mem_intInterval.mp hz0) (mem_blockIntInterval.mp hzd),
    fun d hd d' hd' hne ↦ Finset.disjoint_left.mpr fun _ hzd hzd' ↦
      Set.disjoint_left.mp (hdisj d hd d' hd' hne)
        (mem_blockIntInterval.mp hzd) (mem_blockIntInterval.mp hzd'),
    fun d x hd hx hsum ↦ hrig d (fun i ↦ (x i : ℝ)) hd (fun i ↦ ?_) ?_⟩
  · have hxi := hx i; split_ifs at hxi ⊢
    · exact mem_intInterval.mp hxi
    · exact mem_blockIntInterval.mp hxi
  · have hJ := mem_windowJ.mp hsum; push_cast at hJ; exact hJ

/-! ### 3. Fixed Parameter Hierarchy and Admissibility Witness -/

/-- Upper covering endpoint parameter `μ = 3 h / 4`. -/
noncomputable def paramMu (h : ℕ) : ℝ := 3 * (h : ℝ) / 4

/-- Definitional unfolding of `paramMu`. -/
theorem paramMu_def (h : ℕ) : paramMu h = 3 * (h : ℝ) / 4 := by rfl

/-- Window upper-scale ratio `W = ω + ε`. -/
noncomputable def paramW (ρ : ℝ) : ℝ := blockOmega + paramEps ρ

/-- Definitional unfolding of `paramW`. -/
theorem paramW_def (ρ : ℝ) : paramW ρ = blockOmega + paramEps ρ := by rfl

/-- Lower support threshold parameter `δ = 1 / (2 R)`. -/
noncomputable def paramDelta (R : ℝ) : ℝ := 1 / (2 * R)

/-- Definitional unfolding of `paramDelta`. -/
theorem paramDelta_def (R : ℝ) : paramDelta R = 1 / (2 * R) := by rfl

/-- Lower sum-covering threshold parameter `λ = 5 h / (8 R)`. -/
noncomputable def paramLambda (h : ℕ) (R : ℝ) : ℝ := 5 * (h : ℝ) / (8 * R)

/-- Definitional unfolding of `paramLambda`. -/
theorem paramLambda_def (h : ℕ) (R : ℝ) : paramLambda h R = 5 * (h : ℝ) / (8 * R) := by rfl

/-- Upper endpoint `u = (ω - ε / 2) / h` of the lower covering subinterval `I_-`. -/
noncomputable def paramU (h : ℕ) (ρ : ℝ) : ℝ := (blockOmega - paramEps ρ / 2) / (h : ℝ)

/-- Definitional unfolding of `paramU`. -/
theorem paramU_def (h : ℕ) (ρ : ℝ) :
    paramU h ρ = (blockOmega - paramEps ρ / 2) / (h : ℝ) := by rfl

/-- Lower endpoint `v = ω + ε / 2` of the upper covering subinterval `I_+`. -/
noncomputable def paramV (ρ : ℝ) : ℝ := blockOmega + paramEps ρ / 2

/-- Definitional unfolding of `paramV`. -/
theorem paramV_def (ρ : ℝ) : paramV ρ = blockOmega + paramEps ρ / 2 := by rfl

/-- Minimum width `w_0 = min {u - δ, 1 - v}` of `I_- = [δ, u]` and `I_+ = [v, 1]`. -/
noncomputable def paramW0 (h : ℕ) (ρ R : ℝ) : ℝ := min (paramU h ρ - paramDelta R) (1 - paramV ρ)

/-- Definitional unfolding of `paramW0`. -/
theorem paramW0_def (h : ℕ) (ρ R : ℝ) :
    paramW0 h ρ R = min (paramU h ρ - paramDelta R) (1 - paramV ρ) := by rfl

/-- Endpoint interiority margin `d_0 = (1 / 8) * min {λ - h δ, ε / 2 - (h - 1) δ, h - μ, ...}`. -/
noncomputable def paramD0 (h : ℕ) (ρ R : ℝ) : ℝ :=
  (1 / 8) * min
    (min (paramLambda h R - (h : ℝ) * paramDelta R)
      (paramEps ρ / 2 - ((h - 1 : ℕ) : ℝ) * paramDelta R))
    (min ((h : ℝ) - paramMu h) (1 - 2 * paramV ρ - (h : ℝ) * paramDelta R))

/-- Definitional unfolding of `paramD0`. -/
theorem paramD0_def (h : ℕ) (ρ R : ℝ) : paramD0 h ρ R =
    (1 / 8) * min
      (min (paramLambda h R - (h : ℝ) * paramDelta R)
        (paramEps ρ / 2 - ((h - 1 : ℕ) : ℝ) * paramDelta R))
      (min ((h : ℝ) - paramMu h) (1 - 2 * paramV ρ - (h : ℝ) * paramDelta R)) := by rfl

/-- Interval-placement margin `c_E = d_0 w_0 / (16 h)` for the `E(L)` covering families. -/
noncomputable def paramCE (h : ℕ) (ρ R : ℝ) : ℝ := paramD0 h ρ R * paramW0 h ρ R / (16 * (h : ℝ))

/-- Definitional unfolding of `paramCE`. -/
theorem paramCE_def (h : ℕ) (ρ R : ℝ) :
    paramCE h ρ R = paramD0 h ρ R * paramW0 h ρ R / (16 * (h : ℝ)) := by rfl

/-- Interval-placement margin `c_J = (1 / 4) * min {(h - 1) ρ - δ - ε, h ρ - ε, ρ - δ, 2 ρ}`. -/
noncomputable def paramCJ (h : ℕ) (ρ R : ℝ) : ℝ :=
  (1 / 4) * min
    (min (((h - 1 : ℕ) : ℝ) * ρ - paramDelta R - paramEps ρ)
      ((((h - 1 : ℕ) : ℝ) + 1) * ρ - paramEps ρ))
    (min (ρ - paramDelta R) (2 * ρ))

/-- Definitional unfolding of `paramCJ`. -/
theorem paramCJ_def (h : ℕ) (ρ R : ℝ) : paramCJ h ρ R =
    (1 / 4) * min
      (min (((h - 1 : ℕ) : ℝ) * ρ - paramDelta R - paramEps ρ)
        ((((h - 1 : ℕ) : ℝ) + 1) * ρ - paramEps ρ))
      (min (ρ - paramDelta R) (2 * ρ)) := by rfl

/-- Combined global interval-placement margin `c_g = min {c_E, c_J, 1 / (10 (h - 1))}`. -/
noncomputable def paramCg (h : ℕ) (ρ R : ℝ) : ℝ :=
  min (paramCE h ρ R) (min (paramCJ h ρ R) (1 / (10 * ((h - 1 : ℕ) : ℝ))))

/-- Definitional unfolding of `paramCg`. -/
theorem paramCg_def (h : ℕ) (ρ R : ℝ) :
    paramCg h ρ R = min (paramCE h ρ R) (min (paramCJ h ρ R) (1 / (10 * ((h - 1 : ℕ) : ℝ)))) := by
  rfl

/-- Equivalence between negative-exponent `Real.rpow` forms and natural-power division forms in
the `η`-hierarchy for `h ≥ 2` (`p = h - 1`). -/
theorem eta_rpow_bounds_eq {h : ℕ} (hh : 2 ≤ h) (ζ : ℝ) :
    (2 : ℝ) ^ (-((h - 1 : ℕ) : ℝ) - 2) * ζ / (((h - 1 : ℕ) : ℝ) + 1) =
      ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ)) ∧
    (2 : ℝ) ^ (-((h - 1 : ℕ) : ℝ) - 1) * ζ / ((2 * (h : ℝ) + 3) * ((h : ℝ) + 1)) =
      ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)) := by
  have hp1 : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]; ring
  have hexp1 : -((h - 1 : ℕ) : ℝ) - 2 = -((h + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_add, Nat.cast_one]; ring
  have hexp2 : -((h - 1 : ℕ) : ℝ) - 1 = -(h : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]; ring
  rw [hp1, hexp1, hexp2, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast]
  exact ⟨by field_simp, by field_simp⟩

/-- Complete system of fixed-parameter inequalities governing `(b, ρ, R, σ, ζ, η, q₀, C_*)`. -/
def FixedParamBounds (h b : ℕ) (ρ R σ ζ η q₀ Cstar : ℝ) : Prop :=
  4 * h < b ∧ 0 < ρ ∧
  ρ < min (blockAlpha h b / (100 * (h : ℝ)))
    (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ))) ∧
  max (max 2 (1 / paramTau ρ))
    (max (5 * (h : ℝ) / paramEps ρ) (5 * (h : ℝ) / (8 * (blockOmega - paramEps ρ)))) < R ∧
  0 < σ ∧ σ < paramEps ρ / (100 * (h : ℝ)) ∧
  0 < ζ ∧ ζ ≤ min (1 / 2) (min (paramEps ρ / (24 * σ)) (paramCg h ρ R / 8)) ∧ 0 < η ∧
  η ≤ min (min (1 / (2 * σ)) (ζ / (2 : ℝ) ^ (h - 1)))
    (min (ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ))) (ζ / 1000)) ∧
  η ≤ min (ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)))
    (ρ / (8 * (2 * (h : ℝ) + 3) * σ)) ∧
  η ≤ min (ζ / ((2 : ℝ) ^ (h + 3) * ((h : ℝ) + 7)))
    (paramCg h ρ R / (8 * ((h : ℝ) * ((h : ℝ) + 2) + 4 * (h : ℝ) + 10))) ∧
  max (1000 * (h : ℝ) ^ 3) (96 / ζ) < q₀ ∧ max 1 (96 / (ζ * η * q₀ ^ 4)) < Cstar

/-- Definitional unfolding of `FixedParamBounds`. -/
theorem fixedParamBounds_def (h b : ℕ) (ρ R σ ζ η q₀ Cstar : ℝ) :
    FixedParamBounds h b ρ R σ ζ η q₀ Cstar ↔
      4 * h < b ∧ 0 < ρ ∧
      ρ < min (blockAlpha h b / (100 * (h : ℝ)))
        (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ))) ∧
      max (max 2 (1 / paramTau ρ))
        (max (5 * (h : ℝ) / paramEps ρ) (5 * (h : ℝ) / (8 * (blockOmega - paramEps ρ)))) < R ∧
      0 < σ ∧ σ < paramEps ρ / (100 * (h : ℝ)) ∧
      0 < ζ ∧ ζ ≤ min (1 / 2) (min (paramEps ρ / (24 * σ)) (paramCg h ρ R / 8)) ∧ 0 < η ∧
      η ≤ min (min (1 / (2 * σ)) (ζ / (2 : ℝ) ^ (h - 1)))
        (min (ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ))) (ζ / 1000)) ∧
      η ≤ min (ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)))
        (ρ / (8 * (2 * (h : ℝ) + 3) * σ)) ∧
      η ≤ min (ζ / ((2 : ℝ) ^ (h + 3) * ((h : ℝ) + 7)))
        (paramCg h ρ R / (8 * ((h : ℝ) * ((h : ℝ) + 2) + 4 * (h : ℝ) + 10))) ∧
      max (1000 * (h : ℝ) ^ 3) (96 / ζ) < q₀ ∧ max 1 (96 / (ζ * η * q₀ ^ 4)) < Cstar := by rfl

/-- Characterization of `FixedParamBounds`. -/
@[simp] theorem fixedParamBounds_iff {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} :
    FixedParamBounds h b ρ R σ ζ η q₀ Cstar ↔
      4 * h < b ∧ 0 < ρ ∧
      ρ < min (blockAlpha h b / (100 * (h : ℝ)))
        (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ))) ∧
      max (max 2 (1 / paramTau ρ))
        (max (5 * (h : ℝ) / paramEps ρ) (5 * (h : ℝ) / (8 * (blockOmega - paramEps ρ)))) < R ∧
      0 < σ ∧ σ < paramEps ρ / (100 * (h : ℝ)) ∧
      0 < ζ ∧ ζ ≤ min (1 / 2) (min (paramEps ρ / (24 * σ)) (paramCg h ρ R / 8)) ∧ 0 < η ∧
      η ≤ min (min (1 / (2 * σ)) (ζ / (2 : ℝ) ^ (h - 1)))
        (min (ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ))) (ζ / 1000)) ∧
      η ≤ min (ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)))
        (ρ / (8 * (2 * (h : ℝ) + 3) * σ)) ∧
      η ≤ min (ζ / ((2 : ℝ) ^ (h + 3) * ((h : ℝ) + 7)))
        (paramCg h ρ R / (8 * ((h : ℝ) * ((h : ℝ) + 2) + 4 * (h : ℝ) + 10))) ∧
      max (1000 * (h : ℝ) ^ 3) (96 / ζ) < q₀ ∧ max 1 (96 / (ζ * η * q₀ ^ 4)) < Cstar := by rfl

private lemma derived_bounds_rho_R {h b : ℕ} {ρ R : ℝ} (hh : 2 ≤ h) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < min (blockAlpha h b / (100 * (h : ℝ)))
      (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ))))
    (hR_gt : max (max 2 (1 / paramTau ρ))
      (max (5 * (h : ℝ) / paramEps ρ) (5 * (h : ℝ) / (8 * (blockOmega - paramEps ρ)))) < R) :
    1 / R < paramTau ρ ∧ paramDelta R < paramEps ρ / (10 * (h : ℝ)) ∧
    paramLambda h R < blockOmega - paramEps ρ ∧ (h : ℝ) * paramDelta R < paramLambda h R ∧
    paramLambda h R * R < paramMu h ∧ paramDelta R * R = 1 / 2 ∧ paramW ρ < paramDelta R * R ∧
    0 < paramW0 h ρ R ∧ 0 < paramD0 h ρ R ∧ 0 < paramCE h ρ R ∧ 0 < paramCJ h ρ R ∧
    0 < paramCg h ρ R ∧ 1 < R := by
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_real : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
  have hρ_ub2 : ρ < blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ)) := (lt_min_iff.mp hρ_lt).2
  have hdenom_ge : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) := by nlinarith
  have hρ_small : ρ < 1 / 1600 := by
    have hmul := (lt_div_iff₀' (by linarith)).mp hρ_ub2
    have := mul_le_mul_of_nonneg_right hdenom_ge hρ_pos.le
    rw [blockOmega_def] at hmul; linarith
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; linarith
  have hε_small : paramEps ρ < 1 / 160000 := by rw [paramEps_def]; linarith
  have hτ_pos : 0 < paramTau ρ := by rw [paramTau_def]; linarith
  have hωε_pos : 0 < blockOmega - paramEps ρ := by rw [blockOmega_def]; linarith
  obtain ⟨⟨hR2, hRτ⟩, ⟨hRε, hRω⟩⟩ := (max_lt_iff.mp hR_gt).imp max_lt_iff.mp max_lt_iff.mp
  have hR_pos : 0 < R := by linarith
  have h1R_τ : 1 / R < paramTau ρ := by
    rw [div_lt_iff₀ hR_pos]; have := (div_lt_iff₀ hτ_pos).mp hRτ; linarith
  have hδ_lt : paramDelta R < paramEps ρ / (10 * (h : ℝ)) := by
    rw [paramDelta_def, div_lt_div_iff₀ (by linarith) (by linarith)]
    have := (div_lt_iff₀ hε_pos).mp hRε; linarith
  have hlam_lt : paramLambda h R < blockOmega - paramEps ρ := by
    rw [paramLambda_def, div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ (by linarith : 0 < 8 * (blockOmega - paramEps ρ))).mp hRω; linarith
  have hhδ_lt_lam : (h : ℝ) * paramDelta R < paramLambda h R := by
    rw [paramDelta_def, paramLambda_def, mul_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlamR_lt_mu : paramLambda h R * R < paramMu h := by
    have hlamR : paramLambda h R * R = 5 * (h : ℝ) / 8 := by
      rw [paramLambda_def]; field_simp [hR_pos.ne']
    rw [hlamR, paramMu_def]; linarith
  have hδR : paramDelta R * R = 1 / 2 := by rw [paramDelta_def]; field_simp [hR_pos.ne']
  have hW_lt : paramW ρ < paramDelta R * R := by rw [hδR, paramW_def, blockOmega_def]; linarith
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
  have hhδ_ε : (h : ℝ) * paramDelta R < paramEps ρ / 10 := by
    have := mul_lt_mul_of_pos_left hδ_lt (by linarith : (0 : ℝ) < (h : ℝ))
    have : (h : ℝ) * (paramEps ρ / (10 * (h : ℝ))) = paramEps ρ / 10 := by
      field_simp [(by linarith : (h : ℝ) ≠ 0)]
    linarith
  have hw0_pos : 0 < paramW0 h ρ R := by
    rw [paramW0_def, lt_min_iff]; refine ⟨?_, by rw [paramV_def, blockOmega_def]; linarith⟩
    have hu_mul : (h : ℝ) * paramU h ρ = blockOmega - paramEps ρ / 2 := by
      rw [paramU_def]; field_simp [(by linarith : (h : ℝ) ≠ 0)]
    have hhδ_u : (h : ℝ) * paramDelta R < (h : ℝ) * paramU h ρ := by
      rw [hu_mul, blockOmega_def]; linarith
    have := lt_of_mul_lt_mul_left hhδ_u (by linarith : (0 : ℝ) ≤ (h : ℝ))
    linarith
  have hd0_pos : 0 < paramD0 h ρ R := by
    rw [paramD0_def]; refine mul_pos (by norm_num) (lt_min (lt_min (by linarith) ?_)
      (lt_min (by rw [paramMu_def]; linarith) (by rw [paramV_def, blockOmega_def]; linarith)))
    have hp_le_h : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
    have := mul_le_mul_of_nonneg_right hp_le_h hδ_pos.le; linarith
  have hcE_pos : 0 < paramCE h ρ R := by rw [paramCE_def]; positivity
  have hcJ_pos : 0 < paramCJ h ρ R := by
    rw [paramCJ_def]
    have := mul_le_mul_of_nonneg_right hh_real hδ_pos.le
    have hδ_tiny : paramDelta R < ρ / 2000 := by rw [paramEps_def] at hhδ_ε; linarith
    have hpρ : ρ ≤ ((h - 1 : ℕ) : ℝ) * ρ := le_mul_of_one_le_left hρ_pos.le hp_real
    refine mul_pos (by norm_num) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;>
      (try rw [paramEps_def]) <;> linarith
  have hcG_pos : 0 < paramCg h ρ R := by
    rw [paramCg_def]; exact lt_min hcE_pos (lt_min hcJ_pos (by positivity))
  exact ⟨h1R_τ, hδ_lt, hlam_lt, hhδ_lt_lam, hlamR_lt_mu, hδR, hW_lt, hw0_pos, hd0_pos, hcE_pos,
    hcJ_pos, hcG_pos, by linarith⟩

/-- Derived inequalities and strict positivity of all auxiliary margin constants from
`FixedParamBounds` for `h ≥ 2`. -/
theorem FixedParamBounds.derived_bounds {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    1 / R < paramTau ρ ∧ paramDelta R < paramEps ρ / (10 * (h : ℝ)) ∧
    paramLambda h R < blockOmega - paramEps ρ ∧ (h : ℝ) * paramDelta R < paramLambda h R ∧
    paramLambda h R * R < paramMu h ∧ paramDelta R * R = 1 / 2 ∧ paramW ρ < paramDelta R * R ∧
    0 < paramW0 h ρ R ∧ 0 < paramD0 h ρ R ∧ 0 < paramCE h ρ R ∧ 0 < paramCJ h ρ R ∧
    0 < paramCg h ρ R ∧ 1 < R ∧ 1 < Cstar ∧ 8000 < q₀ ∧ η ≤ ζ / 100 := by
  obtain ⟨_, hρ_pos, hρ_lt, hR_gt, _, _, hζ_pos, _, _, hη1, _, _, hq₀, hCstar⟩ := hbounds
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hR1⟩ :=
    derived_bounds_rho_R hh hρ_pos hρ_lt hR_gt
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh3 : (8 : ℝ) ≤ (h : ℝ) ^ 3 := by nlinarith
  have hη1000 : η ≤ ζ / 1000 := (le_min_iff.mp (le_min_iff.mp hη1).2).2
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hR1, (max_lt_iff.mp hCstar).1,
    lt_of_le_of_lt (by linarith) (max_lt_iff.mp hq₀).1, by linarith⟩

/-- Inclusion of every discrete block interval `blockIntInterval h b ρ L d` (`d ∈ blockSet h b`)
and `[δ L, ρ L] ∩ ℤ` into `[δ L, L] ∩ ℤ` and `[0, τ L] ∩ ℤ` for `L ≥ 0`. -/
theorem blockIntInterval_subset_delta_one {h b d : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hL : 0 ≤ L) (hd : d ∈ blockSet h b) :
    blockIntInterval h b ρ L d ⊆ intInterval (paramDelta R * L) L ∧
    intInterval (paramDelta R * L) (ρ * L) ⊆ intInterval (paramDelta R * L) L ∧
    intInterval (paramDelta R * L) (ρ * L) ⊆ intInterval 0 (paramTau ρ * L) := by
  have hd_bounds := le_blockH_of_mem_blockSet hh hbounds.1 hd
  have hder := hbounds.derived_bounds hh
  have hρ_pos : 0 < ρ := hbounds.2.1
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_real : (1 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - 1)
  have hα_pos : 0 < blockAlpha h b := blockAlpha_pos hh
  have h100h : (100 * (h : ℝ)) * ρ < blockAlpha h b :=
    (lt_div_iff₀' (by linarith)).mp (lt_min_iff.mp hbounds.2.2.1).1
  have h3ρ_α : 3 * ρ < blockAlpha h b :=
    lt_trans (mul_lt_mul_of_pos_right (by linarith : (3 : ℝ) < 100 * (h : ℝ)) hρ_pos) h100h
  have hR1 : 1 < R := hder.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ_pos : 0 < paramDelta R := by rw [paramDelta_def]; positivity
  have hδ_lt_ρ : paramDelta R < ρ := by
    have := (lt_div_iff₀' (by linarith : (0 : ℝ) < 10 * (h : ℝ))).mp hder.2.1
    have := mul_le_mul_of_nonneg_right (by linarith : (20 : ℝ) ≤ 10 * (h : ℝ)) hδ_pos.le
    rw [paramEps_def] at *; linarith
  have hρ_quarter : ρ < 1 / 4 := by
    have hdenom : (400 : ℝ) ≤ 100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ) := by nlinarith
    have hmul := (lt_div_iff₀' (by linarith)).mp (lt_min_iff.mp hbounds.2.2.1).2
    have := mul_le_mul_of_nonneg_right hdenom hρ_pos.le
    rw [blockOmega_def] at hmul; linarith
  refine ⟨?_, intInterval_subset_intInterval le_rfl
      (by simpa using mul_le_mul_of_nonneg_right (by linarith : ρ ≤ 1) hL),
    intInterval_subset_intInterval (mul_nonneg hδ_pos.le hL)
      (by rw [paramTau_def]; exact mul_le_mul_of_nonneg_right (by linarith) hL)⟩
  rw [blockIntInterval_def]; refine intInterval_subset_intInterval ?_ ?_
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_bounds.1
    have := le_mul_of_one_le_right hα_pos.le hd1
    have hlo : paramDelta R ≤ blockAlpha h b * (d : ℝ) - ρ := by linarith
    have := mul_le_mul_of_nonneg_right hlo hL; linarith
  · have hdH : (d : ℝ) ≤ (blockH h b : ℝ) := by exact_mod_cast hd_bounds.2
    have hαd_le : blockAlpha h b * (d : ℝ) ≤ blockOmega :=
      (mul_le_mul_of_nonneg_left hdH hα_pos.le).trans
        ((blockAlpha_mul_blockH hh).trans_le (div_le_self blockOmega_pos.le hp_real))
    rw [blockOmega_def] at hαd_le
    have := mul_le_mul_of_nonneg_right (by linarith : blockAlpha h b * (d : ℝ) + ρ ≤ 1) hL
    linarith

/-- Dot-notation alias of `blockIntInterval_subset_delta_one`. -/
theorem FixedParamBounds.blockIntInterval_subset_delta_one {h b d : ℕ}
    {ρ R σ ζ η q₀ Cstar L : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hL : 0 ≤ L) (hd : d ∈ blockSet h b) :
    blockIntInterval h b ρ L d ⊆ intInterval (paramDelta R * L) L ∧
    intInterval (paramDelta R * L) (ρ * L) ⊆ intInterval (paramDelta R * L) L ∧
    intInterval (paramDelta R * L) (ρ * L) ⊆ intInterval 0 (paramTau ρ * L) :=
  Papers.arxiv_2609_38865.blockIntInterval_subset_delta_one hh hbounds hL hd

/-- Uniform residue-avoidance margin bounds `0 < ζ ≤ c / 8` and `0 < η ≤ min(...)` valid for all
summand counts `m ≤ h` whenever `paramCg h ρ R ≤ c`. -/
theorem FixedParamBounds.lem28_margins {h b m : ℕ} {ρ R σ ζ η q₀ Cstar c : ℝ}
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hm : m ≤ h)
    (hc : paramCg h ρ R ≤ c) :
    0 < ζ ∧ ζ ≤ c / 8 ∧ 0 < η ∧
      η ≤ min (ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7)))
        (c / (8 * ((m : ℝ) * ((m : ℝ) + 2) + 4 * (m : ℝ) + 10))) := by
  obtain ⟨_, _, _, _, _, _, hζ_pos, hζ_le, hη_pos, _, _, hη3, _, _⟩ := hbounds
  have hζ_cg : ζ ≤ paramCg h ρ R / 8 := (le_min_iff.mp (le_min_iff.mp hζ_le).2).2
  have hcg_pos : 0 < paramCg h ρ R := by linarith
  have hm_real : (m : ℝ) ≤ (h : ℝ) := by exact_mod_cast hm
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine ⟨hζ_pos, by linarith, hη_pos, le_min ?_ ?_⟩
  · refine (le_min_iff.mp hη3).1.trans (div_le_div_of_nonneg_left hζ_pos.le (by positivity) ?_)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
      (by positivity) (by positivity)
  · have hden_le : 8 * ((m : ℝ) * ((m : ℝ) + 2) + 4 * (m : ℝ) + 10) ≤
        8 * ((h : ℝ) * ((h : ℝ) + 2) + 4 * (h : ℝ) + 10) := by nlinarith
    exact (le_min_iff.mp hη3).2.trans ((div_le_div_of_nonneg_left hcg_pos.le (by positivity)
      hden_le).trans (div_le_div_of_nonneg_right hc (by positivity)))

/-- Explicit existence of valid fixed parameters `(b, ρ, R, σ, ζ, η, q₀, C_*)` satisfying
`FixedParamBounds` for every order `h ≥ 2`. -/
theorem exists_fixedParamBounds {h : ℕ} (hh : 2 ≤ h) :
    ∃ (b : ℕ) (ρ R σ ζ η q₀ Cstar : ℝ), FixedParamBounds h b ρ R σ ζ η q₀ Cstar := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  let b : ℕ := 4 * h + 1
  let ρ_ub : ℝ := min (blockAlpha h b / (100 * (h : ℝ)))
    (blockOmega / (100 * (h : ℝ) ^ 2 * ((h - 1 : ℕ) : ℝ)))
  have hρ_ub_pos : 0 < ρ_ub :=
    lt_min (div_pos (blockAlpha_pos hh) (by positivity)) (div_pos blockOmega_pos (by positivity))
  let ρ : ℝ := ρ_ub / 2
  have hρ_pos : 0 < ρ := half_pos hρ_ub_pos
  have hρ_lt : ρ < ρ_ub := half_lt_self hρ_ub_pos
  let R : ℝ := max (max 2 (1 / paramTau ρ))
    (max (5 * (h : ℝ) / paramEps ρ) (5 * (h : ℝ) / (8 * (blockOmega - paramEps ρ)))) + 1
  have hcg_pos : 0 < paramCg h ρ R :=
    (derived_bounds_rho_R hh hρ_pos hρ_lt (lt_add_one _)).2.2.2.2.2.2.2.2.2.2.2.1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  let σ : ℝ := (paramEps ρ / (100 * (h : ℝ))) / 2
  have hσ_pos : 0 < σ := half_pos (div_pos hε_pos (by positivity))
  let ζ : ℝ := min (1 / 2) (min (paramEps ρ / (24 * σ)) (paramCg h ρ R / 8))
  have hζ_pos : 0 < ζ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let η₁ : ℝ := min (min (1 / (2 * σ)) (ζ / (2 : ℝ) ^ (h - 1)))
    (min (ζ / ((2 : ℝ) ^ (h + 1) * (h : ℝ))) (ζ / 1000))
  let η₂ : ℝ := min (ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)))
    (ρ / (8 * (2 * (h : ℝ) + 3) * σ))
  let η₃ : ℝ := min (ζ / ((2 : ℝ) ^ (h + 3) * ((h : ℝ) + 7)))
    (paramCg h ρ R / (8 * ((h : ℝ) * ((h : ℝ) + 2) + 4 * (h : ℝ) + 10)))
  let η : ℝ := min η₁ (min η₂ η₃)
  have hη_pos : 0 < η := lt_min
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  let q₀ : ℝ := max (1000 * (h : ℝ) ^ 3) (96 / ζ) + 1
  let Cstar : ℝ := max 1 (96 / (ζ * η * q₀ ^ 4)) + 1
  exact ⟨b, ρ, R, σ, ζ, η, q₀, Cstar, by omega, hρ_pos, hρ_lt, lt_add_one _, hσ_pos,
    half_lt_self (div_pos hε_pos (by positivity)), hζ_pos, le_rfl, hη_pos, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    lt_add_one _, lt_add_one _⟩

/-! ### 4. Modular Shift Sets Modulo `q` and Sum Separation -/

/-- Modular base shift constant `B_0 = 100 * h`. -/
def shiftBase (h : ℕ) : ℕ := 100 * h

/-- Definitional unfolding of `shiftBase`. -/
theorem shiftBase_def (h : ℕ) : shiftBase h = 100 * h := by rfl

/-- Canonical integer representative `r = a + h B_0` for the auxiliary shift modulo `q`. -/
def resR (a h : ℕ) : ℤ := (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ)

/-- Definitional unfolding of `resR`. -/
theorem resR_def (a h : ℕ) : resR a h = (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) := by rfl

/-- Canonical integer representative `t = a + (h - 1) r` for the target residue modulo `q`. -/
def resT (a h : ℕ) : ℤ := (a : ℤ) + ((h - 1 : ℕ) : ℤ) * resR a h

/-- Definitional unfolding of `resT`. -/
theorem resT_def (a h : ℕ) : resT a h = (a : ℤ) + ((h - 1 : ℕ) : ℤ) * resR a h := by rfl

/-- Explicit expansion `resT a h = h a + (h - 1) h B_0` for `h ≥ 1`. -/
theorem resT_eq {a h : ℕ} (hh : 1 ≤ h) :
    resT a h = (h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) := by
  rw [resT_def, resR_def]
  have hp : ((h - 1 : ℕ) : ℤ) + 1 = (h : ℤ) := by omega
  calc (a : ℤ) + ((h - 1 : ℕ) : ℤ) * ((a : ℤ) + (h : ℤ) * (shiftBase h : ℤ))
      = (((h - 1 : ℕ) : ℤ) + 1) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) := by
        ring
    _ = (h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) := by rw [hp]

/-- Residue shift set `R_q = {u mod q : (h - 1) B_0 - 2 ≤ u ≤ h B_0} ⊆ ZMod q`. -/
def resRq (h q : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2) ((h : ℤ) * (shiftBase h : ℤ))).image
    (Int.cast : ℤ → ZMod q)

/-- Definitional unfolding of `resRq`. -/
theorem resRq_def (h q : ℕ) : resRq h q =
    (Finset.Icc (((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2) ((h : ℤ) * (shiftBase h : ℤ))).image
      (Int.cast : ℤ → ZMod q) := by rfl

/-- Membership characterization for `resRq`. -/
@[simp, grind =] theorem mem_resRq {h q : ℕ} {x : ZMod q} :
    x ∈ resRq h q ↔ ∃ u : ℤ, ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2 ≤ u ∧
      u ≤ (h : ℤ) * (shiftBase h : ℤ) ∧ (u : ZMod q) = x := by simp [resRq, and_assoc]

/-- Step width `m_q = ⌈q / h⌉₊` for the covering shift set `B_q`. -/
noncomputable def stepMq (h q : ℕ) : ℕ := ⌈(q : ℝ) / (h : ℝ)⌉₊

/-- Definitional unfolding of `stepMq`. -/
theorem stepMq_def (h q : ℕ) : stepMq h q = ⌈(q : ℝ) / (h : ℝ)⌉₊ := by rfl

/-- Covering residue shift set `B_q = {u mod q : h B_0 ≤ u ≤ h B_0 + m_q} ⊆ ZMod q`. -/
noncomputable def resBq (h q : ℕ) : Finset (ZMod q) :=
  (Finset.Icc ((h : ℤ) * (shiftBase h : ℤ))
    ((h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ))).image (Int.cast : ℤ → ZMod q)

/-- Definitional unfolding of `resBq`. -/
theorem resBq_def (h q : ℕ) : resBq h q =
    (Finset.Icc ((h : ℤ) * (shiftBase h : ℤ))
      ((h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ))).image (Int.cast : ℤ → ZMod q) := by rfl

/-- Membership characterization for `resBq`. -/
@[simp, grind =] theorem mem_resBq {h q : ℕ} {x : ZMod q} :
    x ∈ resBq h q ↔ ∃ u : ℤ, (h : ℤ) * (shiftBase h : ℤ) ≤ u ∧
      u ≤ (h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ) ∧ (u : ZMod q) = x := by
  simp [resBq, and_assoc]

/-- Under `FixedParamBounds`, the prime threshold `q₀` strictly exceeds `10 h^2 B_0 = 1000 h^3`. -/
theorem FixedParamBounds.ten_mul_sq_shiftBase_lt_q0 {h b : ℕ} {ρ R σ ζ η q₀ Cstar : ℝ}
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) < q₀ := by
  have hq0 := (max_lt_iff.mp hbounds.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  have heq : 10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) = 1000 * (h : ℝ) ^ 3 := by
    rw [shiftBase_def]; push_cast; ring
  linarith

/-- Congruence `t ≡ h a + (h - 1) h B_0 (mod q)` whenever `r ≡ a + h B_0 (mod q)` and
`t ≡ a + (h - 1) r (mod q)` for `h ≥ 1`. -/
theorem lem33_target_modEq {h a q : ℕ} {r t : ℤ} (hh : 1 ≤ h)
    (hr : r ≡ (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)])
    (ht : t ≡ (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q : ℤ)]) :
    t ≡ (h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)] := by
  have h1 : (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r ≡
      (a : ℤ) + ((h - 1 : ℕ) : ℤ) * ((a : ℤ) + (h : ℤ) * (shiftBase h : ℤ)) [ZMOD (q : ℤ)] :=
    (Int.ModEq.refl _).add ((Int.ModEq.refl _).mul hr)
  rw [← resR_def, ← resT_def, resT_eq hh] at h1
  exact ht.trans h1

/-- Both `((h - 1) B_0 : ZMod q)` and `(h B_0 : ZMod q)` belong to `resRq h q`. -/
theorem lem33_pair_subset_resRq (h q : ℕ) :
    ({(((h - 1) * shiftBase h : ℕ) : ZMod q), ((h * shiftBase h : ℕ) : ZMod q)} :
      Finset (ZMod q)) ⊆ resRq h q := by
  intro x hx
  have hle : ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) ≤ (h : ℤ) * (shiftBase h : ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le h 1) (Nat.cast_nonneg _)
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact mem_resRq.mpr ⟨((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ), by omega, hle, by push_cast; rfl⟩
  · rw [Finset.mem_singleton.mp hx']
    exact mem_resRq.mpr ⟨(h : ℤ) * (shiftBase h : ℤ), by omega, le_rfl, by push_cast; rfl⟩

/-- For `h = 2`, `{B_0 + u : -2 ≤ u ≤ 2} ∪ {2 B_0}` modulo `q` lies in `resRq 2 q`. -/
theorem lem33_orderTwo_subset_resRq (q : ℕ) :
    (Finset.Icc (-2 : ℤ) 2).image (fun u : ℤ ↦ (((shiftBase 2 : ℤ) + u : ℤ) : ZMod q)) ∪
      {((2 * shiftBase 2 : ℕ) : ZMod q)} ⊆ resRq 2 q := by
  intro x hx
  rcases Finset.mem_union.mp hx with himg | hsing
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp himg
    rcases Finset.mem_Icc.mp hu with ⟨_, _⟩
    exact mem_resRq.mpr ⟨(shiftBase 2 : ℤ) + u, by simp [shiftBase] at *; omega,
      by simp [shiftBase] at *; omega, rfl⟩
  · rw [Finset.mem_singleton.mp hsing]
    exact mem_resRq.mpr ⟨2 * (shiftBase 2 : ℤ), by simp [shiftBase], by simp [shiftBase],
      by push_cast; rfl⟩

private lemma shiftBase_add_mul_stepMq_lt {h q : ℕ} (hh : 2 ≤ h)
    (hq : 10 * h ^ 2 * shiftBase h < q) : h * shiftBase h + (h - 1) * stepMq h q < q := by
  have hh_real : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hp_real : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  have hceil : (stepMq h q : ℝ) < (q : ℝ) / (h : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg q) (by linarith))
  have hq_real : 10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB0_real : (200 : ℝ) ≤ (shiftBase h : ℝ) := by rw [shiftBase_def]; push_cast; linarith
  have hdiv : (h : ℝ) * ((q : ℝ) / (h : ℝ)) = (q : ℝ) := mul_div_cancel₀ _ (by linarith)
  have hceil_h : (h : ℝ) * (stepMq h q : ℝ) < (q : ℝ) + (h : ℝ) := by
    have := mul_lt_mul_of_pos_left hceil (by linarith : (0 : ℝ) < (h : ℝ))
    linarith
  have hp_ceil := mul_lt_mul_of_pos_left hceil_h (by linarith : (0 : ℝ) < (h : ℝ) - 1)
  have hmul : (h : ℝ) * ((h * shiftBase h + (h - 1) * stepMq h q : ℕ) : ℝ) <
      (h : ℝ) * (q : ℝ) := by push_cast; rw [hp_real]; nlinarith
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hmul (by linarith))

/-- Bounds `0 < h B_0 < h B_0 + m_q < q` and `0 ∉ resBq h q` when `2 ≤ h` and `10 h^2 B_0 < q`. -/
theorem lem33_stepMq_bounds {h q : ℕ} (hh : 2 ≤ h) (hq : 10 * h ^ 2 * shiftBase h < q) :
    0 < h * shiftBase h ∧ h * shiftBase h < h * shiftBase h + stepMq h q ∧
    h * shiftBase h + stepMq h q < q ∧ (0 : ZMod q) ∉ resBq h q := by
  have hB0 : 200 ≤ shiftBase h := by rw [shiftBase_def]; omega
  have hhB0_pos : 0 < h * shiftBase h := Nat.mul_pos (by omega) (by omega)
  have hq_pos : 0 < q := lt_trans (Nat.mul_pos (by positivity) (by omega)) hq
  have hmq_pos : 0 < stepMq h q := by
    rw [stepMq_def, Nat.ceil_pos]; exact div_pos (Nat.cast_pos.mpr hq_pos) (by positivity)
  have hle_p : stepMq h q ≤ (h - 1) * stepMq h q := Nat.le_mul_of_pos_left _ (by omega)
  have hupper : h * shiftBase h + stepMq h q < q :=
    lt_of_le_of_lt (Nat.add_le_add_left hle_p _) (shiftBase_add_mul_stepMq_lt hh hq)
  refine ⟨hhB0_pos, by omega, hupper, ?_⟩
  rw [mem_resBq]; rintro ⟨u, hu_lo, hu_hi, hu0⟩
  have hu_pos : 0 < u := lt_of_lt_of_le (by exact_mod_cast hhB0_pos) hu_lo
  have hu_lt : u < (q : ℤ) := lt_of_le_of_lt (by exact_mod_cast hu_hi) (by exact_mod_cast hupper)
  have hun : ((u.toNat : ℕ) : ZMod q) = (u : ZMod q) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hu_pos.le]
  have hdvd : q ∣ u.toNat := (ZMod.natCast_eq_zero_iff u.toNat q).mp (hun.trans hu0)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd

/-- Cardinality bound `#(resBq h q) ≤ q` whenever `2 ≤ h` and `10 h^2 B_0 < q`. -/
theorem card_resBq_le {h q : ℕ} (hh : 2 ≤ h) (hq : 10 * h ^ 2 * shiftBase h < q) :
    #(resBq h q) ≤ q := by
  obtain ⟨hhB0, _, hup, _⟩ := lem33_stepMq_bounds hh hq
  rw [resBq_def]; refine Finset.card_image_le.trans ?_; rw [Int.card_Icc]; omega

private lemma image_intCast_nsmul (q : ℕ) (S : Finset ℤ) :
    ∀ n : ℕ, n • S.image (Int.cast : ℤ → ZMod q) = (n • S).image (Int.cast : ℤ → ZMod q)
  | 0 => by rw [zero_nsmul, zero_nsmul]; ext x; simp [Finset.mem_zero]
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul, image_intCast_nsmul q S n]
    ext x; simp only [Finset.mem_add, Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.cast_add a b⟩,
      by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
         exact ⟨(a : ZMod q), ⟨a, ha, rfl⟩, (b : ZMod q), ⟨b, hb, rfl⟩, (Int.cast_add a b).symm⟩⟩

/-- Exact interval-image formula `h • resBq h q = [h^2 B_0, h^2 B_0 + h m_q] mod q`. -/
theorem lem33_nsmul_resBq_eq_image (h q : ℕ) : h • resBq h q =
    (Finset.Icc ((h : ℤ) ^ 2 * (shiftBase h : ℤ))
      ((h : ℤ) ^ 2 * (shiftBase h : ℤ) + (h : ℤ) * (stepMq h q : ℤ))).image
      (Int.cast : ℤ → ZMod q) := by
  rw [resBq_def, image_intCast_nsmul, PaperLib.Finset.nsmul_Icc_int (by omega) h]
  congr 2 <;> ring

/-- Every residue `x : ZMod q` belongs to `h • resBq h q` whenever `1 ≤ h` and `1 ≤ q`. -/
theorem lem33_mem_nsmul_resBq {h q : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (x : ZMod q) :
    x ∈ h • resBq h q := by
  have : NeZero q := ⟨by omega⟩
  rw [lem33_nsmul_resBq_eq_image, Finset.mem_image]
  let A : ℤ := (h : ℤ) ^ 2 * (shiftBase h : ℤ)
  let r : ℤ := ((x.val : ℤ) - A) % (q : ℤ)
  have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hq_pos.ne'
  have hrq : r < (q : ℤ) := Int.emod_lt_of_pos _ hq_pos
  have hhmq : (q : ℤ) ≤ (h : ℤ) * (stepMq h q : ℤ) := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    exact_mod_cast (div_le_iff₀' hh_pos).mp (Nat.le_ceil ((q : ℝ) / (h : ℝ)) : _ ≤ (stepMq h q : ℝ))
  refine ⟨A + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hmod : A + r = (x.val : ℤ) - (q : ℤ) * (((x.val : ℤ) - A) / (q : ℤ)) := by
    dsimp [r]; rw [Int.emod_def]; ring
  rw [hmod]; push_cast; simp [CharP.cast_eq_zero]

/-- Full sumset coverage `h • resBq h q = Finset.univ` in `ZMod q` for `h ≥ 1` and `[NeZero q]`. -/
theorem lem33_nsmul_resBq_eq_univ {h q : ℕ} [NeZero q] (hh : 1 ≤ h) :
    h • resBq h q = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr (lem33_mem_nsmul_resBq hh (Nat.pos_of_ne_zero (NeZero.ne q)))

/-- Deviation bounds `0 < D < q` for mixed sums of `1 ≤ s ≤ h - 1` terms in `resBq` and `resRq`. -/
theorem lem33_deviation {h q s : ℕ} (hh : 2 ≤ h) (hq : 10 * h ^ 2 * shiftBase h < q)
    (hs1 : 1 ≤ s) (hsp : s ≤ h - 1) {β : Fin s → ℤ} {γ : Fin (h - s) → ℤ}
    (hβ : ∀ i, (h : ℤ) * (shiftBase h : ℤ) ≤ β i ∧
      β i ≤ (h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ))
    (hγ : ∀ j, ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2 ≤ γ j ∧
      γ j ≤ (h : ℤ) * (shiftBase h : ℤ)) :
    let D : ℤ := ∑ i, β i + ∑ j, γ j - ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ)
    0 < D ∧ D < (q : ℤ) := by
  intro D
  have hβ_lo : (s : ℤ) * ((h : ℤ) * (shiftBase h : ℤ)) ≤ ∑ i, β i := by
    simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hβ i).1
  have hβ_hi : ∑ i, β i ≤ (s : ℤ) * ((h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ)) := by
    simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hβ i).2
  have hγ_lo : ((h - s : ℕ) : ℤ) * (((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2) ≤ ∑ j, γ j := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hγ j).1
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hγ_hi : ∑ j, γ j ≤ ((h - s : ℕ) : ℤ) * ((h : ℤ) * (shiftBase h : ℤ)) := by
    simpa [Finset.sum_const] using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hγ j).2
  have hhs : ((h - s : ℕ) : ℤ) = (h : ℤ) - (s : ℤ) := by omega
  have hp : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
  refine ⟨?_, ?_⟩
  · have hid_lo : (s : ℤ) * ((h : ℤ) * (shiftBase h : ℤ)) +
        ((h : ℤ) - (s : ℤ)) * (((h : ℤ) - 1) * (shiftBase h : ℤ) - 2) -
        ((h : ℤ) - 1) * (h : ℤ) * (shiftBase h : ℤ) =
        (s : ℤ) * (shiftBase h : ℤ) - 2 * ((h : ℤ) - (s : ℤ)) := by ring
    have hD_ge : (s : ℤ) * (shiftBase h : ℤ) - 2 * ((h : ℤ) - (s : ℤ)) ≤ D := by
      dsimp [D]; rw [hhs] at hγ_lo; rw [hp] at hγ_lo ⊢; linarith
    have hsB0 : (shiftBase h : ℤ) ≤ (s : ℤ) * (shiftBase h : ℤ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by omega)
    have hB0_eq : (shiftBase h : ℤ) = 100 * (h : ℤ) := by rw [shiftBase_def]; push_cast; rfl
    linarith
  · have hid_hi : (s : ℤ) * ((h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ)) +
        ((h : ℤ) - (s : ℤ)) * ((h : ℤ) * (shiftBase h : ℤ)) -
        ((h : ℤ) - 1) * (h : ℤ) * (shiftBase h : ℤ) =
        (h : ℤ) * (shiftBase h : ℤ) + (s : ℤ) * (stepMq h q : ℤ) := by ring
    have hD_le : D ≤ (h : ℤ) * (shiftBase h : ℤ) + ((h - 1 : ℕ) : ℤ) * (stepMq h q : ℤ) := by
      have hsmq := mul_le_mul_of_nonneg_right (by exact_mod_cast hsp : (s : ℤ) ≤ ((h - 1 : ℕ) : ℤ))
        (Nat.cast_nonneg (stepMq h q))
      dsimp [D]; rw [hhs] at hγ_hi; rw [hp] at hsmq ⊢; linarith
    have hint_lt :
        (h : ℤ) * (shiftBase h : ℤ) + ((h - 1 : ℕ) : ℤ) * (stepMq h q : ℤ) < (q : ℤ) := by
      exact_mod_cast shiftBase_add_mul_stepMq_lt hh hq
    linarith

/-- Mixed sum incongruence `h a + ∑ β_i + ∑ γ_j ≡ t + D ≢ t (mod q)` when `1 ≤ s ≤ h - 1`. -/
theorem lem33_sum_not_modEq {h a q s : ℕ} {r t : ℤ} (hh : 2 ≤ h) (hq : 10 * h ^ 2 * shiftBase h < q)
    (hr : r ≡ (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)])
    (ht : t ≡ (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q : ℤ)]) (hs1 : 1 ≤ s) (hsp : s ≤ h - 1)
    {β : Fin s → ℤ} {γ : Fin (h - s) → ℤ}
    (hβ : ∀ i, (h : ℤ) * (shiftBase h : ℤ) ≤ β i ∧
      β i ≤ (h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ))
    (hγ : ∀ j, ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2 ≤ γ j ∧
      γ j ≤ (h : ℤ) * (shiftBase h : ℤ)) :
    let D : ℤ := ∑ i, β i + ∑ j, γ j - ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ)
    (h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j ≡ t + D [ZMOD (q : ℤ)] ∧
      ¬ ((h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j ≡ t [ZMOD (q : ℤ)]) := by
  intro D
  obtain ⟨hD_pos, hD_lt⟩ := lem33_deviation hh hq hs1 hsp hβ hγ
  have ht_mod := lem33_target_modEq (by omega : 1 ≤ h) hr ht
  have hcong : (h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j ≡ t + D [ZMOD (q : ℤ)] := by
    have heq : (h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j =
        ((h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ)) + D := by
      dsimp [D]; ring
    rw [heq]; exact ht_mod.symm.add (Int.ModEq.refl D)
  refine ⟨hcong, fun hmod ↦ ?_⟩
  have hD_mod : t + D ≡ t + 0 [ZMOD (q : ℤ)] := by simpa using hcong.symm.trans hmod
  have hdvd : (q : ℤ) ∣ D := by simpa using (Int.ModEq.add_left_cancel' t hD_mod).symm.dvd
  have hdvd_nat : q ∣ D.toNat := Int.ofNat_dvd.mp (Int.toNat_of_nonneg hD_pos.le ▸ hdvd)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_nat

/-- Combined modular shift properties for `q ≥ q₀ > 10 h^2 B_0`: target congruence, `resRq`
memberships, `0 ∉ resBq`, `h • resBq = ZMod q`, and `0 < D < q` with incongruence modulo `q`. -/
theorem lem33 {h a q : ℕ} {q₀ : ℝ} {r t : ℤ} (hh : 2 ≤ h)
    (hq0 : 10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) < q₀) (hq : q₀ ≤ (q : ℝ))
    (hr : r ≡ (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)])
    (ht : t ≡ (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q : ℤ)]) :
    t ≡ (h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)] ∧
    ({(((h - 1) * shiftBase h : ℕ) : ZMod q), ((h * shiftBase h : ℕ) : ZMod q)} :
      Finset (ZMod q)) ⊆ resRq h q ∧
    (0 < h * shiftBase h ∧ h * shiftBase h < h * shiftBase h + stepMq h q ∧
      h * shiftBase h + stepMq h q < q ∧ (0 : ZMod q) ∉ resBq h q) ∧
    (h • resBq h q = (Finset.Icc ((h : ℤ) ^ 2 * (shiftBase h : ℤ))
        ((h : ℤ) ^ 2 * (shiftBase h : ℤ) + (h : ℤ) * (stepMq h q : ℤ))).image
        (Int.cast : ℤ → ZMod q) ∧ ∀ x : ZMod q, x ∈ h • resBq h q) ∧
    (∀ (s : ℕ), 1 ≤ s → s ≤ h - 1 → ∀ (β : Fin s → ℤ) (γ : Fin (h - s) → ℤ),
      (∀ i, (h : ℤ) * (shiftBase h : ℤ) ≤ β i ∧
        β i ≤ (h : ℤ) * (shiftBase h : ℤ) + (stepMq h q : ℤ)) →
      (∀ j, ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) - 2 ≤ γ j ∧
        γ j ≤ (h : ℤ) * (shiftBase h : ℤ)) →
      let D : ℤ := ∑ i, β i + ∑ j, γ j - ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ)
      0 < D ∧ D < (q : ℤ) ∧ (h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j ≡ t + D [ZMOD (q : ℤ)] ∧
        ¬ ((h : ℤ) * (a : ℤ) + ∑ i, β i + ∑ j, γ j ≡ t [ZMOD (q : ℤ)])) := by
  have hlt : ((10 * h ^ 2 * shiftBase h : ℕ) : ℝ) < (q : ℝ) := by push_cast; exact hq0.trans_le hq
  have hq_nat : 10 * h ^ 2 * shiftBase h < q := Nat.cast_lt.mp hlt
  refine ⟨lem33_target_modEq (by omega) hr ht, lem33_pair_subset_resRq h q,
    lem33_stepMq_bounds hh hq_nat, ⟨lem33_nsmul_resBq_eq_image h q,
      lem33_mem_nsmul_resBq (by omega) (lt_of_le_of_lt (Nat.zero_le _) hq_nat)⟩,
    fun s hs1 hsp β γ hβ hγ ↦ ?_⟩
  obtain ⟨hD1, hD2⟩ := lem33_deviation hh hq_nat hs1 hsp hβ hγ
  obtain ⟨hc1, hc2⟩ := lem33_sum_not_modEq hh hq_nat hr ht hs1 hsp hβ hγ
  exact ⟨hD1, hD2, hc1, hc2⟩

end Papers.arxiv_2609_38865

