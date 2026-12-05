module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Berti, Francesco Ghisoni,
   "Efficient Complex-Valued State Preparation on Bucket Brigade QRAM", arXiv:2604.25644v1,
   https://arxiv.org/abs/2604.25644v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25644.BBQRAM
public import Papers.arxiv_2604_25644.Encodings
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment Tree, Angle Tree, Complex Angle Tree, Quantization, and BBQRAM Memory Layouts

This module formalizes Section 3.4 (`def:segment_tree`), Section 4.1 (`def:theta_precompute`,
`eq:ry_theta`, `def:angle_segment_tree`), Section 4.2 (`prop:angle_tree_mapping`), Section 5
(`eq:polar`, `eq:atan2`, `def:complex_segment_tree`), Section 5.1 (`prop:memory_layout_complex`),
and the nearest-grid fixed-point quantization bounds used in Equation `eq:prec_corr` of
*Efficient Complex-Valued State Preparation on Bucket Brigade QRAM* (`arXiv:2604.25644v1`) by
Alessandro Berti and Francesco Ghisoni.

## Main definitions

* `Papers.arxiv_2604_25644.segmentTree`: segment tree `T_{h,p}` of squared moduli
  (`def:segment_tree`).
* `Papers.arxiv_2604_25644.heapLevel`, `Papers.arxiv_2604_25644.heapPos`: level
  `l(z) = ⌊log_2 z⌋ + 1` and position `d(z) = z - 2^{⌊log_2 z⌋}`.
* `Papers.arxiv_2604_25644.precomputedAngle`: precomputed rotation angle `θ_z`
  (`def:theta_precompute`).
* `Papers.arxiv_2604_25644.angleTree`: angle tree `Θ_{h,p} = θ_{2^h + p}`
  (`def:angle_segment_tree`).
* `Papers.arxiv_2604_25644.entryPhase`, `Papers.arxiv_2604_25644.entryPhaseModTwoPi`,
  `Papers.arxiv_2604_25644.ComplexAngleTree`, `Papers.arxiv_2604_25644.complexAngleTree`:
  polar phase `φ_z ∈ (-π, π]`, modulo-`2π` phase `φ̄_z ∈ [0, 2π)`, and complex angle tree
  `Γ = (Θ, Φ)` (`def:complex_segment_tree`).
* `Papers.arxiv_2604_25644.circleDist`, `Papers.arxiv_2604_25644.nearestMagnitudeBits`,
  `Papers.arxiv_2604_25644.nearestPhaseBits`: circular distance `d_{2π}` and nearest-grid
  fixed-point encoders.
* `Papers.arxiv_2604_25644.angleMemoryCell`, `Papers.arxiv_2604_25644.realSignedMemoryCell`,
  `Papers.arxiv_2604_25644.complexMemoryCell`, `Papers.arxiv_2604_25644.angleTreeBBQRAM`,
  `Papers.arxiv_2604_25644.realSignedBBQRAM`, `Papers.arxiv_2604_25644.complexAngleTreeBBQRAM`:
  BBQRAM memory layouts (`prop:angle_tree_mapping`, `prop:memory_layout_complex`).

## Main results

* `Papers.arxiv_2604_25644.segmentTree_root`, `Papers.arxiv_2604_25644.segmentTree_leaf`,
  `Papers.arxiv_2604_25644.segmentTree_parent_eq_add_children`: structural identities of `T`.
* `Papers.arxiv_2604_25644.ryGate_precomputedAngle_eval_ket_false`: Equation `eq:ry_theta`.
* `Papers.arxiv_2604_25644.sqrt_segmentTree_mul_cos_half`,
  `Papers.arxiv_2604_25644.sqrt_segmentTree_mul_sin_half`: unconditional child-splitting
  identities including zero-weight subtrees.
* `Papers.arxiv_2604_25644.polar_decomposition`,
  `Papers.arxiv_2604_25644.abs_magnitudeDecode_nearestMagnitudeBits_sub_le`,
  `Papers.arxiv_2604_25644.circleDist_phaseDecode_nearestPhaseBits_le`: polar reconstruction and
  nearest-grid quantization bounds `δ_θ ≤ 2^{1 - t}` (`t ≥ 2`) and `δ_φ ≤ π 2^{-t}`.
* `Papers.arxiv_2604_25644.angle_tree_memory_layout`,
  `Papers.arxiv_2604_25644.real_signed_memory_layout`,
  `Papers.arxiv_2604_25644.complex_memory_layout`: Propositions `prop:angle_tree_mapping` and
  `prop:memory_layout_complex`.
-/

public section

namespace Papers.arxiv_2604_25644

open Cslib Cslib.Quantum Matrix Finset BigOperators Filter

/-! ### Segment tree of squared moduli (`def:segment_tree`) -/

/-- Segment tree of squared moduli (`def:segment_tree`): at height `h ∈ [0, k]` and position
`p ∈ [0, 2^h)`, stores `T_{h,p} = ∑_{z = p · K/2^h}^{(p+1) · K/2^h - 1} |a_z|^2`. -/
noncomputable def segmentTree {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (h p : ℕ) : ℝ :=
  ∑ z : Fin (2 ^ (m + n)),
    if p * 2 ^ (m + n - h) ≤ z.val ∧ z.val < (p + 1) * 2 ^ (m + n - h) then
      ‖rowMajorEntry A z‖ ^ 2
    else 0

/-- Every segment tree node value is nonnegative. -/
theorem segmentTree_nonneg {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (h p : ℕ) :
    0 ≤ segmentTree A h p :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Root value `T_{0,0} = ‖A‖_F^2` (`def:segment_tree`). -/
theorem segmentTree_root {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    segmentTree A 0 0 = frobeniusNormSq A := by
  rw [segmentTree, frobeniusNormSq_eq_sum_rowMajor]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Nat.sub_zero, zero_mul, Nat.zero_le, zero_add, one_mul, z.isLt, and_self, ↓reduceIte]

/-- Square root of the root node equals the Frobenius norm: `√(T_{0,0}) = ‖A‖_F`. -/
theorem sqrt_segmentTree_root {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    Real.sqrt (segmentTree A 0 0) = frobeniusNorm A := by
  rw [segmentTree_root, frobeniusNorm_eq_sqrt]

/-- Leaf value `T_{k, p} = |a_p|^2` (`def:segment_tree`). -/
theorem segmentTree_leaf {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (p : Fin (2 ^ (m + n))) :
    segmentTree A (m + n) p.val = ‖rowMajorEntry A p‖ ^ 2 := by
  rw [segmentTree]
  have hcond : ∀ z : Fin (2 ^ (m + n)),
      (p.val * 2 ^ (m + n - (m + n)) ≤ z.val ∧ z.val < (p.val + 1) * 2 ^ (m + n - (m + n))) ↔
        z = p := by
    intro z
    simp only [Nat.sub_self, pow_zero, mul_one, Fin.ext_iff]
    omega
  trans ∑ z : Fin (2 ^ (m + n)), if z = p then ‖rowMajorEntry A z‖ ^ 2 else 0
  · refine Finset.sum_congr rfl fun z _ ↦ if_congr (hcond z) rfl rfl
  · simp

/-- Parent-child relation `T_{h, p} = T_{h+1, 2p} + T_{h+1, 2p+1}` for `h < m + n`
(`def:segment_tree`). -/
theorem segmentTree_parent_eq_add_children {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {h : ℕ} (hh : h < m + n) (p : ℕ) :
    segmentTree A h p = segmentTree A (h + 1) (2 * p) + segmentTree A (h + 1) (2 * p + 1) := by
  rw [segmentTree, segmentTree, segmentTree, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpow : 2 ^ (m + n - h) = 2 * 2 ^ (m + n - (h + 1)) := by
    have hsub : m + n - h = (m + n - (h + 1)) + 1 := by omega
    rw [hsub, pow_succ, mul_comm]
  set s := 2 ^ (m + n - (h + 1))
  rw [hpow]
  by_cases h1 : 2 * p * s ≤ z.val ∧ z.val < (2 * p + 1) * s
  · have hp : p * (2 * s) ≤ z.val ∧ z.val < (p + 1) * (2 * s) := by
      constructor <;> nlinarith
    have h2 : ¬((2 * p + 1) * s ≤ z.val ∧ z.val < (2 * p + 1 + 1) * s) := by
      intro h; linarith
    simp [hp, h1, h2]
  · by_cases h2 : (2 * p + 1) * s ≤ z.val ∧ z.val < (2 * p + 1 + 1) * s
    · have hp : p * (2 * s) ≤ z.val ∧ z.val < (p + 1) * (2 * s) := by
        constructor <;> nlinarith
      simp [hp, h1, h2]
    · have hnp : ¬(p * (2 * s) ≤ z.val ∧ z.val < (p + 1) * (2 * s)) := by
        rintro ⟨hl, hu⟩
        by_cases hmid : z.val < (2 * p + 1) * s
        · exact h1 ⟨by linarith, hmid⟩
        · exact h2 ⟨by omega, by linarith⟩
      simp [hnp, h1, h2]

/-- Total number of nodes `∑_{h=0}^{k} 2^h` in a complete binary segment tree of depth `k`. -/
def segmentTreeNodeCount (k : ℕ) : ℕ :=
  ∑ h ∈ Finset.range (k + 1), 2 ^ h

/-- A segment tree for `K = 2^k` entries has `2K - 1` nodes. -/
theorem segmentTreeNodeCount_eq (k : ℕ) :
    segmentTreeNodeCount k = 2 * 2 ^ k - 1 := by
  induction k with
  | zero => simp [segmentTreeNodeCount]
  | succ k ih =>
    rw [segmentTreeNodeCount, Finset.sum_range_succ, ← segmentTreeNodeCount, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Building the segment tree bottom-up takes `O(K)` operations for `K = 2^k`. -/
theorem segmentTreeNodeCount_isBigO :
    (fun k : ℕ ↦ (segmentTreeNodeCount k : ℝ)) =O[atTop] (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards with k
  rw [segmentTreeNodeCount_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : 2 * 2 ^ k - 1 ≤ 2 * 2 ^ k := Nat.sub_le _ _
  have hle' : ((2 * 2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hle
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hle'
  exact hle'

/-! ### Heap level/position indexing (`l(z)`, `d(z)`) -/

/-- Level function `l(z) = ⌊log_2 z⌋ + 1` (Section 4.1). -/
def heapLevel (z : ℕ) : ℕ :=
  Nat.log 2 z + 1

/-- Position function `d(z) = z - 2^{⌊log_2 z⌋}` (Section 4.1). -/
def heapPos (z : ℕ) : ℕ :=
  z - 2 ^ Nat.log 2 z

/-- For `p < 2^h`, `Nat.log 2 (2^h + p) = h`. -/
theorem log_two_pow_add {h p : ℕ} (hp : p < 2 ^ h) :
    Nat.log 2 (2 ^ h + p) = h := by
  refine le_antisymm ?_ ?_
  · exact Nat.lt_succ_iff.mp <| Nat.log_lt_of_lt_pow (by positivity) (by rw [pow_succ]; omega)
  · exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _)

/-- For `p < 2^h`, `l(2^h + p) = h + 1`. -/
theorem heapLevel_two_pow_add {h p : ℕ} (hp : p < 2 ^ h) :
    heapLevel (2 ^ h + p) = h + 1 := by
  simp [heapLevel, log_two_pow_add hp]

/-- For `p < 2^h`, `d(2^h + p) = p`. -/
theorem heapPos_two_pow_add {h p : ℕ} (hp : p < 2 ^ h) :
    heapPos (2 ^ h + p) = p := by
  simp [heapPos, log_two_pow_add hp]

/-- Reconstruction `2^{l(z) - 1} + d(z) = z` for all `z ≥ 1`. -/
theorem two_pow_add_heapPos {z : ℕ} (hz : 1 ≤ z) :
    2 ^ (heapLevel z - 1) + heapPos z = z := by
  simp only [heapLevel, heapPos, Nat.add_sub_cancel]
  exact Nat.add_sub_of_le (Nat.pow_log_le_self 2 (by omega))

/-- Bound `d(z) < 2^{l(z) - 1}` for all `z ≥ 1`. -/
theorem heapPos_lt {z : ℕ} (hz : 1 ≤ z) :
    heapPos z < 2 ^ (heapLevel z - 1) := by
  simp only [heapLevel, heapPos, Nat.add_sub_cancel]
  have hlt : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
  rw [pow_succ] at hlt
  omega

/-- Bound `l(z) ≤ k` for `1 ≤ z < 2^k`. -/
theorem heapLevel_le {k z : ℕ} (hz1 : 1 ≤ z) (hzk : z < 2 ^ k) :
    heapLevel z ≤ k := by
  simp only [heapLevel]
  exact Nat.log_lt_of_lt_pow (by omega) hzk

/-! ### Precomputed angles (`def:theta_precompute`) and angle tree (`def:angle_segment_tree`) -/

/-- Left child weight `T_L(z) = T_{l(z), 2 d(z)}` (`def:theta_precompute`). -/
noncomputable def segmentTreeLeft {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : ℕ) : ℝ :=
  segmentTree A (heapLevel z) (2 * heapPos z)

/-- Right child weight `T_R(z) = T_{l(z), 2 d(z) + 1}` (`def:theta_precompute`). -/
noncomputable def segmentTreeRight {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : ℕ) : ℝ :=
  segmentTree A (heapLevel z) (2 * heapPos z + 1)

/-- Left child weight at heap index `2^h + p` (`p < 2^h`) equals `T_{h + 1, 2p}`. -/
theorem segmentTreeLeft_two_pow_add {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {h p : ℕ} (hp : p < 2 ^ h) :
    segmentTreeLeft A (2 ^ h + p) = segmentTree A (h + 1) (2 * p) := by
  simp [segmentTreeLeft, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]

/-- Right child weight at heap index `2^h + p` (`p < 2^h`) equals `T_{h + 1, 2p + 1}`. -/
theorem segmentTreeRight_two_pow_add {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {h p : ℕ} (hp : p < 2 ^ h) :
    segmentTreeRight A (2 ^ h + p) = segmentTree A (h + 1) (2 * p + 1) := by
  simp [segmentTreeRight, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]

/-- `T_L(z) + T_R(z) = T_{l(z) - 1, d(z)}` for every internal cell index `1 ≤ z < 2^{m+n}`. -/
theorem segmentTreeLeft_add_right {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {z : ℕ} (hz1 : 1 ≤ z) (hzk : z < 2 ^ (m + n)) :
    segmentTreeLeft A z + segmentTreeRight A z =
      segmentTree A (heapLevel z - 1) (heapPos z) := by
  have hle : heapLevel z ≤ m + n := heapLevel_le hz1 hzk
  have hlt : heapLevel z - 1 < m + n := by
    simp only [heapLevel, Nat.add_sub_cancel] at hle ⊢
    omega
  have heq : heapLevel z - 1 + 1 = heapLevel z := by simp [heapLevel]
  rw [segmentTree_parent_eq_add_children A hlt (heapPos z), heq, segmentTreeLeft, segmentTreeRight]

/-- Precomputed rotation angle (`def:theta_precompute`):
`θ_z = 2 arcsin(√(T_R(z) / (T_L(z) + T_R(z))))` when `T_L(z) + T_R(z) > 0`, and `0` otherwise. -/
noncomputable def precomputedAngle {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : ℕ) : ℝ :=
  if 0 < segmentTreeLeft A z + segmentTreeRight A z then
    2 * Real.arcsin
      (Real.sqrt (segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z)))
  else 0

/-- When both child subtrees have zero weight, the precomputed angle defaults to `0`. -/
theorem precomputedAngle_eq_zero_of_add_eq_zero {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) {z : ℕ}
    (hz : segmentTreeLeft A z + segmentTreeRight A z = 0) :
    precomputedAngle A z = 0 := by
  simp [precomputedAngle, hz]

/-- Every precomputed rotation angle lies in `[0, π]`. -/
theorem precomputedAngle_mem_Icc {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : ℕ) :
    precomputedAngle A z ∈ Set.Icc 0 Real.pi := by
  unfold precomputedAngle
  split_ifs with hpos
  · have hL : 0 ≤ segmentTreeLeft A z := segmentTree_nonneg A _ _
    have hR : 0 ≤ segmentTreeRight A z := segmentTree_nonneg A _ _
    have hfrac_nonneg : 0 ≤ segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z) :=
      div_nonneg hR hpos.le
    have hfrac_le : segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (segmentTreeRight A z /
        (segmentTreeLeft A z + segmentTreeRight A z)) := Real.sqrt_nonneg _
    have hsqrt_le : Real.sqrt (segmentTreeRight A z /
        (segmentTreeLeft A z + segmentTreeRight A z)) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hfrac_le
    constructor
    · have : 0 ≤ Real.arcsin (Real.sqrt (segmentTreeRight A z /
          (segmentTreeLeft A z + segmentTreeRight A z))) :=
        Real.arcsin_nonneg.mpr hsqrt_nonneg
      linarith
    · have : Real.arcsin (Real.sqrt (segmentTreeRight A z /
          (segmentTreeLeft A z + segmentTreeRight A z))) ≤ Real.pi / 2 :=
        Real.arcsin_le_pi_div_two _
      linarith
  · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- `sin(θ_z / 2) = √(T_R(z) / (T_L(z) + T_R(z)))` whenever `T_L(z) + T_R(z) > 0`. -/
theorem sin_half_precomputedAngle {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : ℕ)
    (hpos : 0 < segmentTreeLeft A z + segmentTreeRight A z) :
    Real.sin (precomputedAngle A z / 2) =
      Real.sqrt (segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z)) := by
  have hL : 0 ≤ segmentTreeLeft A z := segmentTree_nonneg A _ _
  have hR : 0 ≤ segmentTreeRight A z := segmentTree_nonneg A _ _
  have hfrac_le : segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  have hsqrt_le : Real.sqrt (segmentTreeRight A z /
      (segmentTreeLeft A z + segmentTreeRight A z)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hfrac_le
  have hsqrt_ge : -1 ≤ Real.sqrt (segmentTreeRight A z /
      (segmentTreeLeft A z + segmentTreeRight A z)) := by
    have hnn := Real.sqrt_nonneg (segmentTreeRight A z /
      (segmentTreeLeft A z + segmentTreeRight A z))
    linarith
  unfold precomputedAngle
  rw [ite_eq_left hpos, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.sin_arcsin hsqrt_ge hsqrt_le

/-- `cos(θ_z / 2) = √(T_L(z) / (T_L(z) + T_R(z)))` whenever `T_L(z) + T_R(z) > 0`. -/
theorem cos_half_precomputedAngle {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : ℕ)
    (hpos : 0 < segmentTreeLeft A z + segmentTreeRight A z) :
    Real.cos (precomputedAngle A z / 2) =
      Real.sqrt (segmentTreeLeft A z / (segmentTreeLeft A z + segmentTreeRight A z)) := by
  have hL : 0 ≤ segmentTreeLeft A z := segmentTree_nonneg A _ _
  have hR : 0 ≤ segmentTreeRight A z := segmentTree_nonneg A _ _
  have hfrac_nonneg : 0 ≤ segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z) :=
    div_nonneg hR hpos.le
  unfold precomputedAngle
  rw [ite_eq_left hpos, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arcsin,
    Real.sq_sqrt hfrac_nonneg]
  congr 1
  field_simp [hpos.ne']
  ring

/-- **Equation `eq:ry_theta`**: when `T_L(z) + T_R(z) > 0`,
`R_y(θ_z)|0⟩ = √(T_L(z)/(T_L(z)+T_R(z)))|0⟩ + √(T_R(z)/(T_L(z)+T_R(z)))|1⟩`. -/
theorem ryGate_precomputedAngle_eval_ket_false {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : ℕ)
    (hpos : 0 < segmentTreeLeft A z + segmentTreeRight A z) :
    (PlacedGate.mk 1 (ryGate (precomputedAngle A z)) (singleWireEmb 0)).eval
        (ket (fun _ : Fin 1 ↦ false)) =
      (Real.sqrt (segmentTreeLeft A z / (segmentTreeLeft A z + segmentTreeRight A z)) : ℂ) •
        ket (fun _ : Fin 1 ↦ false) +
      (Real.sqrt (segmentTreeRight A z / (segmentTreeLeft A z + segmentTreeRight A z)) : ℂ) •
        ket (fun _ : Fin 1 ↦ true) := by
  rw [placedSingle_eval_ket]
  simp only [ryGate_apply, cos_half_precomputedAngle A z hpos, sin_half_precomputedAngle A z hpos]
  have hf : Function.update (fun _ : Fin 1 ↦ false) 0 false = fun _ ↦ false := by
    funext i; fin_cases i; rfl
  have ht : Function.update (fun _ : Fin 1 ↦ false) 0 true = fun _ ↦ true := by
    funext i; fin_cases i; rfl
  rw [hf, ht]

/-- Angle tree (`def:angle_segment_tree`): for `h ∈ [0, k - 1]` and `p ∈ [0, 2^h)`, stores
`Θ_{h, p} = θ_{2^h + p}`. -/
noncomputable def angleTree {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (h p : ℕ) : ℝ :=
  precomputedAngle A (2 ^ h + p)

/-- Explicit relation `Θ_{h, p} = θ_{2^h + p}` (`def:angle_segment_tree`). -/
theorem angleTree_eq_precomputedAngle {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (h p : ℕ) :
    angleTree A h p = precomputedAngle A (2 ^ h + p) := by
  unfold angleTree
  rfl

/-- Number of nodes `∑_{h=0}^{k-1} 2^h` in an angle tree of depth `k - 1`. -/
def angleTreeNodeCount (k : ℕ) : ℕ :=
  ∑ h ∈ Finset.range k, 2 ^ h

/-- The angle tree for `K = 2^k` entries has `K - 1` nodes (`def:angle_segment_tree`). -/
theorem angleTreeNodeCount_eq (k : ℕ) :
    angleTreeNodeCount k = 2 ^ k - 1 := by
  induction k with
  | zero => simp [angleTreeNodeCount]
  | succ k ih =>
    rw [angleTreeNodeCount, Finset.sum_range_succ, ← angleTreeNodeCount, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Every angle tree entry lies in `[0, π]`. -/
theorem angleTree_mem_Icc {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (h p : ℕ) :
    angleTree A h p ∈ Set.Icc 0 Real.pi :=
  precomputedAngle_mem_Icc A (2 ^ h + p)

/-- Unconditional left-child splitting identity (valid even when `T_{h,p} = 0`):
`√(T_{h,p}) · cos(Θ_{h,p} / 2) = √(T_{h+1, 2p})`. -/
theorem sqrt_segmentTree_mul_cos_half {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {h p : ℕ} (hh : h < m + n) (hp : p < 2 ^ h) :
    Real.sqrt (segmentTree A h p) * Real.cos (angleTree A h p / 2) =
      Real.sqrt (segmentTree A (h + 1) (2 * p)) := by
  have hL : segmentTreeLeft A (2 ^ h + p) = segmentTree A (h + 1) (2 * p) := by
    simp [segmentTreeLeft, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]
  have hR : segmentTreeRight A (2 ^ h + p) = segmentTree A (h + 1) (2 * p + 1) := by
    simp [segmentTreeRight, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]
  have hsum : segmentTreeLeft A (2 ^ h + p) + segmentTreeRight A (2 ^ h + p) =
      segmentTree A h p := by
    rw [hL, hR, ← segmentTree_parent_eq_add_children A hh p]
  have hLnn : 0 ≤ segmentTree A (h + 1) (2 * p) := segmentTree_nonneg A _ _
  have hRnn : 0 ≤ segmentTree A (h + 1) (2 * p + 1) := segmentTree_nonneg A _ _
  by_cases hpos : 0 < segmentTree A h p
  · rw [angleTree, cos_half_precomputedAngle A (2 ^ h + p) (by rwa [hsum]), hsum, hL,
      ← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  · have hzero : segmentTree A h p = 0 := le_antisymm (not_lt.mp hpos) (segmentTree_nonneg A _ _)
    have hL0 : segmentTree A (h + 1) (2 * p) = 0 := by linarith [hsum, hL, hR]
    simp [hzero, hL0]

/-- Unconditional right-child splitting identity (valid even when `T_{h,p} = 0`):
`√(T_{h,p}) · sin(Θ_{h,p} / 2) = √(T_{h+1, 2p+1})`. -/
theorem sqrt_segmentTree_mul_sin_half {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {h p : ℕ} (hh : h < m + n) (hp : p < 2 ^ h) :
    Real.sqrt (segmentTree A h p) * Real.sin (angleTree A h p / 2) =
      Real.sqrt (segmentTree A (h + 1) (2 * p + 1)) := by
  have hL : segmentTreeLeft A (2 ^ h + p) = segmentTree A (h + 1) (2 * p) := by
    simp [segmentTreeLeft, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]
  have hR : segmentTreeRight A (2 ^ h + p) = segmentTree A (h + 1) (2 * p + 1) := by
    simp [segmentTreeRight, heapLevel_two_pow_add hp, heapPos_two_pow_add hp]
  have hsum : segmentTreeLeft A (2 ^ h + p) + segmentTreeRight A (2 ^ h + p) =
      segmentTree A h p := by
    rw [hL, hR, ← segmentTree_parent_eq_add_children A hh p]
  have hLnn : 0 ≤ segmentTree A (h + 1) (2 * p) := segmentTree_nonneg A _ _
  have hRnn : 0 ≤ segmentTree A (h + 1) (2 * p + 1) := segmentTree_nonneg A _ _
  by_cases hpos : 0 < segmentTree A h p
  · rw [angleTree, sin_half_precomputedAngle A (2 ^ h + p) (by rwa [hsum]), hsum, hR,
      ← Real.sqrt_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
  · have hzero : segmentTree A h p = 0 := le_antisymm (not_lt.mp hpos) (segmentTree_nonneg A _ _)
    have hR0 : segmentTree A (h + 1) (2 * p + 1) = 0 := by linarith [hsum, hL, hR]
    simp [hzero, hR0]

/-! ### Polar decomposition and complex angle tree (`def:complex_segment_tree`) -/

/-- Polar phase `φ = atan2(Im(a), Re(a)) ∈ (-π, π]` (`eq:atan2`), equal to `Complex.arg a`
with `entryPhase 0 = 0`. -/
noncomputable def entryPhase (a : ℂ) : ℝ :=
  Complex.arg a

/-- Modulo-`2π` phase representative `φ̄ = φ mod 2π ∈ [0, 2π)` stored in BBQRAM memory. -/
noncomputable def entryPhaseModTwoPi (a : ℂ) : ℝ :=
  if 0 ≤ a.arg then a.arg else a.arg + 2 * Real.pi

/-- `entryPhase a` lies in `(-π, π]`. -/
theorem entryPhase_mem_Ioc (a : ℂ) : entryPhase a ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg a, Complex.arg_le_pi a⟩

/-- Zero-entry phase convention: `entryPhase 0 = 0`. -/
@[simp]
theorem entryPhase_zero : entryPhase 0 = 0 :=
  Complex.arg_zero

/-- Zero-entry modulo-`2π` phase convention: `entryPhaseModTwoPi 0 = 0`. -/
@[simp]
theorem entryPhaseModTwoPi_zero : entryPhaseModTwoPi 0 = 0 := by
  simp [entryPhaseModTwoPi]

/-- `entryPhaseModTwoPi a` lies in `[0, 2π)`. -/
theorem entryPhaseModTwoPi_mem_Ico (a : ℂ) :
    entryPhaseModTwoPi a ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold entryPhaseModTwoPi
  have hlt := Complex.neg_pi_lt_arg a
  have hle := Complex.arg_le_pi a
  have hpi := Real.pi_pos
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- `e^{i φ̄} = e^{i φ}` (`2π`-periodicity of the phase factor). -/
theorem exp_I_mul_entryPhaseModTwoPi (a : ℂ) :
    Complex.exp (Complex.I * (entryPhaseModTwoPi a : ℂ)) =
      Complex.exp (Complex.I * (a.arg : ℂ)) := by
  unfold entryPhaseModTwoPi
  split_ifs with h
  · rfl
  · rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      push_cast
      rw [show Complex.I * (2 * ↑Real.pi) = 2 * ↑Real.pi * Complex.I by ring]
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]

/-- **Equation `eq:polar`**: polar reconstruction `|a| · e^{i φ̄} = a` for every `a ∈ ℂ`
(including `a = 0`). -/
theorem polar_decomposition (a : ℂ) :
    (‖a‖ : ℂ) * Complex.exp (Complex.I * (entryPhaseModTwoPi a : ℂ)) = a := by
  rw [exp_I_mul_entryPhaseModTwoPi, mul_comm Complex.I (a.arg : ℂ)]
  exact Complex.norm_mul_exp_arg_mul_I a

/-- When `Complex.arg a ≥ 0`, `entryPhaseModTwoPi a = Complex.arg a`. -/
theorem entryPhaseModTwoPi_of_arg_nonneg {a : ℂ} (h : 0 ≤ a.arg) :
    entryPhaseModTwoPi a = a.arg := by
  simp [entryPhaseModTwoPi, h]

/-- When `Complex.arg a < 0`, `entryPhaseModTwoPi a = Complex.arg a + 2π`. -/
theorem entryPhaseModTwoPi_of_arg_neg {a : ℂ} (h : a.arg < 0) :
    entryPhaseModTwoPi a = a.arg + 2 * Real.pi := by
  simp [entryPhaseModTwoPi, not_le.mpr h]

/-- Real nonnegative specialization: `φ̄ = 0` for `x ≥ 0`. -/
theorem entryPhaseModTwoPi_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    entryPhaseModTwoPi (x : ℂ) = 0 := by
  simp [entryPhaseModTwoPi, Complex.arg_ofReal_of_nonneg hx]

/-- Real negative specialization: `φ̄ = π` for `x < 0`. -/
theorem entryPhaseModTwoPi_ofReal_neg {x : ℝ} (hx : x < 0) :
    entryPhaseModTwoPi (x : ℂ) = Real.pi := by
  have harg : Complex.arg (x : ℂ) = Real.pi := Complex.arg_ofReal_of_neg hx
  simp [entryPhaseModTwoPi, harg, Real.pi_pos.le]

/-- One-bit sign field `s_z = 1[a_z < 0]` for real signed data (`cor:real_signed`). -/
noncomputable def realSignBit (a : ℝ) : Bool :=
  decide (a < 0)

/-- `realSignBit a = true` iff `a < 0`. -/
theorem realSignBit_eq_true_iff (a : ℝ) : realSignBit a = true ↔ a < 0 := by
  simp [realSignBit]

/-- Signed real reconstruction `|a| · (-1)^{s} = a` for all `a ∈ ℝ`. -/
theorem real_signed_reconstruction (a : ℝ) :
    (‖(a : ℂ)‖ : ℂ) * (if realSignBit a then (-1 : ℂ) else 1) = (a : ℂ) := by
  simp only [Complex.norm_real, Real.norm_eq_abs, realSignBit, decide_eq_true_eq]
  split_ifs with h
  · rw [abs_of_neg h]; push_cast; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- Complex angle tree `Γ = (Θ, Φ)` (`def:complex_segment_tree`), pairing the magnitude angle tree
`Θ` with the `K`-entry leaf phase layer `Φ = (φ̄_0, …, φ̄_{K-1})`. -/
@[ext]
structure ComplexAngleTree (m n : ℕ) where
  /-- Internal amplitude-splitting angle tree `Θ_{h, p}`. -/
  theta : ℕ → ℕ → ℝ
  /-- Leaf phase layer `Φ_z = φ̄_z ∈ [0, 2π)`. -/
  phi : Fin (2 ^ (m + n)) → ℝ

/-- The complex angle tree `Γ = (Θ, Φ)` associated with a complex matrix `A`
(`def:complex_segment_tree`). -/
noncomputable def complexAngleTree {m n : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : ComplexAngleTree m n where
  theta := angleTree A
  phi z := entryPhaseModTwoPi (rowMajorEntry A z)

/-! ### Circular distance and nearest-grid fixed-point quantization (`eq:prec_corr`) -/

/-- Circular distance `d_{2π}(α, β) = |(α - β) mod 2π| ∈ [0, π]` using `Real.Angle.toReal`. -/
noncomputable def circleDist (α β : ℝ) : ℝ :=
  |((α - β : ℝ) : Real.Angle).toReal|

/-- `circleDist` is nonnegative. -/
theorem circleDist_nonneg (α β : ℝ) : 0 ≤ circleDist α β :=
  abs_nonneg _

private theorem angle_coe_int_mul_two_pi (q : ℤ) :
    (((q : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) = 0 := by
  rw [← Real.Angle.coe_zero, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨q, by ring⟩

private theorem angle_abs_toReal_le_abs (x : ℝ) :
    |((x : ℝ) : Real.Angle).toReal| ≤ |x| := by
  by_cases hle : |x| ≤ Real.pi
  · rw [abs_le] at hle
    by_cases hneg : x = -Real.pi
    · subst hneg
      have hcoe : ((-Real.pi : ℝ) : Real.Angle) = (Real.pi : Real.Angle) := by
        rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
        exact ⟨-1, by ring⟩
      rw [hcoe, Real.Angle.toReal_pi, abs_neg, abs_of_pos Real.pi_pos]
    · have hgt : -Real.pi < x := lt_of_le_of_ne hle.1 (Ne.symm hneg)
      rw [Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hgt, hle.2⟩]
  · exact le_trans (Real.Angle.abs_toReal_le_pi _) (le_of_not_ge hle)

/-- `circleDist α β` is bounded above by `|α - β - q · 2π|` for every integer `q`. -/
theorem circleDist_le_abs_sub_int_mul_two_pi (α β : ℝ) (q : ℤ) :
    circleDist α β ≤ |α - β - (q : ℝ) * (2 * Real.pi)| := by
  have hcoe : ((α - β : ℝ) : Real.Angle) =
      ((α - β - (q : ℝ) * (2 * Real.pi) : ℝ) : Real.Angle) := by
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨q, by ring⟩
  rw [circleDist, hcoe]
  exact angle_abs_toReal_le_abs _

/-- `circleDist α β ≤ |α - β|`. -/
theorem circleDist_le_abs_sub (α β : ℝ) : circleDist α β ≤ |α - β| := by
  simpa using circleDist_le_abs_sub_int_mul_two_pi α β 0

/-- `circleDist` is invariant under shifting the first argument by integer multiples of `2π`. -/
theorem circleDist_add_int_mul_two_pi (α β : ℝ) (q : ℤ) :
    circleDist (α + (q : ℝ) * (2 * Real.pi)) β = circleDist α β := by
  unfold circleDist
  congr 2
  rw [show α + (q : ℝ) * (2 * Real.pi) - β = (α - β) + (q : ℝ) * (2 * Real.pi) by ring,
    Real.Angle.coe_add, angle_coe_int_mul_two_pi, add_zero]

/-- Distance between unit-circle phases is bounded by `circleDist`:
`‖e^{i α} - e^{i β}‖ ≤ d_{2π}(α, β)`. -/
theorem norm_exp_I_sub_exp_I_le_circleDist (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤
      circleDist α β := by
  set δ := ((α - β : ℝ) : Real.Angle).toReal
  have hcoe : (δ : Real.Angle) = ((α - β : ℝ) : Real.Angle) := Real.Angle.coe_toReal _
  obtain ⟨q, hq⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcoe
  have hα : α = β + δ + ((-q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; linarith
  have hexp : Complex.exp (Complex.I * (α : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [hα]
    push_cast
    rw [show Complex.I * (↑β + ↑δ + (-↑q) * (2 * ↑Real.pi)) =
        Complex.I * ↑β + Complex.I * ↑δ + ((-q : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp, show Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (δ : ℂ)) -
      Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * (δ : ℂ)) - 1) by ring,
    norm_mul, mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  have hchord : ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖ = 2 * |Real.sin (δ / 2)| := by
    have hsplit : Complex.exp (Complex.I * (δ : ℂ)) - 1 =
        Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      congr 2
      push_cast
      ring
    rw [hsplit, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((δ / 2 : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.I * (Real.sin (δ / 2) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((δ / 2 : ℝ) : ℂ) * Complex.I) =
        (-((δ / 2 : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hchord, circleDist]
  have hsin_le : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith

/-- Nearest-grid unsigned index in `Fin (2 ^ t)` for a magnitude angle `θ` with spacing
`Δ_θ = 2^{2 - t}`. -/
noncomputable def nearestMagnitudeIdx (t : ℕ) (θ : ℝ) : Fin (2 ^ t) :=
  ⟨min (Int.toNat ⌊θ * (2 : ℝ) ^ ((t : ℤ) - 2) + 1 / 2⌋) (2 ^ t - 1), by
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    exact lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hpos Nat.zero_lt_one)⟩

/-- Nearest-grid `t`-bit encoding of a magnitude angle `θ ∈ [0, π]` with spacing
`Δ_θ = 2^{2 - t}`. -/
noncomputable def nearestMagnitudeBits (t : ℕ) (θ : ℝ) : BitString t :=
  (BitString.equivFin t).symm (nearestMagnitudeIdx t θ)

/-- Nearest-grid quantization error for magnitude angles (`eq:prec_corr`): for `t ≥ 2` and
`θ ∈ [0, π]`, `|magnitudeDecode t (nearestMagnitudeBits t θ) - θ| ≤ 2^{1 - t}`. -/
theorem abs_magnitudeDecode_nearestMagnitudeBits_sub_le {t : ℕ} (ht : 2 ≤ t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    |magnitudeDecode t (nearestMagnitudeBits t θ) - θ| ≤ (2 : ℝ) ^ (1 - (t : ℤ)) := by
  rw [nearestMagnitudeBits, magnitudeDecode_eq_mul, Equiv.apply_symm_apply]
  set s : ℝ := (2 : ℝ) ^ (2 - (t : ℤ))
  have hs_pos : 0 < s := zpow_pos (by norm_num) _
  have hs_inv : (2 : ℝ) ^ ((t : ℤ) - 2) = s⁻¹ := by
    rw [show ((t : ℤ) - 2) = -(2 - (t : ℤ)) by ring, _root_.zpow_neg]
  set u : ℝ := θ * (2 : ℝ) ^ ((t : ℤ) - 2)
  have hu_nonneg : 0 ≤ u := mul_nonneg hθ.1 (zpow_pos (by norm_num) _).le
  have hfloor_nonneg : 0 ≤ ⌊u + 1 / 2⌋ := Int.floor_nonneg.mpr (by linarith)
  set r : ℕ := Int.toNat ⌊u + 1 / 2⌋
  have hr_cast : (r : ℝ) = (⌊u + 1 / 2⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfloor_nonneg
  have hpi_lt : Real.pi < (7 : ℝ) / 2 := by linarith [Real.pi_lt_d2]
  have hs_le_one : s ≤ 1 := by
    have hexp : 2 - (t : ℤ) ≤ 0 := by omega
    calc s = (2 : ℝ) ^ (2 - (t : ℤ)) := rfl
      _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = 1 := by norm_num
  have hpow_mul : (2 : ℝ) ^ t * s = 4 := by
    rw [show (2 : ℝ) ^ t = (2 : ℝ) ^ (t : ℤ) from (zpow_natCast 2 t).symm,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (t : ℤ) + (2 - (t : ℤ)) = 2 by ring]
    norm_num
  have hu_lt : u + 1 / 2 < (2 : ℝ) ^ t := by
    have hθ_lt : θ < 4 - s / 2 := by linarith [hθ.2]
    have hmul : θ * s⁻¹ < (4 - s / 2) * s⁻¹ := mul_lt_mul_of_pos_right hθ_lt (inv_pos.mpr hs_pos)
    have h1 : (4 - s / 2) * s⁻¹ = (2 : ℝ) ^ t - 1 / 2 := by
      have h4 : 4 * s⁻¹ = (2 : ℝ) ^ t := by
        rw [← hpow_mul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
      have hs' : s / 2 * s⁻¹ = 1 / 2 := by field_simp [hs_pos.ne']
      linarith [sub_mul 4 (s / 2) s⁻¹]
    have hu_eq : u = θ * s⁻¹ := by simp only [u, hs_inv]
    linarith
  have hr_le : r ≤ 2 ^ t - 1 := by
    have hlt_int : ⌊u + 1 / 2⌋ < (2 ^ t : ℤ) := by
      have hfl : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le _
      have hcast : ((⌊u + 1 / 2⌋ : ℤ) : ℝ) < ((2 ^ t : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have hlt_nat : r < 2 ^ t := by
      have : (r : ℤ) < (2 ^ t : ℤ) := by
        rw [Int.toNat_of_nonneg hfloor_nonneg]; exact hlt_int
      exact_mod_cast this
    omega
  change |((min r (2 ^ t - 1) : ℕ) : ℝ) * s - θ| ≤ (2 : ℝ) ^ (1 - (t : ℤ))
  rw [Nat.min_eq_left hr_le, hr_cast]
  have hdiff : |(⌊u + 1 / 2⌋ : ℝ) - u| ≤ 1 / 2 := by
    have h1 : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le _
    have h2 : u + 1 / 2 - 1 < (⌊u + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [abs_le]
    constructor <;> linarith
  have hθ_eq : θ = u * s := by
    rw [show u = θ * s⁻¹ from by simp only [u, hs_inv], mul_assoc,
      inv_mul_cancel₀ hs_pos.ne', mul_one]
  rw [hθ_eq, ← sub_mul, abs_mul, abs_of_pos hs_pos]
  have hhalf : (1 / 2 : ℝ) * s = (2 : ℝ) ^ (1 - (t : ℤ)) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  rw [← hhalf]
  exact mul_le_mul_of_nonneg_right hdiff hs_pos.le

/-- Nearest-grid unsigned index in `Fin (2 ^ t)` for a phase `φ` modulo `2π` with spacing
`Δ_φ = 2π / 2^t`. -/
noncomputable def nearestPhaseIdx (t : ℕ) (φ : ℝ) : Fin (2 ^ t) :=
  ⟨Int.toNat (⌊φ / (2 * Real.pi / (2 : ℝ) ^ t) + 1 / 2⌋ % ((2 ^ t : ℕ) : ℤ)), by
    have hpos : (0 : ℤ) < ((2 ^ t : ℕ) : ℤ) := by positivity
    have hnn : 0 ≤ ⌊φ / (2 * Real.pi / (2 : ℝ) ^ t) + 1 / 2⌋ % ((2 ^ t : ℕ) : ℤ) :=
      Int.emod_nonneg _ hpos.ne'
    have hlt : ⌊φ / (2 * Real.pi / (2 : ℝ) ^ t) + 1 / 2⌋ % ((2 ^ t : ℕ) : ℤ) <
        ((2 ^ t : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hpos
    omega⟩

/-- Nearest-grid `t`-bit modulo-`2π` encoding of a phase `φ ∈ ℝ` with spacing `Δ_φ = 2π / 2^t`. -/
noncomputable def nearestPhaseBits (t : ℕ) (φ : ℝ) : BitString t :=
  (BitString.equivFin t).symm (nearestPhaseIdx t φ)

/-- Nearest-grid quantization error for phases (`eq:prec_corr`): for all `t : ℕ` and `φ ∈ ℝ`,
`d_{2π}(phaseDecode t (nearestPhaseBits t φ), φ) ≤ π / 2^t`. -/
theorem circleDist_phaseDecode_nearestPhaseBits_le (t : ℕ) (φ : ℝ) :
    circleDist (phaseDecode t (nearestPhaseBits t φ)) φ ≤ Real.pi / (2 : ℝ) ^ t := by
  rw [nearestPhaseBits, phaseDecode_eq_mul, Equiv.apply_symm_apply]
  set Δ : ℝ := 2 * Real.pi / (2 : ℝ) ^ t
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ t := pow_pos (by norm_num) t
  have hΔ_pos : 0 < Δ := div_pos Real.two_pi_pos hpow_pos
  set q : ℤ := ⌊φ / Δ + 1 / 2⌋
  set M : ℤ := ((2 ^ t : ℕ) : ℤ)
  have hM_pos : 0 < M := by positivity
  have hmod_nn : 0 ≤ q % M := Int.emod_nonneg q hM_pos.ne'
  have hcast : ((Int.toNat (q % M) : ℕ) : ℝ) = ((q % M : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hmod_nn
  change circleDist (((Int.toNat (q % M) : ℕ) : ℝ) * Δ) φ ≤ Real.pi / (2 : ℝ) ^ t
  rw [hcast]
  have hdiv : q = M * (q / M) + q % M := (Int.mul_ediv_add_emod q M).symm
  have hshift : ((q % M : ℤ) : ℝ) * Δ - φ - (-(q / M) : ℤ) * (2 * Real.pi) =
      (q : ℝ) * Δ - φ := by
    have hMΔ : (M : ℝ) * Δ = 2 * Real.pi := by
      simp only [M, Δ]
      push_cast
      exact mul_div_cancel₀ (2 * Real.pi) hpow_pos.ne'
    have hq_real : (q : ℝ) = (M : ℝ) * ((q / M : ℤ) : ℝ) + ((q % M : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    have htmp : (M : ℝ) * ((q / M : ℤ) : ℝ) * Δ = ((q / M : ℤ) : ℝ) * (2 * Real.pi) := by
      calc (M : ℝ) * ((q / M : ℤ) : ℝ) * Δ = ((q / M : ℤ) : ℝ) * ((M : ℝ) * Δ) := by ring
        _ = ((q / M : ℤ) : ℝ) * (2 * Real.pi) := by rw [hMΔ]
    rw [hq_real, add_mul, htmp]
    push_cast
    ring
  calc circleDist (((q % M : ℤ) : ℝ) * Δ) φ
      ≤ |((q % M : ℤ) : ℝ) * Δ - φ - (-(q / M) : ℤ) * (2 * Real.pi)| :=
        circleDist_le_abs_sub_int_mul_two_pi _ _ (-(q / M))
    _ = |(q : ℝ) * Δ - φ| := by rw [hshift]
    _ = |((q : ℝ) - φ / Δ) * Δ| := by
        congr 1; rw [sub_mul, div_mul_cancel₀ _ hΔ_pos.ne']
    _ = |(q : ℝ) - φ / Δ| * Δ := by rw [abs_mul, abs_of_pos hΔ_pos]
    _ ≤ (1 / 2 : ℝ) * Δ := by
        refine mul_le_mul_of_nonneg_right ?_ hΔ_pos.le
        have h1 : (q : ℝ) ≤ φ / Δ + 1 / 2 := Int.floor_le _
        have h2 : φ / Δ + 1 / 2 - 1 < (q : ℝ) := Int.sub_one_lt_floor _
        rw [abs_le]
        constructor <;> linarith
    _ = Real.pi / (2 : ℝ) ^ t := by simp only [Δ]; ring

/-! ### BBQRAM memory layouts (`prop:angle_tree_mapping`, `prop:memory_layout_complex`) -/

/-- Magnitude-only memory cell `L_z` (`prop:angle_tree_mapping`, Equation `eq:angle_tree_mapping`):
cell `0` holds dummy `0^t`, and cell `z ≥ 1` holds the `t`-bit encoding of `Θ_{l(z)-1, d(z)}`. -/
noncomputable def angleMemoryCellWith {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : Fin (2 ^ (m + n))) : BitString t :=
  if z.val = 0 then fun _ ↦ false
  else enc (angleTree A (heapLevel z.val - 1) (heapPos z.val))

/-- Standard nearest-grid magnitude-only memory cell `L_z` (`prop:angle_tree_mapping`). -/
noncomputable def angleMemoryCell {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) : BitString t :=
  angleMemoryCellWith (nearestMagnitudeBits t) A z

/-- BBQRAM storing the angle tree `Θ` with `K = 2^{m+n}` cells of width `t` bits
(`prop:angle_tree_mapping`). -/
noncomputable def angleTreeBBQRAMWith {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    BBQRAM (m + n) t :=
  ⟨angleMemoryCellWith enc A⟩

/-- Each cell `z` of `angleTreeBBQRAMWith enc A` equals `angleMemoryCellWith enc A z`. -/
@[simp]
theorem angleTreeBBQRAMWith_cell {m n t : ℕ} (enc : ℝ → BitString t)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) :
    (angleTreeBBQRAMWith enc A).cell z = angleMemoryCellWith enc A z := by
  unfold angleTreeBBQRAMWith; rfl

/-- Standard nearest-grid BBQRAM storing the angle tree `Θ` (`prop:angle_tree_mapping`). -/
noncomputable def angleTreeBBQRAM {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : BBQRAM (m + n) t :=
  angleTreeBBQRAMWith (nearestMagnitudeBits t) A

/-- Real signed memory cell `L_z^{real} = L_z^t |s_z⟩^1` of width `t + 1` bits
(`prop:angle_tree_mapping`, Equation `eq:real_signed_mapping`). -/
noncomputable def realSignedMemoryCellWith {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ)
    (z : Fin (2 ^ (m + n))) : BitString (t + 1) :=
  Fin.append (angleMemoryCellWith enc (A.map Complex.ofReal) z)
    (fun _ ↦ realSignBit (rowMajorEntry (A.map Complex.ofReal) z).re)

/-- BBQRAM storing the real signed angle layout with `K = 2^{m+n}` cells of width `t + 1` bits
(`prop:angle_tree_mapping`, `cor:real_signed`). -/
noncomputable def realSignedBBQRAMWith {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ) :
    BBQRAM (m + n) (t + 1) :=
  ⟨realSignedMemoryCellWith enc A⟩

/-- Complex memory cell `L_z = |L_z^θ⟩^t |φ̄_z⟩^t` of width `2t` bits
(`prop:memory_layout_complex`, Equation `eq:complex_memory_layout`). -/
noncomputable def complexMemoryCellWith {m n t : ℕ}
    (encθ encφ : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : Fin (2 ^ (m + n))) : BitString (t + t) :=
  Fin.append (angleMemoryCellWith encθ A z)
    (encφ ((complexAngleTree A).phi z))

/-- Standard nearest-grid complex BBQRAM storing `Γ = (Θ, Φ)` with `K = 2^{m+n}` cells of width
`2t` bits (`prop:memory_layout_complex`). -/
noncomputable def complexAngleTreeBBQRAM {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) : BBQRAM (m + n) (t + t) :=
  ⟨complexMemoryCellWith (nearestMagnitudeBits t) (nearestPhaseBits t) A⟩

/-- Phase entry of `complexAngleTree A` at flat leaf index `z`. -/
@[simp]
theorem complexAngleTree_phi {m n : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    (z : Fin (2 ^ (m + n))) :
    (complexAngleTree A).phi z = entryPhaseModTwoPi (rowMajorEntry A z) := by
  unfold complexAngleTree; rfl

/-- Every nonzero cell `z ≥ 1` of `angleMemoryCellWith enc` stores `enc (precomputedAngle A z)`. -/
theorem angleMemoryCellWith_of_ne_zero {m n t : ℕ} (enc : ℝ → BitString t)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) {z : Fin (2 ^ (m + n))} (hz : z.val ≠ 0) :
    angleMemoryCellWith enc A z = enc (precomputedAngle A z.val) := by
  have hz1 : 1 ≤ z.val := Nat.one_le_iff_ne_zero.mpr hz
  simp only [angleMemoryCellWith, hz, ↓reduceIte, angleTree_eq_precomputedAngle,
    two_pow_add_heapPos hz1]

/-- Dummy cell `0` of `angleMemoryCell` stores the all-zero bitstring. -/
theorem angleMemoryCell_zero {m n t : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {z : Fin (2 ^ (m + n))} (hz : z.val = 0) :
    angleMemoryCell (t := t) A z = fun _ ↦ false := by
  simp [angleMemoryCell, angleMemoryCellWith, hz]

/-- Every nonzero cell `z ≥ 1` of `angleMemoryCell` stores `nearestMagnitudeBits t θ_z`. -/
theorem angleMemoryCell_of_ne_zero {m n t : ℕ} (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ)
    {z : Fin (2 ^ (m + n))} (hz : z.val ≠ 0) :
    angleMemoryCell (t := t) A z = nearestMagnitudeBits t (precomputedAngle A z.val) := by
  have hz1 : 1 ≤ z.val := Nat.one_le_iff_ne_zero.mpr hz
  simp only [angleMemoryCell, angleMemoryCellWith, hz, ↓reduceIte,
    angleTree_eq_precomputedAngle, two_pow_add_heapPos hz1]

/-- First `t` bits of `complexMemoryCellWith` recover the angle memory cell. -/
@[simp]
theorem complexMemoryCellWith_fstBits {m n t : ℕ} (encθ encφ : ℝ → BitString t)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) :
    BitString.fstBits (complexMemoryCellWith encθ encφ A z) = angleMemoryCellWith encθ A z := by
  unfold complexMemoryCellWith
  exact BitString.fstBits_append _ _

/-- Last `t` bits of `complexMemoryCellWith` recover the encoded leaf phase. -/
@[simp]
theorem complexMemoryCellWith_sndBits {m n t : ℕ} (encθ encφ : ℝ → BitString t)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) :
    BitString.sndBits (complexMemoryCellWith encθ encφ A z) =
      encφ ((complexAngleTree A).phi z) := by
  unfold complexMemoryCellWith
  exact BitString.sndBits_append _ _

/-- First `t` bits of each cell of `complexAngleTreeBBQRAM A` store `angleMemoryCell A z`. -/
@[simp]
theorem complexAngleTreeBBQRAM_cell_fstBits {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) :
    BitString.fstBits ((complexAngleTreeBBQRAM (t := t) A).cell z) = angleMemoryCell A z := by
  unfold complexAngleTreeBBQRAM angleMemoryCell
  exact complexMemoryCellWith_fstBits _ _ _ _

/-- Last `t` bits of each cell of `complexAngleTreeBBQRAM A` store `nearestPhaseBits t φ̄_z`. -/
@[simp]
theorem complexAngleTreeBBQRAM_cell_sndBits {m n t : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) (z : Fin (2 ^ (m + n))) :
    BitString.sndBits ((complexAngleTreeBBQRAM (t := t) A).cell z) =
      nearestPhaseBits t ((complexAngleTree A).phi z) := by
  unfold complexAngleTreeBBQRAM
  exact complexMemoryCellWith_sndBits _ _ _ _

/-- Bijection between angle-tree coordinates `{(h, p) | h < k ∧ p < 2^h}` and nonzero memory cell
indices `{z : Fin (2^k) | 1 ≤ z.val}` (`prop:angle_tree_mapping`). -/
def angleTreeIndexEquiv (k : ℕ) :
    { hp : ℕ × ℕ // hp.1 < k ∧ hp.2 < 2 ^ hp.1 } ≃ { z : Fin (2 ^ k) // 1 ≤ z.val } where
  toFun x :=
    ⟨⟨2 ^ x.1.1 + x.1.2, by
        have hx2 : x.1.2 < 2 ^ x.1.1 := x.2.2
        have h1 : 2 ^ x.1.1 + x.1.2 < 2 ^ (x.1.1 + 1) := by rw [pow_succ]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) x.2.1)⟩,
      le_trans Nat.one_le_two_pow (Nat.le_add_right (2 ^ x.1.1) x.1.2)⟩
  invFun z :=
    ⟨(heapLevel z.1.val - 1, heapPos z.1.val),
      ⟨by
        have hle := heapLevel_le z.2 z.1.isLt
        simp only [heapLevel, Nat.add_sub_cancel] at hle ⊢
        omega,
        heapPos_lt z.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    ext
    · simp only [heapLevel_two_pow_add x.2.2, Nat.add_sub_cancel]
    · simp only [heapPos_two_pow_add x.2.2]
  right_inv z := by
    apply Subtype.ext
    ext
    exact two_pow_add_heapPos z.2

/-- **Proposition `prop:angle_tree_mapping` (Memory layout for the angle tree)**:
cell `0` stores the dummy zero angle `0^t`, every internal angle-tree node `Θ_{h, p}` (`h < m+n`,
`p < 2^h`) is stored at its unique memory cell `z = 2^h + p`, the BBQRAM has `K = 2^{m+n}` cells,
and total memory is `t · 2^{m+n}` bits. -/
theorem angle_tree_memory_layout {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    (angleTreeBBQRAMWith enc A).cell ⟨0, Nat.two_pow_pos _⟩ = (fun _ ↦ false) ∧
    (∀ (h p : ℕ) (hh : h < m + n) (hp : p < 2 ^ h),
      (angleTreeBBQRAMWith enc A).cell
        (angleTreeIndexEquiv (m + n) ⟨(h, p), ⟨hh, hp⟩⟩).1 = enc (angleTree A h p)) ∧
    (angleTreeBBQRAMWith enc A).cellCount = 2 ^ (m + n) ∧
    (angleTreeBBQRAMWith enc A).memoryBits = t * 2 ^ (m + n) := by
  refine ⟨?_, ?_, BBQRAM.cellCount_eq _, BBQRAM.memoryBits_eq _⟩
  · simp [angleTreeBBQRAMWith, angleMemoryCellWith]
  · intro h p hh hp
    have hne : (2 ^ h + p) ≠ 0 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
    simp only [angleTreeBBQRAMWith, angleMemoryCellWith, angleTreeIndexEquiv, Equiv.coe_fn_mk,
      hne, ↓reduceIte, heapLevel_two_pow_add hp, Nat.add_sub_cancel, heapPos_two_pow_add hp]

/-- **Proposition `prop:angle_tree_mapping` (Real signed extension, `eq:real_signed_mapping`)**:
every cell `z ∈ {0, …, K - 1}` stores the `(t + 1)`-bit pair `(L_z^t, s_z)` with sign bit
`s_z = 1[a_z < 0]`, including cell `0` carrying `s_0 = 1[a_0 < 0]`. -/
theorem real_signed_memory_layout {m n t : ℕ}
    (enc : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℝ) :
    (∀ z : Fin (2 ^ (m + n)),
      BitString.fstBits ((realSignedBBQRAMWith enc A).cell z) =
        angleMemoryCellWith enc (A.map Complex.ofReal) z ∧
      BitString.sndBits ((realSignedBBQRAMWith enc A).cell z) 0 =
        realSignBit (rowMajorEntry (A.map Complex.ofReal) z).re) ∧
    (realSignedBBQRAMWith enc A).cellCount = 2 ^ (m + n) ∧
    (realSignedBBQRAMWith enc A).memoryBits = (t + 1) * 2 ^ (m + n) := by
  refine ⟨fun z ↦ ⟨?_, ?_⟩, BBQRAM.cellCount_eq _, BBQRAM.memoryBits_eq _⟩
  · simp [realSignedBBQRAMWith, realSignedMemoryCellWith]
  · simp [realSignedBBQRAMWith, realSignedMemoryCellWith]

/-- **Proposition `prop:memory_layout_complex` (Memory layout for complex matrices)**:
each cell `z ∈ {0, …, K - 1}` holds `2t` bits `(L_z^θ, φ̄_z)`, where cell `0` stores the dummy
angle `0^t` together with `φ̄_0`, and every `z = 2^h + p ≥ 1` stores `Θ_{h, p}` together with
`φ̄_z`. -/
theorem complex_memory_layout {m n t : ℕ}
    (encθ encφ : ℝ → BitString t) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) ℂ) :
    let Q : BBQRAM (m + n) (t + t) := ⟨complexMemoryCellWith encθ encφ A⟩
    BitString.fstBits (Q.cell ⟨0, Nat.two_pow_pos _⟩) = (fun _ ↦ false) ∧
    (∀ (h p : ℕ) (hh : h < m + n) (hp : p < 2 ^ h),
      BitString.fstBits (Q.cell (angleTreeIndexEquiv (m + n) ⟨(h, p), ⟨hh, hp⟩⟩).1) =
        encθ (angleTree A h p)) ∧
    (∀ z : Fin (2 ^ (m + n)),
      BitString.sndBits (Q.cell z) = encφ ((complexAngleTree A).phi z)) ∧
    Q.cellCount = 2 ^ (m + n) ∧
    Q.memoryBits = (t + t) * 2 ^ (m + n) := by
  refine ⟨?_, ?_, ?_, BBQRAM.cellCount_eq _, BBQRAM.memoryBits_eq _⟩
  · simp [complexMemoryCellWith, BitString.fstBits_append, angleMemoryCellWith]
  · intro h p hh hp
    have hne : (2 ^ h + p) ≠ 0 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
    simp only [complexMemoryCellWith, BitString.fstBits_append, angleMemoryCellWith,
      angleTreeIndexEquiv, Equiv.coe_fn_mk, hne, ↓reduceIte, heapLevel_two_pow_add hp,
      Nat.add_sub_cancel, heapPos_two_pow_add hp]
  · intro z
    exact BitString.sndBits_append _ _

end Papers.arxiv_2604_25644
