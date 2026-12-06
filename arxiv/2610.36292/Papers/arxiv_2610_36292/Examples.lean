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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_36292.Mixing

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Concrete Complete Expanding Interval Maps: Linear Mod-One, Power-Reciprocal, and Gauss Maps

This module instantiates the theory of complete expanding interval maps (CEIMs) on all concrete
benchmark families in the introduction of the source paper — the linear expanding maps
`x ↦ k x mod 1` (`2 ≤ k`), the Gauss continued-fraction map `x ↦ 1 / x - ⌊1 / x⌋`, and the general
power-reciprocal maps `x ↦ x ^ (-d) mod 1` (`1 ≤ d`) — identifies the invariant probability
densities and ergodic ACIPs of `mulModOneMap` and `gaussMap` in closed form, establishes ergodicity
and interval/strong mixing across all three families, and records hypothesis sharpness witnesses,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36292.mulModOneMap`: the linear expanding map `x ↦ k x mod 1` on
  `unitInterval`.
* `Papers.arxiv_2610_36292.mulModOnePartition`, `Papers.arxiv_2610_36292.isCEIM_mulModOneMap`:
  `k`-branch `FundamentalPartition` and `IsCEIM` proof for `mulModOneMap k` when `2 ≤ k`.
* `Papers.arxiv_2610_36292.invariantDensity_mulModOneMap`,
  `Papers.arxiv_2610_36292.invariantMeasure_mulModOneMap`,
  `Papers.arxiv_2610_36292.ergodic_mulModOneMap`,
  `Papers.arxiv_2610_36292.isIntervalMixing_mulModOneMap`,
  `Papers.arxiv_2610_36292.isStronglyMixing_mulModOneMap`: closed-form invariant density `1`,
  Lebesgue invariant measure, ergodicity, and interval/strong mixing for `mulModOneMap k`.
* `Papers.arxiv_2610_36292.gaussMap`: the Gauss continued-fraction map
  `x ↦ 1 / x - ⌊1 / x⌋` on `unitInterval`.
* `Papers.arxiv_2610_36292.gaussPartition`, `Papers.arxiv_2610_36292.isCEIM_gaussMap`:
  countably infinite `FundamentalPartition` and `IsCEIM` proof for `gaussMap`.
* `Papers.arxiv_2610_36292.gaussDensity`, `Papers.arxiv_2610_36292.gaussMeasure`,
  `Papers.arxiv_2610_36292.invariantDensity_gaussMap`,
  `Papers.arxiv_2610_36292.invariantMeasure_gaussMap`,
  `Papers.arxiv_2610_36292.ergodic_gaussMap`,
  `Papers.arxiv_2610_36292.isIntervalMixing_gaussMap`,
  `Papers.arxiv_2610_36292.isStronglyMixing_gaussMap`: explicit Gauss density
  `(log 2 * (1 + x))⁻¹`, Gauss measure, RPF fixed-point identity, invariance, ergodicity, and
  interval/strong mixing.
* `Papers.arxiv_2610_36292.invRpowModOneMap`, `Papers.arxiv_2610_36292.invRpowModOnePartition`,
  `Papers.arxiv_2610_36292.isCEIM_invRpowModOneMap`,
  `Papers.arxiv_2610_36292.ergodic_invRpowModOneMap`,
  `Papers.arxiv_2610_36292.isIntervalMixing_invRpowModOneMap`,
  `Papers.arxiv_2610_36292.isStronglyMixing_invRpowModOneMap`: the power-reciprocal family
  `x ↦ x ^ (-d) mod 1` on `unitInterval` (`invRpowModOneMap 1 = gaussMap`), its countable
  fundamental partition for `1 < d`, and `IsCEIM`, ergodicity, and interval/strong mixing for all
  `1 ≤ d`.
* `Papers.arxiv_2610_36292.not_isCEIM_id`, `Papers.arxiv_2610_36292.not_isCEIM_const`,
  `Papers.arxiv_2610_36292.not_isIntervalMixing_id_volume`,
  `Papers.arxiv_2610_36292.not_isIntervalMixing_two_smul_invariantMeasure`: non-CEIM and non-mixing
  sharpness witnesses.

## Source correspondence

* Linear expanding maps `x ↦ n x mod 1` for `n > 1` in `arXiv:2610.36292v1` (`Mixing.tex`,
  lines 100–101 and `thm:mix-mixing`, lines 333–336): `mulModOneMap`, `mulModOnePartition`,
  `isCEIM_mulModOneMap`, `invariantDensity_mulModOneMap`, `invariantMeasure_mulModOneMap`,
  `ergodic_mulModOneMap`, `isIntervalMixing_mulModOneMap`, `isStronglyMixing_mulModOneMap`.
* Power-reciprocal maps `x ↦ x ^ (-d) mod 1` for `d ≥ 1` in `arXiv:2610.36292v1` (`Mixing.tex`,
  lines 101–102 and `thm:mix-mixing`, lines 333–336): `invRpowModOneMap`, `invRpowModOneMap_one`,
  `invRpowModOnePartition`, `isCEIM_invRpowModOneMap`, `ergodic_invRpowModOneMap`,
  `isIntervalMixing_invRpowModOneMap`, `isStronglyMixing_invRpowModOneMap`.
* The Gauss map `x ↦ 1 / x - ⌊1 / x⌋` in `arXiv:2610.36292v1` (`Mixing.tex`, lines 45–46,
  lines 102–105, `fig:mix-Gauss`, and `thm:mix-mixing`, lines 333–336): `gaussMap`,
  `gaussPartition`, `isCEIM_gaussMap`, `gaussDensity`, `gaussMeasure`,
  `invariantDensity_gaussMap`, `invariantMeasure_gaussMap`, `ergodic_gaussMap`,
  `isIntervalMixing_gaussMap`, `isStronglyMixing_gaussMap`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_36292

/-! ### 1. Linear expanding maps `x ↦ k x mod 1` -/

/-- The linear expanding map `x ↦ k x mod 1` on `unitInterval` for `k : ℕ`, defined via the
fractional part `Int.fract ((k : ℝ) * x)`. -/
@[nolint defsWithUnderscore]
noncomputable def mulModOneMap (k : ℕ) (x : unitInterval) : unitInterval :=
  ⟨Int.fract ((k : ℝ) * (x : ℝ)), unitInterval.fract_mem _⟩

/-- Definitional unfolding of `mulModOneMap`. -/
theorem mulModOneMap_def (k : ℕ) (x : unitInterval) :
    mulModOneMap k x = ⟨Int.fract ((k : ℝ) * (x : ℝ)), unitInterval.fract_mem _⟩ := by
  rfl

/-- Coercion of `mulModOneMap k x` to `ℝ`. -/
@[simp, grind =]
theorem coe_mulModOneMap (k : ℕ) (x : unitInterval) :
    (mulModOneMap k x : ℝ) = Int.fract ((k : ℝ) * (x : ℝ)) := by
  rfl

/-- `mulModOneMap k` fixes `0`. -/
@[simp, grind =]
theorem mulModOneMap_zero (k : ℕ) : mulModOneMap k 0 = 0 := by
  ext
  simp

/-- `mulModOneMap k` sends `1` to `0`. -/
@[simp, grind =]
theorem mulModOneMap_one (k : ℕ) : mulModOneMap k 1 = 0 := by
  ext
  simp

private theorem eq_mulModOne_branch {k : ℕ} (i : Fin k) {x : ℝ}
    (hx : x ∈ Set.Ioo ((i.1 : ℝ) / (k : ℝ)) (((i.1 : ℝ) + 1) / (k : ℝ))) :
    Int.fract ((k : ℝ) * x) = (k : ℝ) * x - (i.1 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  have h1 : (i.1 : ℝ) < (k : ℝ) * x := by
    have := (div_lt_iff₀ hk_pos).mp hx.1
    linarith
  have h2 : (k : ℝ) * x < (i.1 : ℝ) + 1 := by
    have := (lt_div_iff₀ hk_pos).mp hx.2
    linarith
  have hfl : ⌊(k : ℝ) * x⌋ = (i.1 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  rw [Int.fract, hfl, Int.cast_natCast]

private theorem hasDerivAt_extendIcc_mulModOneMap {k : ℕ} (i : Fin k) {z : ℝ}
    (hz : z ∈ Set.Ioo ((i.1 : ℝ) / (k : ℝ)) (((i.1 : ℝ) + 1) / (k : ℝ))) :
    HasDerivAt (extendIcc (mulModOneMap k)) (k : ℝ) z := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  have hi_le : ((i.1 : ℝ) + 1) / (k : ℝ) ≤ 1 :=
    (div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
  have hev : extendIcc (mulModOneMap k) =ᶠ[𝓝 z] fun t : ℝ ↦ (k : ℝ) * t - (i.1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_nonneg (Nat.cast_nonneg i.1) hk_pos.le).trans ht.1.le, ht.2.le.trans hi_le⟩
    rw [extendIcc_of_mem _ ht01, coe_mulModOneMap, eq_mulModOne_branch i ht]
  have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℝ) * t - (i.1 : ℝ)) (k : ℝ) z :=
    (((hasDerivAt_id z).const_mul (k : ℝ)).congr_deriv (mul_one _)).sub_const (i.1 : ℝ)
  exact hlin.congr_of_eventuallyEq hev

private theorem hasDerivAt_iterate_mulModOneMap {k : ℕ} (n : ℕ) (w : Fin n → Fin k)
    (x : unitInterval)
    (hx : ∀ r : Fin n,
      ((mulModOneMap k)^[r.1] x : ℝ) ∈
        Set.Ioo (((w r).1 : ℝ) / (k : ℝ)) ((((w r).1 : ℝ) + 1) / (k : ℝ))) :
    HasDerivAt ((extendIcc (mulModOneMap k))^[n]) ((k : ℝ) ^ n) (x : ℝ) := by
  induction n generalizing x with
  | zero =>
    change HasDerivAt id 1 (x : ℝ)
    exact hasDerivAt_id (x : ℝ)
  | succ m ih =>
    have hx0 : (x : ℝ) ∈ Set.Ioo (((w 0).1 : ℝ) / (k : ℝ)) ((((w 0).1 : ℝ) + 1) / (k : ℝ)) := by
      simpa using hx 0
    have hstep : HasDerivAt (extendIcc (mulModOneMap k)) (k : ℝ) (x : ℝ) :=
      hasDerivAt_extendIcc_mulModOneMap (w 0) hx0
    have htail : ∀ j : Fin m,
        ((mulModOneMap k)^[j.1] (mulModOneMap k x) : ℝ) ∈
          Set.Ioo (((Fin.tail w j).1 : ℝ) / (k : ℝ)) ((((Fin.tail w j).1 : ℝ) + 1) / (k : ℝ)) := by
      intro j
      simpa [Function.iterate_succ_apply, Fin.tail] using hx j.succ
    have hih : HasDerivAt ((extendIcc (mulModOneMap k))^[m]) ((k : ℝ) ^ m)
        (extendIcc (mulModOneMap k) (x : ℝ)) := by
      rw [extendIcc_coe]
      exact ih (Fin.tail w) (mulModOneMap k x) htail
    rw [Function.iterate_succ, pow_succ]
    exact hih.comp (x : ℝ) hstep

/-- Canonical `k`-branch fundamental partition of `unitInterval` into intervals
`[(i : ℝ) / k, (i + 1 : ℝ) / k]` for `mulModOneMap k` when `2 ≤ k`. -/
@[nolint defsWithUnderscore]
noncomputable def mulModOnePartition {k : ℕ} (hk : 2 ≤ k) :
    FundamentalPartition (mulModOneMap k) (Fin k) where
  leftEnd i := (i.1 : ℝ) / (k : ℝ)
  rightEnd i := ((i.1 : ℝ) + 1) / (k : ℝ)
  branchMap i x := (k : ℝ) * x - (i.1 : ℝ)
  zero_le_leftEnd i := by
    have hk_pos : (0 : ℝ) < k := by positivity
    exact div_nonneg (Nat.cast_nonneg i.1) hk_pos.le
  leftEnd_lt_rightEnd i := by
    have hk_pos : (0 : ℝ) < k := by positivity
    exact div_lt_div_of_pos_right (by linarith) hk_pos
  rightEnd_le_one i := by
    have hk_pos : (0 : ℝ) < k := by positivity
    exact (div_le_one hk_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
  pairwise_disjoint_Ioo := by
    intro i j hij
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hle : ((i.1 : ℝ) + 1) / (k : ℝ) ≤ (j.1 : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hk_pos.le
      linarith [hxi.2, hxj.1]
    · have hle : ((j.1 : ℝ) + 1) / (k : ℝ) ≤ (i.1 : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hk_pos.le
      linarith [hxj.2, hxi.1]
  countable_sdiff_iUnion := by
    have hk_pos : (0 : ℝ) < k := by positivity
    let grid : Finset ℝ := Finset.univ.image fun m : Fin (k + 1) ↦ (m.1 : ℝ) / (k : ℝ)
    refine grid.finite_toSet.countable.mono ?_
    intro x ⟨hx01, hx_not⟩
    rw [Finset.mem_coe, Finset.mem_image]
    rcases eq_or_lt_of_le hx01.2 with rfl | hx_lt1
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, Finset.mem_univ _, div_self hk_pos.ne'⟩
    · set y := (k : ℝ) * x
      have hy0 : 0 ≤ y := mul_nonneg hk_pos.le hx01.1
      have hyk : y < k := by simpa [y] using mul_lt_mul_of_pos_left hx_lt1 hk_pos
      let m₀ : ℕ := ⌊y⌋₊
      have hm₀_lt : m₀ < k := (Nat.floor_lt hy0).mpr hyk
      have hm₀_le : (m₀ : ℝ) ≤ y := Nat.floor_le hy0
      have hy_lt : y < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one y
      rcases eq_or_lt_of_le hm₀_le with hm_eq | hm_lt
      · refine ⟨⟨m₀, Nat.lt_succ_of_lt hm₀_lt⟩, Finset.mem_univ _, ?_⟩
        rw [hm_eq]
        exact mul_div_cancel_left₀ x hk_pos.ne'
      · exfalso
        apply hx_not
        refine Set.mem_iUnion.mpr ⟨⟨m₀, hm₀_lt⟩, ?_, ?_⟩
        · exact (div_lt_iff₀ hk_pos).mpr (by linarith)
        · exact (lt_div_iff₀ hk_pos).mpr (by linarith)
  eqOn_branchMap i x hx := eq_mulModOne_branch i hx
  contDiffOn_branchMap i :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  image_branchMap_Icc i := by
    have hk_pos : (0 : ℝ) < k := by positivity
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have h1 : (i.1 : ℝ) ≤ (k : ℝ) * x := by
        have := (div_le_iff₀ hk_pos).mp hx1
        linarith
      have h2 : (k : ℝ) * x ≤ (i.1 : ℝ) + 1 := by
        have := (le_div_iff₀ hk_pos).mp hx2
        linarith
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨(y + (i.1 : ℝ)) / (k : ℝ), ⟨?_, ?_⟩, ?_⟩
      · exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      · exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      · field_simp [hk_pos.ne']
        ring
  expanding := by
    refine ⟨1, zero_lt_one, (k : ℝ), by exact_mod_cast hk, fun n _ w x hx ↦ ?_⟩
    rw [(hasDerivAt_iterate_mulModOneMap n w x hx).deriv, one_mul,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) n)]
  bounded_nonlinearity := by
    refine ⟨1, zero_lt_one, fun i z hz u _ ↦ ?_⟩
    have hd_ev : deriv (extendIcc (mulModOneMap k)) =ᶠ[𝓝 z] fun _ : ℝ ↦ (k : ℝ) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      exact (hasDerivAt_extendIcc_mulModOneMap i ht).deriv
    have hd2 : deriv (deriv (extendIcc (mulModOneMap k))) z = 0 := by
      rw [hd_ev.deriv_eq, deriv_const]
    simp [hd2]

/-- Left endpoint of the `i`-th interval of `mulModOnePartition hk`. -/
@[simp, grind =]
theorem mulModOnePartition_leftEnd {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (mulModOnePartition hk).leftEnd i = (i.1 : ℝ) / (k : ℝ) := by
  rfl

/-- Right endpoint of the `i`-th interval of `mulModOnePartition hk`. -/
@[simp, grind =]
theorem mulModOnePartition_rightEnd {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (mulModOnePartition hk).rightEnd i = ((i.1 : ℝ) + 1) / (k : ℝ) := by
  rfl

/-- Smooth `i`-th branch map of `mulModOnePartition hk`. -/
@[simp, grind =]
theorem mulModOnePartition_branchMap {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (x : ℝ) :
    (mulModOnePartition hk).branchMap i x = (k : ℝ) * x - (i.1 : ℝ) := by
  rfl

/-- Explicit formula for the `i`-th inverse branch of `mulModOnePartition hk`. -/
@[simp, grind =]
theorem coe_mulModOnePartition_invBranch {k : ℕ} (hk : 2 ≤ k) (i : Fin k) (y : unitInterval) :
    ((mulModOnePartition hk).invBranch i y : ℝ) = ((y : ℝ) + (i.1 : ℝ)) / (k : ℝ) := by
  set P := mulModOnePartition hk
  have hk_pos : (0 : ℝ) < k := by positivity
  have hx_mem : ((y : ℝ) + (i.1 : ℝ)) / (k : ℝ) ∈ Set.Icc (P.leftEnd i) (P.rightEnd i) := by
    refine ⟨?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith [y.2.1]) hk_pos.le
    · exact div_le_div_of_nonneg_right (by linarith [y.2.2]) hk_pos.le
  apply P.injOn_branchMap i (P.invBranch_mem_Icc i y) hx_mem
  rw [P.branchMap_invBranch, mulModOnePartition_branchMap]
  field_simp [hk_pos.ne']
  ring

private theorem derivWithin_mulModOnePartition_branchMap {k : ℕ} (hk : 2 ≤ k) (i : Fin k) {x : ℝ}
    (hx : x ∈ Set.Icc ((mulModOnePartition hk).leftEnd i) ((mulModOnePartition hk).rightEnd i)) :
    derivWithin ((mulModOnePartition hk).branchMap i)
      (Set.Icc ((mulModOnePartition hk).leftEnd i) ((mulModOnePartition hk).rightEnd i)) x =
      (k : ℝ) := by
  have hud : UniqueDiffWithinAt ℝ
      (Set.Icc ((mulModOnePartition hk).leftEnd i) ((mulModOnePartition hk).rightEnd i)) x :=
    uniqueDiffOn_Icc ((mulModOnePartition hk).leftEnd_lt_rightEnd i) x hx
  have hbr : (mulModOnePartition hk).branchMap i = fun t : ℝ ↦ (k : ℝ) * t - (i.1 : ℝ) := rfl
  have hd : HasDerivAt ((mulModOnePartition hk).branchMap i) (k : ℝ) x := by
    rw [hbr]
    exact (((hasDerivAt_id x).const_mul (k : ℝ)).congr_deriv (mul_one _)).sub_const (i.1 : ℝ)
  exact hd.hasDerivWithinAt.derivWithin hud

/-- The Ruelle–Perron–Frobenius operator of `mulModOnePartition hk` fixes the constant density
`1`. -/
theorem mulModOnePartition_transferOp_one {k : ℕ} (hk : 2 ≤ k) (y : unitInterval) :
    (mulModOnePartition hk).transferOp (fun _ ↦ 1) y = 1 := by
  set P := mulModOnePartition hk
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [P.transferOp_apply, tsum_fintype]
  have hterm : ∀ i : Fin k,
      (1 : ℝ) *
        |derivWithin (P.branchMap i) (Set.Icc (P.leftEnd i) (P.rightEnd i))
          (P.invBranch i y)|⁻¹ = (k : ℝ)⁻¹ := by
    intro i
    rw [derivWithin_mulModOnePartition_branchMap hk i (P.invBranch_mem_Icc i y),
      one_mul, abs_of_pos hk_pos]
  simp_rw [hterm]
  simp [hk_pos.ne']

/-- For every integer `k ≥ 2`, the linear mod-one map `x ↦ k x mod 1` is a complete expanding
interval map. -/
theorem isCEIM_mulModOneMap {k : ℕ} (hk : 2 ≤ k) : IsCEIM (mulModOneMap k) := by
  rw [isCEIM_iff]
  have hnt : Nontrivial (Fin k) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  exact ⟨Fin k, inferInstance, hnt, ⟨mulModOnePartition hk⟩⟩

/-- For `k ≥ 2`, `mulModOneMap k` preserves Lebesgue `volume` on `unitInterval`. -/
theorem measurePreserving_mulModOneMap_volume {k : ℕ} (hk : 2 ≤ k) :
    MeasurePreserving (mulModOneMap k) volume volume := by
  set P := mulModOnePartition hk
  refine ⟨P.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply P.measurable hE]
  have hcov := P.setIntegral_nthTransferOp 1 (f := fun _ ↦ (1 : ℝ)) measurable_const (B := 1)
    (fun _ ↦ by norm_num) hE
  have hfix : P.nthTransferOp 1 (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    rw [← P.transferOp_eq_nthTransferOp_one]
    ext y
    exact mulModOnePartition_transferOp_one hk y
  rw [hfix, Function.iterate_one] at hcov
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hcov
  have h1 : ENNReal.ofReal (volume.real ((mulModOneMap k) ⁻¹' E)) =
      ENNReal.ofReal (volume.real E) :=
    congrArg ENNReal.ofReal hcov.symm
  rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1

/-- The canonical invariant probability measure of `mulModOneMap k` (`2 ≤ k`) is Lebesgue
`volume`. -/
@[simp, grind =]
theorem invariantMeasure_mulModOneMap {k : ℕ} (hk : 2 ≤ k) :
    (isCEIM_mulModOneMap hk).invariantMeasure = volume :=
  ((isCEIM_mulModOneMap hk).eq_invariantMeasure_of_absolutelyContinuous volume
    (measurePreserving_mulModOneMap_volume hk) Measure.AbsolutelyContinuous.rfl).symm

/-- The canonical continuous invariant density of `mulModOneMap k` (`2 ≤ k`) is the constant
function `1`. -/
@[simp, grind =]
theorem invariantDensity_mulModOneMap {k : ℕ} (hk : 2 ≤ k) :
    (isCEIM_mulModOneMap hk).invariantDensity = ContinuousMap.const unitInterval 1 := by
  have hP := ((isCEIM_mulModOneMap hk).fundamentalPartition_invariant_eq (mulModOnePartition hk)).2
  rw [← hP]
  refine ((mulModOnePartition hk).eq_invariantDensity_of_continuous
    (ContinuousMap.const unitInterval 1) (fun _ ↦ zero_le_one) (by simp) ?_).symm
  have hwd : (volume.withDensity fun _ : unitInterval ↦ ENNReal.ofReal 1) = volume := by
    simp
  change MeasurePreserving (mulModOneMap k)
    (volume.withDensity fun _ : unitInterval ↦ ENNReal.ofReal 1)
    (volume.withDensity fun _ : unitInterval ↦ ENNReal.ofReal 1)
  rw [hwd]
  exact measurePreserving_mulModOneMap_volume hk

/-- For `k ≥ 2`, `mulModOneMap k` is ergodic with respect to Lebesgue `volume` on `unitInterval`. -/
theorem ergodic_mulModOneMap {k : ℕ} (hk : 2 ≤ k) : Ergodic (mulModOneMap k) volume := by
  rw [← invariantMeasure_mulModOneMap hk]
  exact (isCEIM_mulModOneMap hk).ergodic_invariantMeasure

/-- For `k ≥ 2`, `mulModOneMap k` is interval-mixing with respect to Lebesgue `volume` on
`unitInterval`. -/
theorem isIntervalMixing_mulModOneMap {k : ℕ} (hk : 2 ≤ k) :
    IsIntervalMixing (mulModOneMap k) volume := by
  rw [← invariantMeasure_mulModOneMap hk]
  exact (isCEIM_mulModOneMap hk).isIntervalMixing_invariantMeasure

/-- For `k ≥ 2`, `mulModOneMap k` is strongly mixing with respect to Lebesgue `volume` on
`unitInterval`. -/
theorem isStronglyMixing_mulModOneMap {k : ℕ} (hk : 2 ≤ k) :
    IsStronglyMixing (mulModOneMap k) volume := by
  rw [← invariantMeasure_mulModOneMap hk]
  exact (isCEIM_mulModOneMap hk).isStronglyMixing_invariantMeasure

/-! ### 2. The Gauss map `x ↦ 1 / x - ⌊1 / x⌋` -/

/-- The Gauss continued-fraction map `x ↦ 1 / x - ⌊1 / x⌋` on `unitInterval`, conventioned to
map `0` to `0`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussMap (x : unitInterval) : unitInterval :=
  if (x : ℝ) = 0 then 0 else ⟨Int.fract (x : ℝ)⁻¹, unitInterval.fract_mem _⟩

/-- Definitional unfolding of `gaussMap`. -/
theorem gaussMap_def (x : unitInterval) :
    gaussMap x = if (x : ℝ) = 0 then 0 else ⟨Int.fract (x : ℝ)⁻¹, unitInterval.fract_mem _⟩ := by
  rfl

/-- `gaussMap` fixes `0`. -/
@[simp, grind =]
theorem gaussMap_zero : gaussMap 0 = 0 := by
  simp [gaussMap_def]

/-- `gaussMap` maps `1` to `0`. -/
@[simp, grind =]
theorem gaussMap_one : gaussMap 1 = 0 := by
  ext
  simp [gaussMap_def]

/-- On `(0, 1]`, `gaussMap x` equals `Int.fract x⁻¹`. -/
theorem coe_gaussMap_of_pos {x : unitInterval} (hx : 0 < (x : ℝ)) :
    (gaussMap x : ℝ) = Int.fract (x : ℝ)⁻¹ := by
  simp [gaussMap_def, hx.ne']

/-- At every reciprocal integer `1 / (k + 1)` (`k : ℕ`), `gaussMap` vanishes. -/
theorem gaussMap_inv_nat_add_one (k : ℕ) :
    gaussMap ⟨((k : ℝ) + 1)⁻¹,
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩⟩ = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  ext
  rw [coe_gaussMap_of_pos (inv_pos.mpr hk_pos), inv_inv]
  simp

private theorem eq_gauss_branch (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (((k : ℝ) + 2)⁻¹) (((k : ℝ) + 1)⁻¹)) :
    Int.fract x⁻¹ = x⁻¹ - ((k : ℝ) + 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hx_pos : 0 < x := (inv_pos.mpr hk2_pos).trans hx.1
  have h1 : (k : ℝ) + 1 < x⁻¹ := (lt_inv_comm₀ hx_pos hk1_pos).mp hx.2
  have h2 : x⁻¹ < ((k : ℝ) + 1) + 1 := by
    have := (inv_lt_comm₀ hk2_pos hx_pos).mp hx.1
    linarith
  have hfl : ⌊x⁻¹⌋ = (k : ℤ) + 1 :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  rw [Int.fract, hfl]
  push_cast
  rfl

private theorem hasDerivAt_extendIcc_gaussMap (k : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo (((k : ℝ) + 2)⁻¹) (((k : ℝ) + 1)⁻¹)) :
    HasDerivAt (extendIcc gaussMap) (-(z ^ 2)⁻¹) z := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hz_pos : 0 < z := (inv_pos.mpr hk2_pos).trans hz.1
  have hk1_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hev : extendIcc gaussMap =ᶠ[𝓝 z] fun t : ℝ ↦ t⁻¹ - ((k : ℝ) + 1) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    have ht_pos : 0 < t := (inv_pos.mpr hk2_pos).trans ht.1
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht.2.le.trans hk1_le⟩
    rw [extendIcc_of_mem _ ht01, coe_gaussMap_of_pos ht_pos, eq_gauss_branch k ht]
  have hd : HasDerivAt (fun t : ℝ ↦ t⁻¹ - ((k : ℝ) + 1)) (-(z ^ 2)⁻¹) z :=
    (hasDerivAt_inv hz_pos.ne').sub_const ((k : ℝ) + 1)
  exact hd.congr_of_eventuallyEq hev

private theorem hasDerivAt_iterate_gaussMap (n : ℕ) (w : Fin n → ℕ) (x : unitInterval)
    (hx : ∀ r : Fin n,
      (gaussMap^[r.1] x : ℝ) ∈ Set.Ioo (((w r : ℝ) + 2)⁻¹) (((w r : ℝ) + 1)⁻¹)) :
    HasDerivAt ((extendIcc gaussMap)^[n])
      (∏ r : Fin n, -(((gaussMap^[r.1] x : ℝ) ^ 2)⁻¹)) (x : ℝ) := by
  induction n generalizing x with
  | zero =>
    change HasDerivAt id 1 (x : ℝ)
    exact hasDerivAt_id (x : ℝ)
  | succ m ih =>
    have hx0 : (x : ℝ) ∈ Set.Ioo (((w 0 : ℝ) + 2)⁻¹) (((w 0 : ℝ) + 1)⁻¹) := by
      simpa using hx 0
    have hstep : HasDerivAt (extendIcc gaussMap) (-((x : ℝ) ^ 2)⁻¹) (x : ℝ) :=
      hasDerivAt_extendIcc_gaussMap (w 0) hx0
    have htail : ∀ j : Fin m,
        (gaussMap^[j.1] (gaussMap x) : ℝ) ∈
          Set.Ioo (((Fin.tail w j : ℝ) + 2)⁻¹) (((Fin.tail w j : ℝ) + 1)⁻¹) := by
      intro j
      simpa [Function.iterate_succ_apply, Fin.tail] using hx j.succ
    have hih : HasDerivAt ((extendIcc gaussMap)^[m])
        (∏ j : Fin m, -(((gaussMap^[j.1] (gaussMap x) : ℝ) ^ 2)⁻¹))
        (extendIcc gaussMap (x : ℝ)) := by
      rw [extendIcc_coe]
      exact ih (Fin.tail w) (gaussMap x) htail
    rw [Function.iterate_succ]
    refine (hih.comp (x : ℝ) hstep).congr_deriv ?_
    rw [Fin.prod_univ_succ, mul_comm]
    simp [Function.iterate_succ_apply]

private theorem gauss_one_step_expansion {k : ℕ} {z : ℝ}
    (hz : z ∈ Set.Ioo (((k : ℝ) + 2)⁻¹) (((k : ℝ) + 1)⁻¹)) :
    (1 : ℝ) ≤ (z ^ 2)⁻¹ := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hz_pos : 0 < z := (inv_pos.mpr hk2_pos).trans hz.1
  have hz_le1 : z ≤ 1 :=
    hz.2.le.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hsq_pos : 0 < z ^ 2 := sq_pos_of_pos hz_pos
  have hsq_le1 : z ^ 2 ≤ 1 := by nlinarith
  exact one_le_inv₀ hsq_pos |>.mpr hsq_le1

private theorem gauss_two_step_expansion {k : ℕ} {z : unitInterval}
    (hz : (z : ℝ) ∈ Set.Ioo (((k : ℝ) + 2)⁻¹) (((k : ℝ) + 1)⁻¹)) :
    (4 : ℝ) ≤ ((z : ℝ) ^ 2)⁻¹ * ((gaussMap z : ℝ) ^ 2)⁻¹ := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hz_pos : 0 < (z : ℝ) := (inv_pos.mpr hk2_pos).trans hz.1
  have hgz : (gaussMap z : ℝ) = (z : ℝ)⁻¹ - ((k : ℝ) + 1) := by
    rw [coe_gaussMap_of_pos hz_pos, eq_gauss_branch k hz]
  have hprod_eq : (z : ℝ) * (gaussMap z : ℝ) = 1 - ((k : ℝ) + 1) * (z : ℝ) := by
    rw [hgz]
    field_simp [hz_pos.ne']
  have hkz_lt1 : ((k : ℝ) + 1) * (z : ℝ) < 1 := by
    have := mul_lt_mul_of_pos_left hz.2 hk1_pos
    rwa [mul_inv_cancel₀ hk1_pos.ne'] at this
  have hkz_gt : ((k : ℝ) + 1) * ((k : ℝ) + 2)⁻¹ < ((k : ℝ) + 1) * (z : ℝ) :=
    mul_lt_mul_of_pos_left hz.1 hk1_pos
  have hid : 1 - ((k : ℝ) + 1) * ((k : ℝ) + 2)⁻¹ = ((k : ℝ) + 2)⁻¹ := by
    field_simp [hk2_pos.ne']
    ring
  have hk2_inv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ hk2_pos zero_lt_two).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdiff_pos : 0 < 1 - ((k : ℝ) + 1) * (z : ℝ) := sub_pos.mpr hkz_lt1
  have hdiff_lt : 1 - ((k : ℝ) + 1) * (z : ℝ) < 1 / 2 := by linarith
  have hsq_pos : 0 < (1 - ((k : ℝ) + 1) * (z : ℝ)) ^ 2 := sq_pos_of_pos hdiff_pos
  have hsq_le : (1 - ((k : ℝ) + 1) * (z : ℝ)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hinv_ge : (4 : ℝ) ≤ ((1 - ((k : ℝ) + 1) * (z : ℝ)) ^ 2)⁻¹ := by
    have h4 : (4 : ℝ) = ((1 : ℝ) / 4)⁻¹ := by norm_num
    rw [h4]
    exact (inv_le_inv₀ (by positivity) hsq_pos).mpr hsq_le
  calc
    (4 : ℝ) ≤ ((1 - ((k : ℝ) + 1) * (z : ℝ)) ^ 2)⁻¹ := hinv_ge
    _ = (((z : ℝ) * (gaussMap z : ℝ)) ^ 2)⁻¹ := by rw [hprod_eq]
    _ = ((z : ℝ) ^ 2)⁻¹ * ((gaussMap z : ℝ) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]

private theorem gauss_orbit_prod_ge :
    ∀ (n : ℕ) (w : Fin n → ℕ) (x : unitInterval),
      (∀ r : Fin n,
        (gaussMap^[r.1] x : ℝ) ∈ Set.Ioo (((w r : ℝ) + 2)⁻¹) (((w r : ℝ) + 1)⁻¹)) →
      (1 / 2 : ℝ) * (2 : ℝ) ^ n ≤ ∏ r : Fin n, ((gaussMap^[r.1] x : ℝ) ^ 2)⁻¹
  | 0, _, _, _ => by norm_num
  | 1, w, x, hx => by
    rw [Fin.prod_univ_one]
    have h1 := gauss_one_step_expansion (hx 0)
    linarith
  | m + 2, w, x, hx => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    have hx0 : (x : ℝ) ∈ Set.Ioo (((w 0 : ℝ) + 2)⁻¹) (((w 0 : ℝ) + 1)⁻¹) := by
      simpa using hx 0
    have hpair : (4 : ℝ) ≤ ((gaussMap^[0] x : ℝ) ^ 2)⁻¹ * ((gaussMap^[1] x : ℝ) ^ 2)⁻¹ := by
      simpa using gauss_two_step_expansion hx0
    let w' : Fin m → ℕ := fun j ↦ w j.succ.succ
    have hx' : ∀ j : Fin m,
        (gaussMap^[j.1] (gaussMap (gaussMap x)) : ℝ) ∈
          Set.Ioo (((w' j : ℝ) + 2)⁻¹) (((w' j : ℝ) + 1)⁻¹) := by
      intro j
      simpa [w', Function.iterate_succ_apply] using hx j.succ.succ
    have hrem : (1 / 2 : ℝ) * (2 : ℝ) ^ m ≤
        ∏ j : Fin m, ((gaussMap^[(j.succ.succ).1] x : ℝ) ^ 2)⁻¹ := by
      simpa [Function.iterate_succ_apply] using
        gauss_orbit_prod_ge m w' (gaussMap (gaussMap x)) hx'
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (m + 2) = 4 * ((1 / 2 : ℝ) * (2 : ℝ) ^ m) := by ring
      _ ≤ (((gaussMap^[0] x : ℝ) ^ 2)⁻¹ * ((gaussMap^[1] x : ℝ) ^ 2)⁻¹) *
            ∏ j : Fin m, ((gaussMap^[(j.succ.succ).1] x : ℝ) ^ 2)⁻¹ :=
        mul_le_mul hpair hrem (by positivity) (by positivity)

/-- Countably infinite fundamental partition of `unitInterval` into intervals
`[(k + 2)⁻¹, (k + 1)⁻¹]` (`k : ℕ`) for the Gauss map. -/
@[nolint defsWithUnderscore]
noncomputable def gaussPartition : FundamentalPartition gaussMap ℕ where
  leftEnd k := ((k : ℝ) + 2)⁻¹
  rightEnd k := ((k : ℝ) + 1)⁻¹
  branchMap k x := x⁻¹ - ((k : ℝ) + 1)
  zero_le_leftEnd k := by positivity
  leftEnd_lt_rightEnd k :=
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  rightEnd_le_one k :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  pairwise_disjoint_Ioo := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith [hxi.1, hxj.2]
    · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((i : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith [hxj.1, hxi.2]
  countable_sdiff_iUnion := by
    refine ((Set.countable_range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)).insert 0).mono ?_
    intro x ⟨hx01, hx_not⟩
    rcases eq_or_lt_of_le hx01.1 with rfl | hx_pos
    · exact Or.inl rfl
    · have hx_inv_ge1 : 1 ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr hx01.2
      have hfl_ge1 : 1 ≤ ⌊x⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hx_inv_ge1)
      let m : ℕ := ⌊x⁻¹⌋₊ - 1
      have hm_eq : (⌊x⁻¹⌋₊ : ℝ) = (m : ℝ) + 1 := by
        have : m + 1 = ⌊x⁻¹⌋₊ := Nat.sub_add_cancel hfl_ge1
        exact_mod_cast this.symm
      have hm_le : (m : ℝ) + 1 ≤ x⁻¹ := hm_eq ▸ Nat.floor_le (inv_nonneg.mpr hx01.1)
      have hm_lt : x⁻¹ < (m : ℝ) + 2 := by
        have := Nat.lt_floor_add_one x⁻¹
        linarith
      rcases eq_or_lt_of_le hm_le with hm_inv | hm_strict
      · right
        refine ⟨m, ?_⟩
        dsimp only
        rw [hm_inv, inv_inv]
      · exfalso
        apply hx_not
        refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
        · exact (inv_lt_comm₀ hx_pos (by positivity)).mp hm_lt
        · exact (lt_inv_comm₀ (by positivity) hx_pos).mp hm_strict
  eqOn_branchMap k x hx := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hx_pos : 0 < (x : ℝ) := (inv_pos.mpr hk2_pos).trans hx.1
    rw [coe_gaussMap_of_pos hx_pos, eq_gauss_branch k hx]
  contDiffOn_branchMap k := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine (ContDiffOn.inv contDiffOn_id fun x hx ↦ ?_).sub contDiffOn_const
    exact ((inv_pos.mpr hk2_pos).trans_le hx.1).ne'
  image_branchMap_Icc k := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hx_pos : 0 < x := (inv_pos.mpr hk2_pos).trans_le hx1
      have h1 : (k : ℝ) + 1 ≤ x⁻¹ := (le_inv_comm₀ hx_pos hk1_pos).mp hx2
      have h2 : x⁻¹ ≤ (k : ℝ) + 2 := (inv_le_comm₀ hk2_pos hx_pos).mp hx1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      have hky_pos : 0 < (k : ℝ) + 1 + y := by linarith
      refine ⟨((k : ℝ) + 1 + y)⁻¹, ⟨?_, ?_⟩, ?_⟩
      · exact (inv_le_inv₀ hk2_pos hky_pos).mpr (by linarith)
      · exact (inv_le_inv₀ hky_pos hk1_pos).mpr (by linarith)
      · dsimp only
        rw [inv_inv]
        ring
  expanding := by
    refine ⟨1 / 2, by norm_num, 2, one_lt_two, fun n _ w x hx ↦ ?_⟩
    rw [(hasDerivAt_iterate_gaussMap n w x hx).deriv, Finset.abs_prod]
    have habs : ∀ r : Fin n,
        |-(((gaussMap^[r.1] x : ℝ) ^ 2)⁻¹)| = ((gaussMap^[r.1] x : ℝ) ^ 2)⁻¹ := by
      intro r
      rw [abs_neg, abs_of_nonneg (by positivity)]
    simp_rw [habs]
    exact gauss_orbit_prod_ge n w x hx
  bounded_nonlinearity := by
    refine ⟨4, by norm_num, fun k z hz u hu ↦ ?_⟩
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hz_pos : 0 < z := (inv_pos.mpr hk2_pos).trans hz.1
    have hu_pos : 0 < u := (inv_pos.mpr hk2_pos).trans hu.1
    have hdz : deriv (extendIcc gaussMap) z = -(z ^ 2)⁻¹ :=
      (hasDerivAt_extendIcc_gaussMap k hz).deriv
    have hdu : deriv (extendIcc gaussMap) u = -(u ^ 2)⁻¹ :=
      (hasDerivAt_extendIcc_gaussMap k hu).deriv
    have hd_ev : deriv (extendIcc gaussMap) =ᶠ[𝓝 z] fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      exact (hasDerivAt_extendIcc_gaussMap k ht).deriv
    have hd2_at : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 / z ^ 3) z := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z ^ 1) z := hasDerivAt_pow 2 z
      refine (hpow.inv (pow_ne_zero 2 hz_pos.ne')).neg.congr_deriv ?_
      field_simp [hz_pos.ne']
    have hd2 : deriv (deriv (extendIcc gaussMap)) z = 2 / z ^ 3 := by
      rw [hd_ev.deriv_eq, hd2_at.deriv]
    have hquot : deriv (deriv (extendIcc gaussMap)) z /
        (deriv (extendIcc gaussMap) z * deriv (extendIcc gaussMap) u) = 2 * u ^ 2 / z := by
      rw [hd2, hdz, hdu]
      field_simp [hz_pos.ne', hu_pos.ne']
    rw [hquot, abs_of_pos (by positivity)]
    have hu_sq : u ^ 2 ≤ (((k : ℝ) + 1)⁻¹) ^ 2 := by
      have := hu.2.le
      nlinarith
    calc
      2 * u ^ 2 / z ≤ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 / ((k : ℝ) + 2)⁻¹ :=
        div_le_div₀ (by positivity) (by linarith) (inv_pos.mpr hk2_pos) hz.1.le
      _ = 2 * ((k : ℝ) + 2) / ((k : ℝ) + 1) ^ 2 := by
        field_simp [hk1_pos.ne', hk2_pos.ne']
      _ ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hk1_pos)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Left endpoint `((k : ℝ) + 2)⁻¹` of the `k`-th interval of `gaussPartition`. -/
@[simp, grind =]
theorem gaussPartition_leftEnd (k : ℕ) :
    gaussPartition.leftEnd k = ((k : ℝ) + 2)⁻¹ := by
  rfl

/-- Right endpoint `((k : ℝ) + 1)⁻¹` of the `k`-th interval of `gaussPartition`. -/
@[simp, grind =]
theorem gaussPartition_rightEnd (k : ℕ) :
    gaussPartition.rightEnd k = ((k : ℝ) + 1)⁻¹ := by
  rfl

/-- Smooth `k`-th branch map `x ↦ x⁻¹ - (k + 1)` of `gaussPartition`. -/
@[simp, grind =]
theorem gaussPartition_branchMap (k : ℕ) (x : ℝ) :
    gaussPartition.branchMap k x = x⁻¹ - ((k : ℝ) + 1) := by
  rfl

/-- The Gauss map `x ↦ 1 / x - ⌊1 / x⌋` is a complete expanding interval map. -/
theorem isCEIM_gaussMap : IsCEIM gaussMap := by
  rw [isCEIM_iff]
  exact ⟨ℕ, inferInstance, inferInstance, ⟨gaussPartition⟩⟩

/-- Explicit formula `((k : ℝ) + 1 + y)⁻¹` for the `k`-th inverse branch of `gaussPartition`. -/
@[simp, grind =]
theorem coe_gaussPartition_invBranch (k : ℕ) (y : unitInterval) :
    (gaussPartition.invBranch k y : ℝ) = ((k : ℝ) + 1 + (y : ℝ))⁻¹ := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hky_pos : 0 < (k : ℝ) + 1 + (y : ℝ) := by linarith [y.2.1]
  have hx_mem : ((k : ℝ) + 1 + (y : ℝ))⁻¹ ∈
      Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k) :=
    ⟨(inv_le_inv₀ hk2_pos hky_pos).mpr (by linarith [y.2.2]),
      (inv_le_inv₀ hky_pos hk1_pos).mpr (by linarith [y.2.1])⟩
  apply gaussPartition.injOn_branchMap k (gaussPartition.invBranch_mem_Icc k y) hx_mem
  rw [gaussPartition.branchMap_invBranch, gaussPartition_branchMap, inv_inv]
  ring

/-- Subtype formula for the `k`-th inverse branch of `gaussPartition` on `unitInterval`. -/
theorem gaussPartition_invBranch (k : ℕ) (y : unitInterval) :
    gaussPartition.invBranch k y =
      ⟨((k : ℝ) + 1 + (y : ℝ))⁻¹,
        ⟨by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have : 0 < (k : ℝ) + 1 + (y : ℝ) := by linarith [y.2.1]
          positivity,
         inv_le_one_of_one_le₀ (by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith [y.2.1])⟩⟩ :=
  Subtype.ext (coe_gaussPartition_invBranch k y)

private theorem derivWithin_gaussPartition_branchMap (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k)) :
    derivWithin (gaussPartition.branchMap k)
      (Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k)) x = -(x ^ 2)⁻¹ := by
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hx_pos : 0 < x := (inv_pos.mpr hk2_pos).trans_le hx.1
  have hud : UniqueDiffWithinAt ℝ
      (Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k)) x :=
    uniqueDiffOn_Icc (gaussPartition.leftEnd_lt_rightEnd k) x hx
  have hbr : gaussPartition.branchMap k = fun t : ℝ ↦ t⁻¹ - ((k : ℝ) + 1) := rfl
  have hd : HasDerivAt (gaussPartition.branchMap k) (-(x ^ 2)⁻¹) x := by
    rw [hbr]
    exact (hasDerivAt_inv hx_pos.ne').sub_const ((k : ℝ) + 1)
  exact hd.hasDerivWithinAt.derivWithin hud

/-- Explicit inverse-Jacobian weight `((k + 1 + y) ^ 2)⁻¹` along the `k`-th inverse branch of
`gaussPartition`. -/
theorem inv_abs_derivWithin_gaussPartition_invBranch (k : ℕ) (y : unitInterval) :
    |derivWithin (gaussPartition.branchMap k)
      (Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k))
      (gaussPartition.invBranch k y)|⁻¹ = (((k : ℝ) + 1 + (y : ℝ)) ^ 2)⁻¹ := by
  have hky_pos : 0 < (k : ℝ) + 1 + (y : ℝ) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [y.2.1]
  rw [derivWithin_gaussPartition_branchMap k (gaussPartition.invBranch_mem_Icc k y),
    coe_gaussPartition_invBranch, abs_neg, abs_of_nonneg (by positivity), inv_inv, inv_pow]

/-- The Gauss invariant probability density `x ↦ (log 2 * (1 + x))⁻¹` on `unitInterval`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussDensity : C(unitInterval, ℝ) :=
  ⟨fun x ↦ (Real.log 2 * (1 + (x : ℝ)))⁻¹, by
    refine Continuous.inv₀ (continuous_const.mul (continuous_const.add continuous_subtype_val))
      fun x ↦ mul_ne_zero (Real.log_pos one_lt_two).ne' ?_
    linarith [x.2.1]⟩

/-- Definitional unfolding of `gaussDensity` as a function on `unitInterval`. -/
theorem gaussDensity_def :
    (gaussDensity : unitInterval → ℝ) =
      fun x : unitInterval ↦ (Real.log 2 * (1 + (x : ℝ)))⁻¹ := by
  rfl

/-- Pointwise evaluation of `gaussDensity`. -/
@[simp, grind =]
theorem gaussDensity_apply (x : unitInterval) :
    gaussDensity x = (Real.log 2 * (1 + (x : ℝ)))⁻¹ := by
  rfl

/-- Strict positivity of `gaussDensity` on `unitInterval`. -/
theorem gaussDensity_pos (x : unitInterval) : 0 < gaussDensity x := by
  rw [gaussDensity_apply]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1x : 0 < 1 + (x : ℝ) := by linarith [x.2.1]
  positivity

/-- Nonnegativity of `gaussDensity` on `unitInterval`. -/
theorem gaussDensity_nonneg (x : unitInterval) : 0 ≤ gaussDensity x :=
  (gaussDensity_pos x).le

/-- The Gauss invariant probability measure `(log 2)⁻¹ (1 + x)⁻¹ dx` on `unitInterval`. -/
@[nolint defsWithUnderscore]
noncomputable def gaussMeasure : Measure unitInterval :=
  volume.withDensity fun x ↦ ENNReal.ofReal (gaussDensity x)

/-- Definitional unfolding of `gaussMeasure`. -/
theorem gaussMeasure_def :
    gaussMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (gaussDensity x) := by
  rfl

/-- Telescoping Ruelle–Perron–Frobenius fixed-point identity for `gaussDensity`. -/
@[simp, grind =]
theorem gaussPartition_transferOp_gaussDensity (y : unitInterval) :
    gaussPartition.transferOp gaussDensity y = gaussDensity y := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [gaussPartition.transferOp_apply]
  have hterm : ∀ k : ℕ,
      gaussDensity (gaussPartition.invBranch k y) *
        |derivWithin (gaussPartition.branchMap k)
          (Set.Icc (gaussPartition.leftEnd k) (gaussPartition.rightEnd k))
          (gaussPartition.invBranch k y)|⁻¹ =
        (Real.log 2)⁻¹ * (((k : ℝ) + 1 + (y : ℝ))⁻¹ - ((k : ℝ) + 2 + (y : ℝ))⁻¹) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha : (k : ℝ) + 1 + (y : ℝ) ≠ 0 := by linarith [y.2.1]
    have hb : (k : ℝ) + 2 + (y : ℝ) ≠ 0 := by linarith [y.2.1]
    have hc : 1 + ((k : ℝ) + 1 + (y : ℝ))⁻¹ ≠ 0 := by
      have : 0 < ((k : ℝ) + 1 + (y : ℝ))⁻¹ := inv_pos.mpr (by linarith [y.2.1])
      linarith
    rw [inv_abs_derivWithin_gaussPartition_invBranch, gaussDensity_apply,
      coe_gaussPartition_invBranch]
    field_simp [hlog_pos.ne', ha, hb, hc]
    rw [show (k : ℝ) + 1 + (y : ℝ) + 1 = (k : ℝ) + 2 + (y : ℝ) by ring, div_self hb]
    ring
  simp_rw [hterm]
  refine HasSum.tsum_eq ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum_eq : ∀ N : ℕ,
        ∑ k ∈ Finset.range N,
          (Real.log 2)⁻¹ * (((k : ℝ) + 1 + (y : ℝ))⁻¹ - ((k : ℝ) + 2 + (y : ℝ))⁻¹) =
          (Real.log 2)⁻¹ * ((1 + (y : ℝ))⁻¹ - ((N : ℝ) + 1 + (y : ℝ))⁻¹) := by
      intro N
      rw [← Finset.mul_sum]
      congr 1
      let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 + (y : ℝ))⁻¹
      have hg : ∀ k : ℕ, ((k : ℝ) + 1 + (y : ℝ))⁻¹ - ((k : ℝ) + 2 + (y : ℝ))⁻¹ =
          g k - g (k + 1) := by
        intro k
        simp only [g, Nat.cast_add, Nat.cast_one]
        ring
      simp_rw [hg]
      rw [Finset.sum_range_sub' g N]
      simp [g]
    simp_rw [hsum_eq]
    have hinv0 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 + (y : ℝ))⁻¹) atTop (𝓝 0) := by
      have hatTop : Tendsto (fun N : ℕ ↦ (N : ℝ) + (1 + (y : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp (hatTop.congr fun N ↦ by ring)
    have hlim := ((tendsto_const_nhds (x := (1 + (y : ℝ))⁻¹)).sub hinv0).const_mul (Real.log 2)⁻¹
    rw [sub_zero, ← mul_inv, ← gaussDensity_apply] at hlim
    exact hlim
  · intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hle : ((k : ℝ) + 2 + (y : ℝ))⁻¹ ≤ ((k : ℝ) + 1 + (y : ℝ))⁻¹ :=
      (inv_le_inv₀ (by linarith [y.2.1]) (by linarith [y.2.1])).mpr (by linarith)
    exact mul_nonneg (inv_nonneg.mpr hlog_pos.le) (sub_nonneg.mpr hle)

/-- `gaussDensity` integrates to `1` over `unitInterval`. -/
theorem integral_gaussDensity : ∫ x : unitInterval, gaussDensity x = 1 := by
  let g : ℝ → ℝ := fun t ↦ (Real.log 2 * (1 + t))⁻¹
  have hg_coe : (fun x : unitInterval ↦ gaussDensity x) = fun x : unitInterval ↦ g (x : ℝ) :=
    rfl
  rw [hg_coe, unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe g,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let F : ℝ → ℝ := fun t ↦ (Real.log 2)⁻¹ * Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := by
    intro t ht
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    have ht_pos : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := h1.log ht_pos.ne'
    refine (h2.const_mul (Real.log 2)⁻¹).congr_deriv ?_
    simp only [g, one_div, mul_inv]
  have hcont_g : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.inv₀
      (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) fun t ht ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact mul_ne_zero hlog_pos.ne' (by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable]
  simp only [F, add_zero, Real.log_one, mul_zero, sub_zero]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_mul_cancel₀ hlog_pos.ne']

/-- `gaussMeasure` is a probability measure on `unitInterval`. -/
instance isProbabilityMeasure_gaussMeasure : IsProbabilityMeasure gaussMeasure := by
  constructor
  rw [gaussMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (gaussDensity.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall gaussDensity_nonneg),
    integral_gaussDensity, ENNReal.ofReal_one]

/-- The Gauss map preserves `gaussMeasure`. -/
theorem measurePreserving_gaussMap : MeasurePreserving gaussMap gaussMeasure gaussMeasure := by
  refine ⟨gaussPartition.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply gaussPartition.measurable hE, gaussMeasure_def,
    withDensity_apply _ (hE.preimage gaussPartition.measurable), withDensity_apply _ hE]
  have hint : Integrable gaussDensity volume :=
    gaussDensity.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall gaussDensity_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (Filter.Eventually.of_forall gaussDensity_nonneg)]
  congr 1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbdd : ∀ x : unitInterval, |gaussDensity x| ≤ (Real.log 2)⁻¹ := by
    intro x
    rw [abs_of_pos (gaussDensity_pos x), gaussDensity_apply, mul_inv]
    have hle : (1 + (x : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [x.2.1])
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlog_pos.le)).trans_eq (mul_one _)
  have hcov := gaussPartition.setIntegral_nthTransferOp 1 gaussDensity.continuous.measurable
    hbdd hE
  have hfix : gaussPartition.nthTransferOp 1 gaussDensity = gaussDensity := by
    rw [← gaussPartition.transferOp_eq_nthTransferOp_one]
    ext y
    exact gaussPartition_transferOp_gaussDensity y
  rw [hfix, Function.iterate_one] at hcov
  exact hcov.symm

/-- The canonical invariant probability measure of `gaussMap` equals `gaussMeasure`. -/
@[simp, grind =]
theorem invariantMeasure_gaussMap : isCEIM_gaussMap.invariantMeasure = gaussMeasure :=
  (isCEIM_gaussMap.eq_invariantMeasure_of_absolutelyContinuous gaussMeasure
    measurePreserving_gaussMap (withDensity_absolutelyContinuous _ _)).symm

/-- The canonical continuous invariant density of `gaussMap` equals `gaussDensity`. -/
@[simp, grind =]
theorem invariantDensity_gaussMap : isCEIM_gaussMap.invariantDensity = gaussDensity := by
  have hP := (isCEIM_gaussMap.fundamentalPartition_invariant_eq gaussPartition).2
  rw [← hP]
  exact (gaussPartition.eq_invariantDensity_of_continuous gaussDensity gaussDensity_nonneg
    integral_gaussDensity measurePreserving_gaussMap).symm

/-- The Gauss map is ergodic with respect to `gaussMeasure`. -/
theorem ergodic_gaussMap : Ergodic gaussMap gaussMeasure := by
  rw [← invariantMeasure_gaussMap]
  exact isCEIM_gaussMap.ergodic_invariantMeasure

/-- The Gauss map is interval-mixing with respect to `gaussMeasure`. -/
theorem isIntervalMixing_gaussMap : IsIntervalMixing gaussMap gaussMeasure := by
  rw [← invariantMeasure_gaussMap]
  exact isCEIM_gaussMap.isIntervalMixing_invariantMeasure

/-- The Gauss map is strongly mixing with respect to `gaussMeasure`. -/
theorem isStronglyMixing_gaussMap : IsStronglyMixing gaussMap gaussMeasure := by
  rw [← invariantMeasure_gaussMap]
  exact isCEIM_gaussMap.isStronglyMixing_invariantMeasure

/-! ### 3. Power-reciprocal maps `x ↦ x ^ (-d) mod 1` (`d ≥ 1`) -/

/-- The power-reciprocal interval map `x ↦ x ^ (-d) mod 1` on `unitInterval` for `d : ℝ`,
conventioned to map `0` to `0`. For `d = 1`, this coincides with `gaussMap`. -/
@[nolint defsWithUnderscore]
noncomputable def invRpowModOneMap (d : ℝ) (x : unitInterval) : unitInterval :=
  if (x : ℝ) = 0 then 0 else ⟨Int.fract ((x : ℝ) ^ (-d)), unitInterval.fract_mem _⟩

/-- Definitional unfolding of `invRpowModOneMap`. -/
theorem invRpowModOneMap_def (d : ℝ) (x : unitInterval) :
    invRpowModOneMap d x =
      if (x : ℝ) = 0 then 0 else ⟨Int.fract ((x : ℝ) ^ (-d)), unitInterval.fract_mem _⟩ := by
  rfl

/-- `invRpowModOneMap d` fixes `0`. -/
@[simp, grind =]
theorem invRpowModOneMap_zero (d : ℝ) : invRpowModOneMap d 0 = 0 := by
  simp [invRpowModOneMap_def]

/-- `invRpowModOneMap d` maps `1` to `0`. -/
@[simp, grind =]
theorem invRpowModOneMap_apply_one (d : ℝ) : invRpowModOneMap d 1 = 0 := by
  ext
  simp [invRpowModOneMap_def]

/-- On `(0, 1]`, `invRpowModOneMap d x` equals `Int.fract ((x : ℝ) ^ (-d))`. -/
theorem coe_invRpowModOneMap_of_pos (d : ℝ) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    (invRpowModOneMap d x : ℝ) = Int.fract ((x : ℝ) ^ (-d)) := by
  simp [invRpowModOneMap_def, hx.ne']

/-- At `d = 1`, `invRpowModOneMap 1` equals `gaussMap`. -/
@[simp, grind =]
theorem invRpowModOneMap_one : invRpowModOneMap 1 = gaussMap := by
  ext x
  by_cases hx : (x : ℝ) = 0
  · simp [invRpowModOneMap_def, gaussMap_def, hx]
  · simp [invRpowModOneMap_def, gaussMap_def, hx, Real.rpow_neg_one]

private theorem eq_invRpow_branch {d : ℝ} (hd : 1 < d) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (((k : ℝ) + 2) ^ (-d)⁻¹) (((k : ℝ) + 1) ^ (-d)⁻¹)) :
    Int.fract (x ^ (-d)) = x ^ (-d) - ((k : ℝ) + 1) := by
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hneg : -d < 0 := neg_lt_zero.mpr hd_pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hx_pos : 0 < x := (Real.rpow_pos_of_pos hk2_pos _).trans hx.1
  have h1 : (k : ℝ) + 1 < x ^ (-d) :=
    (Real.lt_rpow_inv_iff_of_neg hx_pos hk1_pos hneg).mp hx.2
  have h2 : x ^ (-d) < ((k : ℝ) + 1) + 1 := by
    have := (Real.rpow_inv_lt_iff_of_neg hk2_pos hx_pos hneg).mp hx.1
    linarith
  have hfl : ⌊x ^ (-d)⌋ = (k : ℤ) + 1 :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  rw [Int.fract, hfl]
  push_cast
  rfl

private theorem hasDerivAt_extendIcc_invRpowModOneMap {d : ℝ} (hd : 1 < d) (k : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioo (((k : ℝ) + 2) ^ (-d)⁻¹) (((k : ℝ) + 1) ^ (-d)⁻¹)) :
    HasDerivAt (extendIcc (invRpowModOneMap d)) ((-d) * z ^ (-d - 1)) z := by
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hneg : -d < 0 := neg_lt_zero.mpr hd_pos
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hz_pos : 0 < z := (Real.rpow_pos_of_pos hk2_pos _).trans hz.1
  have hk1_le : ((k : ℝ) + 1) ^ (-d)⁻¹ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (inv_nonpos.mpr hneg.le)
  have hev : extendIcc (invRpowModOneMap d) =ᶠ[𝓝 z] fun t : ℝ ↦ t ^ (-d) - ((k : ℝ) + 1) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
    have ht_pos : 0 < t := (Real.rpow_pos_of_pos hk2_pos _).trans ht.1
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht.2.le.trans hk1_le⟩
    rw [extendIcc_of_mem _ ht01, coe_invRpowModOneMap_of_pos d ht_pos, eq_invRpow_branch hd k ht]
  exact ((Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')).sub_const ((k : ℝ) + 1)
    |>.congr_of_eventuallyEq hev)

private theorem hasDerivAt_iterate_invRpowModOneMap {d : ℝ} (hd : 1 < d) (n : ℕ) (w : Fin n → ℕ)
    (x : unitInterval)
    (hx : ∀ r : Fin n, ((invRpowModOneMap d)^[r.1] x : ℝ) ∈
      Set.Ioo (((w r : ℝ) + 2) ^ (-d)⁻¹) (((w r : ℝ) + 1) ^ (-d)⁻¹)) :
    HasDerivAt ((extendIcc (invRpowModOneMap d))^[n])
      (∏ r : Fin n, (-d) * ((invRpowModOneMap d)^[r.1] x : ℝ) ^ (-d - 1)) (x : ℝ) := by
  induction n generalizing x with
  | zero =>
    change HasDerivAt id 1 (x : ℝ)
    exact hasDerivAt_id (x : ℝ)
  | succ m ih =>
    have hx0 : (x : ℝ) ∈ Set.Ioo (((w 0 : ℝ) + 2) ^ (-d)⁻¹) (((w 0 : ℝ) + 1) ^ (-d)⁻¹) := by
      simpa using hx 0
    have hstep : HasDerivAt (extendIcc (invRpowModOneMap d)) ((-d) * (x : ℝ) ^ (-d - 1))
        (x : ℝ) :=
      hasDerivAt_extendIcc_invRpowModOneMap hd (w 0) hx0
    have htail : ∀ j : Fin m,
        ((invRpowModOneMap d)^[j.1] (invRpowModOneMap d x) : ℝ) ∈
          Set.Ioo (((Fin.tail w j : ℝ) + 2) ^ (-d)⁻¹) (((Fin.tail w j : ℝ) + 1) ^ (-d)⁻¹) := by
      intro j
      simpa [Function.iterate_succ_apply, Fin.tail] using hx j.succ
    have hih : HasDerivAt ((extendIcc (invRpowModOneMap d))^[m])
        (∏ j : Fin m, (-d) *
          ((invRpowModOneMap d)^[j.1] (invRpowModOneMap d x) : ℝ) ^ (-d - 1))
        (extendIcc (invRpowModOneMap d) (x : ℝ)) := by
      rw [extendIcc_coe]
      exact ih (Fin.tail w) (invRpowModOneMap d x) htail
    rw [Function.iterate_succ]
    refine (hih.comp (x : ℝ) hstep).congr_deriv ?_
    rw [Fin.prod_univ_succ, mul_comm]
    simp [Function.iterate_succ_apply]

/-- Countably infinite fundamental partition of `unitInterval` into intervals
`[(k + 2) ^ (-d)⁻¹, (k + 1) ^ (-d)⁻¹]` (`k : ℕ`) for `invRpowModOneMap d` with `1 < d`. -/
@[nolint defsWithUnderscore]
noncomputable def invRpowModOnePartition {d : ℝ} (hd : 1 < d) :
    FundamentalPartition (invRpowModOneMap d) ℕ where
  leftEnd k := ((k : ℝ) + 2) ^ (-d)⁻¹
  rightEnd k := ((k : ℝ) + 1) ^ (-d)⁻¹
  branchMap k x := x ^ (-d) - ((k : ℝ) + 1)
  zero_le_leftEnd k := Real.rpow_nonneg (by positivity) _
  leftEnd_lt_rightEnd k :=
    Real.rpow_lt_rpow_of_neg (by positivity) (by linarith)
      (inv_lt_zero.mpr (neg_lt_zero.mpr (zero_lt_one.trans hd)))
  rightEnd_le_one k :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (inv_nonpos.mpr (neg_nonpos.mpr (zero_lt_one.trans hd).le))
  pairwise_disjoint_Ioo := by
    have hneg_inv : (-d)⁻¹ ≤ 0 := inv_nonpos.mpr (neg_nonpos.mpr (zero_lt_one.trans hd).le)
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((j : ℝ) + 1) ^ (-d)⁻¹ ≤ ((i : ℝ) + 2) ^ (-d)⁻¹ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hneg_inv
      linarith [hxi.1, hxj.2]
    · have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hle : ((i : ℝ) + 1) ^ (-d)⁻¹ ≤ ((j : ℝ) + 2) ^ (-d)⁻¹ :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hneg_inv
      linarith [hxj.1, hxi.2]
  countable_sdiff_iUnion := by
    have hneg : -d < 0 := neg_lt_zero.mpr (zero_lt_one.trans hd)
    refine ((Set.countable_range (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-d)⁻¹)).insert 0).mono ?_
    intro x ⟨hx01, hx_not⟩
    rcases eq_or_lt_of_le hx01.1 with rfl | hx_pos
    · exact Or.inl rfl
    · have hx_rpow_ge1 : 1 ≤ x ^ (-d) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx01.2 hneg.le
      have hfl_ge1 : 1 ≤ ⌊x ^ (-d)⌋₊ := Nat.le_floor (by exact_mod_cast hx_rpow_ge1)
      let m : ℕ := ⌊x ^ (-d)⌋₊ - 1
      have hm_eq : (⌊x ^ (-d)⌋₊ : ℝ) = (m : ℝ) + 1 := by
        have : m + 1 = ⌊x ^ (-d)⌋₊ := Nat.sub_add_cancel hfl_ge1
        exact_mod_cast this.symm
      have hm_le : (m : ℝ) + 1 ≤ x ^ (-d) :=
        hm_eq ▸ Nat.floor_le (Real.rpow_nonneg hx01.1 _)
      have hm_lt : x ^ (-d) < (m : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (x ^ (-d))
        linarith
      rcases eq_or_lt_of_le hm_le with hm_inv | hm_strict
      · right
        refine ⟨m, ?_⟩
        dsimp only
        rw [hm_inv, Real.rpow_rpow_inv hx01.1 hneg.ne]
      · exfalso
        apply hx_not
        refine Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩
        · exact (Real.rpow_inv_lt_iff_of_neg (by positivity) hx_pos hneg).mpr hm_lt
        · exact (Real.lt_rpow_inv_iff_of_neg hx_pos (by positivity) hneg).mpr hm_strict
  eqOn_branchMap k x hx := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hx_pos : 0 < (x : ℝ) := (Real.rpow_pos_of_pos hk2_pos _).trans hx.1
    rw [coe_invRpowModOneMap_of_pos d hx_pos, eq_invRpow_branch hd k hx]
  contDiffOn_branchMap k := by
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine (ContDiffOn.rpow_const_of_ne contDiffOn_id fun x hx ↦ ?_).sub contDiffOn_const
    exact ((Real.rpow_pos_of_pos hk2_pos _).trans_le hx.1).ne'
  image_branchMap_Icc k := by
    have hneg : -d < 0 := neg_lt_zero.mpr (zero_lt_one.trans hd)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hx_pos : 0 < x := (Real.rpow_pos_of_pos hk2_pos _).trans_le hx1
      have h1 : (k : ℝ) + 1 ≤ x ^ (-d) :=
        (Real.le_rpow_inv_iff_of_neg hx_pos hk1_pos hneg).mp hx2
      have h2 : x ^ (-d) ≤ (k : ℝ) + 2 :=
        (Real.rpow_inv_le_iff_of_neg hk2_pos hx_pos hneg).mp hx1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy0, hy1⟩
      have hky_pos : 0 < (k : ℝ) + 1 + y := by linarith
      refine ⟨((k : ℝ) + 1 + y) ^ (-d)⁻¹, ⟨?_, ?_⟩, ?_⟩
      · exact Real.rpow_le_rpow_of_nonpos hky_pos (by linarith) (inv_nonpos.mpr hneg.le)
      · exact Real.rpow_le_rpow_of_nonpos hk1_pos (by linarith) (inv_nonpos.mpr hneg.le)
      · dsimp only
        rw [Real.rpow_inv_rpow hky_pos.le hneg.ne]
        ring
  expanding := by
    have hd_pos : 0 < d := zero_lt_one.trans hd
    have hneg : -d < 0 := neg_lt_zero.mpr hd_pos
    refine ⟨1, zero_lt_one, d, hd, fun n _ w x hx ↦ ?_⟩
    rw [(hasDerivAt_iterate_invRpowModOneMap hd n w x hx).deriv, Finset.abs_prod, one_mul]
    have hprod_const : d ^ n = ∏ _r : Fin n, d := by
      simp
    rw [hprod_const]
    gcongr with r
    have hxr := hx r
    have hw2_pos : (0 : ℝ) < (w r : ℝ) + 2 := by positivity
    have hu_pos : 0 < ((invRpowModOneMap d)^[r.1] x : ℝ) :=
      (Real.rpow_pos_of_pos hw2_pos _).trans hxr.1
    have hu_le1 : ((invRpowModOneMap d)^[r.1] x : ℝ) ≤ 1 :=
      hxr.2.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) (w r)]) (inv_nonpos.mpr hneg.le))
    have hpow_ge1 : 1 ≤ ((invRpowModOneMap d)^[r.1] x : ℝ) ^ (-d - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu_le1 (by linarith)
    rw [abs_mul, abs_neg, abs_of_pos hd_pos, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    calc
      d = d * 1 := (mul_one d).symm
      _ ≤ d * ((invRpowModOneMap d)^[r.1] x : ℝ) ^ (-d - 1) :=
        mul_le_mul_of_nonneg_left hpow_ge1 hd_pos.le
  bounded_nonlinearity := by
    have hd_pos : 0 < d := zero_lt_one.trans hd
    have hneg : -d < 0 := neg_lt_zero.mpr hd_pos
    refine ⟨4, by norm_num, fun k z hz u hu ↦ ?_⟩
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hz_pos : 0 < z := (Real.rpow_pos_of_pos hk2_pos _).trans hz.1
    have hu_pos : 0 < u := (Real.rpow_pos_of_pos hk2_pos _).trans hu.1
    have hdz : deriv (extendIcc (invRpowModOneMap d)) z = (-d) * z ^ (-d - 1) :=
      (hasDerivAt_extendIcc_invRpowModOneMap hd k hz).deriv
    have hdu : deriv (extendIcc (invRpowModOneMap d)) u = (-d) * u ^ (-d - 1) :=
      (hasDerivAt_extendIcc_invRpowModOneMap hd k hu).deriv
    have hd_ev :
        deriv (extendIcc (invRpowModOneMap d)) =ᶠ[𝓝 z] fun t : ℝ ↦ (-d) * t ^ (-d - 1) := by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with t ht
      exact (hasDerivAt_extendIcc_invRpowModOneMap hd k ht).deriv
    have hd2 :
        deriv (deriv (extendIcc (invRpowModOneMap d))) z =
          (-d) * ((-d - 1) * z ^ (-d - 1 - 1)) := by
      rw [hd_ev.deriv_eq,
        ((Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne')).const_mul (-d)).deriv]
    have hz_pow_split : z ^ (-d - 1 - 1) = z ^ (-d - 1) * z⁻¹ := by
      rw [show -d - 1 - 1 = (-d - 1) + (-1) by ring, Real.rpow_add hz_pos, Real.rpow_neg_one]
    have hzr_pos : 0 < z ^ (-d - 1) := Real.rpow_pos_of_pos hz_pos _
    have hur_pos : 0 < u ^ (-d - 1) := Real.rpow_pos_of_pos hu_pos _
    have hquot :
        deriv (deriv (extendIcc (invRpowModOneMap d))) z /
            (deriv (extendIcc (invRpowModOneMap d)) z *
              deriv (extendIcc (invRpowModOneMap d)) u) =
          (d + 1) / (d * (z * u ^ (-d - 1))) := by
      rw [hd2, hz_pow_split, hdz, hdu]
      field_simp [hd_pos.ne', hz_pos.ne', hzr_pos.ne', hur_pos.ne']
      ring
    rw [hquot, abs_of_pos (by positivity)]
    have hexp_ge : (-1 : ℝ) ≤ (-d)⁻¹ := by
      rw [inv_neg, neg_le_neg_iff]
      exact inv_le_one_of_one_le₀ hd.le
    have hz_ge : ((k : ℝ) + 2)⁻¹ ≤ z := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        hexp_ge).trans hz.1.le
    have hu_le1 : u ≤ 1 :=
      hu.2.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (inv_nonpos.mpr hneg.le))
    have hu_inv_ge1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu_pos).mpr hu_le1
    have hud_ge : (k : ℝ) + 1 ≤ u ^ (-d) :=
      ((Real.lt_rpow_inv_iff_of_neg hu_pos hk1_pos hneg).mp hu.2).le
    have hur_ge : (k : ℝ) + 1 ≤ u ^ (-d - 1) := by
      rw [show -d - 1 = (-d) + (-1) by ring, Real.rpow_add hu_pos, Real.rpow_neg_one]
      calc
        (k : ℝ) + 1 = ((k : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ u ^ (-d) * u⁻¹ :=
          mul_le_mul hud_ge hu_inv_ge1 zero_le_one (Real.rpow_nonneg hu_pos.le _)
    have hzu_ge : (1 / 2 : ℝ) ≤ z * u ^ (-d - 1) := by
      calc
        (1 / 2 : ℝ) ≤ ((k : ℝ) + 2)⁻¹ * ((k : ℝ) + 1) := by
          rw [le_inv_mul_iff₀ hk2_pos]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        _ ≤ z * u ^ (-d - 1) := mul_le_mul hz_ge hur_ge hk1_pos.le hz_pos.le
    rw [div_le_iff₀ (mul_pos hd_pos (mul_pos hz_pos hur_pos))]
    nlinarith

/-- Left endpoint `((k : ℝ) + 2) ^ (-d)⁻¹` of the `k`-th interval of
`invRpowModOnePartition hd`. -/
@[simp, grind =]
theorem invRpowModOnePartition_leftEnd {d : ℝ} (hd : 1 < d) (k : ℕ) :
    (invRpowModOnePartition hd).leftEnd k = ((k : ℝ) + 2) ^ (-d)⁻¹ := by
  rfl

/-- Right endpoint `((k : ℝ) + 1) ^ (-d)⁻¹` of the `k`-th interval of
`invRpowModOnePartition hd`. -/
@[simp, grind =]
theorem invRpowModOnePartition_rightEnd {d : ℝ} (hd : 1 < d) (k : ℕ) :
    (invRpowModOnePartition hd).rightEnd k = ((k : ℝ) + 1) ^ (-d)⁻¹ := by
  rfl

/-- Smooth `k`-th branch map `x ↦ x ^ (-d) - (k + 1)` of `invRpowModOnePartition hd`. -/
@[simp, grind =]
theorem invRpowModOnePartition_branchMap {d : ℝ} (hd : 1 < d) (k : ℕ) (x : ℝ) :
    (invRpowModOnePartition hd).branchMap k x = x ^ (-d) - ((k : ℝ) + 1) := by
  rfl

/-- For every real `d ≥ 1`, the power-reciprocal map `x ↦ x ^ (-d) mod 1` on `unitInterval` is a
complete expanding interval map. -/
theorem isCEIM_invRpowModOneMap {d : ℝ} (hd : 1 ≤ d) : IsCEIM (invRpowModOneMap d) := by
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · rw [invRpowModOneMap_one]
    exact isCEIM_gaussMap
  · rw [isCEIM_iff]
    exact ⟨ℕ, inferInstance, inferInstance, ⟨invRpowModOnePartition hd_lt⟩⟩

/-- For every real `d ≥ 1`, `invRpowModOneMap d` is ergodic with respect to its canonical
absolutely continuous invariant probability measure. -/
theorem ergodic_invRpowModOneMap {d : ℝ} (hd : 1 ≤ d) :
    Ergodic (invRpowModOneMap d) (isCEIM_invRpowModOneMap hd).invariantMeasure :=
  (isCEIM_invRpowModOneMap hd).ergodic_invariantMeasure

/-- For every real `d ≥ 1`, `invRpowModOneMap d` is interval-mixing with respect to its canonical
absolutely continuous invariant probability measure. -/
theorem isIntervalMixing_invRpowModOneMap {d : ℝ} (hd : 1 ≤ d) :
    IsIntervalMixing (invRpowModOneMap d) (isCEIM_invRpowModOneMap hd).invariantMeasure :=
  (isCEIM_invRpowModOneMap hd).isIntervalMixing_invariantMeasure

/-- For every real `d ≥ 1`, `invRpowModOneMap d` is strongly mixing with respect to its canonical
absolutely continuous invariant probability measure. -/
theorem isStronglyMixing_invRpowModOneMap {d : ℝ} (hd : 1 ≤ d) :
    IsStronglyMixing (invRpowModOneMap d) (isCEIM_invRpowModOneMap hd).invariantMeasure :=
  (isCEIM_invRpowModOneMap hd).isStronglyMixing_invariantMeasure

/-! ### 4. Hypothesis sharpness witnesses -/

/-- The identity map on `unitInterval` is not a complete expanding interval map (violating both
strict expansion and nontrivial multi-branch surjectivity). -/
theorem not_isCEIM_id : ¬ IsCEIM (id : unitInterval → unitInterval) := by
  intro h
  rw [isCEIM_iff] at h
  rcases h with ⟨ι, _, hnt, ⟨P⟩⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hxi : (1 / 2 : ℝ) ∈ P.branchMap i '' Set.Ioo (P.leftEnd i) (P.rightEnd i) := by
    rwa [P.image_branchMap_Ioo i]
  have hxj : (1 / 2 : ℝ) ∈ P.branchMap j '' Set.Ioo (P.leftEnd j) (P.rightEnd j) := by
    rwa [P.image_branchMap_Ioo j]
  rcases hxi with ⟨x₁, hx₁, hx₁_eq⟩
  rcases hxj with ⟨x₂, hx₂, hx₂_eq⟩
  have hx₁01 : x₁ ∈ Set.Icc (0 : ℝ) 1 := P.Ioo_subset_unitInterval i hx₁
  have hx₂01 : x₂ ∈ Set.Icc (0 : ℝ) 1 := P.Ioo_subset_unitInterval j hx₂
  have hid₁ : x₁ = 1 / 2 := by
    have := P.eqOn_branchMap i ⟨x₁, hx₁01⟩ hx₁
    simpa [hx₁_eq] using this
  have hid₂ : x₂ = 1 / 2 := by
    have := P.eqOn_branchMap j ⟨x₂, hx₂01⟩ hx₂
    simpa [hx₂_eq] using this
  have hx12 : x₁ = x₂ := hid₁.trans hid₂.symm
  exact Set.disjoint_left.mp (P.pairwise_disjoint_Ioo hij) hx₁ (hx12 ▸ hx₂)

/-- No constant map on `unitInterval` is a complete expanding interval map. -/
theorem not_isCEIM_const (c : unitInterval) : ¬ IsCEIM (fun _ : unitInterval ↦ c) := by
  intro h
  rw [isCEIM_iff] at h
  rcases h with ⟨ι, _, hnt, ⟨P⟩⟩
  obtain ⟨i, _, _⟩ := exists_pair_ne ι
  have h1 : (1 / 3 : ℝ) ∈ P.branchMap i '' Set.Ioo (P.leftEnd i) (P.rightEnd i) := by
    rw [P.image_branchMap_Ioo i]
    norm_num
  have h2 : (2 / 3 : ℝ) ∈ P.branchMap i '' Set.Ioo (P.leftEnd i) (P.rightEnd i) := by
    rw [P.image_branchMap_Ioo i]
    norm_num
  rcases h1 with ⟨x₁, hx₁, hx₁_eq⟩
  rcases h2 with ⟨x₂, hx₂, hx₂_eq⟩
  have hc₁ : (c : ℝ) = 1 / 3 := by
    have := P.eqOn_branchMap i ⟨x₁, P.Ioo_subset_unitInterval i hx₁⟩ hx₁
    simpa [hx₁_eq] using this
  have hc₂ : (c : ℝ) = 2 / 3 := by
    have := P.eqOn_branchMap i ⟨x₂, P.Ioo_subset_unitInterval i hx₂⟩ hx₂
    simpa [hx₂_eq] using this
  linarith

/-- The identity map on `unitInterval` is not interval-mixing with respect to Lebesgue `volume`. -/
theorem not_isIntervalMixing_id_volume :
    ¬ IsIntervalMixing (id : unitInterval → unitInterval) volume := by
  intro h
  rcases isIntervalMixing_iff.mp h with ⟨_, _, hmix⟩
  let c : unitInterval := ⟨1 / 2, by norm_num⟩
  have hdisj : Set.Iio c ∩ Set.Ioi c = ∅ := by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2, False.elim⟩
  have hlim := hmix (A := Set.Iio c) (B := Set.Ioi c) ordConnected_Iio ordConnected_Ioi
  have hconst :
      (fun n : ℕ ↦
        |volume.real ((id : unitInterval → unitInterval)^[n] ⁻¹' Set.Iio c ∩ Set.Ioi c) -
          volume.real (Set.Iio c) * volume.real (Set.Ioi c)|) =
        fun _ ↦ (1 / 4 : ℝ) := by
    ext n
    rw [Function.iterate_id, Set.preimage_id, hdisj, measureReal_empty, zero_sub, abs_neg]
    simp only [measureReal_def, unitInterval.volume_Iio, unitInterval.volume_Ioi, c]
    norm_num
  rw [hconst] at hlim
  linarith [tendsto_nhds_unique hlim tendsto_const_nhds]

/-- Sharpness of probability normalization in `isIntervalMixing_of_isCEIM`: for any complete
expanding interval map `T`, the rescaled measure `2 • hT.invariantMeasure` is a finite
`T`-invariant measure absolutely continuous with respect to Lebesgue `volume`, yet `T` is not
interval-mixing with respect to `2 • hT.invariantMeasure`. -/
theorem not_isIntervalMixing_two_smul_invariantMeasure {T : unitInterval → unitInterval}
    (hT : IsCEIM T) :
    let m : Measure unitInterval := (2 : ℝ≥0∞) • hT.invariantMeasure
    IsFiniteMeasure m ∧
      MeasurePreserving T m m ∧
      m ≪ volume ∧
      ¬ IsIntervalMixing T m := by
  have := hT.isProbabilityMeasure_invariantMeasure
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞) • hT.invariantMeasure) :=
    ⟨by simp [hT.isProbabilityMeasure_invariantMeasure.measure_univ]⟩
  have hmp : MeasurePreserving T ((2 : ℝ≥0∞) • hT.invariantMeasure)
      ((2 : ℝ≥0∞) • hT.invariantMeasure) :=
    hT.measurePreserving_invariantMeasure.smul_measure 2
  have hac : ((2 : ℝ≥0∞) • hT.invariantMeasure) ≪ volume :=
    (hT.invariantMeasure_eq_withDensity ▸ withDensity_absolutelyContinuous _ _).smul_left 2
  refine ⟨hfin, hmp, hac, fun hmix ↦ ?_⟩
  rcases isIntervalMixing_iff.mp hmix with ⟨_, _, hlim⟩
  have huniv := hlim (A := Set.univ) (B := Set.univ) ordConnected_univ ordConnected_univ
  have hconst :
      (fun n : ℕ ↦
        |((2 : ℝ≥0∞) • hT.invariantMeasure).real (T^[n] ⁻¹' Set.univ ∩ Set.univ) -
          ((2 : ℝ≥0∞) • hT.invariantMeasure).real Set.univ *
            ((2 : ℝ≥0∞) • hT.invariantMeasure).real Set.univ|) =
        fun _ ↦ (2 : ℝ) := by
    ext n
    simp only [Set.preimage_univ, Set.inter_univ, measureReal_def, smul_apply,
      smul_eq_mul, hT.isProbabilityMeasure_invariantMeasure.measure_univ, mul_one,
      ENNReal.toReal_ofNat]
    norm_num
  rw [hconst] at huniv
  linarith [tendsto_nhds_unique huniv tendsto_const_nhds]

end Papers.arxiv_2610_36292
