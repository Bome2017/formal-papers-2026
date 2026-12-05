/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18142.Functional

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Strict Upper Bound for `C_{N,α}` Near the Critical Exponent `2*`

This module formalizes the near-critical test-function construction and strict upper bound
`C_{N,α} < (2N - 1) / 2` for `α` slightly above the discrete Sobolev critical exponent
`2* = 2N / (N - 2)` on `ℤ^N` (`N ≥ 3`):

1. **Near-critical test profile `v` and scaled family `u_p = (p - 2) v`**:
   `Papers.arxiv_2609_18142.nearCriticalProfile` (`v(0) = 1`, `v(± e_i) = 1 / (2N)`, and `0`
   elsewhere) and `Papers.arxiv_2609_18142.nearCriticalTest`.
2. **Admissibility and exact Born--Infeld energy**:
   bipartite parity separation of `SimpleGraph.intLatticeNeighbors 0`, admissibility of
   `nearCriticalTest N p` when `(p - 2) * (2N - 1) / (2N) ≤ 1`, and exact closed formulas for
   `bornInfeldEnergy (nearCriticalTest N p)` and its rescaled quotient
   `Papers.arxiv_2609_18142.nearCriticalEnergyQuotient`.
3. **Exact `ℓ^{α(p)}` norm and right-hand asymptotic limit as `p → 2⁺`**:
   evaluation of `∑' x, |nearCriticalTest N p x| ^ α(p)` for `α(p) = sobolevConjugate N p`,
   convergence `(p - 2) ^ (2 - p) → 1` and `A_p → (2N - 1) / 2` as `p → 2⁺`, and the strict
   inequality `optimalConst hN α < (2 * (N : ℝ) - 1) / 2` on an interval `(2*, 2* + δ)`.

## Main declarations

- `Papers.arxiv_2609_18142.nearCriticalProfile`,
  `Papers.arxiv_2609_18142.nearCriticalTest`,
  `Papers.arxiv_2609_18142.nearCriticalEnergyQuotient`.
- `Papers.arxiv_2609_18142.nearCriticalTest_mem_admissibleSet`,
  `Papers.arxiv_2609_18142.bornInfeldEnergy_nearCriticalTest`,
  `Papers.arxiv_2609_18142.tsum_rpow_nearCriticalTest`,
  `Papers.arxiv_2609_18142.optimalConst_sobolevConjugate_le_nearCritical`.
- `Papers.arxiv_2609_18142.tendsto_sub_two_rpow_two_sub_nhdsGT_two`,
  `Papers.arxiv_2609_18142.tendsto_nearCriticalEnergyQuotient_nhdsGT_two`,
  `Papers.arxiv_2609_18142.exists_near_critical_optimalConst_lt`.

## Source correspondence

Formalizes the near-critical strict upper bound
of `Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_18142

open Combinatorics.Grid DiscreteSobolev

/-! ### 1. Near-critical test profile `v` and scaled family `u_p` -/

/-- Support `{0} ∪ {± e_i : i < N}` of the near-critical test profile on `ℤ^N`. -/
private def nearCriticalSupport (N : ℕ) : Finset (Fin N → ℤ) :=
  insert 0 (SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ))

/-- Pointwise values of the near-critical test profile `v` on `ℤ^N`. -/
private noncomputable def nearCriticalVal (N : ℕ) (x : Fin N → ℤ) : ℝ :=
  if x = 0 then 1
  else if x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ) then 1 / (2 * (N : ℝ))
  else 0

/-- Finitely supported near-critical test profile `v : (Fin N → ℤ) →₀ ℝ` with `v(0) = 1`,
`v(± e_i) = 1 / (2N)`, and `v(x) = 0` outside `{0} ∪ {± e_i}`. -/
noncomputable def nearCriticalProfile (N : ℕ) : (Fin N → ℤ) →₀ ℝ :=
  Finsupp.onFinset (nearCriticalSupport N) (nearCriticalVal N) (fun x hx ↦ by
    dsimp [nearCriticalSupport]
    by_cases hx0 : x = 0
    · subst hx0; exact Finset.mem_insert_self _ _
    · by_cases hxn : x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)
      · exact Finset.mem_insert_of_mem hxn
      · exfalso; simp [nearCriticalVal, hx0, hxn] at hx)

/-- Pointwise evaluation of `Papers.arxiv_2609_18142.nearCriticalProfile`. -/
@[simp, grind =]
theorem nearCriticalProfile_apply (N : ℕ) (x : Fin N → ℤ) :
    nearCriticalProfile N x =
      if x = 0 then 1
      else if x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ) then 1 / (2 * (N : ℝ))
      else 0 := by
  rfl

/-- Unapplied formula for `Papers.arxiv_2609_18142.nearCriticalProfile` coerced to functions. -/
theorem coe_nearCriticalProfile_def (N : ℕ) :
    (nearCriticalProfile N : (Fin N → ℤ) → ℝ) = fun x ↦
      if x = 0 then 1
      else if x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ) then 1 / (2 * (N : ℝ))
      else 0 := by
  ext x; exact nearCriticalProfile_apply N x

/-- At the origin, `nearCriticalProfile N 0 = 1`. -/
theorem nearCriticalProfile_zero (N : ℕ) : nearCriticalProfile N 0 = 1 := by simp

/-- At every nearest neighbor `x ∈ SimpleGraph.intLatticeNeighbors 0`,
`nearCriticalProfile N x = 1 / (2 * N)`. -/
theorem nearCriticalProfile_of_mem_neighbors {N : ℕ} {x : Fin N → ℤ}
    (hx : x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)) :
    nearCriticalProfile N x = 1 / (2 * (N : ℝ)) := by
  have hx0 : x ≠ 0 := (SimpleGraph.mem_intLatticeNeighbors.mp hx).ne'
  simp [hx0, hx]

/-- Outside `{0} ∪ SimpleGraph.intLatticeNeighbors 0`, `nearCriticalProfile N` vanishes. -/
theorem nearCriticalProfile_of_notMem {N : ℕ} {x : Fin N → ℤ} (hx0 : x ≠ 0)
    (hxn : x ∉ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)) :
    nearCriticalProfile N x = 0 := by
  simp [hx0, hxn]

/-- Scaled near-critical test function `u_p = (p - 2) • ofCc(v)` in `D^{1,2}(ℤ^N)`. -/
noncomputable def nearCriticalTest (N : ℕ) (p : ℝ) : LatticeD1p N 2 (by norm_num) :=
  (p - 2) • LatticeD1p.ofCc N 2 (by norm_num) (nearCriticalProfile N)

/-- Definitional unfolding of `Papers.arxiv_2609_18142.nearCriticalTest`. -/
theorem nearCriticalTest_def (N : ℕ) (p : ℝ) :
    nearCriticalTest N p =
      (p - 2) • LatticeD1p.ofCc N 2 (by norm_num) (nearCriticalProfile N) := by
  rfl

/-- Pointwise evaluation of `LatticeD1p.toFun` on `nearCriticalTest N p` (`3 ≤ N`). -/
@[simp, grind =]
theorem toFun_nearCriticalTest_apply {N : ℕ} (hN : 3 ≤ N) (p : ℝ) (x : Fin N → ℤ) :
    LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N))
        (nearCriticalTest N p) x =
      (p - 2) * nearCriticalProfile N x := by
  rw [nearCriticalTest_def, LatticeD1p.toFun_smul, Pi.smul_apply, LatticeD1p.toFun_ofCc,
    smul_eq_mul]

/-! ### 2. Bipartite neighbor geometry, admissibility, and Born--Infeld energy -/

/-- No two neighbors of `0` in `ℤ^N` are adjacent in `SimpleGraph.intLatticeGraph N` (unit
steps reverse coordinate-sum parity). -/
private lemma not_adj_of_mem_neighbors_zero {N : ℕ} {x y : Fin N → ℤ}
    (hx : x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ))
    (hy : y ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)) :
    ¬ (SimpleGraph.intLatticeGraph N).Adj x y := by
  intro hxy
  rw [SimpleGraph.mem_intLatticeNeighbors,
    SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord] at hx hy
  rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord] at hxy
  obtain ⟨ix, hxeq, hxabs⟩ := hx
  obtain ⟨iy, hyeq, hyabs⟩ := hy
  obtain ⟨iz, hzeq, hzabs⟩ := hxy
  have hunit : ∀ {w : Fin N → ℤ} {i : Fin N},
      (∀ j : Fin N, j ≠ i → (0 : Fin N → ℤ) j = w j) → |(0 : Fin N → ℤ) i - w i| = 1 →
      (∑ j : Fin N, w j = 1 ∨ ∑ j : Fin N, w j = -1) := by
    intro w i hw hw1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ (hw j hj).symm)
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [Pi.zero_apply, zero_sub, abs_neg] at hw1
    exact eq_or_eq_neg_of_abs_eq hw1
  have hsum_sub : ∑ j : Fin N, x j - ∑ j : Fin N, y j = x iz - y iz := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_single iz (fun j _ hj ↦ by rw [hzeq j hj, sub_self])
      (fun h ↦ absurd (Finset.mem_univ iz) h)
  rcases hunit hxeq hxabs with hx1 | hx1 <;> rcases hunit hyeq hyabs with hy1 | hy1 <;>
    rcases eq_or_eq_neg_of_abs_eq hzabs with hz1 | hz1 <;> omega

/-- Edge-difference bound `|v(y) - v(x)| ≤ (2N - 1) / (2N)` across every lattice edge `x ~ y`
when `1 ≤ N`. -/
private lemma abs_sub_nearCriticalProfile_le {N : ℕ} (hN : 1 ≤ N) {x y : Fin N → ℤ}
    (hxy : (SimpleGraph.intLatticeGraph N).Adj x y) :
    |nearCriticalProfile N y - nearCriticalProfile N x| ≤
      (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  by_cases hx0 : x = 0
  · subst hx0
    have hy_mem := SimpleGraph.mem_intLatticeNeighbors.mpr hxy
    rw [nearCriticalProfile_zero, nearCriticalProfile_of_mem_neighbors hy_mem]
    have hsub : 1 / (2 * (N : ℝ)) - 1 = -((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) := by
      field_simp [h2N_pos.ne']; ring
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h2N_pos.le)]
  · by_cases hy0 : y = 0
    · subst hy0
      have hx_mem := SimpleGraph.mem_intLatticeNeighbors.mpr hxy.symm
      rw [nearCriticalProfile_zero, nearCriticalProfile_of_mem_neighbors hx_mem]
      have hsub : 1 - 1 / (2 * (N : ℝ)) = (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
        field_simp [h2N_pos.ne']
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) h2N_pos.le)]
    · by_cases hxn : x ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)
      · have hyn := fun hyn ↦ not_adj_of_mem_neighbors_zero hxn hyn hxy
        rw [nearCriticalProfile_of_mem_neighbors hxn, nearCriticalProfile_of_notMem hy0 hyn,
          zero_sub, abs_neg, abs_of_pos (div_pos one_pos h2N_pos)]
        exact div_le_div_of_nonneg_right (by linarith) h2N_pos.le
      · by_cases hyn : y ∈ SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)
        · rw [nearCriticalProfile_of_mem_neighbors hyn, nearCriticalProfile_of_notMem hx0 hxn,
            sub_zero, abs_of_pos (div_pos one_pos h2N_pos)]
          exact div_le_div_of_nonneg_right (by linarith) h2N_pos.le
        · rw [nearCriticalProfile_of_notMem hx0 hxn, nearCriticalProfile_of_notMem hy0 hyn,
            sub_self, abs_zero]
          exact div_nonneg (by linarith) h2N_pos.le

/-- Admissibility of `nearCriticalTest N p`: when `1 ≤ N`, `2 ≤ p`, and
`(p - 2) * (2N - 1) / (2N) ≤ 1`, `nearCriticalTest N p` belongs to `admissibleSet N`. -/
theorem nearCriticalTest_mem_admissibleSet {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    (hstep : (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1) :
    nearCriticalTest N p ∈ admissibleSet N := by
  intro x y hxy
  rw [nearCriticalTest_def, LatticeD1p.edgeDiff_smul,
    LatticeD1p.edgeDiff_ofCc (nearCriticalProfile N) hxy, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hp)]
  calc (p - 2) * |nearCriticalProfile N y - nearCriticalProfile N x|
      ≤ (p - 2) * ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (abs_sub_nearCriticalProfile_le hN hxy) (sub_nonneg.mpr hp)
    _ = (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by ring
    _ ≤ 1 := hstep

/-- For `1 ≤ N` and `p ≠ 2`, `nearCriticalTest N p` is nonzero in `D^{1,2}(ℤ^N)`. -/
theorem nearCriticalTest_ne_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : p ≠ 2) :
    nearCriticalTest N p ≠ 0 := by
  intro h0
  rcases smul_eq_zero.mp h0 with hp0 | hcc0
  · exact hp (sub_eq_zero.mp hp0)
  · have hprof0 : nearCriticalProfile N = 0 :=
      LatticeD1p.injective_ofCc hN 2 (by norm_num) (by simpa using hcc0)
    have hval := congrArg (fun f : (Fin N → ℤ) →₀ ℝ ↦ f 0) hprof0
    simp at hval

/-- Exact Born--Infeld energy of `nearCriticalTest N p` (`1 ≤ N`): `2N` center-neighbor edges
contribute difference `(p - 2)(2N - 1)/(2N)` and `2N(2N - 1)` neighbor-exterior edges contribute
difference `(p - 2)/(2N)`. -/
theorem bornInfeldEnergy_nearCriticalTest {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    bornInfeldEnergy (nearCriticalTest N p) =
      2 * (N : ℝ) *
          (1 - √(1 - (p - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2))) +
        2 * (N : ℝ) * (2 * (N : ℝ) - 1) *
          (1 - √(1 - (p - 2) ^ 2 / (4 * (N : ℝ) ^ 2))) := by
  classical
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let u := nearCriticalTest N p
  let f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ := fun x y ↦
    1 - √(1 - |LatticeD1p.edgeDiff u x y| ^ 2)
  let c₁ : ℝ := 1 - √(1 - (p - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2))
  let c₂ : ℝ := 1 - √(1 - (p - 2) ^ 2 / (4 * (N : ℝ) ^ 2))
  let S₁ : Finset (Fin N → ℤ) := SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)
  have hsym : ∀ x y : Fin N → ℤ, f x y = f y x := fun x y ↦ by
    dsimp [f]; rw [LatticeD1p.edgeDiff_swap, abs_neg]
  have hf_0 : ∀ y ∈ S₁, f 0 y = c₁ := fun y hy ↦ by
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    dsimp [f, u, c₁]
    rw [nearCriticalTest_def, LatticeD1p.edgeDiff_smul,
      LatticeD1p.edgeDiff_ofCc (nearCriticalProfile N) hxy,
      nearCriticalProfile_of_mem_neighbors hy, nearCriticalProfile_zero, sq_abs]
    congr 2; field_simp [h2N_pos.ne']; ring
  have hf_S₁_ext : ∀ x ∈ S₁, ∀ y, (SimpleGraph.intLatticeGraph N).Adj x y → y ≠ 0 →
      f x y = c₂ := fun x hx y hxy hy0 ↦ by
    have hyn : y ∉ S₁ := fun hyn ↦ not_adj_of_mem_neighbors_zero hx hyn hxy
    dsimp [f, u, c₂]
    rw [nearCriticalTest_def, LatticeD1p.edgeDiff_smul,
      LatticeD1p.edgeDiff_ofCc (nearCriticalProfile N) hxy,
      nearCriticalProfile_of_notMem hy0 hyn, nearCriticalProfile_of_mem_neighbors hx, sq_abs]
    congr 2; field_simp [h2N_pos.ne']; ring
  have h0_notMem_S₁ : (0 : Fin N → ℤ) ∉ S₁ :=
    fun h0 ↦ (SimpleGraph.mem_intLatticeNeighbors.mp h0).ne rfl
  let B : Finset (Fin N → ℤ) := intL1Ball (0 : Fin N → ℤ) 2
  have h0_mem_B : (0 : Fin N → ℤ) ∈ B := self_mem_intL1Ball 0 2
  have hS₁_sub_B : S₁ ⊆ B := fun x hx ↦ mem_intL1Ball.mpr <| by
    have := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
      (SimpleGraph.mem_intLatticeNeighbors.mp hx)
    omega
  have hf_out_B : ∀ x ∉ B, ∀ y ∈ SimpleGraph.intLatticeNeighbors x, f x y = 0 := by
    intro x hxB y hy
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    have hdx : 2 < intL1Dist 0 x := by simpa [B, mem_intL1Ball] using hxB
    have hdxy := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hxy
    have htri := intL1Dist_triangle 0 y x
    rw [intL1Dist_comm y x, hdxy] at htri
    have hy0 : y ≠ 0 := by rintro rfl; rw [intL1Dist_self] at htri; omega
    have hyn : y ∉ S₁ := fun hyn ↦ by
      have := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
        (SimpleGraph.mem_intLatticeNeighbors.mp hyn)
      omega
    have hx0 : x ≠ 0 := by rintro rfl; exact hxB h0_mem_B
    dsimp [f, u]
    rw [nearCriticalTest_def, LatticeD1p.edgeDiff_smul,
      LatticeD1p.edgeDiff_ofCc (nearCriticalProfile N) hxy,
      nearCriticalProfile_of_notMem hy0 hyn,
      nearCriticalProfile_of_notMem hx0 (fun h ↦ hxB (hS₁_sub_B h))]
    simp
  rw [bornInfeldEnergy_def, latticeEdgeEnergySum_eq_sum_of_support B hf_out_B]
  let B_ext : Finset (Fin N → ℤ) := B \ insert 0 S₁
  rw [← Finset.sum_sdiff (Finset.insert_subset_iff.mpr ⟨h0_mem_B, hS₁_sub_B⟩),
    Finset.sum_insert h0_notMem_S₁]
  have hsum0 : ∑ y ∈ SimpleGraph.intLatticeNeighbors 0, f 0 y = 2 * (N : ℝ) * c₁ := by
    rw [Finset.sum_congr rfl hf_0, Finset.sum_const, SimpleGraph.card_intLatticeNeighbors,
      nsmul_eq_mul]
    push_cast; ring
  have h2N1 : 1 ≤ 2 * N := by omega
  have hsumS₁ : ∑ x ∈ S₁, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y =
      2 * (N : ℝ) * c₁ + 2 * (N : ℝ) * (2 * (N : ℝ) - 1) * c₂ := by
    have hx_eq : ∀ x ∈ S₁, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y =
        c₁ + (2 * (N : ℝ) - 1) * c₂ := fun x hx ↦ by
      have h0nx := SimpleGraph.mem_intLatticeNeighbors.mpr
        (SimpleGraph.mem_intLatticeNeighbors.mp hx).symm
      rw [← Finset.add_sum_erase _ _ h0nx, hsym x 0, hf_0 x hx]
      have her : ∀ y ∈ (SimpleGraph.intLatticeNeighbors x).erase 0, f x y = c₂ := fun y hy ↦
        hf_S₁_ext x hx y (SimpleGraph.mem_intLatticeNeighbors.mp (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy)
      rw [Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem h0nx,
        SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_sub h2N1]
      push_cast; ring
    rw [Finset.sum_congr rfl hx_eq, Finset.sum_const, SimpleGraph.card_intLatticeNeighbors,
      nsmul_eq_mul]
    push_cast; ring
  have hsum_ext : ∑ x ∈ B_ext, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y =
      2 * (N : ℝ) * (2 * (N : ℝ) - 1) * c₂ := by
    have hfilt : ∀ x ∈ B_ext, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y =
        ∑ y ∈ S₁, if (SimpleGraph.intLatticeGraph N).Adj x y then c₂ else 0 := fun x hx ↦ by
      have hnot := (Finset.mem_sdiff.mp hx).2
      have hx0 : x ≠ 0 := by rintro rfl; exact hnot (Finset.mem_insert_self _ _)
      have hxn : x ∉ S₁ := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      have hvan : ∀ y ∈ SimpleGraph.intLatticeNeighbors x, y ∉ S₁ → f x y = 0 := fun y hy hyn ↦ by
        have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
        have hy0 : y ≠ 0 := fun h ↦ hxn (SimpleGraph.mem_intLatticeNeighbors.mpr (h ▸ hxy.symm))
        dsimp [f, u]
        rw [nearCriticalTest_def, LatticeD1p.edgeDiff_smul,
          LatticeD1p.edgeDiff_ofCc (nearCriticalProfile N) hxy,
          nearCriticalProfile_of_notMem hy0 hyn, nearCriticalProfile_of_notMem hx0 hxn]
        simp
      rw [← Finset.sum_filter_of_ne (p := fun y ↦ y ∈ S₁) (fun y hy hfy ↦ by
        by_contra hyn; exact hfy (hvan y hy hyn))]
      have hfeq : (SimpleGraph.intLatticeNeighbors x).filter (fun y ↦ y ∈ S₁) =
          S₁.filter (fun y ↦ (SimpleGraph.intLatticeGraph N).Adj x y) := by
        ext y; simp [SimpleGraph.mem_intLatticeNeighbors, and_comm]
      rw [hfeq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      split_ifs with hxy
      · rw [hsym x y]; exact hf_S₁_ext y hy x hxy.symm hx0
      · rfl
    rw [Finset.sum_congr rfl hfilt, Finset.sum_comm]
    have hy_eq : ∀ y ∈ S₁,
        (∑ x ∈ B_ext, if (SimpleGraph.intLatticeGraph N).Adj x y then c₂ else 0) =
          (2 * (N : ℝ) - 1) * c₂ := fun y hy ↦ by
      have hfeq : B_ext.filter (fun x ↦ (SimpleGraph.intLatticeGraph N).Adj x y) =
          (SimpleGraph.intLatticeNeighbors y).erase 0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_intLatticeNeighbors]
        refine ⟨fun ⟨hxB, hxy⟩ ↦ ⟨?_, hxy.symm⟩, fun ⟨hx0, hyx⟩ ↦ ⟨?_, hyx.symm⟩⟩
        · rintro rfl; exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_insert_self _ _)
        · have hxn : x ∉ S₁ := fun hxn ↦ not_adj_of_mem_neighbors_zero hy hxn hyx
          have hdy := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
            (SimpleGraph.mem_intLatticeNeighbors.mp hy)
          have hdyx := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hyx
          have hdx : intL1Dist 0 x ≤ 2 := by have := intL1Dist_triangle 0 y x; omega
          exact Finset.mem_sdiff.mpr ⟨mem_intL1Ball.mpr hdx, by simp [hx0, hxn]⟩
      have h0ny := SimpleGraph.mem_intLatticeNeighbors.mpr
        (SimpleGraph.mem_intLatticeNeighbors.mp hy).symm
      rw [← Finset.sum_filter, hfeq, Finset.sum_const, Finset.card_erase_of_mem h0ny,
        SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul, Nat.cast_sub h2N1]
      push_cast; ring
    rw [Finset.sum_congr rfl hy_eq, Finset.sum_const, SimpleGraph.card_intLatticeNeighbors,
      nsmul_eq_mul]
    push_cast; ring
  change (1 / 2 : ℝ) *
      (∑ x ∈ B_ext, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y +
        ((∑ y ∈ SimpleGraph.intLatticeNeighbors 0, f 0 y) +
          ∑ x ∈ S₁, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y)) = _
  rw [hsum0, hsumS₁, hsum_ext]
  dsimp [c₁, c₂]; ring

/-- The rescaled Born--Infeld energy quotient `A_p = J(u_p) / (p - 2) ^ 2` (`p ≠ 2`). -/
noncomputable def nearCriticalEnergyQuotient (N : ℕ) (p : ℝ) : ℝ :=
  2 * (N : ℝ) *
      ((1 - √(1 - (p - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2))) / (p - 2) ^ 2) +
    2 * (N : ℝ) * (2 * (N : ℝ) - 1) *
      ((1 - √(1 - (p - 2) ^ 2 / (4 * (N : ℝ) ^ 2))) / (p - 2) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2609_18142.nearCriticalEnergyQuotient`. -/
theorem nearCriticalEnergyQuotient_def (N : ℕ) (p : ℝ) :
    nearCriticalEnergyQuotient N p =
      2 * (N : ℝ) *
          ((1 - √(1 - (p - 2) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2))) /
            (p - 2) ^ 2) +
        2 * (N : ℝ) * (2 * (N : ℝ) - 1) *
          ((1 - √(1 - (p - 2) ^ 2 / (4 * (N : ℝ) ^ 2))) / (p - 2) ^ 2) := by
  rfl

/-- Factoring identity `bornInfeldEnergy (nearCriticalTest N p) = (p - 2) ^ 2 * A_p` (`p ≠ 2`). -/
theorem bornInfeldEnergy_nearCriticalTest_eq_mul_quotient {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp : p ≠ 2) :
    bornInfeldEnergy (nearCriticalTest N p) =
      (p - 2) ^ 2 * nearCriticalEnergyQuotient N p := by
  have hp2 : (p - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hp)
  rw [bornInfeldEnergy_nearCriticalTest hN, nearCriticalEnergyQuotient_def]
  field_simp [hp2]

/-! ### 3. Exact `ℓ^α` norm and near-critical variational bound -/

/-- Exact `ℓ^α` series evaluation for `nearCriticalTest N p` (`3 ≤ N`, `2 ≤ p`, `0 < α`):
`∑' x, |u_p(x)| ^ α = (p - 2) ^ α * (1 + (2N) ^ (1 - α))`. -/
theorem tsum_rpow_nearCriticalTest {N : ℕ} (hN : 3 ≤ N) {p α : ℝ} (hp : 2 ≤ p) (hα : 0 < α) :
    (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N))
          (nearCriticalTest N p) x| ^ α) =
      (p - 2) ^ α * (1 + (2 * (N : ℝ)) ^ (1 - α)) := by
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  let S₁ : Finset (Fin N → ℤ) := SimpleGraph.intLatticeNeighbors (0 : Fin N → ℤ)
  have h0_notMem_S₁ : (0 : Fin N → ℤ) ∉ S₁ :=
    fun h0 ↦ (SimpleGraph.mem_intLatticeNeighbors.mp h0).ne rfl
  rw [tsum_eq_sum (s := insert 0 S₁)]
  · rw [Finset.sum_insert h0_notMem_S₁]
    have h0_term : |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N))
        (nearCriticalTest N p) 0| ^ α = (p - 2) ^ α := by
      rw [toFun_nearCriticalTest_apply hN, nearCriticalProfile_zero, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hp)]
    have hS₁_term : ∀ x ∈ S₁,
        |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N))
          (nearCriticalTest N p) x| ^ α =
          (p - 2) ^ α * (2 * (N : ℝ)) ^ (-α) := fun x hx ↦ by
      rw [toFun_nearCriticalTest_apply hN, nearCriticalProfile_of_mem_neighbors hx, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hp), abs_of_pos (div_pos one_pos h2N_pos),
        Real.mul_rpow (sub_nonneg.mpr hp) (div_nonneg zero_le_one h2N_pos.le),
        one_div, Real.inv_rpow h2N_pos.le, Real.rpow_neg h2N_pos.le]
    rw [h0_term, Finset.sum_congr rfl hS₁_term, Finset.sum_const,
      SimpleGraph.card_intLatticeNeighbors, nsmul_eq_mul]
    have h1 : (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (-α) = (2 * (N : ℝ)) ^ (1 - α) := by
      have hadd := Real.rpow_add h2N_pos 1 (-α)
      rw [Real.rpow_one] at hadd
      rw [← hadd, sub_eq_add_neg]
    push_cast
    calc (p - 2) ^ α + 2 * (N : ℝ) * ((p - 2) ^ α * (2 * (N : ℝ)) ^ (-α))
        = (p - 2) ^ α + (p - 2) ^ α * ((2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (-α)) := by ring
      _ = (p - 2) ^ α * (1 + (2 * (N : ℝ)) ^ (1 - α)) := by rw [h1]; ring
  · intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx (Finset.mem_insert_self _ _)
    have hxn : x ∉ S₁ := fun h ↦ hx (Finset.mem_insert_of_mem h)
    rw [toFun_nearCriticalTest_apply hN, nearCriticalProfile_of_notMem hx0 hxn, mul_zero,
      abs_zero, Real.zero_rpow hα.ne']

/-- Variational upper bound at `α(p) = sobolevConjugate N p` (`3 ≤ N`, `2 < p < N`,
`(p - 2)(2N - 1)/(2N) ≤ 1`):
`C_{N,α(p)} ≤ (p - 2) ^ (2 - p) * A_p / (1 + (2N) ^ (1 - α(p))) ^ ((N - p) / N)`. -/
theorem optimalConst_sobolevConjugate_le_nearCritical {N : ℕ} (hN : 3 ≤ N) {p : ℝ}
    (hp2 : 2 < p) (hpN : p < (N : ℝ))
    (hstep : (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1) :
    optimalConst hN (TauCeti.sobolevConjugate N p) ≤
      (p - 2) ^ (2 - p) * nearCriticalEnergyQuotient N p /
        (1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N p)) ^ (((N : ℝ) - p) / (N : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hp_sub_pos : 0 < p - 2 := sub_pos.mpr hp2
  let α : ℝ := TauCeti.sobolevConjugate N p
  have hα_def : α = (N : ℝ) * p / ((N : ℝ) - p) := by
    rw [show α = TauCeti.sobolevConjugate N p from rfl, TauCeti.sobolevConjugate_def, mul_comm]
  have hNp_pos : 0 < (N : ℝ) - p := sub_pos.mpr hpN
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hexp_eq : (N : ℝ) / ((N : ℝ) + α) = ((N : ℝ) - p) / (N : ℝ) := by
    have hden : (N : ℝ) + α ≠ 0 := by positivity
    rw [hα_def]; field_simp [hN0.ne', hNp_pos.ne', hden]; ring
  have hα_mul_exp : α * (((N : ℝ) - p) / (N : ℝ)) = p := by
    rw [hα_def]; field_simp [hN0.ne', hNp_pos.ne']
  have h1N : 1 ≤ N := by omega
  have hu_adm := nearCriticalTest_mem_admissibleSet h1N hp2.le hstep
  have hu_ne := nearCriticalTest_ne_zero h1N hp2.ne'
  have hℓp : Memℓp
      (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N))
        (nearCriticalTest N p))
      (ENNReal.ofReal α) := by
    refine memℓp_toFun_of_criticalExp_le hN ?_ (nearCriticalTest N p)
    rw [criticalExp_def, hα_def, div_le_div_iff₀ (by linarith) hNp_pos]
    nlinarith [mul_pos (sq_pos_of_pos hN0) hp_sub_pos]
  change optimalConst hN α ≤
    (p - 2) ^ (2 - p) * nearCriticalEnergyQuotient N p /
      (1 + (2 * (N : ℝ)) ^ (1 - α)) ^ (((N : ℝ) - p) / (N : ℝ))
  refine (optimalConst_le_div hN hu_adm hℓp hu_ne).trans_eq ?_
  rw [bornInfeldEnergy_nearCriticalTest_eq_mul_quotient (by omega) hp2.ne',
    tsum_rpow_nearCriticalTest hN hp2.le hα_pos, hexp_eq]
  have hbase_pos : 0 < 1 + (2 * (N : ℝ)) ^ (1 - α) := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hp_sub_pos.le _) hbase_pos.le,
    ← Real.rpow_mul hp_sub_pos.le, hα_mul_exp]
  have hpow_div : (p - 2) ^ 2 / (p - 2) ^ p = (p - 2) ^ (2 - p) := by
    rw [← Real.rpow_natCast (p - 2) 2, ← Real.rpow_sub hp_sub_pos]; norm_num
  have hden_ne := (Real.rpow_pos_of_pos hbase_pos (((N : ℝ) - p) / (N : ℝ))).ne'
  have hp_pow_ne := (Real.rpow_pos_of_pos hp_sub_pos p).ne'
  rw [← hpow_div]
  field_simp [hden_ne, hp_pow_ne]

/-! ### 4. Right-hand limits as `p → 2⁺` and strict upper bound near `2*` -/

/-- Right-hand limit `(1 - √(1 - c * (p - 2) ^ 2)) / (p - 2) ^ 2 → c / 2` as `p → 2⁺`. -/
private lemma tendsto_one_sub_sqrt_div_sq_nhdsGT_two (c : ℝ) :
    Tendsto
      (fun p : ℝ ↦ (1 - √(1 - c * (p - 2) ^ 2)) / (p - 2) ^ 2)
      (𝓝[>] 2)
      (𝓝 (c / 2)) := by
  let g : ℝ → ℝ := fun p ↦ c / (1 + √(1 - c * (p - 2) ^ 2))
  have heq :
      (fun p : ℝ ↦ (1 - √(1 - c * (p - 2) ^ 2)) / (p - 2) ^ 2) =ᶠ[𝓝[>] 2] g := by
    have hcont_sub : ContinuousAt (fun p : ℝ ↦ c * (p - 2) ^ 2) 2 :=
      continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)
    have hlt : c * ((2 : ℝ) - 2) ^ 2 < 1 := by norm_num
    have hev1 : ∀ᶠ p : ℝ in 𝓝[>] 2, c * (p - 2) ^ 2 < 1 :=
      (hcont_sub.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hlt)
    filter_upwards [hev1.and self_mem_nhdsWithin] with p ⟨hlt_p, hp2⟩
    have hp_ne : (p - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hp2).ne'
    have hden_pos : 0 < 1 + √(1 - c * (p - 2) ^ 2) := by positivity
    have hsq : √(1 - c * (p - 2) ^ 2) ^ 2 = 1 - c * (p - 2) ^ 2 :=
      Real.sq_sqrt (by linarith)
    dsimp [g]
    rw [div_eq_div_iff hp_ne hden_pos.ne']
    nlinarith
  have hg_cont : ContinuousAt g 2 := by
    refine continuousAt_const.div (continuousAt_const.add ?_) (by norm_num)
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).pow 2)))
  have hg_val : g 2 = c / 2 := by dsimp [g]; norm_num
  exact (hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Right-hand limit `(p - 2) ^ (2 - p) → 1` as `p → 2⁺`. -/
theorem tendsto_sub_two_rpow_two_sub_nhdsGT_two :
    Tendsto (fun p : ℝ ↦ (p - 2) ^ (2 - p)) (𝓝[>] 2) (𝓝 1) := by
  let g : ℝ → ℝ := fun p ↦ Real.exp (-((p - 2) * Real.log (p - 2)))
  have heq : (fun p : ℝ ↦ (p - 2) ^ (2 - p)) =ᶠ[𝓝[>] 2] g := by
    filter_upwards [self_mem_nhdsWithin] with p (hp : 2 < p)
    dsimp [g]
    rw [Real.rpow_def_of_pos (sub_pos.mpr hp)]
    congr 1; ring
  have hg_cont : ContinuousAt g 2 :=
    Real.continuous_exp.continuousAt.comp
      ((Real.continuous_mul_log.continuousAt.comp (continuousAt_id.sub continuousAt_const)).neg)
  have hg_val : g 2 = 1 := by dsimp [g]; simp
  exact (hg_val ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

/-- Right-hand limit `nearCriticalEnergyQuotient N p → (2N - 1) / 2` as `p → 2⁺` (`1 ≤ N`). -/
theorem tendsto_nearCriticalEnergyQuotient_nhdsGT_two {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (nearCriticalEnergyQuotient N) (𝓝[>] 2) (𝓝 ((2 * (N : ℝ) - 1) / 2)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c₁ : ℝ := (2 * (N : ℝ) - 1) ^ 2 / (4 * (N : ℝ) ^ 2)
  let c₂ : ℝ := 1 / (4 * (N : ℝ) ^ 2)
  have hfn_eq : nearCriticalEnergyQuotient N = fun p ↦
      2 * (N : ℝ) * ((1 - √(1 - c₁ * (p - 2) ^ 2)) / (p - 2) ^ 2) +
        2 * (N : ℝ) * (2 * (N : ℝ) - 1) * ((1 - √(1 - c₂ * (p - 2) ^ 2)) / (p - 2) ^ 2) := by
    ext p; rw [nearCriticalEnergyQuotient_def]; dsimp [c₁, c₂]; ring_nf
  rw [hfn_eq]
  have ht1 := (tendsto_one_sub_sqrt_div_sq_nhdsGT_two c₁).const_mul (2 * (N : ℝ))
  have ht2 := (tendsto_one_sub_sqrt_div_sq_nhdsGT_two c₂).const_mul
    (2 * (N : ℝ) * (2 * (N : ℝ) - 1))
  have hlim_eq :
      2 * (N : ℝ) * (c₁ / 2) + 2 * (N : ℝ) * (2 * (N : ℝ) - 1) * (c₂ / 2) =
        (2 * (N : ℝ) - 1) / 2 := by
    dsimp [c₁, c₂]; field_simp [hN0.ne']; ring
  exact hlim_eq ▸ ht1.add ht2

/-- Strict upper bound near `2*`: for every `N ≥ 3`, there exists `δ > 0` such that
`optimalConst hN α < (2 * N - 1) / 2` whenever `criticalExp N < α < criticalExp N + δ`. -/
theorem exists_near_critical_optimalConst_lt {N : ℕ} (hN : 3 ≤ N) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ α : ℝ, criticalExp N < α → α < criticalExp N + δ →
        optimalConst hN α < (2 * (N : ℝ) - 1) / 2 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have h1N : 1 ≤ N := by omega
  let Q : ℝ → ℝ := fun p ↦
    (p - 2) ^ (2 - p) * nearCriticalEnergyQuotient N p /
      (1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N p)) ^ (((N : ℝ) - p) / (N : ℝ))
  let L : ℝ :=
    ((2 * (N : ℝ) - 1) / 2) /
      (1 + (2 * (N : ℝ)) ^ (1 - criticalExp N)) ^ (((N : ℝ) - 2) / (N : ℝ))
  have hden_cont : ContinuousAt
      (fun p : ℝ ↦
        (1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N p)) ^ (((N : ℝ) - p) / (N : ℝ)))
      2 := by
    have hconj_cont : ContinuousAt (TauCeti.sobolevConjugate N) 2 := by
      rw [funext (TauCeti.sobolevConjugate_def N)]
      refine (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by linarith)
    have hbase_cont : ContinuousAt
        (fun p : ℝ ↦ 1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N p)) 2 :=
      continuousAt_const.add
        (continuousAt_const.rpow (continuousAt_const.sub hconj_cont) (Or.inl h2N_pos.ne'))
    exact hbase_cont.rpow ((continuousAt_const.sub continuousAt_id).div_const (N : ℝ))
      (Or.inl (by positivity))
  have hden_pos :
      0 < (1 + (2 * (N : ℝ)) ^ (1 - criticalExp N)) ^ (((N : ℝ) - 2) / (N : ℝ)) := by positivity
  have hQ_tend : Tendsto Q (𝓝[>] 2) (𝓝 L) := by
    have hnum_tend := tendsto_sub_two_rpow_two_sub_nhdsGT_two.mul
      (tendsto_nearCriticalEnergyQuotient_nhdsGT_two h1N)
    have hden_val :
        (1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N 2)) ^ (((N : ℝ) - 2) / (N : ℝ)) =
          (1 + (2 * (N : ℝ)) ^ (1 - criticalExp N)) ^ (((N : ℝ) - 2) / (N : ℝ)) := by
      rw [criticalExp_eq_sobolevConjugate]
    have hden_tend : Tendsto
        (fun p : ℝ ↦
          (1 + (2 * (N : ℝ)) ^ (1 - TauCeti.sobolevConjugate N p)) ^ (((N : ℝ) - p) / (N : ℝ)))
        (𝓝[>] 2)
        (𝓝 ((1 + (2 * (N : ℝ)) ^ (1 - criticalExp N)) ^ (((N : ℝ) - 2) / (N : ℝ)))) :=
      hden_val ▸ hden_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hL_eq : L = (1 * ((2 * (N : ℝ) - 1) / 2)) /
        (1 + (2 * (N : ℝ)) ^ (1 - criticalExp N)) ^ (((N : ℝ) - 2) / (N : ℝ)) := by
      dsimp [L]; ring
    rw [hL_eq]
    exact hnum_tend.div hden_tend hden_pos.ne'
  have hL_lt : L < (2 * (N : ℝ) - 1) / 2 := by
    have h1_lt_base : 1 < 1 + (2 * (N : ℝ)) ^ (1 - criticalExp N) := by
      linarith [Real.rpow_pos_of_pos h2N_pos (1 - criticalExp N)]
    exact div_lt_self (by linarith) (Real.one_lt_rpow h1_lt_base (div_pos (by linarith) hN0))
  have hbound : ∀ᶠ p : ℝ in 𝓝[>] 2, p < (N : ℝ) ∧
      (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1 ∧ Q p < (2 * (N : ℝ) - 1) / 2 := by
    have hevN : ∀ᶠ p : ℝ in 𝓝[>] 2, p < (N : ℝ) :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by linarith : (2 : ℝ) < (N : ℝ)))
    have hstep_cont :
        ContinuousAt (fun p : ℝ ↦ (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ))) 2 :=
      ((continuousAt_id.sub continuousAt_const).mul continuousAt_const).div_const _
    have hevS : ∀ᶠ p : ℝ in 𝓝[>] 2, (p - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) < 1 :=
      (hstep_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : ((2 : ℝ) - 2) * (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) < 1))
    exact hevN.and ((hevS.mono fun _ h ↦ h.le).and (hQ_tend.eventually (gt_mem_nhds hL_lt)))
  have hp_tend : Tendsto (pAlpha N) (𝓝[>] (criticalExp N)) (𝓝[>] 2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pAlpha_nhdsGT_criticalExp hN) ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : criticalExp N < α)
    exact (two_lt_pAlpha_iff hN ((criticalExp_pos hN).trans hα)).mpr hα
  have hev_α : ∀ᶠ α : ℝ in 𝓝[>] (criticalExp N), optimalConst hN α < (2 * (N : ℝ) - 1) / 2 := by
    filter_upwards [hp_tend.eventually hbound, self_mem_nhdsWithin] with α ⟨hpN, hpS, hQ⟩ hα_gt
    have hα_pos : 0 < α := (criticalExp_pos hN).trans hα_gt
    have hp2 : 2 < pAlpha N α := (two_lt_pAlpha_iff hN hα_pos).mpr hα_gt
    have hle : optimalConst hN α ≤ Q (pAlpha N α) := by
      conv_lhs => rw [← sobolevConjugate_pAlpha h1N hα_pos]
      exact optimalConst_sobolevConjugate_le_nearCritical hN hp2 hpN hpS
    exact hle.trans_lt hQ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_α
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_α
  refine ⟨δ, hδ_pos, fun α hα_gt hα_lt ↦ hδ ?_ hα_gt⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα_gt)]
  linarith

end Papers.arxiv_2609_18142
