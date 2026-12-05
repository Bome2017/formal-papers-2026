module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Submodular Power-Complement Rank Functions and Greedy Multi-Path Selection

This module formalizes the submodular polymatroid structure and skewed draft distribution of
greedy multi-path block verification from `arXiv:2602.16961` (v1):

* **Submodular power-complement rank function**: `powerComplementFn`
  (`T ↦ 1 - (1 - ∑ x ∈ T, q x) ^ K`) and `isPolymatroidFn_powerComplementFn`, establishing
  normalization, monotonicity, and diminishing marginal returns on finite ground sets.
* **Greedy skewed mass along a global ranking**: `greedySkewedMass`
  (`x ↦ (∑ y ≤ x, q y) ^ K - (∑ y < x, q y) ^ K`), nonnegativity (`greedySkewedMass_nonneg`),
  unit-path specialization (`greedySkewedMass_one`), prefix and global telescoping
  (`sum_greedySkewedMass_Iic`, `sum_greedySkewedMass_eq`, `sum_greedySkewedMass_eq_one`),
  submodular domination (`sum_greedySkewedMass_le_powerComplementFn`), and likelihood-ratio
  monotonicity along the global ranking (`greedySkewedMass_ratio_mul_le`,
  `greedySkewedMass_div_le_div`).
* **Polymatroid greedy connection**: `greedySkewedMass_eq_greedyVec` identifies `greedySkewedMass`
  with Edmonds' greedy vector `greedyVec (powerComplementFn q K) σ` along any antitone enumeration
  `σ : Fin n ≃ Ω`, yielding polymatroid membership (`greedySkewedMass_mem_polymatroid`) and
  weighted greedy optimality (`greedySkewedMass_edmonds_optimal`).
* **Canonical max-rank selection distribution**: `greedySelectRule` (selecting the highest-ranked
  candidate path and breaking ties by smallest index), `greedySelectPMF`,
  `le_apply_greedySelectRule`, `greedySelectRule_le_of_eq`, `iidPMF`, and
  `greedySelect_induced_dist` proving that under i.i.d. sampling from `q : PMF Ω`, the selected
  candidate follows `greedySkewedMass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators

/-! ### Submodular power-complement rank function -/

/-- The power-complement set function `T ↦ 1 - (1 - ∑ x ∈ T, q x) ^ K` associated with weight
function `q : Ω → ℝ` and exponent `K : ℕ`. -/
def powerComplementFn {Ω : Type*} (q : Ω → ℝ) (K : ℕ) (T : Finset Ω) : ℝ :=
  1 - (1 - ∑ x ∈ T, q x) ^ K

/-- Definitional formula for `powerComplementFn`. -/
theorem powerComplementFn_def {Ω : Type*} (q : Ω → ℝ) (K : ℕ) :
    powerComplementFn q K = fun T : Finset Ω ↦ 1 - (1 - ∑ x ∈ T, q x) ^ K := rfl

/-- Pointwise evaluation of `powerComplementFn`. -/
@[simp, grind =] theorem powerComplementFn_apply {Ω : Type*} (q : Ω → ℝ) (K : ℕ)
    (T : Finset Ω) : powerComplementFn q K T = 1 - (1 - ∑ x ∈ T, q x) ^ K := rfl

/-- For any nonnegative weight function `q : Ω → ℝ` with total weight at most `1` and any
`K ≥ 1`, `powerComplementFn q K` is a polymatroid rank function. -/
theorem isPolymatroidFn_powerComplementFn {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {q : Ω → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x ≤ 1) {K : ℕ} (hK : 1 ≤ K) :
    IsPolymatroidFn (powerComplementFn q K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [isPolymatroidFn_iff]
  refine ⟨by simp, fun S T hST ↦ ?_, ?_⟩
  · simp only [powerComplementFn_apply]
    have hT1 : 0 ≤ 1 - ∑ x ∈ T, q x :=
      sub_nonneg.mpr ((Finset.sum_le_univ_sum_of_nonneg hq0).trans hq1)
    have hST_sum : ∑ x ∈ S, q x ≤ ∑ x ∈ T, q x :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ ↦ hq0 x
    exact sub_le_sub_left (pow_le_pow_left₀ hT1 (sub_le_sub_left hST_sum 1) (m + 1)) 1
  · rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST e heT
    have heS : e ∉ S := fun h ↦ heT (hST h)
    rw [marginalReturn_def, marginalReturn_def, powerComplementFn_apply, powerComplementFn_apply,
      powerComplementFn_apply, powerComplementFn_apply, Finset.sum_insert heT,
      Finset.sum_insert heS]
    set u : ℝ := 1 - (q e + ∑ x ∈ T, q x)
    set v : ℝ := 1 - (q e + ∑ x ∈ S, q x)
    have hu : 0 ≤ u := by
      have hins : q e + ∑ x ∈ T, q x ≤ ∑ x, q x := by
        rw [← Finset.sum_insert heT]
        exact Finset.sum_le_univ_sum_of_nonneg hq0
      exact sub_nonneg.mpr (hins.trans hq1)
    have huv : u ≤ v := by
      have hST_sum : ∑ x ∈ S, q x ≤ ∑ x ∈ T, q x :=
        Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ ↦ hq0 x
      linarith
    have hv : 0 ≤ v := hu.trans huv
    have hu_add : 1 - ∑ x ∈ T, q x = q e + u := by ring
    have hv_add : 1 - ∑ x ∈ S, q x = q e + v := by ring
    rw [hu_add, hv_add]
    have hgeom_u : (1 - u ^ (m + 1)) - (1 - (q e + u) ^ (m + 1)) =
        (∑ i ∈ Finset.range (m + 1), (q e + u) ^ i * u ^ (m + 1 - 1 - i)) * q e := by
      have h := geom_sum₂_mul_add (q e) u (m + 1)
      linarith
    have hgeom_v : (1 - v ^ (m + 1)) - (1 - (q e + v) ^ (m + 1)) =
        (∑ i ∈ Finset.range (m + 1), (q e + v) ^ i * v ^ (m + 1 - 1 - i)) * q e := by
      have h := geom_sum₂_mul_add (q e) v (m + 1)
      linarith
    rw [hgeom_u, hgeom_v]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (hq0 e)
    exact mul_le_mul
      (pow_le_pow_left₀ (add_nonneg (hq0 e) hu) (add_le_add_right huv (q e)) i)
      (pow_le_pow_left₀ hu huv _)
      (pow_nonneg hu _)
      (pow_nonneg (add_nonneg (hq0 e) hv) i)

/-! ### Greedy skewed mass along a global ranking -/

/-- Greedy skewed mass assigned to `x : Ω` under weight `q : Ω → ℝ` and `K : ℕ` draws along
the linear ordering on `Ω`. -/
def greedySkewedMass {Ω : Type*} [Fintype Ω] [LinearOrder Ω] (q : Ω → ℝ) (K : ℕ) (x : Ω) : ℝ :=
  (∑ y : Ω with y ≤ x, q y) ^ K - (∑ y : Ω with y < x, q y) ^ K

/-- Definitional formula for `greedySkewedMass`. -/
theorem greedySkewedMass_def {Ω : Type*} [Fintype Ω] [LinearOrder Ω] (q : Ω → ℝ) (K : ℕ) :
    greedySkewedMass q K =
      fun x : Ω ↦ (∑ y : Ω with y ≤ x, q y) ^ K - (∑ y : Ω with y < x, q y) ^ K := rfl

/-- Pointwise evaluation of `greedySkewedMass`. -/
@[simp, grind =] theorem greedySkewedMass_apply {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : Ω → ℝ) (K : ℕ) (x : Ω) :
    greedySkewedMass q K x =
      (∑ y : Ω with y ≤ x, q y) ^ K - (∑ y : Ω with y < x, q y) ^ K := rfl

private lemma sum_filter_le_eq_sum_filter_lt_add {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : Ω → ℝ) (x : Ω) :
    ∑ y : Ω with y ≤ x, q y = (∑ y : Ω with y < x, q y) + q x := by
  have hfilt : Finset.univ.filter (fun y : Ω ↦ y ≤ x) =
      insert x (Finset.univ.filter (fun y : Ω ↦ y < x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hx : x ∉ Finset.univ.filter (fun y : Ω ↦ y < x) := by simp
  rw [hfilt, Finset.sum_insert hx, add_comm]

/-- For nonnegative weights `q : Ω → ℝ` and `K ≥ 1`, `greedySkewedMass q K x` is nonnegative. -/
theorem greedySkewedMass_nonneg {Ω : Type*} [Fintype Ω] [LinearOrder Ω] {q : Ω → ℝ}
    (hq0 : ∀ y, 0 ≤ q y) {K : ℕ} (hK : 1 ≤ K) (x : Ω) :
    0 ≤ greedySkewedMass q K x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [greedySkewedMass_apply, sum_filter_le_eq_sum_filter_lt_add]
  have hlt_nonneg : 0 ≤ ∑ y : Ω with y < x, q y :=
    Finset.sum_nonneg fun y _ ↦ hq0 y
  exact sub_nonneg.mpr (pow_le_pow_left₀ hlt_nonneg (le_add_of_nonneg_right (hq0 x)) (m + 1))

/-- When `K = 1`, `greedySkewedMass q 1 x` reduces to `q x`. -/
theorem greedySkewedMass_one {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : Ω → ℝ) (x : Ω) : greedySkewedMass q 1 x = q x := by
  rw [greedySkewedMass_apply, pow_one, pow_one, sum_filter_le_eq_sum_filter_lt_add,
    add_sub_cancel_left]

private lemma sum_greedySkewedMass_orderIso_prefix {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : Ω → ℝ) (K : ℕ) {k : ℕ} (hk : k ≤ Fintype.card Ω) :
    let τ : Fin (Fintype.card Ω) ≃o Ω := Fintype.orderIsoFinOfCardEq Ω rfl
    ∑ j : Fin (Fintype.card Ω) with j.val < k, greedySkewedMass q K (τ j) =
      (∑ j : Fin (Fintype.card Ω) with j.val < k, q (τ j)) ^ K - 0 ^ K := by
  intro τ
  let F : ℕ → ℝ := fun m ↦ (∑ j : Fin (Fintype.card Ω) with j.val < m, q (τ j)) ^ K
  have hterm : ∀ i : Fin (Fintype.card Ω),
      greedySkewedMass q K (τ i) = F (i.val + 1) - F i.val := by
    intro i
    rw [greedySkewedMass_apply]
    have hle : ∑ y : Ω with y ≤ τ i, q y =
        ∑ j : Fin (Fintype.card Ω) with j.val < i.val + 1, q (τ j) := by
      refine Finset.sum_bij (fun y _ ↦ τ.symm y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ τ.symm.injective h) (fun j hj ↦ ?_) (fun y _ ↦ by simp)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hsymm : τ.symm y ≤ i := by simpa using τ.symm.le_iff_le.mpr hy
        exact Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hsymm)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨τ j, τ.le_iff_le.mpr (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hj)),
          τ.symm_apply_apply j⟩
    have hlt : ∑ y : Ω with y < τ i, q y =
        ∑ j : Fin (Fintype.card Ω) with j.val < i.val, q (τ j) := by
      refine Finset.sum_bij (fun y _ ↦ τ.symm y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ τ.symm.injective h) (fun j hj ↦ ?_) (fun y _ ↦ by simp)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hsymm : τ.symm y < i := by simpa using τ.symm.lt_iff_lt.mpr hy
        exact Fin.lt_def.mp hsymm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨τ j, τ.lt_iff_lt.mpr (Fin.lt_def.mpr hj), τ.symm_apply_apply j⟩
    rw [hle, hlt]
  have hbij : ∑ j : Fin (Fintype.card Ω) with j.val < k, greedySkewedMass q K (τ j) =
      ∑ m ∈ Finset.range k, (F (m + 1) - F m) := by
    refine Finset.sum_bij (fun j _ ↦ j.val)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_) (fun j _ ↦ hterm j)
    have hm_lt : m < Fintype.card Ω := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) hk
    exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  rw [hbij, Finset.sum_range_sub F k]
  have hF0 : ∑ j : Fin (Fintype.card Ω) with j.val < 0, q (τ j) = 0 := by simp
  dsimp only [F]
  rw [hF0]

/-- Summing `greedySkewedMass q K` over all `x : Ω` telescopes to `(∑ x : Ω, q x) ^ K - 0 ^ K`. -/
theorem sum_greedySkewedMass_eq {Ω : Type*} [Fintype Ω] [LinearOrder Ω] (q : Ω → ℝ) (K : ℕ) :
    ∑ x : Ω, greedySkewedMass q K x = (∑ x : Ω, q x) ^ K - 0 ^ K := by
  let τ : Fin (Fintype.card Ω) ≃o Ω := Fintype.orderIsoFinOfCardEq Ω rfl
  have hpref := sum_greedySkewedMass_orderIso_prefix q K (le_refl (Fintype.card Ω))
  have hL : ∑ j : Fin (Fintype.card Ω) with j.val < Fintype.card Ω, greedySkewedMass q K (τ j) =
      ∑ x : Ω, greedySkewedMass q K x := by
    rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]
    exact Equiv.sum_comp τ.toEquiv (greedySkewedMass q K)
  have hR : ∑ j : Fin (Fintype.card Ω) with j.val < Fintype.card Ω, q (τ j) = ∑ x : Ω, q x := by
    rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt)]
    exact Equiv.sum_comp τ.toEquiv q
  simpa only [τ, hL, hR] using hpref

/-- When `∑ x : Ω, q x = 1` and `1 ≤ K`, `greedySkewedMass q K` has total mass `1`. -/
theorem sum_greedySkewedMass_eq_one {Ω : Type*} [Fintype Ω] [LinearOrder Ω] {q : Ω → ℝ}
    (hq1 : ∑ x : Ω, q x = 1) {K : ℕ} (hK : 1 ≤ K) :
    ∑ x : Ω, greedySkewedMass q K x = 1 := by
  rw [sum_greedySkewedMass_eq, hq1, one_pow, zero_pow (by omega), sub_zero]

/-- For `1 ≤ K`, the prefix sum `∑ y ≤ x, greedySkewedMass q K y` telescopes to
`(∑ y ≤ x, q y) ^ K`. -/
theorem sum_greedySkewedMass_Iic {Ω : Type*} [Fintype Ω] [LinearOrder Ω] (q : Ω → ℝ)
    {K : ℕ} (hK : 1 ≤ K) (x : Ω) :
    ∑ y : Ω with y ≤ x, greedySkewedMass q K y = (∑ y : Ω with y ≤ x, q y) ^ K := by
  let τ : Fin (Fintype.card Ω) ≃o Ω := Fintype.orderIsoFinOfCardEq Ω rfl
  let i₀ : Fin (Fintype.card Ω) := τ.symm x
  have hpref := sum_greedySkewedMass_orderIso_prefix q K (Nat.succ_le_of_lt i₀.isLt)
  have hL : ∑ j : Fin (Fintype.card Ω) with j.val < i₀.val + 1, greedySkewedMass q K (τ j) =
      ∑ y : Ω with y ≤ x, greedySkewedMass q K y := by
    refine Finset.sum_bij (fun j _ ↦ τ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ τ.injective h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hji : j ≤ i₀ := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hj)
      simpa only [i₀, τ.apply_symm_apply] using τ.le_iff_le.mpr hji
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsymm : τ.symm y ≤ i₀ := by simpa only [i₀] using τ.symm.le_iff_le.mpr hy
      exact ⟨τ.symm y, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hsymm), τ.apply_symm_apply y⟩
  have hR : ∑ j : Fin (Fintype.card Ω) with j.val < i₀.val + 1, q (τ j) =
      ∑ y : Ω with y ≤ x, q y := by
    refine Finset.sum_bij (fun j _ ↦ τ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ τ.injective h)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hji : j ≤ i₀ := Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hj)
      simpa only [i₀, τ.apply_symm_apply] using τ.le_iff_le.mpr hji
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have hsymm : τ.symm y ≤ i₀ := by simpa only [i₀] using τ.symm.le_iff_le.mpr hy
      exact ⟨τ.symm y, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hsymm), τ.apply_symm_apply y⟩
  dsimp only [τ] at hpref
  rw [hL, hR, zero_pow (by omega), sub_zero] at hpref
  exact hpref

/-! ### Likelihood-ratio monotonicity along the global ranking -/

/-- Cross-multiplied likelihood-ratio monotonicity along the linear ordering on `Ω`: for
nonnegative `q`, `K ≥ 1`, and `x ≤ y`,
`greedySkewedMass q K x * q y ≤ greedySkewedMass q K y * q x`. -/
theorem greedySkewedMass_ratio_mul_le {Ω : Type*} [Fintype Ω] [LinearOrder Ω] {q : Ω → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) {K : ℕ} (hK : 1 ≤ K) {x y : Ω} (hxy : x ≤ y) :
    greedySkewedMass q K x * q y ≤ greedySkewedMass q K y * q x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rw [greedySkewedMass_apply, greedySkewedMass_apply]
    set Ax : ℝ := ∑ z : Ω with z < x, q z
    set Bx : ℝ := ∑ z : Ω with z ≤ x, q z
    set Ay : ℝ := ∑ z : Ω with z < y, q z
    set By : ℝ := ∑ z : Ω with z ≤ y, q z
    have hBx : Bx = q x + Ax := by
      dsimp only [Bx, Ax]
      rw [sum_filter_le_eq_sum_filter_lt_add, add_comm]
    have hBy : By = q y + Ay := by
      dsimp only [By, Ay]
      rw [sum_filter_le_eq_sum_filter_lt_add, add_comm]
    have hAx0 : 0 ≤ Ax := Finset.sum_nonneg fun z _ ↦ hq0 z
    have hBx0 : 0 ≤ Bx := Finset.sum_nonneg fun z _ ↦ hq0 z
    have hBxAy : Bx ≤ Ay := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) (fun z _ _ ↦ hq0 z)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans_lt hlt
    have hAy0 : 0 ≤ Ay := hBx0.trans hBxAy
    have hAxAy : Ax ≤ Ay := (hBx ▸ le_add_of_nonneg_left (hq0 x)).trans hBxAy
    have hBxBy : Bx ≤ By := hBxAy.trans (hBy ▸ le_add_of_nonneg_left (hq0 y))
    have hgeom_x : Bx ^ (m + 1) - Ax ^ (m + 1) =
        (∑ i ∈ Finset.range (m + 1), Bx ^ i * Ax ^ (m + 1 - 1 - i)) * q x := by
      have h := geom_sum₂_mul_add (q x) Ax (m + 1)
      rw [← hBx] at h
      linarith
    have hgeom_y : By ^ (m + 1) - Ay ^ (m + 1) =
        (∑ i ∈ Finset.range (m + 1), By ^ i * Ay ^ (m + 1 - 1 - i)) * q y := by
      have h := geom_sum₂_mul_add (q y) Ay (m + 1)
      rw [← hBy] at h
      linarith
    rw [hgeom_x, hgeom_y]
    have hsum_le : ∑ i ∈ Finset.range (m + 1), Bx ^ i * Ax ^ (m + 1 - 1 - i) ≤
        ∑ i ∈ Finset.range (m + 1), By ^ i * Ay ^ (m + 1 - 1 - i) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ hBx0 hBxBy i)
        (pow_le_pow_left₀ hAx0 hAxAy _) (pow_nonneg hAx0 _) (pow_nonneg (hBx0.trans hBxBy) i)
    calc
      (∑ i ∈ Finset.range (m + 1), Bx ^ i * Ax ^ (m + 1 - 1 - i)) * q x * q y =
          (∑ i ∈ Finset.range (m + 1), Bx ^ i * Ax ^ (m + 1 - 1 - i)) * (q x * q y) := by ring
      _ ≤ (∑ i ∈ Finset.range (m + 1), By ^ i * Ay ^ (m + 1 - 1 - i)) * (q x * q y) :=
          mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (hq0 x) (hq0 y))
      _ = (∑ i ∈ Finset.range (m + 1), By ^ i * Ay ^ (m + 1 - 1 - i)) * q y * q x := by ring

/-- Likelihood-ratio monotonicity along the linear ordering on `Ω`: for nonnegative `q`, `K ≥ 1`,
and `x ≤ y` with `0 < q y`, `greedySkewedMass q K x / q x ≤ greedySkewedMass q K y / q y`. -/
theorem greedySkewedMass_div_le_div {Ω : Type*} [Fintype Ω] [LinearOrder Ω] {q : Ω → ℝ}
    (hq0 : ∀ z, 0 ≤ q z) {K : ℕ} (hK : 1 ≤ K) {x y : Ω} (hxy : x ≤ y) (hqy : 0 < q y) :
    greedySkewedMass q K x / q x ≤ greedySkewedMass q K y / q y := by
  rcases eq_or_lt_of_le (hq0 x) with hqx0 | hqx
  · have hx_mass : greedySkewedMass q K x = 0 := by
      rw [greedySkewedMass_apply, sum_filter_le_eq_sum_filter_lt_add, ← hqx0, add_zero, sub_self]
    rw [hx_mass, zero_div]
    exact div_nonneg (greedySkewedMass_nonneg hq0 hK y) hqy.le
  · rw [div_le_div_iff₀ hqx hqy]
    exact greedySkewedMass_ratio_mul_le hq0 hK hxy

/-! ### Polymatroid greedy connection and submodular domination -/

private lemma antitone_le_iff_le {Ω : Type*} [LinearOrder Ω] {n : ℕ} (σ : Fin n ≃ Ω)
    (hσ : Antitone σ) (i j : Fin n) : σ i ≤ σ j ↔ j ≤ i :=
  ⟨fun hij ↦ not_lt.mp fun hlt ↦ (σ.injective.ne hlt.ne) (le_antisymm hij (hσ hlt.le)),
    fun hji ↦ hσ hji⟩

private lemma antitone_lt_iff_lt {Ω : Type*} [LinearOrder Ω] {n : ℕ} (σ : Fin n ≃ Ω)
    (hσ : Antitone σ) (i j : Fin n) : σ i < σ j ↔ j < i := by
  rw [lt_iff_not_ge, lt_iff_not_ge, not_congr]
  exact antitone_le_iff_le σ hσ j i

private lemma chainPrefix_antitone_eq {Ω : Type*} [Fintype Ω] [LinearOrder Ω] {n : ℕ}
    (σ : Fin n ≃ Ω) (hσ : Antitone σ) (x : Ω) :
    chainPrefix σ (σ.symm x).castSucc = Finset.univ.filter (fun y : Ω ↦ x < y) := by
  ext y
  rw [mem_chainPrefix_iff, Fin.val_castSucc, ← Fin.lt_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : σ.symm y < σ.symm x ↔ x < y := by
    simpa only [σ.apply_symm_apply] using (antitone_lt_iff_lt σ hσ (σ.symm x) (σ.symm y)).symm
  exact hlt

private lemma insert_chainPrefix_antitone_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [LinearOrder Ω] {n : ℕ} (σ : Fin n ≃ Ω) (hσ : Antitone σ) (x : Ω) :
    insert x (chainPrefix σ (σ.symm x).castSucc) = Finset.univ.filter (fun y : Ω ↦ x ≤ y) := by
  rw [chainPrefix_antitone_eq σ hσ x]
  ext y
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (or_congr_left eq_comm).trans (le_iff_eq_or_lt (a := x) (b := y)).symm

/-- When `∑ x : Ω, q x = 1` and `1 ≤ K`, `greedySkewedMass q K` agrees pointwise with Edmonds'
greedy vector `greedyVec (powerComplementFn q K) σ` along any antitone `σ : Fin n ≃ Ω`. -/
theorem greedySkewedMass_eq_greedyVec {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [LinearOrder Ω]
    (q : Ω → ℝ) (hq1 : ∑ x : Ω, q x = 1) {K : ℕ} (hK : 1 ≤ K) {n : ℕ}
    (σ : Fin n ≃ Ω) (hσ : Antitone σ) (x : Ω) :
    greedySkewedMass q K x = greedyVec (powerComplementFn q K) σ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rw [greedyVec_apply, marginalReturn_def, insert_chainPrefix_antitone_eq σ hσ x,
    chainPrefix_antitone_eq σ hσ x, powerComplementFn_apply, powerComplementFn_apply,
    greedySkewedMass_apply]
  have hle_comp : 1 - ∑ y : Ω with x < y, q y = ∑ y : Ω with y ≤ x, q y := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Ω ↦ y ≤ x) q
    have hnot : Finset.univ.filter (fun y : Ω ↦ ¬ y ≤ x) =
        Finset.univ.filter (fun y : Ω ↦ x < y) := by
      ext y; simp [not_le]
    rw [hnot, hq1] at hsplit
    linarith
  have hlt_comp : 1 - ∑ y : Ω with x ≤ y, q y = ∑ y : Ω with y < x, q y := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Ω ↦ y < x) q
    have hnot : Finset.univ.filter (fun y : Ω ↦ ¬ y < x) =
        Finset.univ.filter (fun y : Ω ↦ x ≤ y) := by
      ext y; simp [not_lt]
    rw [hnot, hq1] at hsplit
    linarith
  rw [hle_comp, hlt_comp]
  ring

/-- For nonnegative `q : Ω → ℝ` with `∑ x, q x ≤ 1` and `1 ≤ K`, the partial sums of
`greedySkewedMass q K` over any finite subset `T : Finset Ω` are bounded above by
`powerComplementFn q K T`. -/
theorem sum_greedySkewedMass_le_powerComplementFn {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    {q : Ω → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : Ω, q x ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    (T : Finset Ω) :
    ∑ x ∈ T, greedySkewedMass q K x ≤ powerComplementFn q K T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone (id : Ω → Ω)
  have hσ' : Antitone σ := hσ
  have hpoly : IsPolymatroidFn (powerComplementFn q (m + 1)) :=
    isPolymatroidFn_powerComplementFn hq0 hq1 (Nat.succ_pos m)
  have hEP := greedyVec_mem_extendedPolymatroid hpoly.map_empty hpoly.submodular σ
  rw [mem_extendedPolymatroid_iff] at hEP
  have hpt : ∀ x : Ω, greedySkewedMass q (m + 1) x ≤
      greedyVec (powerComplementFn q (m + 1)) σ x := by
    intro x
    rw [greedyVec_apply, marginalReturn_def, insert_chainPrefix_antitone_eq σ hσ' x,
      chainPrefix_antitone_eq σ hσ' x, powerComplementFn_apply, powerComplementFn_apply,
      greedySkewedMass_apply]
    set Px : ℝ := ∑ y : Ω with y < x, q y
    set Rx : ℝ := ∑ y : Ω with x < y, q y
    have hSx : ∑ y : Ω with y ≤ x, q y = q x + Px := by
      rw [sum_filter_le_eq_sum_filter_lt_add, add_comm]
    have hRx_sum : ∑ y : Ω with x ≤ y, q y = q x + Rx := by
      have hfilt : Finset.univ.filter (fun y : Ω ↦ x ≤ y) =
          insert x (Finset.univ.filter (fun y : Ω ↦ x < y)) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact (le_iff_eq_or_lt (a := x) (b := y)).trans (or_congr_left eq_comm)
      have hx : x ∉ Finset.univ.filter (fun y : Ω ↦ x < y) := by simp
      rw [hfilt, Finset.sum_insert hx]
    rw [hSx, hRx_sum]
    set u : ℝ := Px
    set v : ℝ := 1 - (q x + Rx)
    have hu : 0 ≤ u := Finset.sum_nonneg fun y _ ↦ hq0 y
    have huv : u ≤ v := by
      have hdisj : Disjoint (Finset.univ.filter (fun y : Ω ↦ y < x))
          (Finset.univ.filter (fun y : Ω ↦ x ≤ y)) := by
        rw [Finset.disjoint_filter]
        intro y _ hy1 hy2
        exact hy1.not_ge hy2
      have hunion : Finset.univ.filter (fun y : Ω ↦ y < x) ∪
          Finset.univ.filter (fun y : Ω ↦ x ≤ y) = Finset.univ := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge y x
      have htot : Px + (q x + Rx) ≤ 1 := by
        rw [← hRx_sum, ← Finset.sum_union hdisj, hunion]
        exact hq1
      dsimp only [u, v]
      linarith
    have hv : 0 ≤ v := hu.trans huv
    have hv_eq : 1 - Rx = q x + v := by dsimp only [v]; ring
    rw [hv_eq]
    have hgeom_u : (q x + u) ^ (m + 1) - u ^ (m + 1) =
        (∑ i ∈ Finset.range (m + 1), (q x + u) ^ i * u ^ (m + 1 - 1 - i)) * q x := by
      have h := geom_sum₂_mul_add (q x) u (m + 1)
      linarith
    have hgeom_v : (1 - v ^ (m + 1)) - (1 - (q x + v) ^ (m + 1)) =
        (∑ i ∈ Finset.range (m + 1), (q x + v) ^ i * v ^ (m + 1 - 1 - i)) * q x := by
      have h := geom_sum₂_mul_add (q x) v (m + 1)
      linarith
    rw [hgeom_u, hgeom_v]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (hq0 x)
    exact mul_le_mul
      (pow_le_pow_left₀ (add_nonneg (hq0 x) hu) (add_le_add_right huv (q x)) i)
      (pow_le_pow_left₀ hu huv _)
      (pow_nonneg hu _)
      (pow_nonneg (add_nonneg (hq0 x) hv) i)
  exact (Finset.sum_le_sum fun x _ ↦ hpt x).trans (hEP T)

/-- For nonnegative `q : Ω → ℝ` with `∑ z, q z = 1` and `1 ≤ K`, `greedySkewedMass q K` belongs
to `polymatroid (powerComplementFn q K)`. -/
theorem greedySkewedMass_mem_polymatroid {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    {q : Ω → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z : Ω, q z = 1) {K : ℕ} (hK : 1 ≤ K) :
    greedySkewedMass q K ∈ polymatroid (powerComplementFn q K) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone (id : Ω → Ω)
  have hσ' : Antitone σ := hσ
  have hmem := (isPolymatroidFn_powerComplementFn hq0 hq1.le hK).greedyVec_mem_polymatroid σ
  have heq : greedySkewedMass q K = greedyVec (powerComplementFn q K) σ :=
    funext fun x ↦ greedySkewedMass_eq_greedyVec q hq1 hK σ hσ' x
  rwa [heq]

/-- **Edmonds Polymatroid Optimality of `greedySkewedMass`**: for nonnegative `q : Ω → ℝ` with
`∑ z, q z = 1`, `1 ≤ K`, and any nonnegative monotone weight `w : Ω → ℝ`, `greedySkewedMass q K`
maximizes `∑ z, w z * v z` over `v ∈ polymatroid (powerComplementFn q K)`. -/
theorem greedySkewedMass_edmonds_optimal {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    {q : Ω → ℝ} (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∑ z : Ω, q z = 1) {K : ℕ} (hK : 1 ≤ K)
    {w : Ω → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw : Monotone w) :
    ∀ v ∈ polymatroid (powerComplementFn q K),
      ∑ z : Ω, w z * v z ≤ ∑ z : Ω, w z * greedySkewedMass q K z := by
  obtain ⟨σ, hσ⟩ := exists_equiv_antitone (id : Ω → Ω)
  have hσ' : Antitone σ := hσ
  have hwσ : Antitone (w ∘ σ) := fun _ _ hij ↦ hw (hσ' hij)
  have hopt :=
    (isPolymatroidFn_powerComplementFn hq0 hq1.le hK).edmonds_greedy_polymatroid hw0 hwσ
  have heq : greedySkewedMass q K = greedyVec (powerComplementFn q K) σ :=
    funext fun x ↦ greedySkewedMass_eq_greedyVec q hq1 hK σ hσ' x
  simpa only [heq] using hopt.2

/-! ### Canonical max-rank path selection distribution -/

/-- Canonical deterministic max-rank selection rule on `K ≥ 1` candidate paths `X : Fin K → Ω`:
returns the unique index `k₀ : Fin K` maximizing `X k`, breaking ties by smallest `k.val`. -/
def greedySelectRule {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K) (X : Fin K → Ω) : Fin K :=
  (Finset.univ.filter (fun k : Fin K ↦
    X k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X)).min' (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩)

/-- Definitional formula for `greedySelectRule`. -/
theorem greedySelectRule_def {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K) :
    greedySelectRule (Ω := Ω) K hK = fun X : Fin K → Ω ↦
      (Finset.univ.filter (fun k : Fin K ↦
        X k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X)).min' (by
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩) := rfl

/-- Pointwise evaluation of `greedySelectRule`. -/
@[simp, grind =] theorem greedySelectRule_apply {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → Ω) :
    greedySelectRule K hK X =
      (Finset.univ.filter (fun k : Fin K ↦
        X k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X)).min' (by
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩) := rfl

/-- Pure PMF on `Fin K` concentrating mass `1` on `greedySelectRule K hK X`. -/
noncomputable def greedySelectPMF {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → Ω) : PMF (Fin K) :=
  PMF.pure (greedySelectRule K hK X)

/-- Definitional formula for `greedySelectPMF`. -/
theorem greedySelectPMF_def {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K) (X : Fin K → Ω) :
    greedySelectPMF K hK X = PMF.pure (greedySelectRule K hK X) := rfl

/-- Pointwise evaluation of `greedySelectPMF`. -/
@[simp, grind =] theorem greedySelectPMF_apply {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → Ω) (k : Fin K) :
    greedySelectPMF K hK X k = if k = greedySelectRule K hK X then 1 else 0 := by
  rw [greedySelectPMF_def]
  convert PMF.pure_apply (greedySelectRule K hK X) k

/-- Every candidate `X k` is bounded above by `X (greedySelectRule K hK X)`. -/
theorem le_apply_greedySelectRule {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → Ω) (k : Fin K) : X k ≤ X (greedySelectRule K hK X) := by
  have hne : (Finset.univ.filter (fun j : Fin K ↦
      X j = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X)).Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  rw [greedySelectRule_apply, hmem.2]
  exact Finset.le_sup' X (Finset.mem_univ k)

/-- Among indices achieving the maximum value `X (greedySelectRule K hK X)`, `greedySelectRule`
selects the smallest index in `Fin K`. -/
theorem greedySelectRule_le_of_eq {Ω : Type*} [LinearOrder Ω] (K : ℕ) (hK : 1 ≤ K)
    (X : Fin K → Ω) {k : Fin K} (hk : X k = X (greedySelectRule K hK X)) :
    greedySelectRule K hK X ≤ k := by
  have hne : (Finset.univ.filter (fun j : Fin K ↦
      X j = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X)).Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ X
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm⟩⟩
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  rw [greedySelectRule_apply]
  exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans hmem.2⟩)

/-- The i.i.d. product probability mass function on `Fin K → Ω` induced by `q : PMF Ω`. -/
noncomputable def iidPMF {Ω : Type*} [Fintype Ω] (q : PMF Ω) (K : ℕ) : PMF (Fin K → Ω) :=
  PMF.ofFintype (fun X : Fin K → Ω ↦ ∏ k : Fin K, q (X k)) (by
    have hq1 : ∑ x : Ω, q x = 1 := (tsum_fintype fun x ↦ q x).symm.trans q.tsum_coe
    rw [← Fintype.sum_pow q K, hq1, one_pow])

/-- Definitional formula for `iidPMF`. -/
theorem iidPMF_def {Ω : Type*} [Fintype Ω] (q : PMF Ω) (K : ℕ) :
    iidPMF q K = PMF.ofFintype (fun X : Fin K → Ω ↦ ∏ k : Fin K, q (X k)) (by
      have hq1 : ∑ x : Ω, q x = 1 := (tsum_fintype fun x ↦ q x).symm.trans q.tsum_coe
      rw [← Fintype.sum_pow q K, hq1, one_pow]) := rfl

/-- Pointwise evaluation of `iidPMF`. -/
@[simp, grind =] theorem iidPMF_apply {Ω : Type*} [Fintype Ω] (q : PMF Ω) (K : ℕ)
    (X : Fin K → Ω) : iidPMF q K X = ∏ k : Fin K, q (X k) := rfl

/-- When `μ : PMF (Fin K → Ω)` is the i.i.d. product of `q : PMF Ω`, the induced distribution of
`X (greedySelectRule K hK X)` assigns to every `x : Ω` real mass
`greedySkewedMass (fun y ↦ (q y).toReal) K x`. -/
theorem greedySelect_induced_dist_of_eq {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : PMF Ω) (K : ℕ) (hK : 1 ≤ K) (μ : PMF (Fin K → Ω))
    (hμ : ∀ X : Fin K → Ω, μ X = ∏ k : Fin K, q (X k)) (x : Ω) :
    ((μ.map (fun X ↦ X (greedySelectRule K hK X))) x).toReal =
      greedySkewedMass (fun y ↦ (q y).toReal) K x := by
  classical
  have hmap : (μ.map (fun X ↦ X (greedySelectRule K hK X))) x =
      ∑ X : Fin K → Ω with X (greedySelectRule K hK X) = x, ∏ k : Fin K, q (X k) := by
    rw [PMF.map_apply, tsum_fintype]
    simp_rw [@eq_comm Ω x, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun X _ ↦ hμ X
  rw [hmap, ENNReal.toReal_sum fun X _ ↦ ENNReal.prod_ne_top fun k _ ↦ q.apply_ne_top (X k)]
  simp_rw [ENNReal.toReal_prod]
  let qR : Ω → ℝ := fun y ↦ (q y).toReal
  let S_le : Finset (Fin K → Ω) :=
    Fintype.piFinset (fun _ : Fin K ↦ Finset.univ.filter (fun y : Ω ↦ y ≤ x))
  let S_lt : Finset (Fin K → Ω) :=
    Fintype.piFinset (fun _ : Fin K ↦ Finset.univ.filter (fun y : Ω ↦ y < x))
  have hsub : S_lt ⊆ S_le := by
    intro X hX
    rw [Fintype.mem_piFinset] at hX ⊢
    intro k
    have hk := hX k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.le
  have hsdiff : S_le \ S_lt =
      Finset.univ.filter (fun X : Fin K → Ω ↦ X (greedySelectRule K hK X) = x) := by
    ext X
    simp only [S_le, S_lt, Finset.mem_sdiff, Fintype.mem_piFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_forall, not_lt]
    constructor
    · rintro ⟨hle, k, hk⟩
      exact le_antisymm (hle (greedySelectRule K hK X))
        (hk.trans (le_apply_greedySelectRule K hK X k))
    · intro heq
      refine ⟨fun k ↦ heq ▸ le_apply_greedySelectRule K hK X k,
        greedySelectRule K hK X, heq.ge⟩
  have hsum_le : ∑ X ∈ S_le, ∏ k : Fin K, qR (X k) = (∑ y : Ω with y ≤ x, qR y) ^ K :=
    (Finset.sum_pow' (Finset.univ.filter (fun y : Ω ↦ y ≤ x)) qR K).symm
  have hsum_lt : ∑ X ∈ S_lt, ∏ k : Fin K, qR (X k) = (∑ y : Ω with y < x, qR y) ^ K :=
    (Finset.sum_pow' (Finset.univ.filter (fun y : Ω ↦ y < x)) qR K).symm
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub, hsum_le, hsum_lt, greedySkewedMass_apply]

/-- When `X : Fin K → Ω` is sampled i.i.d. from `q : PMF Ω`, the induced distribution of
`X (greedySelectRule K hK X)` assigns to every `x : Ω` real mass
`greedySkewedMass (fun y ↦ (q y).toReal) K x`. -/
theorem greedySelect_induced_dist {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : PMF Ω) (K : ℕ) (hK : 1 ≤ K) (x : Ω) :
    (((iidPMF q K).map (fun X ↦ X (greedySelectRule K hK X))) x).toReal =
      greedySkewedMass (fun y ↦ (q y).toReal) K x :=
  greedySelect_induced_dist_of_eq q K hK (iidPMF q K) (iidPMF_apply q K) x

/-- Binding i.i.d. draws `X` from `iidPMF q K` with `greedySelectPMF K hK X` and evaluating `X`
induces the distribution `greedySkewedMass (fun y ↦ (q y).toReal) K`. -/
theorem bind_greedySelectPMF_induced_dist {Ω : Type*} [Fintype Ω] [LinearOrder Ω]
    (q : PMF Ω) (K : ℕ) (hK : 1 ≤ K) (x : Ω) :
    (((iidPMF q K).bind (fun X ↦ (greedySelectPMF K hK X).map X)) x).toReal =
      greedySkewedMass (fun y ↦ (q y).toReal) K x := by
  have hbind : (iidPMF q K).bind (fun X ↦ (greedySelectPMF K hK X).map X) =
      (iidPMF q K).map (fun X ↦ X (greedySelectRule K hK X)) := by
    simp_rw [greedySelectPMF_def, PMF.pure_map]
    rfl
  rw [hbind]
  exact greedySelect_induced_dist q K hK x

end Papers.arxiv_2602_16961
