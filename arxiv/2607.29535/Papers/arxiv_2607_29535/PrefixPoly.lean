module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On the size
   of $h$-fold sumsets", arXiv:2607.29535, https://arxiv.org/abs/2607.29535. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29535.Basic
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Polynomials and Representation Lemmas for $\{0, 1, \ldots, s, a, b\}$

This module develops the shortest-representation and generating-polynomial machinery of Section 3
of *On the size of $h$-fold sumsets*:

1. **Incremental shortest-representation formulas**: For `B ⊆ ℕ` containing `0, 1` and `b > max B`,
   `Finset.shortestRepLen_insert_mul_add` expresses `ℓ_{B ∪ {b}}(t * b + v)` via
   `min_{0 ≤ j ≤ t} (ℓ_B(v + j * b) - j)`, specializing to `t + ℓ_B(v)` when
   `ℓ_B(t * b + v) ≥ t + ℓ_B(v)` (`Finset.shortestRepLen_insert_eq_add`) and to `t + ⌈x / s⌉` on
   `B = {0, 1, ..., s, a}` (`Finset.shortestRepLen_insert_Icc_zero`).
2. **Prefix polynomials `F_{s,N}` and `P_{s,N}`**: Defining `L_{s,N} = ⌊(N - 1) / s⌋`,
   `τ_{s,N} = N - 1 - s * L_{s,N}`, `P_{s,N}(z)`, and `F_{s,N}(z) = ∑_{x=0}^{N-1} z^{⌈x/s⌉}`,
   we establish `F_{s,N}(z) = 1 + s ∑_{j=1}^{L_{s,N}} z^j + τ_{s,N} z^{L_{s,N}+1}`,
   the algebraic identity `(1 - X) * F_{s,N} = P_{s,N}` (`Polynomial.one_sub_X_mul_prefixSumPoly`),
   the support bound `(P_{s,N}).support ⊆ range (N + 2)`, and the `s = 1` reduction
   `P_{1,N} = 1 - X^N`.

## Main declarations

* `Finset.finiteRepLen_insert_mul_add`, `Finset.shortestRepLen_insert_mul_add`:
  quotient-remainder minimum formula for `ℓ_{B ∪ {b}}(t * b + v)`.
* `Finset.shortestRepLen_insert_eq_add`, `Finset.finiteRepLen_insert_eq_add`:
  additivity formula `ℓ_{B ∪ {b}}(t * b + v) = t + ℓ_B(v)` when `ℓ_B(t * b + v) ≥ t + ℓ_B(v)`.
* `Finset.shortestRepLen_insert_Icc_zero`, `Finset.finiteRepLen_insert_Icc_zero`:
  exact formula `ℓ_{{0,...,s,a}}(t * a + x) = t + ⌈x / s⌉`.
* `Nat.splitQuot`, `Nat.splitRem`, `Polynomial.stepPoly`, `Polynomial.prefixSumPoly`:
  quotient/remainder parameters `L_{s,N}`, `τ_{s,N}` and polynomials `P_{s,N}`, `F_{s,N}`.
* `Polynomial.prefixSumPoly_eq_expanded`, `Polynomial.one_sub_X_mul_prefixSumPoly`,
  `Polynomial.coe_prefixSumPoly_powerSeries`, `Polynomial.stepPoly_one`:
  the prefix polynomial identity and its `PowerSeries ℤ` and `s = 1` specializations.

## Source correspondence

* Section 1 and Section 3 (`arXiv:2607.29535`, 2026-07-31):
  `\label{lema31}` (`Finset.finiteRepLen_insert_mul_add`, `Finset.shortestRepLen_insert_mul_add`),
  `\label{lema32}` (`Finset.shortestRepLen_insert_eq_add`, `Finset.finiteRepLen_insert_eq_add`),
  `\label{lema33}` (`Finset.shortestRepLen_insert_Icc_zero`, `Finset.finiteRepLen_insert_Icc_zero`),
  Section 1 `\label{eq11}` (`Nat.splitQuot`, `Nat.splitRem`, `Polynomial.stepPoly`),
  `\label{lema335}` (`Polynomial.prefixSumPoly_eq_expanded`,
  `Polynomial.one_sub_X_mul_prefixSumPoly`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

/-! ### Shortest representation lengths under inserting a new maximum element -/

namespace Finset

private lemma mem_nsmul_insert_decompose {B : Finset ℕ} {b h n : ℕ}
    (hn : n ∈ h • insert b B) :
    ∃ y ≤ h, y * b ≤ n ∧ n - y * b ∈ (h - y) • B := by
  induction h generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hn
    subst hn
    exact ⟨0, le_rfl, by simp, by simp [Finset.mem_zero]⟩
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at hn
    rcases hn with ⟨m, hm, c, hc, rfl⟩
    obtain ⟨y, hyh, hym, hrem⟩ := ih hm
    rcases Finset.mem_insert.mp hc with hcb | hcB
    · refine ⟨y + 1, Nat.succ_le_succ hyh, ?_, ?_⟩
      · rw [Nat.succ_mul, hcb]
        exact Nat.add_le_add_right hym b
      · have heq : m + c - (y + 1) * b = m - y * b := by
          rw [hcb, Nat.succ_mul]
          omega
        have hsub : h + 1 - (y + 1) = h - y := by omega
        rw [heq, hsub]
        exact hrem
    · refine ⟨y, Nat.le_succ_of_le hyh, le_trans hym (Nat.le_add_right m c), ?_⟩
      have heq : m + c - y * b = (m - y * b) + c := by omega
      have hsub : h + 1 - y = (h - y) + 1 := by omega
      rw [heq, hsub, succ_nsmul]
      exact Finset.add_mem_add hrem hcB

/-- Finite-valued quotient-remainder formula for inserting a new maximum `b`: when `0, 1 ∈ B`,
`∀ x ∈ B, x < b`, `v < b`, and `A = insert b B`,
`ℓ_A(t * b + v) = t + min_{0 ≤ j ≤ t} (ℓ_B(v + j * b) - j)`. -/
theorem finiteRepLen_insert_mul_add {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    {b : ℕ} (hmax : ∀ x ∈ B, x < b) {v : ℕ} (hv : v < b) (t : ℕ) :
    (insert b B).finiteRepLen (Finset.mem_insert_of_mem h1) (t * b + v) =
      t + ((Finset.range (t + 1)).image fun j ↦ B.finiteRepLen h1 (v + j * b) - j).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩) := by
  let A := insert b B
  have hA0 : 0 ∈ A := Finset.mem_insert_of_mem h0
  have hA1 : 1 ∈ A := Finset.mem_insert_of_mem h1
  let S : Finset ℕ := (Finset.range (t + 1)).image fun j ↦ B.finiteRepLen h1 (v + j * b) - j
  have hS : S.Nonempty := Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
  let M : ℕ := S.min' hS
  change A.finiteRepLen hA1 (t * b + v) = t + M
  apply le_antisymm
  · obtain ⟨j₀, hj₀, hMj₀⟩ := Finset.mem_image.mp (S.min'_mem hS)
    have hj₀_le : j₀ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀)
    have hjb : j₀ ≤ B.finiteRepLen h1 (v + j₀ * b) :=
      le_finiteRepLen_of_lt_bound h1 hmax v j₀
    let s := B.finiteRepLen h1 (v + j₀ * b)
    have hs_eq : t - j₀ + s = t + M := by
      have hMs : M + j₀ = s := by
        change S.min' hS + j₀ = s
        rw [← hMj₀, Nat.sub_add_cancel hjb]
      omega
    have hmul : (t - j₀) * b + (v + j₀ * b) = t * b + v := by
      rw [Nat.sub_mul]
      have hlt_mul : j₀ * b ≤ t * b := Nat.mul_le_mul_right b hj₀_le
      omega
    rw [finiteRepLen_le_iff hA0 hA1, ← hs_eq, ← hmul, add_nsmul]
    refine Finset.add_mem_add ?_ ?_
    · have hbA : b ∈ A := Finset.mem_insert_self b B
      simpa only [smul_eq_mul] using Finset.nsmul_mem_nsmul (n := t - j₀) hbA
    · exact Finset.nsmul_subset_nsmul_left (Finset.subset_insert b B)
        (mem_nsmul_finiteRepLen h1 (v + j₀ * b))
  · set h := A.finiteRepLen hA1 (t * b + v)
    obtain ⟨y, hyh, hym, hrem⟩ :=
      mem_nsmul_insert_decompose (mem_nsmul_finiteRepLen hA1 (t * b + v))
    have hy_le : y ≤ t := by
      by_contra hgt
      push Not at hgt
      have hmul : (t + 1) * b ≤ y * b := Nat.mul_le_mul_right b hgt
      rw [Nat.succ_mul] at hmul
      omega
    let j := t - y
    have hj_mem : j ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hM_le : M ≤ B.finiteRepLen h1 (v + j * b) - j :=
      S.min'_le _ (Finset.mem_image_of_mem _ hj_mem)
    have hrem_eq : t * b + v - y * b = v + j * b := by
      rw [Nat.sub_mul]
      have hle_tb : y * b ≤ t * b := Nat.mul_le_mul_right b hy_le
      omega
    rw [hrem_eq] at hrem
    have hB_le : B.finiteRepLen h1 (v + j * b) ≤ h - y :=
      (finiteRepLen_le_iff h0 h1).mpr hrem
    have hjb : j ≤ B.finiteRepLen h1 (v + j * b) :=
      le_finiteRepLen_of_lt_bound h1 hmax v j
    omega

/-- Quotient-remainder formula in `WithTop ℕ` for inserting a new maximum `b`: expresses
`(insert b B).shortestRepLen (t * b + v)` when `0, 1 ∈ B`, `∀ x ∈ B, x < b`, and `v < b`. -/
theorem shortestRepLen_insert_mul_add {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    {b : ℕ} (hmax : ∀ x ∈ B, x < b) {v : ℕ} (hv : v < b) (t : ℕ) :
    (insert b B).shortestRepLen (t * b + v) =
      ((t + ((Finset.range (t + 1)).image fun j ↦ B.finiteRepLen h1 (v + j * b) - j).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩) : ℕ) :
          WithTop ℕ) := by
  rw [← coe_finiteRepLen (Finset.mem_insert_of_mem h1), finiteRepLen_insert_mul_add h0 h1 hmax hv t]

/-- Finite-valued additivity under inserting a new maximum `b`: if `0, 1 ∈ B`, `∀ x ∈ B, x < b`,
and `t + ℓ_B(v) ≤ ℓ_B(t * b + v)` for all `v < b` and `t`, then `ℓ_{insert b B}(t * b + v) =
t + ℓ_B(v)`. -/
theorem finiteRepLen_insert_eq_add {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    {b : ℕ} (hmax : ∀ x ∈ B, x < b)
    (hstep : ∀ v < b, ∀ t, t + B.finiteRepLen h1 v ≤ B.finiteRepLen h1 (t * b + v))
    {v : ℕ} (hv : v < b) (t : ℕ) :
    (insert b B).finiteRepLen (Finset.mem_insert_of_mem h1) (t * b + v) =
      t + B.finiteRepLen h1 v := by
  rw [finiteRepLen_insert_mul_add h0 h1 hmax hv t]
  congr 1
  let f : ℕ → ℕ := fun j ↦ B.finiteRepLen h1 (v + j * b) - j
  apply le_antisymm
  · have h0_le := Finset.min'_le ((Finset.range (t + 1)).image f) (f 0)
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.succ_pos t)))
    simpa [f] using h0_le
  · apply Finset.le_min'
    rintro _ hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    have hjb := hstep v hv j
    rw [add_comm v (j * b)]
    omega

/-- Additivity in `WithTop ℕ` under inserting a new maximum `b`: if `0, 1 ∈ B`, `∀ x ∈ B, x < b`,
and `(t : WithTop ℕ) + B.shortestRepLen v ≤ B.shortestRepLen (t * b + v)` for all `v < b` and
`t`, then `ℓ_{insert b B}(t * b + v) = t + ℓ_B(v)`. -/
theorem shortestRepLen_insert_eq_add {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    {b : ℕ} (hmax : ∀ x ∈ B, x < b)
    (hstep : ∀ v < b, ∀ t : ℕ, (t : WithTop ℕ) + B.shortestRepLen v ≤ B.shortestRepLen (t * b + v))
    {v : ℕ} (hv : v < b) (t : ℕ) :
    (insert b B).shortestRepLen (t * b + v) = (t : WithTop ℕ) + B.shortestRepLen v := by
  have hstep_nat : ∀ v < b, ∀ t, t + B.finiteRepLen h1 v ≤ B.finiteRepLen h1 (t * b + v) := by
    intro u hu s
    have hs := hstep u hu s
    rw [← coe_finiteRepLen h1 u, ← coe_finiteRepLen h1 (s * b + u)] at hs
    exact Nat.cast_le.mp (le_trans (le_of_eq (Nat.cast_add s _)) hs)
  rw [← coe_finiteRepLen (Finset.mem_insert_of_mem h1), ← coe_finiteRepLen h1 v,
    finiteRepLen_insert_eq_add h0 h1 hmax hstep_nat hv t, Nat.cast_add]

/-- Finite-valued shortest representation length on `B = {0, ..., s, a}` for `1 ≤ s < a` and
`x < a`: `ℓ_B(t * a + x) = t + (x + s - 1) / s`. -/
theorem finiteRepLen_insert_Icc_zero {s a : ℕ} (hs : 1 ≤ s) (hsa : s < a)
    {x : ℕ} (hx : x < a) (t : ℕ) :
    (insert a (Finset.Icc 0 s)).finiteRepLen
      (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)) (t * a + x) =
        t + (x + s - 1) / s := by
  have h0 : 0 ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩
  have h1 : 1 ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨by omega, hs⟩
  have hmax : ∀ y ∈ Finset.Icc 0 s, y < a := fun y hy ↦
    lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 hsa
  rw [finiteRepLen_insert_mul_add h0 h1 hmax hx t]
  congr 1
  apply le_antisymm
  · have hmin0 := Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun j ↦ (Finset.Icc 0 s).finiteRepLen h1 (x + j * a) - j)
        (Finset.mem_range.mpr (Nat.succ_pos t)))
    simpa only [zero_mul, add_zero, Nat.sub_zero, finiteRepLen_Icc_zero hs] using hmin0
  · apply Finset.le_min'
    rintro _ hj
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    rw [finiteRepLen_Icc_zero hs]
    have hsplit : x + j * a + s - 1 = (x + j * (a - s) + s - 1) + s * j := by
      have hmul : j * a = j * (a - s) + j * s := by
        rw [← mul_add, Nat.sub_add_cancel hsa.le]
      rw [hmul]
      have : j * s = s * j := mul_comm j s
      omega
    rw [hsplit, Nat.add_mul_div_left _ _ hs, Nat.add_sub_cancel]
    exact Nat.div_le_div_right (by omega)

/-- Exact ceiling shortest representation length on `B = {0, ..., s, a}` for `1 ≤ s < a` and
`x < a`: `ℓ_B(t * a + x) = t + ⌈x / s⌉`. -/
theorem shortestRepLen_insert_Icc_zero {s a : ℕ} (hs : 1 ≤ s) (hsa : s < a)
    {x : ℕ} (hx : x < a) (t : ℕ) :
    (insert a (Finset.Icc 0 s)).shortestRepLen (t * a + x) =
      ((t + Nat.ceil ((x : ℚ) / s) : ℕ) : WithTop ℕ) := by
  have h1 : 1 ∈ insert a (Finset.Icc 0 s) :=
    Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
  rw [← coe_finiteRepLen h1, finiteRepLen_insert_Icc_zero hs hsa hx t,
    natCeil_div_eq_sub_div hs x]

end Finset

/-! ### Quotient/remainder parameters `L_{s,N}`, `τ_{s,N}` and prefix polynomials -/

namespace Nat

/-- Quotient parameter `L_{s,N} = (N - 1) / s`. -/
def splitQuot (s N : ℕ) : ℕ := (N - 1) / s

/-- Remainder parameter `τ_{s,N} = (N - 1) % s`. -/
def splitRem (s N : ℕ) : ℕ := (N - 1) % s

theorem splitQuot_def (s N : ℕ) : splitQuot s N = (N - 1) / s := rfl

theorem splitRem_def (s N : ℕ) : splitRem s N = (N - 1) % s := rfl

/-- Euclidean division identity `s * splitQuot s N + splitRem s N = N - 1`. -/
theorem splitQuot_mul_add_splitRem (s N : ℕ) :
    s * splitQuot s N + splitRem s N = N - 1 :=
  Nat.div_add_mod (N - 1) s

/-- Strict remainder bound `splitRem s N < s` for `1 ≤ s`. -/
theorem splitRem_lt {s : ℕ} (hs : 1 ≤ s) (N : ℕ) : splitRem s N < s :=
  Nat.mod_lt (N - 1) hs

@[simp]
theorem splitQuot_one (N : ℕ) : splitQuot 1 N = N - 1 :=
  Nat.div_one (N - 1)

@[simp]
theorem splitRem_one (N : ℕ) : splitRem 1 N = 0 :=
  Nat.mod_one (N - 1)

end Nat

namespace Polynomial

/-- Step polynomial `P_{s,N}(z)`: `0` at `N = 0`, and
`1 + (s - 1) z + (τ_{s,N} - s) z^{L_{s,N}+1} - τ_{s,N} z^{L_{s,N}+2}` for `N ≥ 1`. -/
noncomputable def stepPoly (s N : ℕ) : Polynomial ℤ :=
  if N = 0 then 0
  else 1 + Polynomial.C ((s : ℤ) - 1) * Polynomial.X +
    Polynomial.C ((Nat.splitRem s N : ℤ) - s) * Polynomial.X ^ (Nat.splitQuot s N + 1) -
    Polynomial.C (Nat.splitRem s N : ℤ) * Polynomial.X ^ (Nat.splitQuot s N + 2)

/-- Prefix sum polynomial `F_{s,N}(z) = ∑_{x=0}^{N-1} z^{⌈x/s⌉}`. -/
noncomputable def prefixSumPoly (s N : ℕ) : Polynomial ℤ :=
  ∑ x ∈ Finset.range N, Polynomial.X ^ Nat.ceil ((x : ℚ) / s)

theorem stepPoly_def (s N : ℕ) :
    stepPoly s N =
      if N = 0 then 0
      else 1 + Polynomial.C ((s : ℤ) - 1) * Polynomial.X +
        Polynomial.C ((Nat.splitRem s N : ℤ) - s) * Polynomial.X ^ (Nat.splitQuot s N + 1) -
        Polynomial.C (Nat.splitRem s N : ℤ) * Polynomial.X ^ (Nat.splitQuot s N + 2) := rfl

theorem prefixSumPoly_def (s N : ℕ) :
    prefixSumPoly s N =
      ∑ x ∈ Finset.range N, Polynomial.X ^ Nat.ceil ((x : ℚ) / s) := rfl

@[simp]
theorem stepPoly_zero (s : ℕ) : stepPoly s 0 = 0 := by
  rw [stepPoly_def]
  exact ite_eq_left rfl

@[simp]
theorem prefixSumPoly_zero (s : ℕ) : prefixSumPoly s 0 = 0 := by
  rw [prefixSumPoly_def, Finset.range_zero, Finset.sum_empty]

@[simp]
theorem stepPoly_one (N : ℕ) : stepPoly 1 N = 1 - Polynomial.X ^ N := by
  rw [stepPoly_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [ite_eq_right hN.ne']
    simp only [Nat.cast_one, sub_self, map_zero, zero_mul, add_zero,
      Nat.splitRem_one, Nat.cast_zero, zero_sub, Nat.splitQuot_one, map_neg, map_one,
      neg_mul, one_mul, sub_zero, Nat.sub_add_cancel hN]
    ring

/-- Every exponent in the support of `stepPoly s N` lies in `Finset.range (N + 2)`. -/
theorem stepPoly_support_subset (s N : ℕ) :
    (stepPoly s N).support ⊆ Finset.range (N + 2) := by
  rw [stepPoly_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [ite_eq_right hN.ne']
    have hq_le : Nat.splitQuot s N ≤ N - 1 := by
      rw [Nat.splitQuot_def]
      exact Nat.div_le_self (N - 1) s
    intro e he
    rw [Polynomial.mem_support_iff] at he
    by_contra hlt
    rw [Finset.mem_range, not_lt] at hlt
    have he1 : e ≠ 0 := by omega
    have he2 : e ≠ 1 := by omega
    have he3 : e ≠ Nat.splitQuot s N + 1 := by omega
    have he4 : e ≠ Nat.splitQuot s N + 2 := by omega
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow] at he
    simp [he1, he2, he3, he4] at he

/-- Rewrite `prefixSumPoly s N` in terms of `(x + s - 1) / s` for `1 ≤ s`. -/
theorem prefixSumPoly_eq_sum_sub_div {s N : ℕ} (hs : 1 ≤ s) :
    prefixSumPoly s N = ∑ x ∈ Finset.range N, Polynomial.X ^ ((x + s - 1) / s) := by
  rw [prefixSumPoly_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.natCeil_div_eq_sub_div hs x]

/-- Expanded form of the prefix sum polynomial for `1 ≤ s` and `1 ≤ N`:
`F_{s,N}(z) = 1 + s ∑_{j=1}^{L_{s,N}} z^j + τ_{s,N} z^{L_{s,N}+1}`. -/
theorem prefixSumPoly_eq_expanded {s N : ℕ} (hs : 1 ≤ s) (hN : 1 ≤ N) :
    prefixSumPoly s N =
      1 + Polynomial.C (s : ℤ) * (∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N), Polynomial.X ^ j) +
        Polynomial.C (Nat.splitRem s N : ℤ) * Polynomial.X ^ (Nat.splitQuot s N + 1) := by
  rw [prefixSumPoly_eq_sum_sub_div hs]
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Nat.splitQuot_def, Nat.splitRem_def, Nat.div_eq_of_lt (by omega : s - 1 < s)]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih]
    set q := Nat.splitQuot s N
    set r := Nat.splitRem s N
    have hqr : s * q + r = N - 1 := Nat.splitQuot_mul_add_splitRem s N
    have hr : r < s := Nat.splitRem_lt hs N
    have hdiv_N : (N + s - 1) / s = q + 1 := by
      rw [show N + s - 1 = (N - 1) + 1 * s by omega, Nat.add_mul_div_right _ _ hs]
      rfl
    rw [hdiv_N]
    rcases Nat.lt_or_ge (r + 1) s with hr_lt | hr_ge
    · have hq1 : Nat.splitQuot s (N + 1) = q := by
        rw [Nat.splitQuot_def, Nat.add_sub_cancel]
        have hN_eq : N = r + 1 + s * q := by omega
        rw [hN_eq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hr_lt, zero_add]
      have hr1 : Nat.splitRem s (N + 1) = r + 1 := by
        rw [Nat.splitRem_def, Nat.add_sub_cancel]
        have hN_eq : N = r + 1 + s * q := by omega
        rw [hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      rw [hq1, hr1, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
      ring
    · have hr_eq : r + 1 = s := by omega
      have hN_eq : N = s * (q + 1) := by rw [Nat.mul_succ]; omega
      have hq1 : Nat.splitQuot s (N + 1) = q + 1 := by
        rw [Nat.splitQuot_def, Nat.add_sub_cancel, hN_eq, Nat.mul_div_right _ hs]
      have hr1 : Nat.splitRem s (N + 1) = 0 := by
        rw [Nat.splitRem_def, Nat.add_sub_cancel, hN_eq, Nat.mul_mod_right]
      rw [hq1, hr1, Nat.cast_zero, map_zero, zero_mul, add_zero,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1)]
      have hrs : (r : ℤ) = (s : ℤ) - 1 := by omega
      rw [hrs, Polynomial.C_sub, Polynomial.C_1]
      ring

/-- Polynomial identity `(1 - X) * F_{s,N} = P_{s,N}` in `ℤ[X]` for `1 ≤ s`. -/
theorem one_sub_X_mul_prefixSumPoly {s N : ℕ} (hs : 1 ≤ s) :
    (1 - Polynomial.X) * prefixSumPoly s N = stepPoly s N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [prefixSumPoly_eq_expanded hs hN, stepPoly_def, ite_eq_right hN.ne']
    have hteles : (1 - (Polynomial.X : Polynomial ℤ)) *
        (∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N), Polynomial.X ^ j) =
          Polynomial.X - Polynomial.X ^ (Nat.splitQuot s N + 1) := by
      have hrew : ∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N),
          (1 - (Polynomial.X : Polynomial ℤ)) * Polynomial.X ^ j =
          ∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N),
            ((Polynomial.X : Polynomial ℤ) ^ j - Polynomial.X ^ (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring
      rw [Finset.mul_sum, hrew]
      clear hrew
      induction Nat.splitQuot s N with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ q + 1), ih]
        ring
    have hcalc : (1 - (Polynomial.X : Polynomial ℤ)) *
        (1 + Polynomial.C (s : ℤ) *
            (∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N), Polynomial.X ^ j) +
          Polynomial.C (Nat.splitRem s N : ℤ) * Polynomial.X ^ (Nat.splitQuot s N + 1)) =
        (1 - Polynomial.X) +
          Polynomial.C (s : ℤ) * ((1 - Polynomial.X) *
            ∑ j ∈ Finset.Icc 1 (Nat.splitQuot s N), Polynomial.X ^ j) +
          Polynomial.C (Nat.splitRem s N : ℤ) *
            ((1 - Polynomial.X) * Polynomial.X ^ (Nat.splitQuot s N + 1)) := by ring
    rw [hcalc, hteles]
    simp only [Polynomial.C_sub, Polynomial.C_1]
    have hpow : (Polynomial.X : Polynomial ℤ) ^ (Nat.splitQuot s N + 2) =
        Polynomial.X * Polynomial.X ^ (Nat.splitQuot s N + 1) := by
      rw [pow_succ']
    rw [hpow]
    ring

/-- Power series lift of the prefix polynomial identity:
`(prefixSumPoly s N : PowerSeries ℤ) = (stepPoly s N : PowerSeries ℤ) * invOneSubPow ℤ 1`
for `1 ≤ s`. -/
theorem coe_prefixSumPoly_powerSeries {s N : ℕ} (hs : 1 ≤ s) :
    ((prefixSumPoly s N : Polynomial ℤ) : PowerSeries ℤ) =
      ((stepPoly s N : Polynomial ℤ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ 1).val := by
  have hpoly : (1 - PowerSeries.X : PowerSeries ℤ) *
      ((prefixSumPoly s N : Polynomial ℤ) : PowerSeries ℤ) =
      ((stepPoly s N : Polynomial ℤ) : PowerSeries ℤ) := by
    have h := congrArg (fun p : Polynomial ℤ ↦ (p : PowerSeries ℤ))
      (one_sub_X_mul_prefixSumPoly (N := N) hs)
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      using h
  calc ((prefixSumPoly s N : Polynomial ℤ) : PowerSeries ℤ)
      = ((PowerSeries.invOneSubPow ℤ 1).val * (PowerSeries.invOneSubPow ℤ 1).inv) *
          ((prefixSumPoly s N : Polynomial ℤ) : PowerSeries ℤ) := by
        rw [(PowerSeries.invOneSubPow ℤ 1).val_inv, one_mul]
    _ = (PowerSeries.invOneSubPow ℤ 1).val *
          ((1 - PowerSeries.X : PowerSeries ℤ) *
            ((prefixSumPoly s N : Polynomial ℤ) : PowerSeries ℤ)) := by
        rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one, mul_assoc]
    _ = ((stepPoly s N : Polynomial ℤ) : PowerSeries ℤ) * (PowerSeries.invOneSubPow ℤ 1).val := by
        rw [hpoly, mul_comm]

end Polynomial
